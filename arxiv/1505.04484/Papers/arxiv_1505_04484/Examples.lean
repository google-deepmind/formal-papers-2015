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

public import Papers.arxiv_1505_04484.QSplit
public import Papers.arxiv_1505_04484.BraidCertificates
public import Papers.arxiv_1505_04484.BraidInvariance

/-!
# Certified computations for the examples of Section 3

Section 3 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) reports machine computations of the invariants `W_i` of several closed
braids. This module reproduces three pieces of those computations over an arbitrary field `K`.
Every finite check is carried out in the kernel by `decide`.

## Main definitions

* `braid812B1`, `braid812B2`: the 5-strand braids `b_1` and `b_2` of Example 3.1, both with
  closure the knot `8_{12}`.
* `stabUnknotEx`: the stabilized unknot `BR[5, {-1, -2, 3, -4}]` of Section 3.
* `braid812B1RestrictQ9Iso`, `braid812B2RestrictQ9HomotopyEquiv`, `stabUnknotExRestrictQ3Iso`:
  the normal forms of the pieces of the three complexes in one quantum degree.

## Main results

* `braidDimW_8_12_b1_q9_a1`: `dim W_0^{4, 9, 1} = 1` for `b_1`, and
  `braidDimW_8_12_b1_q9_a3`: `dim W_0^{4, 9, 3} = 0` for `b_1`.
* `braidDimW_8_12_b2_q9_a3`: `dim W_0^{4, 9, 3} = 1` for `b_2`, and
  `braidDimW_8_12_b2_q9_a1`: `dim W_0^{4, 9, 1} = 0` for `b_2`.
* `example_3_1_not_homotopyEquiv`: the complexes of `b_1` and `b_2` are not homotopy equivalent.
* `example_3_1_not_isConj`: `b_1` and `b_2` are not conjugate in the braid group. This uses the
  invariance of the complex under conjugation, proved in `BraidInvariance.lean`.
* `braidDimW_stabUnknotEx_q3_zero`, `braidDimW_stabUnknotEx_q3_step1`: for the stabilized unknot,
  `W_0` vanishes in quantum degree `3`, and `dim W_1^{0, 3, 5} = 1`.

## Method

The complex of a closed braid `w` is `braidAnnularDeformedComplex w K`: the free `K[β]`-module on
the enhanced states of the closure, with differential `d_Kh^0 + β d_Kh^{-2}`. The differential
preserves the quantum grading, so `dim W_i^{s, q, a}` only depends on the summand in quantum
degree `q` (`GradedFreePolyComplex.dimW_eq_dimW_restrictQ`). For `q` at the top of its range this
summand is small, and we determine it by hand in four steps.

1. *Restrict to one quantum degree.* We take `q = 9` for `b_1` and `b_2`, and `q = 3` for the
   stabilized unknot.
2. *Bound the vertices of the cube that contribute.* For a vertex `s` of the cube of resolutions,
   `maxQDeg D s` is the largest quantum degree of an enhanced state over `s`. It is attained only
   by the state all of whose circles are labelled `v_+`, and it does not decrease when a
   `0`-smoothing is replaced by a `1`-smoothing (`maxQDeg_mono_cubeState`). So if the vertex with
   `0`-smoothings exactly at a set `Z` of crossings has `maxQDeg` below `q`, then no vertex with
   `0`-smoothings at all crossings of `Z` contributes to quantum degree `q`.
3. *Enumerate the generators with circle certificates.* The value of `maxQDeg` at a vertex is
   its quantum shift plus its number of circles. A circle certificate (`CircleCert`) for a vertex
   is a labelling of the half-edges of the diagram by circles, checked by `decide`. It gives the
   number of circles, and also the number of essential circles, which is the annular degree of
   the all-`v_+` generator.
4. *Write down the small complex and put it in normal form.* The surviving generators are
   all-`v_+` states. The differential between two of them is nonzero only along an edge of the
   cube that merges two circles, where it is the sign of the edge times `1` if the annular
   degree is preserved and times `β` if it drops by `2`
   (`braidAnnularDeformedComplex_d_merge`). The resulting complex is then identified with a
   direct sum of elementary complexes, and `dim W_i` is read off
   (`braidDimW_eq_of_restrictQ_elemZero`, `braidDimW_eq_of_restrictQ_elemStep`).

In the tables, crossings are numbered from `0` along the braid word, and the Boolean `false`
stands for the `1`-smoothing of a crossing. So the constant function `false` is the top vertex of
the cube, and `PDCode.cubeState S` is the vertex with `1`-smoothings exactly at `S`.

## The three computations

* **`b_1`, quantum degree `9`: one generator.** Only the top vertex contributes. It has five
  circles, one of them essential, so the complex is `0 → K[β] → 0` in tridegree `(4, 9, 1)`.
* **`b_2`, quantum degree `9`: five generators.** They lie over the top vertex, the three
  vertices with a single `0`-smoothing at crossing `8`, `6` or `2`, and the vertex with
  `0`-smoothings at crossings `6` and `8`. The complex is the sum of `0 → K[β] → 0` in tridegree
  `(4, 9, 3)` and two contractible complexes `K[β] → K[β]` with differential `1`.
* **Stabilized unknot, quantum degree `3`: two generators.** They lie over the top vertex and the
  vertex with a single `0`-smoothing at crossing `2`. The complex is `K[β] → K[β]` with
  differential `β`, from tridegree `(0, 3, 5)` to tridegree `(1, 3, 3)`.

The leading terms `t^4 q^9 z` for `b_1` and `t^4 q^9 z^3` for `b_2` are those displayed in
Example 3.1 of the paper, and they distinguish the two braids.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open Polynomial Matrix Finset TauCeti

/-! ### Reading off `dim W_i` from one quantum degree -/

/-- If the quantum degree `q` piece of the complex of the closed braid `w` is homotopy equivalent
to `0 → K[β] → 0` in tridegree `(s₀, q, a₀)`, then `dim W_0^{s, q, a}` is `1` for
`(s, a) = (s₀, a₀)` and `0` otherwise. -/
private theorem braidDimW_eq_of_restrictQ_elemZero {n : ℕ} {w : BraidWord n} {K : Type} [Field K]
    {s₀ q a₀ : ℤ}
    (h : GradedFreePolyComplex.HomotopyEquiv ((braidAnnularDeformedComplex w K).restrictQ q)
      (GradedFreePolyComplex.elemZero (K := K) s₀ q a₀)) (s a : ℤ) :
    braidDimW w K 0 s q a = if s₀ = s ∧ a₀ = a then 1 else 0 := by
  dsimp only [braidDimW]
  rw [GradedFreePolyComplex.dimW_eq_dimW_restrictQ]
  have hred : GradedFreePolyComplex.IsReducedNormalForm [.zero s₀ q a₀] := fun e he => by
    simp only [List.mem_singleton] at he; subst he; trivial
  rw [GradedFreePolyComplex.dimW_eq_of_reducedNormalForm hred
    ⟨h.trans (GradedFreePolyComplex.elemZeroIsoNormalForm s₀ q a₀).toHomotopyEquiv⟩]
  simp [GradedFreePolyComplex.normalFormZeroCount, List.count_singleton]

/-- If the quantum degree `q` piece of the complex of the closed braid `w` is homotopy equivalent
to `K[β] --(β^k)--> K[β]` with `k > 0` and source in tridegree `(s₀, q, a₀)`, then
`dim W_i^{s, q, a}` is `1` for `(i, s, a) = (k, s₀, a₀)` and `0` otherwise. -/
private theorem braidDimW_eq_of_restrictQ_elemStep {n : ℕ} {w : BraidWord n} {K : Type} [Field K]
    {s₀ q a₀ : ℤ} {k : ℕ} (hk : 0 < k)
    (h : GradedFreePolyComplex.HomotopyEquiv ((braidAnnularDeformedComplex w K).restrictQ q)
      (GradedFreePolyComplex.elemStep (K := K) s₀ q a₀ k)) (i : ℕ) (s a : ℤ) :
    braidDimW w K i s q a = if s₀ = s ∧ a₀ = a ∧ k = i then 1 else 0 := by
  dsimp only [braidDimW]
  rw [GradedFreePolyComplex.dimW_eq_dimW_restrictQ]
  have hred : GradedFreePolyComplex.IsReducedNormalForm [.step s₀ q a₀ k] := fun e he => by
    simp only [List.mem_singleton] at he; subst he; exact hk
  rw [GradedFreePolyComplex.dimW_eq_of_reducedNormalForm hred
    ⟨h.trans (GradedFreePolyComplex.elemStepIsoNormalForm s₀ q a₀ k).toHomotopyEquiv⟩]
  cases i with
  | zero => simp [GradedFreePolyComplex.normalFormZeroCount, hk.ne']
  | succ j => simp [GradedFreePolyComplex.normalFormStepCount, List.count_singleton]

/-! ### Vertices of the cube and their maximal quantum degree -/

/-- The top vertex of the cube: every crossing has its `1`-smoothing. -/
private theorem cubeState_univ {m : ℕ} :
    PDCode.cubeState (Finset.univ : Finset (Fin m)) = fun _ => false := by
  funext j; rw [PDCode.cubeState_apply]; simp

/-- The vertex whose only `0`-smoothing is at the crossing `c`. -/
private theorem cubeState_univ_erase {m : ℕ} (c : Fin m) :
    PDCode.cubeState (Finset.univ.erase c) = fun j => decide (j = c) := by
  funext j; rw [PDCode.cubeState_apply]; simp

/-- The vertex whose only `0`-smoothings are at the crossings `c₁` and `c₂`. -/
private theorem cubeState_univ_erase_erase {m : ℕ} (c₁ c₂ : Fin m) :
    PDCode.cubeState ((Finset.univ.erase c₁).erase c₂) = fun j => decide (j = c₁ ∨ j = c₂) := by
  funext j; rw [PDCode.cubeState_apply]
  by_cases h1 : j = c₁ <;> by_cases h2 : j = c₂ <;> simp [h1, h2]

private theorem card_univ_erase {m : ℕ} (c : Fin m) : #(Finset.univ.erase c) = m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]

private theorem card_univ_erase_erase {m : ℕ} (c₁ c₂ : Fin m) :
    #((Finset.univ.erase c₁).erase c₂) = if c₂ = c₁ then m - 1 else m - 2 := by
  split_ifs with h
  · rw [h, Finset.erase_idem, card_univ_erase]
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c₂⟩), card_univ_erase]
    omega

/-- The enhanced state over `s` with every circle labelled `v_+` has quantum degree
`maxQDeg D s`. -/
private theorem enhancedQuantumDegree_const_false {m : ℕ} (D : OrientedPDCode m)
    (s : Fin m → Bool) :
    D.enhancedQuantumDegree ⟨s, fun _ => false⟩ = maxQDeg D s := by
  rw [OrientedPDCode.enhancedQuantumDegree_def, maxQDeg, Khovanov.labelingQuantumDegree_def]
  simp only [Bool.cond_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- An enhanced state over the vertex `s` whose quantum degree is `maxQDeg D s` is the all-`v_+`
state over `s`. -/
private theorem eq_mk_const_false {m : ℕ} {D : OrientedPDCode m}
    {e : D.toPDCode.EnhancedState} {s : Fin m → Bool} {q : ℤ}
    (hq : D.enhancedQuantumDegree e = q) (hs : e.fst = s) (hmax : maxQDeg D s = q) :
    e = ⟨s, fun _ => false⟩ := by
  obtain ⟨s', l⟩ := e
  dsimp only at hs
  subst hs
  obtain rfl : l = fun _ => false :=
    eq_const_false_of_enhancedQuantumDegree_eq_maxQDeg D (hq.trans hmax.symm)
  rfl

/-- If the vertex `s` has a `0`-smoothing at every crossing outside `S`, then its maximal quantum
degree is at most that of the vertex with `0`-smoothings exactly outside `S`. -/
private theorem maxQDeg_le_cubeState {m : ℕ} (D : OrientedPDCode m) (hD : D.toPDCode.IsPlanar)
    {s : Fin m → Bool} {S : Finset (Fin m)} (hs : ∀ c, c ∉ S → s c = true) :
    maxQDeg D s ≤ maxQDeg D (PDCode.cubeState S) := by
  classical
  -- `s` is the vertex with `1`-smoothings exactly at `T`, and `T ⊆ S`.
  let T : Finset (Fin m) := Finset.univ.filter fun j => s j = false
  have hT : PDCode.cubeState T = s := by
    funext j; rw [PDCode.cubeState_apply]; cases hj : s j <;> simp [T, hj]
  have hsub : T ⊆ S := fun j hj => by
    by_contra hjS
    simp [T, hs j hjS] at hj
  exact hT ▸ maxQDeg_mono_cubeState D hD hsub

/-- If the vertex with `0`-smoothings exactly outside `S` does not reach quantum degree `q`, then
an enhanced state of quantum degree `q` has a `1`-smoothing at some crossing outside `S`. -/
private theorem exists_notMem_fst_eq_false {m : ℕ} {D : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) {e : D.toPDCode.EnhancedState} {q : ℤ}
    (hq : D.enhancedQuantumDegree e = q) {S : Finset (Fin m)}
    (hS : maxQDeg D (PDCode.cubeState S) < q) : ∃ c, c ∉ S ∧ e.fst c = false := by
  by_contra hcon
  have hle := maxQDeg_le_cubeState D hD (s := e.fst) (S := S) fun c hc => by
    cases h : e.fst c
    · exact (hcon ⟨c, hc, h⟩).elim
    · rfl
  have hmax := enhancedQuantumDegree_le_maxQDeg D e
  omega

/-- If the vertex with a single `0`-smoothing, at the crossing `c`, does not reach quantum degree
`q`, then every enhanced state of quantum degree `q` has the `1`-smoothing at `c`. -/
private theorem fst_eq_false_of_maxQDeg_erase_lt {m : ℕ} {D : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) {e : D.toPDCode.EnhancedState} {q : ℤ}
    (hq : D.enhancedQuantumDegree e = q) {c : Fin m}
    (hc : maxQDeg D (PDCode.cubeState (Finset.univ.erase c)) < q) : e.fst c = false := by
  obtain ⟨c', hc', h⟩ := exists_notMem_fst_eq_false hD hq hc
  obtain rfl : c' = c := by simpa using hc'
  exact h

/-- If the vertex with exactly two `0`-smoothings, at the crossings `c₁` and `c₂`, does not reach
quantum degree `q`, then every enhanced state of quantum degree `q` has the `1`-smoothing at `c₁`
or at `c₂`. -/
private theorem fst_eq_false_or_of_maxQDeg_erase_erase_lt {m : ℕ} {D : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) {e : D.toPDCode.EnhancedState} {q : ℤ}
    (hq : D.enhancedQuantumDegree e = q) {c₁ c₂ : Fin m}
    (hc : maxQDeg D (PDCode.cubeState ((Finset.univ.erase c₁).erase c₂)) < q) :
    e.fst c₁ = false ∨ e.fst c₂ = false := by
  obtain ⟨c', hc', h⟩ := exists_notMem_fst_eq_false hD hq hc
  by_cases h2 : c' = c₂
  · exact Or.inr (h2 ▸ h)
  · by_cases h1 : c' = c₁
    · exact Or.inl (h1 ▸ h)
    · exact (hc' (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)).elim

/-- The maximal quantum degree at the vertex with `1`-smoothings exactly at `S`, computed from a
circle certificate with `k` circles: it is `|S| + n_+ - 2 n_- + k`. -/
private theorem maxQDeg_cubeState_eq_of_circleCert {m k : ℕ} (D : OrientedPDCode m)
    {S : Finset (Fin m)} {s : Fin m → Bool} (hs : PDCode.cubeState S = s)
    (cert : CircleCert D.toPDCode s k) (h0 : D.toPDCode.crossinglessComponentCount = 0) :
    maxQDeg D (PDCode.cubeState S) =
      (#S : ℤ) + D.positiveCrossingCount - 2 * D.negativeCrossingCount + k := by
  subst hs
  dsimp only [maxQDeg]
  rw [OrientedPDCode.stateQuantumShift_cubeState, cert.card_resolvedCircle, h0, add_zero]

/-! ### Circle certificates from tables -/

/-- Entry `i` of a table `L` of natural numbers, read as an element of `Fin k` (and `0` beyond
the end of the table). -/
private def arrGet {k : ℕ} (L : List ℕ) (i : ℕ) (hk : 0 < k) : Fin k :=
  ⟨L.getD i 0 % k, Nat.mod_lt _ hk⟩

/-- A circle certificate for a vertex `s` of the cube of the closure of `w`, from a table `ep` of
the arc pairing (checked once against `braidEP w`), a table `cid` assigning a circle to every
half-edge and a table `rep` of representatives. The four remaining hypotheses are closed by
`decide`. -/
private def mkBraidCert {n k : ℕ} (w : BraidWord n) (ep : Fin (4 * w.length) → Fin (4 * w.length))
    (hep : ∀ x, braidEP w x = ep x) (s : Fin w.length → Bool)
    (cid : Fin (4 * w.length) → Fin k) (rep : Fin k → Fin (4 * w.length))
    (h1 : ∀ x, cid (ep x) = cid x)
    (h2 : ∀ x, cid (braidSP w s x) = cid x)
    (h3 : ∀ i, cid (rep i) = i)
    (h4 : ∀ x, walkEdge ep (braidSP w s) (2 * w.length) x (rep (cid x)) = true) :
    CircleCert w.closure.toPDCode s k where
  ep := ep
  sp := braidSP w s
  hep := fun x => (braidEP_eq w x).trans (hep x)
  hsp := braidSP_eq w s
  cid := cid
  rep := rep
  hcid_ep := h1
  hcid_sp := h2
  hcid_rep := h3
  hwalk := h4

/-! ### The differential between all-`v_+` generators -/

/-- The matrix entry of the differential `d_Kh^0 + β d_Kh^{-2}` of the complex of a closed
braid. -/
private theorem braidAnnularDeformedComplex_d {n : ℕ} (w : BraidWord n) (K : Type) [Field K]
    (a b : w.closure.toPDCode.EnhancedState) :
    (braidAnnularDeformedComplex w K).d a b =
      Polynomial.C (if (braidAnnularCut w).enhancedAnnularDegree a =
            (braidAnnularCut w).enhancedAnnularDegree b then
          khovanovMatrix w.closure (TauCeti.BraidWord.isPlanar_closure w) K a b else 0) +
      Polynomial.X *
        Polynomial.C (if (braidAnnularCut w).enhancedAnnularDegree a =
            (braidAnnularCut w).enhancedAnnularDegree b - 2 then
          khovanovMatrix w.closure (TauCeti.BraidWord.isPlanar_closure w) K a b else 0) :=
  annularDeformedComplex_d_apply w.closure w.isPlanar_closure (braidAnnularCut w) a b

/-- The differential of the complex of a closed braid raises the homological degree by `1`. -/
private theorem braidAnnularDeformedComplex_d_eq_zero_of_hDeg_ne {n : ℕ} (w : BraidWord n)
    (K : Type) [Field K] (a b : w.closure.toPDCode.EnhancedState)
    (hne : w.closure.stateCochainDegree a.fst ≠ w.closure.stateCochainDegree b.fst + 1) :
    (braidAnnularDeformedComplex w K).d a b = 0 := by
  by_contra h0
  exact hne ((braidAnnularDeformedComplex w K).d_hDeg a b h0)

/-- The differential of the complex of a closed braid preserves the annular degree or lowers it
by `2`. -/
private theorem braidAnnularDeformedComplex_d_eq_zero_of_aDeg_ne {n : ℕ} (w : BraidWord n)
    (K : Type) [Field K] (a b : w.closure.toPDCode.EnhancedState)
    (h0 : (braidAnnularCut w).enhancedAnnularDegree a ≠
      (braidAnnularCut w).enhancedAnnularDegree b)
    (h2 : (braidAnnularCut w).enhancedAnnularDegree a ≠
      (braidAnnularCut w).enhancedAnnularDegree b - 2) :
    (braidAnnularDeformedComplex w K).d a b = 0 := by
  simp [braidAnnularDeformedComplex_d, h0, h2]

/-- The differential along a merge edge, between all-`v_+` generators. Let `s₁ → s₂` be the edge
of the cube that changes the crossing `c` from its `0`-smoothing to its `1`-smoothing, and
suppose that `c` meets two distinct circles of `s₁` (read off from a circle certificate), so that
the edge merges them. Let `m` be the number of `1`-smoothed crossings of `s₁` before `c`, and let
`a₁`, `a₂` be the annular degrees of the two generators. Then the matrix entry is `(-1)^m` if
`a₂ = a₁`, and `(-1)^m β` if `a₂ = a₁ - 2`. -/
private theorem braidAnnularDeformedComplex_d_merge {n k m : ℕ} (w : BraidWord n) (K : Type)
    [Field K] {s₁ s₂ : Fin w.length → Bool} (cert : CircleCert w.closure.toPDCode s₁ k)
    (c : Fin w.length) (hc0 : s₁ c = true) (hc1 : s₂ c = false)
    (hst : ∀ j, j ≠ c → s₁ j = s₂ j)
    (hne : cert.cid ⟨4 * c.val, by omega⟩ ≠ cert.cid ⟨4 * c.val + 2, by omega⟩)
    (hm : ((List.finRange w.length).countP fun b => decide (s₁ b = false ∧ b < c)) = m)
    {a₁ a₂ : ℤ}
    (ha₁ : (braidAnnularCut w).enhancedAnnularDegree ⟨s₁, fun _ => false⟩ = a₁)
    (ha₂ : (braidAnnularCut w).enhancedAnnularDegree ⟨s₂, fun _ => false⟩ = a₂) :
    (braidAnnularDeformedComplex w K).d ⟨s₂, fun _ => false⟩ ⟨s₁, fun _ => false⟩ =
      C ((-1 : K) ^ m) * if a₂ = a₁ then 1 else if a₂ = a₁ - 2 then X else 0 := by
  -- The Khovanov differential sends `v_+ ⊗ v_+` to `v_+`, up to the sign of the edge.
  have hkh : khovanovMatrix w.closure w.isPlanar_closure K
      ⟨s₂, fun _ => false⟩ ⟨s₁, fun _ => false⟩ = (-1 : K) ^ m := by
    rw [khovanovMatrix_const_false_merge w.closure w.isPlanar_closure K hc0 hc1 hst
      (cert.card_circlesAt_eq_two_braid w hne), card_fin_filter_eq_countP, hm]
    simp only [Int.cast_neg, Int.cast_one]
  rw [braidAnnularDeformedComplex_d, ha₁, ha₂, hkh]
  by_cases h0 : a₂ = a₁
  · subst h0
    have h2 : a₂ ≠ a₂ - 2 := by omega
    simp [h2]
  · by_cases h2 : a₂ = a₁ - 2
    · simp [h2, mul_comm]
    · simp [h0, h2]

/-! ### Reindexing a complex along a bijection of bases -/

/-- The complex `C` with its basis relabelled along a bijection `e : C.Basis ≃ ι`. -/
private def reindexComplex {K : Type} [CommRing K] (C : GradedFreePolyComplex K)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : C.Basis ≃ ι) : GradedFreePolyComplex K where
  Basis := ι
  fintypeBasis := inferInstance
  decEqBasis := inferInstance
  hDeg i := C.hDeg (e.symm i)
  qDeg i := C.qDeg (e.symm i)
  aDeg i := C.aDeg (e.symm i)
  d := Matrix.of fun i j => C.d (e.symm i) (e.symm j)
  d_hDeg i j h := C.d_hDeg _ _ h
  d_homog i j := C.d_homog _ _
  d_sq := by
    apply Matrix.ext; intro i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have h0 := congrFun (congrFun C.d_sq (e.symm i)) (e.symm k)
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0
    rw [← Equiv.sum_comp e.symm] at h0
    exact h0

/-- A complex is isomorphic to each of its relabellings. -/
private def reindexComplexIso {K : Type} [CommRing K] (C : GradedFreePolyComplex K)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : C.Basis ≃ ι) :
    GradedFreePolyComplex.Iso C (reindexComplex C e) :=
  GradedFreePolyComplex.isoOfBasisEquiv e
    (fun b => congrArg C.hDeg (e.symm_apply_apply b))
    (fun b => congrArg C.qDeg (e.symm_apply_apply b))
    (fun b => congrArg C.aDeg (e.symm_apply_apply b))
    (fun b₂ b₁ => congrArg₂ C.d (e.symm_apply_apply b₂) (e.symm_apply_apply b₁))

private theorem reindexComplex_restrictQ_aDeg {K : Type} [CommRing K]
    (C : GradedFreePolyComplex K) (q₀ : ℤ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : (C.restrictQ q₀).Basis ≃ ι) (i : ι) :
    (reindexComplex (C.restrictQ q₀) e).aDeg i = C.aDeg (e.symm i).val := rfl

private theorem braidAnnularDeformedComplex_aDeg {n : ℕ} (w : BraidWord n) (K : Type) [Field K]
    (e : w.closure.toPDCode.EnhancedState) :
    (braidAnnularDeformedComplex w K).aDeg e = (braidAnnularCut w).enhancedAnnularDegree e := rfl

/-! ### Example 3.1: the braid `b_1`, quantum degree `9` -/

/-- The braid `b_1` of Example 3.1, a 5-strand braid with closure the knot `8_{12}`:
`BR[5, {-1, 2, -1, -3, 2, 4, -3, 4}]`. -/
@[expose] def braid812B1 : BraidWord 5 :=
  [(0, -1), (1, 1), (0, -1), (2, -1), (1, 1), (3, 1), (2, -1), (3, 1)]

section Braid812B1

-- The arc pairing of the closure of `b_1`, tabulated once and checked against `braidEP`.
private def b1_ep_list : List ℕ :=
  [18, 7, 11, 10, 26, 15, 8, 1, 6, 19, 3, 2, 30, 23, 16, 5,
   14, 27, 0, 9, 29, 28, 24, 13, 22, 31, 4, 17, 21, 20, 12, 25]

private def b1_ep (x : Fin (4 * braid812B1.length)) : Fin (4 * braid812B1.length) :=
  arrGet b1_ep_list x.val (by decide)

private theorem b1_ep_eq : ∀ x, braidEP braid812B1 x = b1_ep x := by decide

-- The closure has four positive and four negative crossings, and every strand meets a crossing.
private theorem b1_pos : braid812B1.closure.positiveCrossingCount = 4 := by
  rw [positiveCrossingCount_closure_eq]; decide

private theorem b1_neg : braid812B1.closure.negativeCrossingCount = 4 := by
  rw [negativeCrossingCount_closure_eq]; decide

private theorem b1_cless : braid812B1.closure.crossinglessComponentCount = 0 := by
  rw [crossinglessComponentCount_closure_eq]; decide

-- The top vertex `b1_s4` of the cube, in homological degree `4`. It has five circles.
private def b1_s4 : Fin braid812B1.length → Bool := fun _ => false

private theorem b1_s4_eq :
    b1_s4 = PDCode.cubeState (Finset.univ : Finset (Fin braid812B1.length)) :=
  cubeState_univ.symm

private def b1_cid_s4 : Fin (4 * braid812B1.length) → Fin 5 := fun x =>
  arrGet [0, 0, 1, 1, 0, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2,
          2, 0, 0, 2, 3, 4, 4, 3, 4, 4, 0, 0, 4, 3, 3, 4] x.val (by decide)

private def b1_rep_s4 : Fin 5 → Fin (4 * braid812B1.length) := fun i =>
  arrGet [0, 2, 5, 12, 21] i.val (by decide)

private def b1_cert_s4 : CircleCert braid812B1.closure.toPDCode b1_s4 5 :=
  mkBraidCert braid812B1 b1_ep b1_ep_eq b1_s4 b1_cid_s4 b1_rep_s4
    (by decide) (by decide) (by decide) (by decide)

-- The eight vertices with a single `0`-smoothing, at the crossing `c`. Each has four circles.
private def b1_excl_data : Fin braid812B1.length → (List ℕ × List ℕ)
  | ⟨0, _⟩ => ([0,0,0,0,0,1,1,0,1,1,0,0,2,2,1,1,1,0,0,1,2,3,3,2,3,3,0,0,3,2,2,3], [0,5,12,21])
  | ⟨1, _⟩ => ([0,0,1,1,0,0,0,0,0,0,1,1,2,2,0,0,0,0,0,0,2,3,3,2,3,3,0,0,3,2,2,3], [0,2,12,21])
  | ⟨2, _⟩ => ([0,0,1,1,0,1,1,0,1,1,1,1,2,2,1,1,1,0,0,1,2,3,3,2,3,3,0,0,3,2,2,3], [0,2,12,21])
  | ⟨3, _⟩ => ([0,0,1,1,0,2,2,0,2,2,1,1,2,2,2,2,2,0,0,2,2,3,3,2,3,3,0,0,3,2,2,3], [0,2,5,21])
  | ⟨4, _⟩ => ([0,0,1,1,0,0,0,0,0,0,1,1,2,2,0,0,0,0,0,0,2,3,3,2,3,3,0,0,3,2,2,3], [0,2,12,21])
  | ⟨5, _⟩ => ([0,0,1,1,0,2,2,0,2,2,1,1,3,3,2,2,2,0,0,2,3,3,3,3,3,3,0,0,3,3,3,3], [0,2,5,12])
  | ⟨6, _⟩ => ([0,0,1,1,0,2,2,0,2,2,1,1,3,3,2,2,2,0,0,2,3,0,0,3,0,0,0,0,0,3,3,0], [0,2,5,12])
  | ⟨7, _⟩ => ([0,0,1,1,0,2,2,0,2,2,1,1,3,3,2,2,2,0,0,2,3,3,3,3,3,3,0,0,3,3,3,3], [0,2,5,12])

private def b1_cert_excl (c : Fin braid812B1.length) :
    CircleCert braid812B1.closure.toPDCode (fun j => decide (j = c)) 4 :=
  mkBraidCert braid812B1 b1_ep b1_ep_eq (fun j => decide (j = c))
    (fun x => arrGet (b1_excl_data c).fst x.val (by decide))
    (fun i => arrGet (b1_excl_data c).snd i.val (by decide))
    (by fin_cases c <;> decide)
    (by fin_cases c <;> decide)
    (by fin_cases c <;> decide)
    (by fin_cases c <;> decide)

-- Maximal quantum degrees: `9` at the top vertex and `7` at the vertices with a single
-- `0`-smoothing. By monotonicity, only the top vertex reaches quantum degree `9`.
private theorem b1_maxQDeg_s4 : maxQDeg braid812B1.closure b1_s4 = 9 := by
  rw [b1_s4_eq, maxQDeg_cubeState_eq_of_circleCert _ b1_s4_eq.symm b1_cert_s4 b1_cless, b1_pos,
    b1_neg, Finset.card_univ, Fintype.card_fin]
  decide

private theorem b1_maxQDeg_excl (c : Fin braid812B1.length) :
    maxQDeg braid812B1.closure (PDCode.cubeState (Finset.univ.erase c)) = 7 := by
  rw [maxQDeg_cubeState_eq_of_circleCert _ (cubeState_univ_erase c) (b1_cert_excl c) b1_cless,
    b1_pos, b1_neg, card_univ_erase]
  decide

-- The single generator `b1_e` in quantum degree `9`: the all-`v_+` state over the top vertex.
private def b1_e : braid812B1.closure.toPDCode.EnhancedState := ⟨b1_s4, fun _ => false⟩

private theorem b1_e_qDeg : braid812B1.closure.enhancedQuantumDegree b1_e = 9 :=
  (enhancedQuantumDegree_const_false _ b1_s4).trans b1_maxQDeg_s4

/-- Every enhanced state of quantum degree `9` is the generator `b1_e`. -/
private theorem b1_q9_eq (e : braid812B1.closure.toPDCode.EnhancedState)
    (hq : braid812B1.closure.enhancedQuantumDegree e = 9) : e = b1_e := by
  have hs : e.fst = b1_s4 := funext fun c =>
    fst_eq_false_of_maxQDeg_erase_lt braid812B1.isPlanar_closure hq
      ((b1_maxQDeg_excl c).trans_lt (by decide))
  exact eq_mk_const_false hq hs b1_maxQDeg_s4

-- The generator has tridegree `(4, 9, 1)`: exactly one of the five circles is essential.
private theorem b1_hDeg_s4 : braid812B1.closure.stateCochainDegree b1_s4 = 4 := by
  rw [b1_s4_eq, OrientedPDCode.stateCochainDegree_cubeState, b1_neg, Finset.card_univ,
    Fintype.card_fin]
  decide

private theorem b1_aDeg_s4 : (braidAnnularCut braid812B1).enhancedAnnularDegree b1_e = 1 :=
  (b1_cert_s4.labelingAnnularDegree_const_false_braid braid812B1 b1_cless).trans (by decide)

/-- The quantum degree `9` piece of the complex of `b_1` is `0 → K[β] → 0` in tridegree
`(4, 9, 1)`, over any field `K`. -/
def braid812B1RestrictQ9Iso (K : Type) [Field K] :
    GradedFreePolyComplex.Iso
      ((braidAnnularDeformedComplex braid812B1 K).restrictQ 9)
      (GradedFreePolyComplex.elemZero (K := K) 4 9 1) :=
  GradedFreePolyComplex.isoOfBasisEquiv
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨⟨fun _ => false, fun _ => false⟩, b1_e_qDeg⟩
      left_inv := fun ⟨e, hq⟩ => Subtype.ext (b1_q9_eq e hq).symm
      right_inv := fun _ => rfl }
    (fun ⟨e, hq⟩ => by obtain rfl := b1_q9_eq e hq; exact b1_hDeg_s4.symm)
    (fun ⟨_, hq⟩ => hq.symm)
    (fun ⟨e, hq⟩ => by obtain rfl := b1_q9_eq e hq; exact b1_aDeg_s4.symm)
    (fun ⟨e₂, hq₂⟩ ⟨e₁, hq₁⟩ => by
      obtain rfl := b1_q9_eq e₂ hq₂
      obtain rfl := b1_q9_eq e₁ hq₁
      -- There is no differential from a generator to itself.
      exact (braidAnnularDeformedComplex_d_eq_zero_of_hDeg_ne braid812B1 K b1_e b1_e
        (by omega)).symm)

/-- **Example 3.1, leading term for `b_1`**: `dim W_0^{4, 9, 1} = 1`, the term `t^4 q^9 z`. -/
theorem braidDimW_8_12_b1_q9_a1 (K : Type) [Field K] :
    braidDimW braid812B1 K 0 4 9 1 = 1 := by
  rw [braidDimW_eq_of_restrictQ_elemZero (braid812B1RestrictQ9Iso K).toHomotopyEquiv]
  decide

/-- For `b_1`, `dim W_0^{4, 9, 3} = 0` over every field `K`. -/
theorem braidDimW_8_12_b1_q9_a3 (K : Type) [Field K] :
    braidDimW braid812B1 K 0 4 9 3 = 0 := by
  rw [braidDimW_eq_of_restrictQ_elemZero (braid812B1RestrictQ9Iso K).toHomotopyEquiv]
  decide

end Braid812B1

/-! ### Example 3.1: the braid `b_2`, quantum degree `9` -/

/-- The braid `b_2` of Example 3.1, a 5-strand braid with closure the knot `8_{12}`:
`BR[5, {-1, 2, -3, 4, -3, 4, -2, -1, 3, 2}]`. -/
@[expose] def braid812B2 : BraidWord 5 :=
  [(0, -1), (1, 1), (2, -1), (3, 1), (2, -1), (3, 1), (1, -1), (0, -1), (2, 1), (1, 1)]

section Braid812B2

-- The arc pairing of the closure of `b_2`, tabulated once and checked against `braidEP`.
private def b2_ep_list : List ℕ :=
  [38, 7, 31, 30, 37, 11, 27, 1, 33, 15, 19, 5, 21, 20, 16, 9, 14, 23, 24, 10,
   13, 12, 32, 17, 18, 35, 28, 6, 26, 39, 3, 2, 22, 8, 36, 25, 34, 4, 0, 29]

private def b2_ep (x : Fin (4 * braid812B2.length)) : Fin (4 * braid812B2.length) :=
  arrGet b2_ep_list x.val (by decide)

private theorem b2_ep_eq : ∀ x, braidEP braid812B2 x = b2_ep x := by decide

-- The closure has five positive and five negative crossings, and every strand meets a crossing.
private theorem b2_pos : braid812B2.closure.positiveCrossingCount = 5 := by
  rw [positiveCrossingCount_closure_eq]; decide

private theorem b2_neg : braid812B2.closure.negativeCrossingCount = 5 := by
  rw [negativeCrossingCount_closure_eq]; decide

private theorem b2_cless : braid812B2.closure.crossinglessComponentCount = 0 := by
  rw [crossinglessComponentCount_closure_eq]; decide

-- The five vertices of the cube that reach quantum degree `9`, named by homological degree:
-- the top vertex `b2_s5`, the vertices `b2_s4a`, `b2_s4b`, `b2_s4c` with a single `0`-smoothing
-- at crossing `8`, `6`, `2`, and the vertex `b2_s3` with `0`-smoothings at crossings `6` and `8`.
private def b2_s5 : Fin braid812B2.length → Bool := fun _ => false
private def b2_s4a : Fin braid812B2.length → Bool := fun j => decide (j = ⟨8, by decide⟩)
private def b2_s4b : Fin braid812B2.length → Bool := fun j => decide (j = ⟨6, by decide⟩)
private def b2_s4c : Fin braid812B2.length → Bool := fun j => decide (j = ⟨2, by decide⟩)
private def b2_s3 : Fin braid812B2.length → Bool :=
  fun j => decide (j = ⟨6, by decide⟩ ∨ j = ⟨8, by decide⟩)

private theorem b2_s5_eq :
    b2_s5 = PDCode.cubeState (Finset.univ : Finset (Fin braid812B2.length)) :=
  cubeState_univ.symm

private theorem b2_s4a_eq :
    b2_s4a = PDCode.cubeState (Finset.univ.erase ⟨8, by decide⟩) :=
  (cubeState_univ_erase ⟨8, by decide⟩).symm

private theorem b2_s4b_eq :
    b2_s4b = PDCode.cubeState (Finset.univ.erase ⟨6, by decide⟩) :=
  (cubeState_univ_erase ⟨6, by decide⟩).symm

private theorem b2_s4c_eq :
    b2_s4c = PDCode.cubeState (Finset.univ.erase ⟨2, by decide⟩) :=
  (cubeState_univ_erase ⟨2, by decide⟩).symm

private theorem b2_s3_eq :
    b2_s3 = PDCode.cubeState ((Finset.univ.erase ⟨6, by decide⟩).erase ⟨8, by decide⟩) :=
  (cubeState_univ_erase_erase ⟨6, by decide⟩ ⟨8, by decide⟩).symm

-- Circle certificates for the five vertices: four circles over `b2_s5`, five circles over each
-- of `b2_s4a`, `b2_s4b`, `b2_s4c`, and six circles over `b2_s3`.
private def b2_cid_s5 : Fin (4 * braid812B2.length) → Fin 4 := fun x =>
  arrGet [0,0,1,1,0,2,2,0,2,2,2,2,2,3,3,2,3,3,2,2,3,2,2,3,2,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2]
    x.val (by decide)

private def b2_cert_s5 : CircleCert braid812B2.closure.toPDCode b2_s5 4 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq b2_s5 b2_cid_s5
    (fun i => arrGet [0, 2, 5, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def b2_cid_s4a : Fin (4 * braid812B2.length) → Fin 5 := fun x =>
  arrGet [0,0,1,1,0,2,2,0,3,3,2,2,3,4,4,3,4,4,2,2,4,3,3,4,2,2,2,2,2,2,1,1,3,3,2,2,2,0,0,2]
    x.val (by decide)

private def b2_cert_s4a : CircleCert braid812B2.closure.toPDCode b2_s4a 5 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq b2_s4a b2_cid_s4a
    (fun i => arrGet [0, 2, 5, 8, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def b2_cid_s4b : Fin (4 * braid812B2.length) → Fin 5 := fun x =>
  arrGet [0,0,1,1,0,2,2,0,3,3,2,2,3,4,4,3,4,4,2,2,4,3,3,4,2,3,3,2,3,3,1,1,3,3,3,3,3,0,0,3]
    x.val (by decide)

private def b2_cert_s4b : CircleCert braid812B2.closure.toPDCode b2_s4b 5 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq b2_s4b b2_cid_s4b
    (fun i => arrGet [0, 2, 5, 8, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def b2_cid_s4c : Fin (4 * braid812B2.length) → Fin 5 := fun x =>
  arrGet [0,0,1,1,0,2,2,0,2,3,3,2,3,4,4,3,4,4,3,3,4,3,3,4,3,3,2,2,2,2,1,1,3,2,2,3,2,0,0,2]
    x.val (by decide)

private def b2_cert_s4c : CircleCert braid812B2.closure.toPDCode b2_s4c 5 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq b2_s4c b2_cid_s4c
    (fun i => arrGet [0, 2, 5, 9, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def b2_cid_s3 : Fin (4 * braid812B2.length) → Fin 6 := fun x =>
  arrGet [0,0,1,1,0,2,2,0,3,3,2,2,3,4,4,3,4,4,2,2,4,3,3,4,2,5,5,2,5,5,1,1,3,3,5,5,5,0,0,5]
    x.val (by decide)

private def b2_cert_s3 : CircleCert braid812B2.closure.toPDCode b2_s3 6 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq b2_s3 b2_cid_s3
    (fun i => arrGet [0, 2, 5, 8, 13, 25] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

-- The seven vertices with a single `0`-smoothing at one of the crossings `0, 1, 3, 4, 5, 7, 9`.
-- Each has three circles.
private def b2_excl_data : Fin 7 → Fin braid812B2.length × List ℕ × List ℕ
  | ⟨0, _⟩ => (⟨0, by decide⟩,
      [0,0,0,0,0,1,1,0,1,1,1,1,1,2,2,1,2,2,1,1,2,1,1,2,1,1,1,1,1,1,0,0,1,1,1,1,1,0,0,1], [0,5,13])
  | ⟨1, _⟩ => (⟨1, by decide⟩,
      [0,0,1,1,0,0,0,0,0,0,0,0,0,2,2,0,2,2,0,0,2,0,0,2,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0], [0,2,13])
  | ⟨2, _⟩ => (⟨3, by decide⟩,
      [0,0,1,1,0,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2], [0,2,5])
  | ⟨3, _⟩ => (⟨4, by decide⟩,
      [0,0,1,1,0,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2], [0,2,5])
  | ⟨4, _⟩ => (⟨5, by decide⟩,
      [0,0,1,1,0,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2], [0,2,5])
  | ⟨5, _⟩ => (⟨7, by decide⟩,
      [0,0,1,1,0,1,1,0,1,1,1,1,1,2,2,1,2,2,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1], [0,2,13])
  | ⟨6, _⟩ => (⟨9, by decide⟩,
      [0,0,1,1,0,0,0,0,0,0,0,0,0,2,2,0,2,2,0,0,2,0,0,2,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0], [0,2,13])

private def b2_cert_excl (idx : Fin 7) :
    CircleCert braid812B2.closure.toPDCode (fun j => decide (j = (b2_excl_data idx).fst)) 3 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq (fun j => decide (j = (b2_excl_data idx).fst))
    (fun x => arrGet (b2_excl_data idx).snd.fst x.val (by decide))
    (fun i => arrGet (b2_excl_data idx).snd.snd i.val (by decide))
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)

-- The two vertices with `0`-smoothings at crossings `2, 6` and at crossings `2, 8`. Each has four
-- circles.
private def b2_cert_excl_2_6 :
    CircleCert braid812B2.closure.toPDCode
      (fun j => decide (j = ⟨2, by decide⟩ ∨ j = ⟨6, by decide⟩)) 4 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq
    (fun j => decide (j = ⟨2, by decide⟩ ∨ j = ⟨6, by decide⟩))
    b2_cid_s5 (fun i => arrGet [0, 2, 5, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def b2_cert_excl_2_8 :
    CircleCert braid812B2.closure.toPDCode
      (fun j => decide (j = ⟨2, by decide⟩ ∨ j = ⟨8, by decide⟩)) 4 :=
  mkBraidCert braid812B2 b2_ep b2_ep_eq
    (fun j => decide (j = ⟨2, by decide⟩ ∨ j = ⟨8, by decide⟩))
    b2_cid_s5 (fun i => arrGet [0, 2, 5, 13] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

-- Maximal quantum degrees: `9` at the five vertices above and `7` at the nine excluded vertices.
-- By monotonicity, a vertex that reaches quantum degree `9` has `1`-smoothings at the crossings
-- `0, 1, 3, 4, 5, 7, 9`, and does not have `0`-smoothings at both `2` and `6`, or both `2` and
-- `8`. This leaves exactly the five vertices above.
private theorem b2_maxQDeg_s5 : maxQDeg braid812B2.closure b2_s5 = 9 := by
  rw [b2_s5_eq, maxQDeg_cubeState_eq_of_circleCert _ b2_s5_eq.symm b2_cert_s5 b2_cless, b2_pos,
    b2_neg, Finset.card_univ, Fintype.card_fin]
  decide

private theorem b2_maxQDeg_s4a : maxQDeg braid812B2.closure b2_s4a = 9 := by
  rw [b2_s4a_eq, maxQDeg_cubeState_eq_of_circleCert _ b2_s4a_eq.symm b2_cert_s4a b2_cless,
    b2_pos, b2_neg, card_univ_erase]
  decide

private theorem b2_maxQDeg_s4b : maxQDeg braid812B2.closure b2_s4b = 9 := by
  rw [b2_s4b_eq, maxQDeg_cubeState_eq_of_circleCert _ b2_s4b_eq.symm b2_cert_s4b b2_cless,
    b2_pos, b2_neg, card_univ_erase]
  decide

private theorem b2_maxQDeg_s4c : maxQDeg braid812B2.closure b2_s4c = 9 := by
  rw [b2_s4c_eq, maxQDeg_cubeState_eq_of_circleCert _ b2_s4c_eq.symm b2_cert_s4c b2_cless,
    b2_pos, b2_neg, card_univ_erase]
  decide

private theorem b2_maxQDeg_s3 : maxQDeg braid812B2.closure b2_s3 = 9 := by
  rw [b2_s3_eq, maxQDeg_cubeState_eq_of_circleCert _ b2_s3_eq.symm b2_cert_s3 b2_cless, b2_pos,
    b2_neg, card_univ_erase_erase]
  decide

private theorem b2_maxQDeg_excl (idx : Fin 7) :
    maxQDeg braid812B2.closure
      (PDCode.cubeState (Finset.univ.erase (b2_excl_data idx).fst)) = 7 := by
  rw [maxQDeg_cubeState_eq_of_circleCert _ (cubeState_univ_erase _) (b2_cert_excl idx) b2_cless,
    b2_pos, b2_neg, card_univ_erase]
  decide

private theorem b2_maxQDeg_excl_2_6 :
    maxQDeg braid812B2.closure
      (PDCode.cubeState ((Finset.univ.erase ⟨2, by decide⟩).erase ⟨6, by decide⟩)) = 7 := by
  rw [maxQDeg_cubeState_eq_of_circleCert _ (cubeState_univ_erase_erase _ _) b2_cert_excl_2_6
    b2_cless, b2_pos, b2_neg, card_univ_erase_erase]
  decide

private theorem b2_maxQDeg_excl_2_8 :
    maxQDeg braid812B2.closure
      (PDCode.cubeState ((Finset.univ.erase ⟨2, by decide⟩).erase ⟨8, by decide⟩)) = 7 := by
  rw [maxQDeg_cubeState_eq_of_circleCert _ (cubeState_univ_erase_erase _ _) b2_cert_excl_2_8
    b2_cless, b2_pos, b2_neg, card_univ_erase_erase]
  decide

/-- The five generators `e₀, …, e₄` of the complex of `b_2` in quantum degree `9`: the all-`v_+`
states over `b2_s3`, `b2_s4a`, `b2_s4b`, `b2_s4c`, `b2_s5`. -/
private def b2_e (i : Fin 5) : braid812B2.closure.toPDCode.EnhancedState :=
  match i with
  | ⟨0, _⟩ => ⟨b2_s3, fun _ => false⟩
  | ⟨1, _⟩ => ⟨b2_s4a, fun _ => false⟩
  | ⟨2, _⟩ => ⟨b2_s4b, fun _ => false⟩
  | ⟨3, _⟩ => ⟨b2_s4c, fun _ => false⟩
  | ⟨4, _⟩ => ⟨b2_s5, fun _ => false⟩

private theorem b2_e_qDeg (i : Fin 5) :
    braid812B2.closure.enhancedQuantumDegree (b2_e i) = 9 := by
  have hmax := enhancedQuantumDegree_const_false braid812B2.closure
  fin_cases i
  exacts [(hmax b2_s3).trans b2_maxQDeg_s3, (hmax b2_s4a).trans b2_maxQDeg_s4a,
    (hmax b2_s4b).trans b2_maxQDeg_s4b, (hmax b2_s4c).trans b2_maxQDeg_s4c,
    (hmax b2_s5).trans b2_maxQDeg_s5]

/-- Two vertices that have the `1`-smoothing at the crossings `0, 1, 3, 4, 5, 7, 9` and agree at
the crossings `2`, `6` and `8` are equal. -/
private theorem b2_state_ext {s t : Fin braid812B2.length → Bool}
    (hs : ∀ idx, s (b2_excl_data idx).fst = false)
    (ht : ∀ idx, t (b2_excl_data idx).fst = false)
    (h2 : s ⟨2, by decide⟩ = t ⟨2, by decide⟩) (h6 : s ⟨6, by decide⟩ = t ⟨6, by decide⟩)
    (h8 : s ⟨8, by decide⟩ = t ⟨8, by decide⟩) : s = t := by
  have h (idx : Fin 7) : s (b2_excl_data idx).fst = t (b2_excl_data idx).fst :=
    (hs idx).trans (ht idx).symm
  funext j
  fin_cases j
  exacts [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h2, h ⟨2, by decide⟩, h ⟨3, by decide⟩,
    h ⟨4, by decide⟩, h6, h ⟨5, by decide⟩, h8, h ⟨6, by decide⟩]

/-- Every enhanced state of quantum degree `9` is one of the five generators `e₀, …, e₄`. -/
private theorem b2_q9_mem (e : braid812B2.closure.toPDCode.EnhancedState)
    (hq : braid812B2.closure.enhancedQuantumDegree e = 9) :
    ∃ i : Fin 5, e = b2_e i := by
  have hD := braid812B2.isPlanar_closure
  -- The crossings `0, 1, 3, 4, 5, 7, 9` have their `1`-smoothing.
  have hexcl : ∀ idx, e.fst (b2_excl_data idx).fst = false := fun idx =>
    fst_eq_false_of_maxQDeg_erase_lt hD hq ((b2_maxQDeg_excl idx).trans_lt (by decide))
  -- A `0`-smoothing at the crossing `2` excludes `0`-smoothings at the crossings `6` and `8`.
  have h26 := fst_eq_false_or_of_maxQDeg_erase_erase_lt hD hq
    (b2_maxQDeg_excl_2_6.trans_lt (by decide))
  have h28 := fst_eq_false_or_of_maxQDeg_erase_erase_lt hD hq
    (b2_maxQDeg_excl_2_8.trans_lt (by decide))
  cases h2 : e.fst ⟨2, by decide⟩
  · cases h6 : e.fst ⟨6, by decide⟩ <;> cases h8 : e.fst ⟨8, by decide⟩
    · exact ⟨⟨4, by decide⟩,
        eq_mk_const_false hq (b2_state_ext (t := b2_s5) hexcl (by decide) h2 h6 h8) b2_maxQDeg_s5⟩
    · exact ⟨⟨1, by decide⟩,
        eq_mk_const_false hq (b2_state_ext (t := b2_s4a) hexcl (by decide) h2 h6 h8) b2_maxQDeg_s4a⟩
    · exact ⟨⟨2, by decide⟩,
        eq_mk_const_false hq (b2_state_ext (t := b2_s4b) hexcl (by decide) h2 h6 h8) b2_maxQDeg_s4b⟩
    · exact ⟨⟨0, by decide⟩,
        eq_mk_const_false hq (b2_state_ext (t := b2_s3) hexcl (by decide) h2 h6 h8) b2_maxQDeg_s3⟩
  · have h6 : e.fst ⟨6, by decide⟩ = false := h26.resolve_left (by simp [h2])
    have h8 : e.fst ⟨8, by decide⟩ = false := h28.resolve_left (by simp [h2])
    exact ⟨⟨3, by decide⟩,
      eq_mk_const_false hq (b2_state_ext (t := b2_s4c) hexcl (by decide) h2 h6 h8) b2_maxQDeg_s4c⟩

private theorem b2_e_injective : Function.Injective b2_e := by
  intro i j h
  have hf := congrArg Sigma.fst h
  have h2 := congrFun hf ⟨2, by decide⟩
  have h6 := congrFun hf ⟨6, by decide⟩
  have h8 := congrFun hf ⟨8, by decide⟩
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [b2_e, b2_s3, b2_s4a, b2_s4b, b2_s4c, b2_s5] at h2 h6 h8)

/-- The numbering `e₀, …, e₄` of the basis of the complex of `b_2` in quantum degree `9`. -/
private def b2_basisEquiv (K : Type) [Field K] :
    ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9).Basis ≃ Fin 5 :=
  (Equiv.ofBijective (fun i : Fin 5 =>
      (⟨b2_e i, b2_e_qDeg i⟩ : ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9).Basis))
    ⟨fun _ _ h => b2_e_injective (congrArg Subtype.val h),
     fun ⟨e, hq⟩ => by obtain ⟨i, rfl⟩ := b2_q9_mem e hq; exact ⟨i, rfl⟩⟩).symm

-- Homological degrees of the five vertices: the number of `1`-smoothings minus `n_- = 5`.
private theorem b2_hDeg_s5 : braid812B2.closure.stateCochainDegree b2_s5 = 5 := by
  rw [b2_s5_eq, OrientedPDCode.stateCochainDegree_cubeState, b2_neg, Finset.card_univ,
    Fintype.card_fin]
  decide

private theorem b2_hDeg_s4a : braid812B2.closure.stateCochainDegree b2_s4a = 4 := by
  rw [b2_s4a_eq, OrientedPDCode.stateCochainDegree_cubeState, b2_neg, card_univ_erase]
  decide

private theorem b2_hDeg_s4b : braid812B2.closure.stateCochainDegree b2_s4b = 4 := by
  rw [b2_s4b_eq, OrientedPDCode.stateCochainDegree_cubeState, b2_neg, card_univ_erase]
  decide

private theorem b2_hDeg_s4c : braid812B2.closure.stateCochainDegree b2_s4c = 4 := by
  rw [b2_s4c_eq, OrientedPDCode.stateCochainDegree_cubeState, b2_neg, card_univ_erase]
  decide

private theorem b2_hDeg_s3 : braid812B2.closure.stateCochainDegree b2_s3 = 3 := by
  rw [b2_s3_eq, OrientedPDCode.stateCochainDegree_cubeState, b2_neg,
    card_univ_erase_erase]
  decide

private theorem b2_e_hDeg (i : Fin 5) :
    braid812B2.closure.stateCochainDegree (b2_e i).fst =
      match i.val with | 0 => 3 | 4 => 5 | _ => 4 := by
  fin_cases i
  exacts [b2_hDeg_s3, b2_hDeg_s4a, b2_hDeg_s4b, b2_hDeg_s4c, b2_hDeg_s5]

-- Annular degrees of the five generators, that is, the numbers of essential circles: three
-- over `b2_s4c` and one over each of the other four vertices.
private theorem b2_aDeg_s5 :
    (braidAnnularCut braid812B2).enhancedAnnularDegree ⟨b2_s5, fun _ => false⟩ = 1 :=
  (b2_cert_s5.labelingAnnularDegree_const_false_braid braid812B2 b2_cless).trans (by decide)

private theorem b2_aDeg_s4a :
    (braidAnnularCut braid812B2).enhancedAnnularDegree ⟨b2_s4a, fun _ => false⟩ = 1 :=
  (b2_cert_s4a.labelingAnnularDegree_const_false_braid braid812B2 b2_cless).trans (by decide)

private theorem b2_aDeg_s4b :
    (braidAnnularCut braid812B2).enhancedAnnularDegree ⟨b2_s4b, fun _ => false⟩ = 1 :=
  (b2_cert_s4b.labelingAnnularDegree_const_false_braid braid812B2 b2_cless).trans (by decide)

private theorem b2_aDeg_s4c :
    (braidAnnularCut braid812B2).enhancedAnnularDegree ⟨b2_s4c, fun _ => false⟩ = 3 :=
  (b2_cert_s4c.labelingAnnularDegree_const_false_braid braid812B2 b2_cless).trans (by decide)

private theorem b2_aDeg_s3 :
    (braidAnnularCut braid812B2).enhancedAnnularDegree ⟨b2_s3, fun _ => false⟩ = 1 :=
  (b2_cert_s3.labelingAnnularDegree_const_false_braid braid812B2 b2_cless).trans (by decide)

private theorem b2_e_aDeg (i : Fin 5) :
    (braidAnnularCut braid812B2).enhancedAnnularDegree (b2_e i) =
      match i.val with | 3 => 3 | _ => 1 := by
  fin_cases i
  exacts [b2_aDeg_s3, b2_aDeg_s4a, b2_aDeg_s4b, b2_aDeg_s4c, b2_aDeg_s5]

/-- The differential between the five generators of the complex of `b_2` in quantum degree `9`:
`d e₀ = e₁ - e₂`, `d e₁ = e₄`, `d e₂ = e₄` and `d e₃ = β e₄`, where `eᵢ = b2_e i`. -/
private theorem b2_d_table (K : Type) [Field K] (i j : Fin 5) :
    (braidAnnularDeformedComplex braid812B2 K).d (b2_e i) (b2_e j) =
      match i.val, j.val with
      | 1, 0 => 1
      | 2, 0 => -1
      | 4, 1 => 1
      | 4, 2 => 1
      | 4, 3 => Polynomial.X
      | _, _ => 0 := by
  have hzero := braidAnnularDeformedComplex_d_eq_zero_of_hDeg_ne braid812B2 K
  -- Nineteen of the entries vanish because the homological degree does not rise by `1`.
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    try exact hzero _ _ (by simp only [b2_e_hDeg]; decide)
  · -- `e₀ → e₁`: the crossing `6` merges two circles, with sign `(-1)^6`.
    refine (braidAnnularDeformedComplex_d_merge (m := 6) braid812B2 K b2_cert_s3
      ⟨6, by decide⟩ (s₂ := b2_s4a) (by decide) (by decide) (by decide) (by decide)
      (by decide) b2_aDeg_s3 b2_aDeg_s4a).trans ?_
    norm_num
  · -- `e₀ → e₂`: the crossing `8` merges two circles, with sign `(-1)^7`.
    refine (braidAnnularDeformedComplex_d_merge (m := 7) braid812B2 K b2_cert_s3
      ⟨8, by decide⟩ (s₂ := b2_s4b) (by decide) (by decide) (by decide) (by decide)
      (by decide) b2_aDeg_s3 b2_aDeg_s4b).trans ?_
    norm_num
  · -- `e₀ → e₃`: no entry, since the annular degree would rise from `1` to `3`.
    exact braidAnnularDeformedComplex_d_eq_zero_of_aDeg_ne braid812B2 K _ _
      (by simp only [b2_e_aDeg]; decide) (by simp only [b2_e_aDeg]; decide)
  · -- `e₁ → e₄`: the crossing `8` merges two circles, with sign `(-1)^8`.
    refine (braidAnnularDeformedComplex_d_merge (m := 8) braid812B2 K b2_cert_s4a
      ⟨8, by decide⟩ (s₂ := b2_s5) (by decide) (by decide) (by decide) (by decide)
      (by decide) b2_aDeg_s4a b2_aDeg_s5).trans ?_
    norm_num
  · -- `e₂ → e₄`: the crossing `6` merges two circles, with sign `(-1)^6`.
    refine (braidAnnularDeformedComplex_d_merge (m := 6) braid812B2 K b2_cert_s4b
      ⟨6, by decide⟩ (s₂ := b2_s5) (by decide) (by decide) (by decide) (by decide)
      (by decide) b2_aDeg_s4b b2_aDeg_s5).trans ?_
    norm_num
  · -- `e₃ → e₄`: the crossing `2` merges two essential circles into an inessential one, with
    -- sign `(-1)^2`. The annular degree drops from `3` to `1`, so the entry is `β`.
    refine (braidAnnularDeformedComplex_d_merge (m := 2) braid812B2 K b2_cert_s4c
      ⟨2, by decide⟩ (s₂ := b2_s5) (by decide) (by decide) (by decide) (by decide)
      (by decide) b2_aDeg_s4c b2_aDeg_s5).trans ?_
    norm_num

/-
The complex of `b_2` in quantum degree `9`, and its normal form.

Write `e₀, …, e₄` for the generators `b2_e 0, …, b2_e 4`. They have homological degrees
`3, 4, 4, 4, 5` and annular degrees `1, 1, 1, 3, 1`. By `b2_d_table` the differential is

    d e₀ = e₁ - e₂,      d e₁ = e₄,      d e₂ = e₄,      d e₃ = β e₄.

Consider the new basis

    f₀ = e₀,    f₁ = e₁ - e₂,    f₂ = e₁,    f₃ = e₃ - β e₁,    f₄ = e₄.

It is homogeneous, with the same degrees as `e₀, …, e₄`, and

    d f₀ = f₁,      d f₂ = f₄,      d f₁ = d f₃ = d f₄ = 0.

So the complex is the direct sum of `0 → K[β] f₃ → 0` in tridegree `(4, 9, 3)` and of the two
contractible complexes `K[β] f₀ → K[β] f₁` and `K[β] f₂ → K[β] f₄` with differential `1`. This is
the complex `b2_model`, with its basis numbered by `b2_model_equiv`.

The matrix `b2_gMat` has the vectors `f₀, …, f₄` as its columns, and `b2_fMat` is its inverse:

               ⎡ 1   0   0   0   0 ⎤                 ⎡ 1   0   0   0   0 ⎤
               ⎢ 0   1   1  -β   0 ⎥                 ⎢ 0   0  -1   0   0 ⎥
    b2_gMat =  ⎢ 0  -1   0   0   0 ⎥ ,    b2_fMat =  ⎢ 0   1   1   β   0 ⎥ .
               ⎢ 0   0   0   1   0 ⎥                 ⎢ 0   0   0   1   0 ⎥
               ⎣ 0   0   0   0   1 ⎦                 ⎣ 0   0   0   0   1 ⎦

They are the chain maps `b2_gHom` and `b2_fHom`, and together they form the isomorphism `b2_iso5`.
-/

/-- The normal form of the complex of `b_2` in quantum degree `9`: the direct sum of
`0 → K[β] → 0` in tridegree `(4, 9, 3)` and two contractible complexes `K[β] --1--> K[β]`. -/
private def b2_model (K : Type) [Field K] : GradedFreePolyComplex K :=
  ((GradedFreePolyComplex.elemZero (K := K) 4 9 3).directSum
    (GradedFreePolyComplex.elemStep (K := K) 3 9 1 0)).directSum
    (GradedFreePolyComplex.elemStep (K := K) 4 9 1 0)

/-- The numbering `f₀, …, f₄` of the basis of `b2_model`. -/
private def b2_model_equiv (K : Type) [Field K] : (b2_model K).Basis ≃ Fin 5 where
  toFun
    | .inl (.inl _) => ⟨3, by decide⟩
    | .inl (.inr false) => ⟨0, by decide⟩
    | .inl (.inr true) => ⟨1, by decide⟩
    | .inr false => ⟨2, by decide⟩
    | .inr true => ⟨4, by decide⟩
  invFun
    | ⟨0, _⟩ => .inl (.inr false)
    | ⟨1, _⟩ => .inl (.inr true)
    | ⟨2, _⟩ => .inr false
    | ⟨3, _⟩ => .inl (.inl PUnit.unit)
    | ⟨4, _⟩ => .inr true
  left_inv x := by
    rcases x with (x | b) | b
    · cases x; rfl
    · cases b <;> rfl
    · cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The change of basis from `e₀, …, e₄` to `f₀, …, f₄`: column `j` holds the coordinates of `eⱼ`
in the basis `f₀, …, f₄`. -/
private def b2_fMat (K : Type) [Field K] : Matrix (Fin 5) (Fin 5) K[X] :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => 1
    | 1, 2 => -1
    | 2, 1 => 1
    | 2, 2 => 1
    | 2, 3 => Polynomial.X
    | 3, 3 => 1
    | 4, 4 => 1
    | _, _ => 0

/-- The inverse change of basis: column `j` holds the coordinates of `fⱼ` in the basis
`e₀, …, e₄`. -/
private def b2_gMat (K : Type) [Field K] : Matrix (Fin 5) (Fin 5) K[X] :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 1, 3 => -Polynomial.X
    | 2, 1 => -1
    | 3, 3 => 1
    | 4, 4 => 1
    | _, _ => 0

-- The gradings and the differential of `b2_model` in the numbering `f₀, …, f₄`.
private theorem b2_model_hDeg_reindex (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex (b2_model K) (b2_model_equiv K)).hDeg i =
      match i.val with | 0 => 3 | 4 => 5 | _ => 4 := by
  fin_cases i <;> rfl

private theorem b2_model_qDeg_reindex (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex (b2_model K) (b2_model_equiv K)).qDeg i = 9 := by
  fin_cases i <;> rfl

private theorem b2_model_aDeg_reindex (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex (b2_model K) (b2_model_equiv K)).aDeg i =
      match i.val with | 3 => 3 | _ => 1 := by
  fin_cases i <;> rfl

private theorem b2_model_equiv_symm (K : Type) [Field K] (i : Fin 5) :
    (b2_model_equiv K).symm i = match i.val with
      | 0 => .inl (.inr false)
      | 1 => .inl (.inr true)
      | 2 => .inr false
      | 3 => .inl (.inl PUnit.unit)
      | _ => .inr true := by
  fin_cases i <;> rfl

private theorem b2_model_d_reindex (K : Type) [Field K] (i j : Fin 5) :
    (reindexComplex (b2_model K) (b2_model_equiv K)).d i j =
      match i.val, j.val with | 1, 0 => 1 | 4, 2 => 1 | _, _ => 0 := by
  dsimp only [reindexComplex, Matrix.of_apply]
  rw [b2_model_equiv_symm, b2_model_equiv_symm]
  fin_cases i <;> fin_cases j <;>
    simp only [b2_model, GradedFreePolyComplex.directSum, GradedFreePolyComplex.elemZero,
      GradedFreePolyComplex.elemStep, pow_zero] <;>
    rfl

-- The gradings and the differential of the complex of `b_2` in quantum degree `9`, in the
-- numbering `e₀, …, e₄`.
private theorem b2_basisEquiv_symm_val (K : Type) [Field K] (i : Fin 5) :
    ((b2_basisEquiv K).symm i).val = b2_e i := rfl

private theorem b2_C5_hDeg (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
      (b2_basisEquiv K)).hDeg i = match i.val with | 0 => 3 | 4 => 5 | _ => 4 :=
  (congrArg (braidAnnularDeformedComplex braid812B2 K).hDeg
    (b2_basisEquiv_symm_val K i)).trans (b2_e_hDeg i)

private theorem b2_C5_qDeg (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
      (b2_basisEquiv K)).qDeg i = 9 :=
  (congrArg (braidAnnularDeformedComplex braid812B2 K).qDeg
    (b2_basisEquiv_symm_val K i)).trans (b2_e_qDeg i)

private theorem b2_C5_aDeg (K : Type) [Field K] (i : Fin 5) :
    (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
      (b2_basisEquiv K)).aDeg i = match i.val with | 3 => 3 | _ => 1 := by
  rw [reindexComplex_restrictQ_aDeg, b2_basisEquiv_symm_val, braidAnnularDeformedComplex_aDeg]
  exact b2_e_aDeg i

private theorem b2_C5_d (K : Type) [Field K] (i j : Fin 5) :
    (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
      (b2_basisEquiv K)).d i j =
      match i.val, j.val with
      | 1, 0 => 1 | 2, 0 => -1 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => Polynomial.X | _, _ => 0 :=
  (congrArg₂ (braidAnnularDeformedComplex braid812B2 K).d
    (b2_basisEquiv_symm_val K i) (b2_basisEquiv_symm_val K j)).trans (b2_d_table K i j)

private theorem isHomogEntry_neg_one {K : Type} [Field K] (q a : ℤ) :
    IsHomogEntry q a q a (-1 : K[X]) := by
  simpa using isHomogEntry_C_mul_X_pow (K := K) (q₁ := q) (a₁ := a) (q₂ := q) (a₂ := a)
    (-1 : K) 0 rfl (by omega)

/-- The chain map with matrix `b2_fMat`, from the complex of `b_2` in quantum degree `9` to its
normal form. -/
private def b2_fHom (K : Type) [Field K] :
    GradedFreePolyComplex.Hom
      (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
        (b2_basisEquiv K))
      (reindexComplex (b2_model K) (b2_model_equiv K)) where
  mat := b2_fMat K
  hDeg_eq := fun (r : Fin 5) (c : Fin 5) hne => by
    rw [b2_model_hDeg_reindex, b2_C5_hDeg]
    fin_cases r <;> fin_cases c <;> simp [b2_fMat] at hne ⊢
  homog := fun (r : Fin 5) (c : Fin 5) => by
    rw [b2_C5_qDeg, b2_C5_aDeg, b2_model_qDeg_reindex, b2_model_aDeg_reindex]
    have hhom_X : IsHomogEntry 9 3 9 1 (Polynomial.X : K[X]) := by
      simpa using isHomogEntry_X_pow (K := K) (q₁ := 9) (a₁ := 3) (q₂ := 9) (a₂ := 1) 1 rfl
        (by omega)
    fin_cases r <;> fin_cases c <;> dsimp [b2_fMat]
    all_goals first
      | exact isHomogEntry_zero _ _ _ _
      | exact isHomogEntry_one_of_eq rfl rfl
      | exact isHomogEntry_neg_one _ _
      | exact hhom_X
  comm := by
    apply Matrix.ext; intro (r : Fin 5) (c : Fin 5)
    -- Expand matrix multiplication over `Fin 5`.
    change ∑ k : Fin 5, (reindexComplex (b2_model K) (b2_model_equiv K)).d r k * b2_fMat K k c =
      ∑ k : Fin 5, b2_fMat K r k *
        (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
          (b2_basisEquiv K)).d k c
    simp only [Fin.sum_univ_five, b2_model_d_reindex, b2_C5_d]
    fin_cases r <;> fin_cases c <;> simp [b2_fMat]

/-- The chain map with matrix `b2_gMat`, inverse to `b2_fHom`. -/
private def b2_gHom (K : Type) [Field K] :
    GradedFreePolyComplex.Hom
      (reindexComplex (b2_model K) (b2_model_equiv K))
      (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
        (b2_basisEquiv K)) where
  mat := b2_gMat K
  hDeg_eq := fun (r : Fin 5) (c : Fin 5) hne => by
    rw [b2_C5_hDeg, b2_model_hDeg_reindex]
    fin_cases r <;> fin_cases c <;> simp [b2_gMat] at hne ⊢
  homog := fun (r : Fin 5) (c : Fin 5) => by
    rw [b2_C5_qDeg, b2_C5_aDeg, b2_model_qDeg_reindex, b2_model_aDeg_reindex]
    have hhom_negX : IsHomogEntry 9 3 9 1 (-Polynomial.X : K[X]) := by
      simpa using isHomogEntry_C_mul_X_pow (K := K) (q₁ := 9) (a₁ := 3) (q₂ := 9) (a₂ := 1)
        (-1 : K) 1 rfl (by omega)
    fin_cases r <;> fin_cases c <;> dsimp [b2_gMat]
    all_goals first
      | exact isHomogEntry_zero _ _ _ _
      | exact isHomogEntry_one_of_eq rfl rfl
      | exact isHomogEntry_neg_one _ _
      | exact hhom_negX
  comm := by
    apply Matrix.ext; intro (r : Fin 5) (c : Fin 5)
    -- Expand matrix multiplication over `Fin 5`.
    change ∑ k : Fin 5,
        (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
          (b2_basisEquiv K)).d r k * b2_gMat K k c =
      ∑ k : Fin 5, b2_gMat K r k * (reindexComplex (b2_model K) (b2_model_equiv K)).d k c
    simp only [Fin.sum_univ_five, b2_C5_d, b2_model_d_reindex]
    fin_cases r <;> fin_cases c <;> simp [b2_gMat]

/-- The complex of `b_2` in quantum degree `9` is isomorphic to its normal form `b2_model`, both
with bases numbered by `Fin 5`. -/
private def b2_iso5 (K : Type) [Field K] :
    GradedFreePolyComplex.Iso
      (reindexComplex ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
        (b2_basisEquiv K))
      (reindexComplex (b2_model K) (b2_model_equiv K)) where
  hom := b2_fHom K
  inv := b2_gHom K
  inv_comp_hom := by
    apply GradedFreePolyComplex.Hom.ext
    rw [GradedFreePolyComplex.Hom.comp_mat, GradedFreePolyComplex.Hom.id_mat]
    apply Matrix.ext; intro (r : Fin 5) (c : Fin 5)
    -- Expand `gMat * fMat = 1` entrywise over `Fin 5`.
    change ∑ k : Fin 5, b2_gMat K r k * b2_fMat K k c = (if r = c then (1 : K[X]) else 0)
    simp only [Fin.sum_univ_five]
    fin_cases r <;> fin_cases c <;> simp [b2_fMat, b2_gMat]
  hom_comp_inv := by
    apply GradedFreePolyComplex.Hom.ext
    rw [GradedFreePolyComplex.Hom.comp_mat, GradedFreePolyComplex.Hom.id_mat]
    apply Matrix.ext; intro (r : Fin 5) (c : Fin 5)
    -- Expand `fMat * gMat = 1` entrywise over `Fin 5`.
    change ∑ k : Fin 5, b2_fMat K r k * b2_gMat K k c = (if r = c then (1 : K[X]) else 0)
    simp only [Fin.sum_univ_five]
    fin_cases r <;> fin_cases c <;> simp [b2_fMat, b2_gMat]

/-- The quantum degree `9` piece of the complex of `b_2` has five generators. It is isomorphic to
the direct sum of `0 → K[β] → 0` in tridegree `(4, 9, 3)` and two contractible complexes, hence
homotopy equivalent to `0 → K[β] → 0` in tridegree `(4, 9, 3)`, over any field `K`. -/
def braid812B2RestrictQ9HomotopyEquiv (K : Type) [Field K] :
    GradedFreePolyComplex.HomotopyEquiv
      ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
      (GradedFreePolyComplex.elemZero (K := K) 4 9 3) :=
  let isoC := reindexComplexIso ((braidAnnularDeformedComplex braid812B2 K).restrictQ 9)
    (b2_basisEquiv K)
  let isoM := reindexComplexIso (b2_model K) (b2_model_equiv K)
  ((isoC.trans ((b2_iso5 K).trans isoM.symm)).toHomotopyEquiv).trans
    ((GradedFreePolyComplex.directSumElemStepZeroHomotopyEquiv _ 4 9 1).trans
      (GradedFreePolyComplex.directSumElemStepZeroHomotopyEquiv _ 3 9 1))

/-- **Example 3.1, leading term for `b_2`**: `dim W_0^{4, 9, 3} = 1`, the term
`t^4 q^9 z^3`. -/
theorem braidDimW_8_12_b2_q9_a3 (K : Type) [Field K] :
    braidDimW braid812B2 K 0 4 9 3 = 1 := by
  rw [braidDimW_eq_of_restrictQ_elemZero (braid812B2RestrictQ9HomotopyEquiv K)]
  decide

/-- For `b_2`, `dim W_0^{4, 9, 1} = 0` over every field `K`. -/
theorem braidDimW_8_12_b2_q9_a1 (K : Type) [Field K] :
    braidDimW braid812B2 K 0 4 9 1 = 0 := by
  rw [braidDimW_eq_of_restrictQ_elemZero (braid812B2RestrictQ9HomotopyEquiv K)]
  decide

/-- **Example 3.1, the invariants differ**: the complexes of the two 5-strand braids `b_1` and
`b_2` with closure `8_{12}` are not homotopy equivalent, over any field `K`. They are told apart
by the leading terms `t^4 q^9 z` and `t^4 q^9 z^3` of `dim W_0`. -/
theorem example_3_1_not_homotopyEquiv (K : Type) [Field K] :
    ¬ Nonempty (GradedFreePolyComplex.HomotopyEquiv
      (braidAnnularDeformedComplex braid812B1 K)
      (braidAnnularDeformedComplex braid812B2 K)) := by
  rintro ⟨e⟩
  have h := GradedFreePolyComplex.dimW_eq_of_homotopyEquiv e 0 4 9 1
  -- Fold `(braidAnnularDeformedComplex _ _).dimW` into `braidDimW`.
  change braidDimW braid812B1 K 0 4 9 1 = braidDimW braid812B2 K 0 4 9 1 at h
  rw [braidDimW_8_12_b1_q9_a1 K, braidDimW_8_12_b2_q9_a1 K] at h
  omega

/-- **Example 3.1**: "the closures are not isotopic as annular links, so the braids are
non-conjugate". The 5-strand braids `b_1` and `b_2` are not conjugate in the braid group
`TauCeti.BraidGroup 5`. -/
theorem example_3_1_not_isConj :
    ¬ IsConj braid812B1.toBraid braid812B2.toBraid := fun hconj =>
  example_3_1_not_homotopyEquiv ℚ
    (braidAnnularDeformedComplex_homotopyEquiv_of_isConj braid812B1 braid812B2 hconj)

end Braid812B2

/-! ### The stabilized unknot of Section 3, quantum degree `3` -/

/-- The stabilized unknot of Section 3:
`Stabilization[BR[1, {}], {-1, -1, 1, -1}] = BR[5, {-1, -2, 3, -4}]`. -/
@[expose] def stabUnknotEx : BraidWord 5 :=
  [(0, -1), (1, -1), (2, 1), (3, -1)]

section StabUnknotEx

-- The arc pairing of the closure, tabulated once and checked against `braidEP`.
private def su_ep_list : List ℕ :=
  [6, 7, 3, 2, 10, 11, 0, 1, 14, 15, 4, 5, 13, 12, 8, 9]

private def su_ep (x : Fin (4 * stabUnknotEx.length)) : Fin (4 * stabUnknotEx.length) :=
  arrGet su_ep_list x.val (by decide)

private theorem su_ep_eq : ∀ x, braidEP stabUnknotEx x = su_ep x := by decide

-- The closure has one positive and three negative crossings, and every strand meets a crossing.
private theorem su_pos : stabUnknotEx.closure.positiveCrossingCount = 1 := by
  rw [positiveCrossingCount_closure_eq]; decide

private theorem su_neg : stabUnknotEx.closure.negativeCrossingCount = 3 := by
  rw [negativeCrossingCount_closure_eq]; decide

private theorem su_cless : stabUnknotEx.closure.crossinglessComponentCount = 0 := by
  rw [crossinglessComponentCount_closure_eq]; decide

-- The two vertices of the cube that reach quantum degree `3`, named by homological degree: the
-- top vertex `su_s1` and the vertex `su_s0` with a single `0`-smoothing at the crossing `2`.
private def su_s1 : Fin stabUnknotEx.length → Bool := fun _ => false
private def su_s0 : Fin stabUnknotEx.length → Bool := fun j => decide (j = ⟨2, by decide⟩)

private theorem su_s1_eq :
    su_s1 = PDCode.cubeState (Finset.univ : Finset (Fin stabUnknotEx.length)) :=
  cubeState_univ.symm

private theorem su_s0_eq :
    su_s0 = PDCode.cubeState (Finset.univ.erase ⟨2, by decide⟩) :=
  (cubeState_univ_erase ⟨2, by decide⟩).symm

-- Circle certificates for the two vertices: four circles over `su_s1`, five over `su_s0`.
private def su_cert_s1 : CircleCert stabUnknotEx.closure.toPDCode su_s1 4 :=
  mkBraidCert stabUnknotEx su_ep su_ep_eq su_s1
    (fun x => arrGet [0,0,1,1,2,2,0,0,2,2,2,2,3,3,2,2] x.val (by decide))
    (fun i => arrGet [0, 2, 4, 12] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

private def su_cert_s0 : CircleCert stabUnknotEx.closure.toPDCode su_s0 5 :=
  mkBraidCert stabUnknotEx su_ep su_ep_eq su_s0
    (fun x => arrGet [0,0,1,1,2,2,0,0,3,3,2,2,4,4,3,3] x.val (by decide))
    (fun i => arrGet [0, 2, 4, 8, 12] i.val (by decide))
    (by decide) (by decide) (by decide) (by decide)

-- The three vertices with a single `0`-smoothing at one of the crossings `0, 1, 3`. Each has
-- three circles.
private def su_excl_data : Fin 3 → Fin stabUnknotEx.length × List ℕ × List ℕ
  | ⟨0, _⟩ => (⟨0, by decide⟩, [0,0,0,0,1,1,0,0,1,1,1,1,2,2,1,1], [0, 4, 12])
  | ⟨1, _⟩ => (⟨1, by decide⟩, [0,0,1,1,0,0,0,0,0,0,0,0,2,2,0,0], [0, 2, 12])
  | ⟨2, _⟩ => (⟨3, by decide⟩, [0,0,1,1,2,2,0,0,2,2,2,2,2,2,2,2], [0, 2, 4])

private def su_cert_excl (idx : Fin 3) :
    CircleCert stabUnknotEx.closure.toPDCode (fun j => decide (j = (su_excl_data idx).fst)) 3 :=
  mkBraidCert stabUnknotEx su_ep su_ep_eq (fun j => decide (j = (su_excl_data idx).fst))
    (fun x => arrGet (su_excl_data idx).snd.fst x.val (by decide))
    (fun i => arrGet (su_excl_data idx).snd.snd i.val (by decide))
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)
    (by fin_cases idx <;> decide)

-- Maximal quantum degrees: `3` at the two vertices above and `1` at the three excluded vertices.
-- By monotonicity, a vertex that reaches quantum degree `3` has `1`-smoothings at the crossings
-- `0, 1, 3`. This leaves exactly the two vertices above.
private theorem su_maxQDeg_s1 : maxQDeg stabUnknotEx.closure su_s1 = 3 := by
  rw [su_s1_eq, maxQDeg_cubeState_eq_of_circleCert _ su_s1_eq.symm su_cert_s1 su_cless, su_pos,
    su_neg, Finset.card_univ, Fintype.card_fin]
  decide

private theorem su_maxQDeg_s0 : maxQDeg stabUnknotEx.closure su_s0 = 3 := by
  rw [su_s0_eq, maxQDeg_cubeState_eq_of_circleCert _ su_s0_eq.symm su_cert_s0 su_cless, su_pos,
    su_neg, card_univ_erase]
  decide

private theorem su_maxQDeg_excl (idx : Fin 3) :
    maxQDeg stabUnknotEx.closure
      (PDCode.cubeState (Finset.univ.erase (su_excl_data idx).fst)) = 1 := by
  rw [maxQDeg_cubeState_eq_of_circleCert _ (cubeState_univ_erase _) (su_cert_excl idx) su_cless,
    su_pos, su_neg, card_univ_erase]
  decide

/-- The two generators of the complex of the stabilized unknot in quantum degree `3`: the
all-`v_+` states `su_e false` over `su_s0` and `su_e true` over `su_s1`. -/
private def su_e (b : Bool) : stabUnknotEx.closure.toPDCode.EnhancedState :=
  if b then ⟨su_s1, fun _ => false⟩ else ⟨su_s0, fun _ => false⟩

private theorem su_e_qDeg (b : Bool) :
    stabUnknotEx.closure.enhancedQuantumDegree (su_e b) = 3 := by
  have hmax := enhancedQuantumDegree_const_false stabUnknotEx.closure
  cases b
  exacts [(hmax su_s0).trans su_maxQDeg_s0, (hmax su_s1).trans su_maxQDeg_s1]

/-- Every enhanced state of quantum degree `3` is one of the two generators. -/
private theorem su_q3_mem (e : stabUnknotEx.closure.toPDCode.EnhancedState)
    (hq : stabUnknotEx.closure.enhancedQuantumDegree e = 3) :
    ∃ b : Bool, e = su_e b := by
  -- The crossings `0, 1, 3` have their `1`-smoothing.
  have hexcl : ∀ idx, e.fst (su_excl_data idx).fst = false := fun idx =>
    fst_eq_false_of_maxQDeg_erase_lt stabUnknotEx.isPlanar_closure hq
      ((su_maxQDeg_excl idx).trans_lt (by decide))
  -- So the vertex of `e` is determined by its smoothing at the crossing `2`.
  have hext : ∀ t : Fin stabUnknotEx.length → Bool, (∀ idx, t (su_excl_data idx).fst = false) →
      e.fst ⟨2, by decide⟩ = t ⟨2, by decide⟩ → e.fst = t := by
    intro t ht h2
    have h (idx : Fin 3) : e.fst (su_excl_data idx).fst = t (su_excl_data idx).fst :=
      (hexcl idx).trans (ht idx).symm
    funext j
    fin_cases j
    exacts [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h2, h ⟨2, by decide⟩]
  cases h2 : e.fst ⟨2, by decide⟩
  · exact ⟨true, eq_mk_const_false hq (hext su_s1 (by decide) h2) su_maxQDeg_s1⟩
  · exact ⟨false, eq_mk_const_false hq (hext su_s0 (by decide) h2) su_maxQDeg_s0⟩

private theorem su_e_injective : Function.Injective su_e := by
  intro a b h
  have h2 := congrFun (congrArg Sigma.fst h) ⟨2, by decide⟩
  cases a <;> cases b <;> first
    | rfl
    | (exfalso; simp [su_e, su_s0, su_s1] at h2)

/-- The numbering by `Bool` of the basis of the complex of the stabilized unknot in quantum degree
`3`. -/
private def su_basisEquiv (K : Type) [Field K] :
    ((braidAnnularDeformedComplex stabUnknotEx K).restrictQ 3).Basis ≃
      (GradedFreePolyComplex.elemStep (K := K) 0 3 5 1).Basis :=
  (Equiv.ofBijective (fun b : Bool =>
      (⟨su_e b, su_e_qDeg b⟩ : ((braidAnnularDeformedComplex stabUnknotEx K).restrictQ 3).Basis))
    ⟨fun _ _ h => su_e_injective (congrArg Subtype.val h),
     fun ⟨e, hq⟩ => by obtain ⟨b, rfl⟩ := su_q3_mem e hq; exact ⟨b, rfl⟩⟩).symm

-- Homological degrees of the two vertices: the number of `1`-smoothings minus `n_- = 3`.
private theorem su_hDeg_s1 : stabUnknotEx.closure.stateCochainDegree su_s1 = 1 := by
  rw [su_s1_eq, OrientedPDCode.stateCochainDegree_cubeState, su_neg, Finset.card_univ,
    Fintype.card_fin]
  decide

private theorem su_hDeg_s0 : stabUnknotEx.closure.stateCochainDegree su_s0 = 0 := by
  rw [su_s0_eq, OrientedPDCode.stateCochainDegree_cubeState, su_neg, card_univ_erase]
  decide

-- Annular degrees of the two generators, that is, the numbers of essential circles: three of the
-- four circles over `su_s1`, and all five circles over `su_s0`.
private theorem su_aDeg_s1 :
    (braidAnnularCut stabUnknotEx).enhancedAnnularDegree ⟨su_s1, fun _ => false⟩ = 3 :=
  (su_cert_s1.labelingAnnularDegree_const_false_braid stabUnknotEx su_cless).trans (by decide)

private theorem su_aDeg_s0 :
    (braidAnnularCut stabUnknotEx).enhancedAnnularDegree ⟨su_s0, fun _ => false⟩ = 5 :=
  (su_cert_s0.labelingAnnularDegree_const_false_braid stabUnknotEx su_cless).trans (by decide)

/-- The differential between the two generators of the complex of the stabilized unknot in
quantum degree `3` is that of `K[β] --β--> K[β]`: the crossing `2` merges two essential circles
into an inessential one, with sign `(-1)^2`, and the annular degree drops from `5` to `3`. -/
private theorem su_d_table (K : Type) [Field K] (b₂ b₁ : Bool) :
    (braidAnnularDeformedComplex stabUnknotEx K).d (su_e b₂) (su_e b₁) =
      (GradedFreePolyComplex.elemStep (K := K) 0 3 5 1).d b₂ b₁ := by
  have h0 : stabUnknotEx.closure.stateCochainDegree (su_e false).fst = 0 := su_hDeg_s0
  have h1 : stabUnknotEx.closure.stateCochainDegree (su_e true).fst = 1 := su_hDeg_s1
  have hzero := braidAnnularDeformedComplex_d_eq_zero_of_hDeg_ne stabUnknotEx K
  cases b₂ <;> cases b₁
  · rw [hzero _ _ (by omega)]; simp [GradedFreePolyComplex.elemStep]
  · rw [hzero _ _ (by omega)]; simp [GradedFreePolyComplex.elemStep]
  · refine (braidAnnularDeformedComplex_d_merge (m := 2) stabUnknotEx K su_cert_s0
      ⟨2, by decide⟩ (s₂ := su_s1) (by decide) (by decide) (by decide) (by decide) (by decide)
      su_aDeg_s0 su_aDeg_s1).trans ?_
    simp [GradedFreePolyComplex.elemStep]
  · rw [hzero _ _ (by omega)]; simp [GradedFreePolyComplex.elemStep]

/-- The quantum degree `3` piece of the complex of the stabilized unknot `BR[5, {-1, -2, 3, -4}]`
has two generators. It is isomorphic to `K[β] --β--> K[β]`, from tridegree `(0, 3, 5)` to
tridegree `(1, 3, 3)`, over any field `K`. -/
def stabUnknotExRestrictQ3Iso (K : Type) [Field K] :
    GradedFreePolyComplex.Iso
      ((braidAnnularDeformedComplex stabUnknotEx K).restrictQ 3)
      (GradedFreePolyComplex.elemStep (K := K) 0 3 5 1) :=
  (GradedFreePolyComplex.isoOfBasisEquiv (su_basisEquiv K).symm
    (fun b => by cases b; exacts [su_hDeg_s0, su_hDeg_s1])
    su_e_qDeg
    (fun b => by cases b; exacts [su_aDeg_s0, su_aDeg_s1])
    (su_d_table K)).symm

/-- For the stabilized unknot of Section 3, `W_0` vanishes in quantum degree `3`. The paper
displays the coefficient of `E` as `q z + q^3 z^3`; this shows that there is no term `q^3 z^3`.
The displayed polynomial is `q^2` times the value `q^{-1} z + q z^3` predicted by
Conjecture 4.1. -/
theorem braidDimW_stabUnknotEx_q3_zero (K : Type) [Field K] (s a : ℤ) :
    braidDimW stabUnknotEx K 0 s 3 a = 0 := by
  rw [braidDimW_eq_of_restrictQ_elemStep Nat.one_pos
    (stabUnknotExRestrictQ3Iso K).toHomotopyEquiv]
  simp

/-- For the stabilized unknot of Section 3, `dim W_1^{0, 3, 5} = 1` over every field `K`: the
two generators in quantum degree `3` are joined by the differential `β`. -/
theorem braidDimW_stabUnknotEx_q3_step1 (K : Type) [Field K] :
    braidDimW stabUnknotEx K 1 0 3 5 = 1 := by
  rw [braidDimW_eq_of_restrictQ_elemStep Nat.one_pos
    (stabUnknotExRestrictQ3Iso K).toHomotopyEquiv]
  decide

end StabUnknotEx

end Papers.arxiv_1505_04484
