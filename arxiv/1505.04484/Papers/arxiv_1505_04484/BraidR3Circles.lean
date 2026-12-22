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
import Mathlib.Tactic.FinCases
import TauCeti.Data.List.Rotate

/-!
# The two sides of the braid relation: arcs and small circles

For `j = i + 1`, the braid relation `σ_i σ_j σ_i = σ_j σ_i σ_j` (the third Reidemeister move)
relates the closures of the two braid words

* `r3WordL i j ε v = σ_i^ε σ_j^ε σ_i^ε v` and
* `r3WordR i j ε v = σ_j^ε σ_i^ε σ_j^ε v`.

This module describes the two diagrams near the three crossings of the move. It is the
combinatorial input for `BraidR3Ports.lean`, `BraidR3Reduce.lean` and `BraidR3.lean`, which
prove that the complex of Lemma 1.1 is invariant under the braid relation.

## The local picture

Braid words are read from the bottom to the top, so the three crossings of the move are the
crossings `0`, `1`, `2` of each word, and a crossing `k` of `v` becomes the crossing `r3Sh k` of
`r3WordL` and of `r3WordR`. The move involves the three strand positions

* `p₀ = strand i`, `p₁ = strandSucc i = strand j` and `p₂ = strandSucc j`

(`r3Strand`). In `r3WordL` the position `p₀` meets the crossings `0, 2`, the position `p₁` meets
`0, 1, 2` and `p₂` meets `1`; in `r3WordR` they meet `1`, then `0, 1, 2`, then `0, 2`
(`r3WordL_crossingsAt_p0`, ..., `r3WordR_crossingsAt_p2`).

A crossing with letter `σ_m` has four slots: the strand on the position `m` enters at slot `3`
and leaves at slot `2`, and the strand on the position `m + 1` enters at slot `0` and leaves at
slot `1`. The three-crossing tangle has six boundary points, its *ports*: the ports `0, 1, 2`
are the points where `p₀, p₁, p₂` enter the tangle from below, and the ports `3, 4, 5` are the
points where they leave it at the top (`r3PortL`, `r3PortR`).

Each crossing has two smoothings. The smoothing `V` (`smoothingChoice = true`) joins the slots
`0, 1` and `2, 3`, so both strands run straight up. The smoothing `H` (`smoothingChoice = false`)
joins `0, 3` and `1, 2`, a cap below a cup. Each side of the move therefore has eight local
resolutions, indexed by a word in `V`, `H` for the crossings `0, 1, 2`. Exactly one of them,
`(H, V, H)`, contains a circle that lies inside the tangle: the cup above the crossing `0` and
the cap below the crossing `2` are joined directly on one side, and through a vertical arc of the
crossing `1` on the other side. This small circle consists of six half-edges (`r3BigonSetL`,
`r3BigonSetR`).

## Main definitions

* `r3WordL`, `r3WordR`: the two braid words.
* `r3Sh`, `r3LocalIdx`: the crossings of `v`, and the three local crossings, as crossings of
  either word.
* `r3PortL`, `r3PortR`: the six ports of each tangle, with coordinates `r3PortCoordL`,
  `r3PortCoordR`.
* `r3BigonSetL`, `r3BigonSetR`: the half-edges of the small circle of the resolution `(H, V, H)`.
* `r3CrossinglessEquiv`: the bijection between the strand positions without crossings in the two
  words.

## Main results

* `r3WordL_edgePair_0_2`, `r3WordL_edgePair_0_1`, `r3WordL_edgePair_1_2` and
  `r3WordR_edgePair_0_2`, `r3WordR_edgePair_1_1`, `r3WordR_edgePair_0_1`: the three arcs inside
  each tangle.
* `r3WordL_edgePair_out`, `r3WordR_edgePair_out`: the arc leaving the tangle at a top port ends
  at the first crossing of `v` on that strand, or at the bottom port of the strand if there is
  none.
* `r3WordL_edgePair_sh_of_mem`, `r3WordR_edgePair_sh_of_mem`: the arcs leaving the crossings of
  `v`; the last one on a strand `p₀, p₁, p₂` ends at the bottom port of that strand.
* `r3BigonL_mem_iff`, `r3BigonR_mem_iff`: in the resolution `(H, V, H)`, the circle through the
  half-edge `(0, 2)` is exactly the small circle.
* `r3BigonL_circleEssential_zero`, `r3BigonR_circleEssential_zero`: the small circle is trivial,
  that is, it does not enclose the braid axis.
* `r3BigonL_circlesAt_two`, `r3BigonR_circlesAt_two`: in the resolution `(H, V, H)` each of the
  three crossings meets two distinct circles.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset

section Move4RIIICircles

/-! ### The two words, their crossings and their ports -/

/-- The left-hand side `σ_i^ε σ_j^ε σ_i^ε v` of the braid relation, as the braid word
`(i, ε) :: (j, ε) :: (i, ε) :: v`. -/
abbrev r3WordL {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : BraidWord n :=
  (i, ε) :: (j, ε) :: (i, ε) :: v

/-- The right-hand side `σ_j^ε σ_i^ε σ_j^ε v` of the braid relation, as the braid word
`(j, ε) :: (i, ε) :: (j, ε) :: v`. -/
abbrev r3WordR {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : BraidWord n :=
  (j, ε) :: (i, ε) :: (j, ε) :: v

/-- The crossing `k` of `v`, as a crossing of `r3WordL` or of `r3WordR`: it comes after the three
crossings of the braid relation. -/
abbrev r3Sh {m : ℕ} (k : Fin m) : Fin (m + 1 + 1 + 1) :=
  k.succ.succ.succ

/-- The three crossings `0, 1, 2` of the braid relation, as crossings of a word with `m` further
crossings. -/
@[expose] def r3LocalIdx {m : ℕ} : Fin 3 → Fin (m + 1 + 1 + 1)
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- The crossing and slot of each of the six ports of the tangle `σ_i σ_j σ_i`. The ports
`0, 1, 2` are the points where the strands `p₀, p₁, p₂` enter the tangle from below, and the
ports `3, 4, 5` are the points where they leave it at the top. -/
@[expose] def r3PortCoordL : Fin 6 → Fin 3 × Fin 4
  | 0 => (0, 3)
  | 1 => (0, 0)
  | 2 => (1, 0)
  | 3 => (2, 2)
  | 4 => (2, 1)
  | 5 => (1, 1)

/-- The crossing and slot of each of the six ports of the tangle `σ_j σ_i σ_j`. The ports
`0, 1, 2` are the points where the strands `p₀, p₁, p₂` enter the tangle from below, and the
ports `3, 4, 5` are the points where they leave it at the top. -/
@[expose] def r3PortCoordR : Fin 6 → Fin 3 × Fin 4
  | 0 => (1, 3)
  | 1 => (0, 3)
  | 2 => (0, 0)
  | 3 => (1, 2)
  | 4 => (2, 2)
  | 5 => (2, 1)

/-- The six ports of the tangle `σ_i σ_j σ_i`, as half-edges of the closure of `r3WordL i j ε v`. -/
@[expose] def r3PortL {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) (b : Fin 6) :
    Fin (4 * (r3WordL i j ε v).length) :=
  (r3WordL i j ε v).closure.crossing (r3LocalIdx (r3PortCoordL b).fst) (r3PortCoordL b).snd

/-- The six ports of the tangle `σ_j σ_i σ_j`, as half-edges of the closure of `r3WordR i j ε v`. -/
@[expose] def r3PortR {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) (b : Fin 6) :
    Fin (4 * (r3WordR i j ε v).length) :=
  (r3WordR i j ε v).closure.crossing (r3LocalIdx (r3PortCoordR b).fst) (r3PortCoordR b).snd

/-- The six half-edges of the small circle in the resolution `(H, V, H)` of `r3WordL`: the cup
`(0, 1), (0, 2)` above the crossing `0`, the cap `(2, 0), (2, 3)` below the crossing `2`, and the
vertical arc `(1, 2), (1, 3)` of the crossing `1`. -/
@[expose] def r3BigonSetL {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    Finset (Fin (4 * (r3WordL i j ε v).length)) :=
  {(r3WordL i j ε v).closure.crossing 0 1, (r3WordL i j ε v).closure.crossing 0 2,
   (r3WordL i j ε v).closure.crossing 1 2, (r3WordL i j ε v).closure.crossing 1 3,
   (r3WordL i j ε v).closure.crossing 2 0, (r3WordL i j ε v).closure.crossing 2 3}

/-- The six half-edges of the small circle in the resolution `(H, V, H)` of `r3WordR`: the cup
`(0, 1), (0, 2)` above the crossing `0`, the cap `(2, 0), (2, 3)` below the crossing `2`, and the
vertical arc `(1, 0), (1, 1)` of the crossing `1`. -/
@[expose] def r3BigonSetR {n : ℕ} (i j : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    Finset (Fin (4 * (r3WordR i j ε v).length)) :=
  {(r3WordR i j ε v).closure.crossing 0 1, (r3WordR i j ε v).closure.crossing 0 2,
   (r3WordR i j ε v).closure.crossing 1 0, (r3WordR i j ε v).closure.crossing 1 1,
   (r3WordR i j ε v).closure.crossing 2 0, (r3WordR i j ε v).closure.crossing 2 3}

/-! ### The crossings on each strand position -/

/-- The middle strand position `p₁`: the lower position of `σ_j` is the upper position of `σ_i`. -/
theorem r3_strand_j {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    BraidGroup.strand j = BraidGroup.strandSucc i :=
  Fin.ext (by simp [hij])

private theorem r3_strand_i_ne_strandSucc_j {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    BraidGroup.strand i ≠ BraidGroup.strandSucc j := fun h => by
  simpa [hij, Nat.add_assoc] using congrArg Fin.val h

private theorem r3_strandSucc_i_ne_strandSucc_j {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) : BraidGroup.strandSucc i ≠ BraidGroup.strandSucc j := fun h => by
  simpa [hij] using congrArg Fin.val h

/-- Value of `0` in `Fin (m + 1 + 1 + 1)`. -/
theorem r3_val_zero {m : ℕ} : ((0 : Fin (m + 1 + 1 + 1)) : ℕ) = 0 := by simp
/-- Value of `1` in `Fin (m + 1 + 1 + 1)`. -/
theorem r3_val_one {m : ℕ} : ((1 : Fin (m + 1 + 1 + 1)) : ℕ) = 1 := by simp
/-- Value of `2` in `Fin (m + 1 + 1 + 1)`. -/
theorem r3_val_two {m : ℕ} : ((2 : Fin (m + 1 + 1 + 1)) : ℕ) = 2 := Fin.val_two

private theorem r3_val_zero_len {α : Type*} (x y z : α) (v : List α) :
    ((0 : Fin (x :: y :: z :: v).length) : ℕ) = 0 := Fin.val_zero _

private theorem r3_val_one_len {α : Type*} (x y z : α) (v : List α) :
    ((1 : Fin (x :: y :: z :: v).length) : ℕ) = 1 := Nat.mod_eq_of_lt (by simp)

private theorem r3_val_two_len {α : Type*} (x y z : α) (v : List α) :
    ((2 : Fin (x :: y :: z :: v).length) : ℕ) = 2 := Nat.mod_eq_of_lt (by simp)

/-- The entry of `x :: y :: z :: v` at the index `0`. -/
private theorem r3_getElem_zero {α : Type*} (x y z : α) (v : List α) :
    (x :: y :: z :: v)[(0 : Fin (x :: y :: z :: v).length).val] = x := rfl

/-- The entry of `x :: y :: z :: v` at the index `1`. -/
theorem r3_getElem_one {α : Type*} (x y z : α) (v : List α) :
    (x :: y :: z :: v)[(1 : Fin (x :: y :: z :: v).length).val] = y := by
  simp only [r3_val_one_len, List.getElem_cons_succ, List.getElem_cons_zero]

/-- The entry of `x :: y :: z :: v` at the index `2`. -/
theorem r3_getElem_two {α : Type*} (x y z : α) (v : List α) :
    (x :: y :: z :: v)[(2 : Fin (x :: y :: z :: v).length).val] = z := by
  simp only [r3_val_two_len, List.getElem_cons_succ, List.getElem_cons_zero]

/-- A crossing of `r3WordL` or of `r3WordR` is one of the three crossings of the braid relation or
a crossing of `v`. -/
theorem r3_fin_cases {m : ℕ} (k : Fin (m + 1 + 1 + 1)) :
    (∃ a : Fin 3, k = r3LocalIdx a) ∨ ∃ k₀ : Fin m, k = r3Sh k₀ := by
  refine Fin.cases (Or.inl ⟨0, rfl⟩)
    (Fin.cases (Or.inl ⟨1, Fin.ext (by simp [r3LocalIdx])⟩)
      (Fin.cases (Or.inl ⟨2, Fin.ext (by simp [r3LocalIdx])⟩)
        (fun k₀ => Or.inr ⟨k₀, rfl⟩))) k

/-- The crossings of `x :: y :: z :: v` on a strand position: those among `0, 1, 2` whose letter
involves the position, followed by the crossings of `v`. -/
private theorem crossingsAt_cons₃ {n : ℕ} (x y z : Fin (n - 1) × ℤˣ) (v : BraidWord n)
    (p : Fin n) :
    BraidWord.crossingsAt (x :: y :: z :: v) p =
      (if p = BraidGroup.strand x.fst ∨ p = BraidGroup.strandSucc x.fst then [0] else []) ++
        (if p = BraidGroup.strand y.fst ∨ p = BraidGroup.strandSucc y.fst then [1] else []) ++
        (if p = BraidGroup.strand z.fst ∨ p = BraidGroup.strandSucc z.fst then [2] else []) ++
        (v.crossingsAt p).map r3Sh := by
  rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons]
  have h1 : (Fin.succ (0 : Fin (v.length + 1 + 1)) : Fin (v.length + 1 + 1 + 1)) = 1 :=
    Fin.ext (by simp)
  have h2 : (Fin.succ (Fin.succ (0 : Fin (v.length + 1))) : Fin (v.length + 1 + 1 + 1)) = 2 :=
    Fin.ext (by simp)
  simp only [List.map_append, List.map_map, List.append_assoc]
  split_ifs <;> simp [h1, Function.comp_def]

/-- The crossings of `r3WordL` on the strand position `p₀`. -/
theorem r3WordL_crossingsAt_p0 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).crossingsAt (BraidGroup.strand i) =
      [0, 2] ++ (v.crossingsAt (BraidGroup.strand i)).map r3Sh := by
  rw [crossingsAt_cons₃]
  simp [r3_strand_j hij, BraidGroup.strand_ne_strandSucc, r3_strand_i_ne_strandSucc_j hij]

/-- The crossings of `r3WordL` on the strand position `p₁`. -/
theorem r3WordL_crossingsAt_p1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).crossingsAt (BraidGroup.strandSucc i) =
      [0, 1, 2] ++ (v.crossingsAt (BraidGroup.strandSucc i)).map r3Sh := by
  rw [crossingsAt_cons₃]; simp [r3_strand_j hij]

/-- The crossings of `r3WordL` on the strand position `p₂`. -/
theorem r3WordL_crossingsAt_p2 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).crossingsAt (BraidGroup.strandSucc j) =
      [1] ++ (v.crossingsAt (BraidGroup.strandSucc j)).map r3Sh := by
  rw [crossingsAt_cons₃]
  simp [(r3_strand_i_ne_strandSucc_j hij).symm, (r3_strandSucc_i_ne_strandSucc_j hij).symm]

/-- On a strand position other than `p₀, p₁, p₂`, the crossings of `r3WordL` are those of `v`. -/
theorem r3WordL_crossingsAt_other {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {p : Fin n} (h0 : p ≠ BraidGroup.strand i)
    (h1 : p ≠ BraidGroup.strandSucc i) (h2 : p ≠ BraidGroup.strandSucc j) :
    (r3WordL i j ε v).crossingsAt p = (v.crossingsAt p).map r3Sh := by
  rw [crossingsAt_cons₃]; simp [r3_strand_j hij, h0, h1, h2]

/-- The crossings of `r3WordR` on the strand position `p₀`. -/
theorem r3WordR_crossingsAt_p0 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).crossingsAt (BraidGroup.strand i) =
      [1] ++ (v.crossingsAt (BraidGroup.strand i)).map r3Sh := by
  rw [crossingsAt_cons₃]
  simp [r3_strand_j hij, BraidGroup.strand_ne_strandSucc, r3_strand_i_ne_strandSucc_j hij]

/-- The crossings of `r3WordR` on the strand position `p₁`. -/
theorem r3WordR_crossingsAt_p1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).crossingsAt (BraidGroup.strandSucc i) =
      [0, 1, 2] ++ (v.crossingsAt (BraidGroup.strandSucc i)).map r3Sh := by
  rw [crossingsAt_cons₃]; simp [r3_strand_j hij]

/-- The crossings of `r3WordR` on the strand position `p₂`. -/
theorem r3WordR_crossingsAt_p2 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).crossingsAt (BraidGroup.strandSucc j) =
      [0, 2] ++ (v.crossingsAt (BraidGroup.strandSucc j)).map r3Sh := by
  rw [crossingsAt_cons₃]
  simp [(r3_strand_i_ne_strandSucc_j hij).symm, (r3_strandSucc_i_ne_strandSucc_j hij).symm]

/-- On a strand position other than `p₀, p₁, p₂`, the crossings of `r3WordR` are those of `v`. -/
theorem r3WordR_crossingsAt_other {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {p : Fin n} (h0 : p ≠ BraidGroup.strand i)
    (h1 : p ≠ BraidGroup.strandSucc i) (h2 : p ≠ BraidGroup.strandSucc j) :
    (r3WordR i j ε v).crossingsAt p = (v.crossingsAt p).map r3Sh := by
  rw [crossingsAt_cons₃]; simp [r3_strand_j hij, h0, h1, h2]

/-- A strand position has no crossing in `r3WordL` exactly when it has none in `v` and is not one
of `p₀, p₁, p₂`. -/
theorem r3WordL_crossingsAt_eq_nil_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) (p : Fin n) :
    (r3WordL i j ε v).crossingsAt p = [] ↔
      v.crossingsAt p = [] ∧ p ≠ BraidGroup.strand i ∧
        p ≠ BraidGroup.strandSucc i ∧ p ≠ BraidGroup.strandSucc j := by
  rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff,
    BraidWord.crossingsAt_cons_eq_nil_iff, r3_strand_j hij]
  tauto

/-- A strand position has no crossing in `r3WordR` exactly when it has none in `v` and is not one
of `p₀, p₁, p₂`. -/
theorem r3WordR_crossingsAt_eq_nil_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) (p : Fin n) :
    (r3WordR i j ε v).crossingsAt p = [] ↔
      v.crossingsAt p = [] ∧ p ≠ BraidGroup.strand i ∧
        p ≠ BraidGroup.strandSucc i ∧ p ≠ BraidGroup.strandSucc j := by
  rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff,
    BraidWord.crossingsAt_cons_eq_nil_iff, r3_strand_j hij]
  tauto

/-- The two words have the same strand positions without crossings. This is the induced
bijection between the corresponding circles of the two closures. -/
def r3CrossinglessEquiv {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    Fin (r3WordL i j ε v).closure.toPDCode.crossinglessComponentCount ≃
      Fin (r3WordR i j ε v).closure.toPDCode.crossinglessComponentCount where
  toFun c := (r3WordR i j ε v).crossinglessIndex
    ((r3WordR_crossingsAt_eq_nil_iff hij ε v _).mpr
      ((r3WordL_crossingsAt_eq_nil_iff hij ε v _).mp
        ((r3WordL i j ε v).crossingsAt_crossinglessPosition c)))
  invFun c := (r3WordL i j ε v).crossinglessIndex
    ((r3WordL_crossingsAt_eq_nil_iff hij ε v _).mpr
      ((r3WordR_crossingsAt_eq_nil_iff hij ε v _).mp
        ((r3WordR i j ε v).crossingsAt_crossinglessPosition c)))
  left_inv c := by
    apply (r3WordL i j ε v).crossinglessPosition_strictMono.injective; simp
  right_inv c := by
    apply (r3WordR i j ε v).crossinglessPosition_strictMono.injective; simp


/-! ### Arcs of the closures

An arc of the closure of a braid word leaves a crossing upwards along a strand position `p` and
enters the next crossing on `p`. The arc leaving the last crossing on `p` runs around the braid
axis to the first crossing on `p`. -/

/-- The crossing after the first crossing on `p` is the second one. -/
private theorem nextCrossing_of_cons_cons {n : ℕ} {w : BraidWord n} {p : Fin n}
    {x y : Fin w.length} {l : List (Fin w.length)} (hw : w.crossingsAt p = x :: y :: l) :
    w.nextCrossing p x = y := by
  rw [BraidWord.nextCrossing_def, hw]
  exact List.formPerm_apply_head x y l (hw ▸ (w.sortedLT_crossingsAt p).nodup)

/-- The crossing after the second crossing on `p` is the third one. -/
private theorem nextCrossing_of_cons_cons_cons {n : ℕ} {w : BraidWord n} {p : Fin n}
    {x y z : Fin w.length} {l : List (Fin w.length)} (hw : w.crossingsAt p = x :: y :: z :: l) :
    w.nextCrossing p y = z := by
  have hnd := (w.sortedLT_crossingsAt p).nodup
  rw [hw] at hnd
  rw [BraidWord.nextCrossing_def, hw, List.formPerm_cons_cons, Equiv.Perm.mul_apply,
    List.formPerm_apply_head y z l hnd.of_cons]
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hnd.left.right.left) (Ne.symm hnd.right.left.left)

/-- If the crossings on `p` are `T ++ V`, the crossing after the last one of `T` is the first one
of `V`, or the first one of `T` if `V` is empty. -/
private theorem nextCrossing_getLast_left {n : ℕ} {w : BraidWord n} {p : Fin n}
    {T V : List (Fin w.length)} (hw : w.crossingsAt p = T ++ V) (hT : T ≠ []) :
    w.nextCrossing p (T.getLast hT) = (V ++ T).head (by simp [hT]) := by
  rw [BraidWord.nextCrossing_def, hw]
  exact List.formPerm_append_apply_getLast_left (hw ▸ (w.sortedLT_crossingsAt p).nodup) hT

/-- If the crossings on `p` are `T ++ V`, the crossing after a crossing `x` of `V` is the next
one in `V`, or the first one of `T ++ V` if `x` is the last one. -/
private theorem nextCrossing_of_mem_right {n : ℕ} {w : BraidWord n} {p : Fin n}
    {T V : List (Fin w.length)} (hw : w.crossingsAt p = T ++ V) {x : Fin w.length} (hx : x ∈ V) :
    w.nextCrossing p x =
      if V.formPerm x = V.head (List.ne_nil_of_mem hx) then
        (T ++ V).head (by simp [List.ne_nil_of_mem hx])
      else V.formPerm x := by
  rw [BraidWord.nextCrossing_def, hw]
  exact List.formPerm_append_apply_of_mem_right (hw ▸ (w.sortedLT_crossingsAt p).nodup) hx

/-- A crossing with letter `σ_m` is entered at slot `3` by the strand on the position `m`. -/
private theorem incomingSlot_strand_of_letter {n : ℕ} {w : BraidWord n} {k : Fin w.length}
    {m : Fin (n - 1)} {ε : ℤˣ} (hk : w[k.val] = (m, ε)) :
    w.incomingSlot k (BraidGroup.strand m) = 3 := by
  have h := w.incomingSlot_strand k
  rwa [hk] at h

/-- A crossing with letter `σ_m` is left at slot `2` by the strand on the position `m`. -/
private theorem outgoingSlot_strand_of_letter {n : ℕ} {w : BraidWord n} {k : Fin w.length}
    {m : Fin (n - 1)} {ε : ℤˣ} (hk : w[k.val] = (m, ε)) :
    w.outgoingSlot k (BraidGroup.strand m) = 2 := by
  have h := w.outgoingSlot_strand k
  rwa [hk] at h

/-- A crossing with letter `σ_m` is entered at slot `0` by the strand on the position `m + 1`. -/
private theorem incomingSlot_strandSucc_of_letter {n : ℕ} {w : BraidWord n} {k : Fin w.length}
    {m : Fin (n - 1)} {ε : ℤˣ} (hk : w[k.val] = (m, ε)) :
    w.incomingSlot k (BraidGroup.strandSucc m) = 0 := by
  have h := w.incomingSlot_strandSucc k
  rwa [hk] at h

/-- A crossing with letter `σ_m` is left at slot `1` by the strand on the position `m + 1`. -/
private theorem outgoingSlot_strandSucc_of_letter {n : ℕ} {w : BraidWord n} {k : Fin w.length}
    {m : Fin (n - 1)} {ε : ℤˣ} (hk : w[k.val] = (m, ε)) :
    w.outgoingSlot k (BraidGroup.strandSucc m) = 1 := by
  have h := w.outgoingSlot_strandSucc k
  rwa [hk] at h

/-- The arc leaving the crossing `k` at the slot `so` along the strand position `p` enters the
next crossing `k'` on `p` at the slot `si`. -/
private theorem edgePair_crossing_of_nextCrossing {n : ℕ} {w : BraidWord n} {p : Fin n}
    {k k' : Fin w.length} {so si : Fin 4} (hk : k ∈ w.crossingsAt p)
    (hnext : w.nextCrossing p k = k') (hso : w.outgoingSlot k p = so)
    (hsi : w.incomingSlot k' p = si) :
    w.closure.edgePair.val (w.closure.crossing k so) = w.closure.crossing k' si := by
  subst hnext hso hsi
  exact w.edgePair_closure_outgoingSlot hk

/-! ### The three arcs inside each tangle -/

/-- In `r3WordL` the strand `p₀` runs from the crossing `0` (slot `2`) to the crossing `2`
(slot `3`). -/
theorem r3WordL_edgePair_0_2 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).closure.edgePair.val ((r3WordL i j ε v).closure.crossing 0 2) =
      (r3WordL i j ε v).closure.crossing 2 3 := by
  have hw := r3WordL_crossingsAt_p0 hij ε v
  exact edgePair_crossing_of_nextCrossing (p := BraidGroup.strand i) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons hw) (outgoingSlot_strand_of_letter (r3_getElem_zero _ _ _ v))
    (incomingSlot_strand_of_letter (r3_getElem_two _ _ _ v))

/-- In `r3WordL` the strand `p₁` runs from the crossing `0` (slot `1`) to the crossing `1`
(slot `3`). -/
theorem r3WordL_edgePair_0_1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).closure.edgePair.val ((r3WordL i j ε v).closure.crossing 0 1) =
      (r3WordL i j ε v).closure.crossing 1 3 := by
  have hw := r3WordL_crossingsAt_p1 hij ε v
  refine edgePair_crossing_of_nextCrossing (p := BraidGroup.strandSucc i) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons hw) (outgoingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))
    ?_
  rw [← r3_strand_j hij]
  exact incomingSlot_strand_of_letter (r3_getElem_one _ _ _ v)

/-- In `r3WordL` the strand `p₁` runs from the crossing `1` (slot `2`) to the crossing `2`
(slot `0`). -/
theorem r3WordL_edgePair_1_2 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordL i j ε v).closure.edgePair.val ((r3WordL i j ε v).closure.crossing 1 2) =
      (r3WordL i j ε v).closure.crossing 2 0 := by
  have hw := r3WordL_crossingsAt_p1 hij ε v
  refine edgePair_crossing_of_nextCrossing (p := BraidGroup.strandSucc i) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons_cons hw) ?_
    (incomingSlot_strandSucc_of_letter (r3_getElem_two _ _ _ v))
  rw [← r3_strand_j hij]
  exact outgoingSlot_strand_of_letter (r3_getElem_one _ _ _ v)

/-- In `r3WordR` the strand `p₁` runs from the crossing `0` (slot `2`) to the crossing `1`
(slot `0`). -/
theorem r3WordR_edgePair_0_2 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).closure.edgePair.val ((r3WordR i j ε v).closure.crossing 0 2) =
      (r3WordR i j ε v).closure.crossing 1 0 := by
  have hw := r3WordR_crossingsAt_p1 hij ε v
  refine edgePair_crossing_of_nextCrossing (p := BraidGroup.strandSucc i) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons hw) ?_
    (incomingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v))
  rw [← r3_strand_j hij]
  exact outgoingSlot_strand_of_letter (r3_getElem_zero _ _ _ v)

/-- In `r3WordR` the strand `p₁` runs from the crossing `1` (slot `1`) to the crossing `2`
(slot `3`). -/
theorem r3WordR_edgePair_1_1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).closure.edgePair.val ((r3WordR i j ε v).closure.crossing 1 1) =
      (r3WordR i j ε v).closure.crossing 2 3 := by
  have hw := r3WordR_crossingsAt_p1 hij ε v
  refine edgePair_crossing_of_nextCrossing (p := BraidGroup.strandSucc i) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons_cons hw)
    (outgoingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v)) ?_
  rw [← r3_strand_j hij]
  exact incomingSlot_strand_of_letter (r3_getElem_two _ _ _ v)

/-- In `r3WordR` the strand `p₂` runs from the crossing `0` (slot `1`) to the crossing `2`
(slot `0`). -/
theorem r3WordR_edgePair_0_1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3WordR i j ε v).closure.edgePair.val ((r3WordR i j ε v).closure.crossing 0 1) =
      (r3WordR i j ε v).closure.crossing 2 0 := by
  have hw := r3WordR_crossingsAt_p2 hij ε v
  exact edgePair_crossing_of_nextCrossing (p := BraidGroup.strandSucc j) (by rw [hw]; simp)
    (nextCrossing_of_cons_cons hw) (outgoingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))
    (incomingSlot_strandSucc_of_letter (r3_getElem_two _ _ _ v))

/-! ### Arcs leaving the tangle and arcs between crossings of `v`

Both words have the form `w = x :: y :: z :: v`, and on every strand position `p` the crossings
of `w` are a list `T` of local crossings followed by the crossings of `v`, shifted by `r3Sh`. The
next two lemmas describe the arcs of such a word along `p` that do not stay inside `T`. -/

private theorem r3Sh_injective {m : ℕ} : Function.Injective (r3Sh (m := m)) := fun _ _ h =>
  Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ h))

/-- Suppose that the crossings of `w` on `p` are `T`, with last entry `kl` and first entry `kf`,
followed by the crossings of `v` on `p` shifted by `sh`. The arc leaving `kl` along `p` ends at
the first crossing of `v` on `p` if there is one. Otherwise it runs around the braid axis to
`kf`. -/
private theorem edgePair_crossing_getLast {n : ℕ} {w v : BraidWord n}
    {sh : Fin v.length → Fin w.length} (hsh : ∀ k, w[(sh k).val] = v[k.val]) {p : Fin n}
    {T : List (Fin w.length)} (hw : w.crossingsAt p = T ++ (v.crossingsAt p).map sh)
    (hT : T ≠ []) {kl kf : Fin w.length} {so si : Fin 4} (hkl : T.getLast hT = kl)
    (hkf : T.head hT = kf) (hso : w.outgoingSlot kl p = so) (hsi : w.incomingSlot kf p = si) :
    w.closure.edgePair.val (w.closure.crossing kl so) =
      if hpv : v.crossingsAt p ≠ [] then
        w.closure.crossing (sh ((v.crossingsAt p).head hpv))
          (v.incomingSlot ((v.crossingsAt p).head hpv) p)
      else w.closure.crossing kf si := by
  subst hkl hkf hso hsi
  have hmem : T.getLast hT ∈ w.crossingsAt p := by
    rw [hw]; exact List.mem_append_left _ (List.getLast_mem hT)
  rw [w.edgePair_closure_outgoingSlot hmem, nextCrossing_getLast_left hw hT]
  by_cases hpv : v.crossingsAt p ≠ []
  · have hhead : ((v.crossingsAt p).map sh ++ T).head (by simp [hT]) =
        sh ((v.crossingsAt p).head hpv) := by
      rw [List.head_append_of_ne_nil (by simpa using hpv), List.head_map]
    rw [dite_eq_left hpv, hhead, BraidWord.incomingSlot_congr (hsh _) p]
  · rw [dite_eq_right hpv]
    simp [not_not.mp hpv]

/-- Suppose that the crossings of `w` on `p` are a list `T` followed by the crossings of `v` on
`p` shifted by `sh`, and let `kf` be the first of them all. The arc leaving a crossing `k` of `v`
along `p` ends at the next crossing of `v` on `p`, unless `k` is the last one. In that case it
runs around the braid axis to `kf`. -/
private theorem edgePair_crossing_sh {n : ℕ} {w v : BraidWord n}
    {sh : Fin v.length → Fin w.length} (hinj : Function.Injective sh)
    (hsh : ∀ k, w[(sh k).val] = v[k.val]) {p : Fin n} {T : List (Fin w.length)}
    (hw : w.crossingsAt p = T ++ (v.crossingsAt p).map sh) {k : Fin v.length}
    (hk : k ∈ v.crossingsAt p) {kf : Fin w.length} {si : Fin 4}
    (hkf : (T ++ (v.crossingsAt p).map sh).head (by simp [List.ne_nil_of_mem hk]) = kf)
    (hsi : w.incomingSlot kf p = si) :
    w.closure.edgePair.val (w.closure.crossing (sh k) (v.outgoingSlot k p)) =
      if v.nextCrossing p k = (v.crossingsAt p).head (List.ne_nil_of_mem hk) then
        w.closure.crossing kf si
      else w.closure.crossing (sh (v.nextCrossing p k))
        (v.incomingSlot (v.nextCrossing p k) p) := by
  subst hkf hsi
  have hk' : sh k ∈ (v.crossingsAt p).map sh := List.mem_map_of_mem hk
  have hmem : sh k ∈ w.crossingsAt p := by rw [hw]; exact List.mem_append_right _ hk'
  have hfp : ((v.crossingsAt p).map sh).formPerm (sh k) = sh (v.nextCrossing p k) := by
    rw [BraidWord.nextCrossing_def]
    exact List.formPerm_map_apply hinj (v.crossingsAt p) k
  have he := w.edgePair_closure_outgoingSlot hmem
  rw [BraidWord.outgoingSlot_congr (hsh k) p, nextCrossing_of_mem_right hw hk'] at he
  simp only [hfp, List.head_map, hinj.eq_iff] at he
  rw [he]
  split_ifs with hc
  · rfl
  · rw [BraidWord.incomingSlot_congr (hsh _) p]

/-- The letters of `x :: y :: z :: v` at the shifted crossings are those of `v`. -/
private theorem r3_getElem_sh {α : Type*} (x y z : α) (v : List α) (k : Fin v.length) :
    (x :: y :: z :: v)[(r3Sh k).val] = v[k.val] := rfl

/-- The three strand positions `p₀, p₁, p₂` of the braid relation. -/
abbrev r3Strand {n : ℕ} (i j : Fin (n - 1)) : Fin 3 → Fin n
  | 0 => BraidGroup.strand i
  | 1 => BraidGroup.strandSucc i
  | 2 => BraidGroup.strandSucc j

/-- The arc leaving `r3WordL` at the top port `a + 3`, on the strand `r3Strand i j a`, ends at
the first crossing of `v` on that strand. If `v` has no crossing there, it runs around the braid
axis to the bottom port `a`. -/
theorem r3WordL_edgePair_out {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) (a : Fin 3) :
    let w := r3WordL i j ε v
    let p := r3Strand i j a
    w.closure.edgePair.val (r3PortL i j ε v ⟨a.val + 3, by omega⟩) =
      if hpv : v.crossingsAt p ≠ [] then
        w.closure.crossing (r3Sh ((v.crossingsAt p).head hpv))
          (v.incomingSlot ((v.crossingsAt p).head hpv) p)
      else
        r3PortL i j ε v ⟨a.val, by omega⟩ := by
  have hsh := r3_getElem_sh (i, ε) (j, ε) (i, ε) v
  match a with
  | 0 =>
    -- `p₀` meets the crossings `0, 2`: it enters at `(0, 3)` and leaves at `(2, 2)`.
    exact edgePair_crossing_getLast hsh (r3WordL_crossingsAt_p0 hij ε v) (by simp)
      (kl := 2) (kf := 0) (so := 2) (si := 3) rfl rfl
      (outgoingSlot_strand_of_letter (r3_getElem_two _ _ _ v))
      (incomingSlot_strand_of_letter (r3_getElem_zero _ _ _ v))
  | 1 =>
    -- `p₁` meets the crossings `0, 1, 2`: it enters at `(0, 0)` and leaves at `(2, 1)`.
    exact edgePair_crossing_getLast hsh (r3WordL_crossingsAt_p1 hij ε v) (by simp)
      (kl := 2) (kf := 0) (so := 1) (si := 0) rfl rfl
      (outgoingSlot_strandSucc_of_letter (r3_getElem_two _ _ _ v))
      (incomingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))
  | 2 =>
    -- `p₂` meets the crossing `1` only: it enters at `(1, 0)` and leaves at `(1, 1)`.
    exact edgePair_crossing_getLast hsh (r3WordL_crossingsAt_p2 hij ε v) (by simp)
      (kl := 1) (kf := 1) (so := 1) (si := 0) rfl rfl
      (outgoingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v))
      (incomingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v))

/-- The arc leaving `r3WordR` at the top port `a + 3`, on the strand `r3Strand i j a`, ends at
the first crossing of `v` on that strand. If `v` has no crossing there, it runs around the braid
axis to the bottom port `a`. -/
theorem r3WordR_edgePair_out {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) (a : Fin 3) :
    let w := r3WordR i j ε v
    let p := r3Strand i j a
    w.closure.edgePair.val (r3PortR i j ε v ⟨a.val + 3, by omega⟩) =
      if hpv : v.crossingsAt p ≠ [] then
        w.closure.crossing (r3Sh ((v.crossingsAt p).head hpv))
          (v.incomingSlot ((v.crossingsAt p).head hpv) p)
      else
        r3PortR i j ε v ⟨a.val, by omega⟩ := by
  have hsh := r3_getElem_sh (j, ε) (i, ε) (j, ε) v
  have hp₁ := r3_strand_j hij
  match a with
  | 0 =>
    -- `p₀` meets the crossing `1` only: it enters at `(1, 3)` and leaves at `(1, 2)`.
    exact edgePair_crossing_getLast hsh (r3WordR_crossingsAt_p0 hij ε v) (by simp)
      (kl := 1) (kf := 1) (so := 2) (si := 3) rfl rfl
      (outgoingSlot_strand_of_letter (r3_getElem_one _ _ _ v))
      (incomingSlot_strand_of_letter (r3_getElem_one _ _ _ v))
  | 1 =>
    -- `p₁` meets the crossings `0, 1, 2`: it enters at `(0, 3)` and leaves at `(2, 2)`.
    exact edgePair_crossing_getLast hsh (r3WordR_crossingsAt_p1 hij ε v) (by simp)
      (kl := 2) (kf := 0) (so := 2) (si := 3) rfl rfl
      (hp₁ ▸ outgoingSlot_strand_of_letter (r3_getElem_two _ _ _ v))
      (hp₁ ▸ incomingSlot_strand_of_letter (r3_getElem_zero _ _ _ v))
  | 2 =>
    -- `p₂` meets the crossings `0, 2`: it enters at `(0, 0)` and leaves at `(2, 1)`.
    exact edgePair_crossing_getLast hsh (r3WordR_crossingsAt_p2 hij ε v) (by simp)
      (kl := 2) (kf := 0) (so := 1) (si := 0) rfl rfl
      (outgoingSlot_strandSucc_of_letter (r3_getElem_two _ _ _ v))
      (incomingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))

/-- The arc leaving a crossing `k` of `v` along the strand position `p`, seen in `r3WordL`. It
ends at the next crossing of `v` on `p`, unless `k` is the last crossing of `v` on `p` and `p` is
one of `p₀, p₁, p₂`. In that case it runs around the braid axis to the bottom port of `p`. -/
theorem r3WordL_edgePair_sh_of_mem {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {p : Fin n} {k : Fin v.length} (hk : k ∈ v.crossingsAt p) :
    let w := r3WordL i j ε v
    w.closure.edgePair.val (w.closure.crossing (r3Sh k) (v.outgoingSlot k p)) =
      if v.nextCrossing p k = (v.crossingsAt p).head (List.ne_nil_of_mem hk) then
        if p = BraidGroup.strand i then r3PortL i j ε v 0
        else if p = BraidGroup.strandSucc i then r3PortL i j ε v 1
        else if p = BraidGroup.strandSucc j then r3PortL i j ε v 2
        else w.closure.crossing (r3Sh (v.nextCrossing p k)) (v.incomingSlot (v.nextCrossing p k) p)
      else w.closure.crossing (r3Sh (v.nextCrossing p k))
        (v.incomingSlot (v.nextCrossing p k) p) := by
  have hsh := r3_getElem_sh (i, ε) (j, ε) (i, ε) v
  dsimp only
  by_cases hp0 : p = BraidGroup.strand i
  · -- The first crossing on `p₀` is `0`, entered at slot `3`: this is the port `0`.
    subst hp0
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordL_crossingsAt_p0 hij ε v) hk (kf := 0) rfl
      (incomingSlot_strand_of_letter (r3_getElem_zero _ _ _ v))]
    simp only [↓reduceIte]
    rfl
  by_cases hp1 : p = BraidGroup.strandSucc i
  · -- The first crossing on `p₁` is `0`, entered at slot `0`: this is the port `1`.
    subst hp1
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordL_crossingsAt_p1 hij ε v) hk (kf := 0) rfl
      (incomingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))]
    simp only [hp0, ↓reduceIte]
    rfl
  by_cases hp2 : p = BraidGroup.strandSucc j
  · -- The first crossing on `p₂` is `1`, entered at slot `0`: this is the port `2`.
    subst hp2
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordL_crossingsAt_p2 hij ε v) hk (kf := 1) rfl
      (incomingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v))]
    simp only [hp0, hp1, ↓reduceIte]
    rfl
  · -- On the other strands all crossings belong to `v`.
    rw [edgePair_crossing_sh (T := []) r3Sh_injective hsh
      (r3WordL_crossingsAt_other hij ε v hp0 hp1 hp2) hk (List.head_map _)
      (BraidWord.incomingSlot_congr (hsh _) p)]
    simp only [hp0, hp1, hp2, ↓reduceIte]
    split_ifs with hc
    · rw [hc]
    · rfl

/-- The arc leaving a crossing `k` of `v` along the strand position `p`, seen in `r3WordR`. It
ends at the next crossing of `v` on `p`, unless `k` is the last crossing of `v` on `p` and `p` is
one of `p₀, p₁, p₂`. In that case it runs around the braid axis to the bottom port of `p`. -/
theorem r3WordR_edgePair_sh_of_mem {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {p : Fin n} {k : Fin v.length} (hk : k ∈ v.crossingsAt p) :
    let w := r3WordR i j ε v
    w.closure.edgePair.val (w.closure.crossing (r3Sh k) (v.outgoingSlot k p)) =
      if v.nextCrossing p k = (v.crossingsAt p).head (List.ne_nil_of_mem hk) then
        if p = BraidGroup.strand i then r3PortR i j ε v 0
        else if p = BraidGroup.strandSucc i then r3PortR i j ε v 1
        else if p = BraidGroup.strandSucc j then r3PortR i j ε v 2
        else w.closure.crossing (r3Sh (v.nextCrossing p k)) (v.incomingSlot (v.nextCrossing p k) p)
      else w.closure.crossing (r3Sh (v.nextCrossing p k))
        (v.incomingSlot (v.nextCrossing p k) p) := by
  have hsh := r3_getElem_sh (j, ε) (i, ε) (j, ε) v
  dsimp only
  by_cases hp0 : p = BraidGroup.strand i
  · -- The first crossing on `p₀` is `1`, entered at slot `3`: this is the port `0`.
    subst hp0
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordR_crossingsAt_p0 hij ε v) hk (kf := 1) rfl
      (incomingSlot_strand_of_letter (r3_getElem_one _ _ _ v))]
    simp only [↓reduceIte]
    rfl
  by_cases hp1 : p = BraidGroup.strandSucc i
  · -- The first crossing on `p₁` is `0`, entered at slot `3`: this is the port `1`.
    subst hp1
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordR_crossingsAt_p1 hij ε v) hk (kf := 0) rfl
      (r3_strand_j hij ▸ incomingSlot_strand_of_letter (r3_getElem_zero _ _ _ v))]
    simp only [hp0, ↓reduceIte]
    rfl
  by_cases hp2 : p = BraidGroup.strandSucc j
  · -- The first crossing on `p₂` is `0`, entered at slot `0`: this is the port `2`.
    subst hp2
    rw [edgePair_crossing_sh r3Sh_injective hsh (r3WordR_crossingsAt_p2 hij ε v) hk (kf := 0) rfl
      (incomingSlot_strandSucc_of_letter (r3_getElem_zero _ _ _ v))]
    simp only [hp0, hp1, ↓reduceIte]
    rfl
  · -- On the other strands all crossings belong to `v`.
    rw [edgePair_crossing_sh (T := []) r3Sh_injective hsh
      (r3WordR_crossingsAt_other hij ε v hp0 hp1 hp2) hk (List.head_map _)
      (BraidWord.incomingSlot_congr (hsh _) p)]
    simp only [hp0, hp1, hp2, ↓reduceIte]
    split_ifs with hc
    · rw [hc]
    · rfl

/-! ### The small circle of the resolution `(H, V, H)` -/

/-- A property preserved by two involutions `f` and `g` is constant on the classes of the
equivalence relation generated by `f` and `g`. -/
private theorem eqvGen_iff_of_invol {α : Type*} {f g : α → α} {P : α → Prop}
    (hf_inv : ∀ x, f (f x) = x) (hg_inv : ∀ x, g (g x) = x)
    (hf : ∀ x, P x → P (f x)) (hg : ∀ x, P x → P (g x)) {a b : α}
    (hab : Relation.EqvGen (fun x y => y = f x ∨ y = g x) a b) : P a ↔ P b := by
  induction hab with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact ⟨hf x, fun hy => by simpa [hf_inv x] using hf (f x) hy⟩
    · exact ⟨hg x, fun hy => by simpa [hg_inv x] using hg (g x) hy⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Six half-edges `x₀, ..., x₅` joined cyclically, alternately by a smoothing arc and by an arc
of the diagram, form a complete circle of the resolution. -/
private theorem crossingCircle_mk_eq_iff_of_hexagon {N : ℕ} {D : PDCode N} {s : Fin N → Bool}
    {x₀ x₁ x₂ x₃ x₄ x₅ : Fin (4 * N)}
    (ht01 : D.smoothingTurn (D.smoothingChoice s) x₀ = x₁) (he12 : D.edgePair.val x₁ = x₂)
    (ht23 : D.smoothingTurn (D.smoothingChoice s) x₂ = x₃) (he34 : D.edgePair.val x₃ = x₄)
    (ht45 : D.smoothingTurn (D.smoothingChoice s) x₄ = x₅) (he50 : D.edgePair.val x₅ = x₀)
    (h : Fin (4 * N)) :
    (⟦h⟧ : D.CrossingCircle s) = ⟦x₀⟧ ↔
      h = x₀ ∨ h = x₁ ∨ h = x₂ ∨ h = x₃ ∨ h = x₄ ∨ h = x₅ := by
  have ht10 : D.smoothingTurn (D.smoothingChoice s) x₁ = x₀ := by
    rw [← ht01, PDCode.smoothingTurn_apply_apply]
  have ht32 : D.smoothingTurn (D.smoothingChoice s) x₃ = x₂ := by
    rw [← ht23, PDCode.smoothingTurn_apply_apply]
  have ht54 : D.smoothingTurn (D.smoothingChoice s) x₅ = x₄ := by
    rw [← ht45, PDCode.smoothingTurn_apply_apply]
  have he21 : D.edgePair.val x₂ = x₁ := by rw [← he12, PerfectMatching.apply_apply]
  have he43 : D.edgePair.val x₄ = x₃ := by rw [← he34, PerfectMatching.apply_apply]
  have he05 : D.edgePair.val x₀ = x₅ := by rw [← he50, PerfectMatching.apply_apply]
  constructor
  · -- The six half-edges are closed under both involutions, so the circle of `x₀` is among them.
    intro heq
    refine (eqvGen_iff_of_invol
      (P := fun y => y = x₀ ∨ y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
      (fun x => PerfectMatching.apply_apply _ x)
      (fun x => PDCode.smoothingTurn_apply_apply _ _ x) ?_ ?_ (Quotient.exact heq)).mpr
      (Or.inl rfl)
    · intro x hx
      rcases hx with hx | hx | hx | hx | hx | hx <;>
        simp only [hx, he05, he12, he21, he34, he43, he50, eq_self, true_or, or_true]
    · intro x hx
      rcases hx with hx | hx | hx | hx | hx | hx <;>
        simp only [hx, ht01, ht10, ht23, ht32, ht45, ht54, eq_self, true_or, or_true]
  · -- Conversely each of them is joined to `x₀` by going back along the chain.
    have q1 : (⟦x₁⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
      rw [← ht01]; exact PDCode.CrossingCircle.mk_smoothingTurn x₀
    have q2 : (⟦x₂⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
      rw [← he12]; exact (PDCode.CrossingCircle.mk_edgePair x₁).trans q1
    have q3 : (⟦x₃⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
      rw [← ht23]; exact (PDCode.CrossingCircle.mk_smoothingTurn x₂).trans q2
    have q4 : (⟦x₄⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
      rw [← he34]; exact (PDCode.CrossingCircle.mk_edgePair x₃).trans q3
    have q5 : (⟦x₅⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
      rw [← ht45]; exact (PDCode.CrossingCircle.mk_smoothingTurn x₄).trans q4
    rintro (hx | hx | hx | hx | hx | hx) <;> rw [hx]
    exacts [q1, q2, q3, q4, q5]

/-- The smoothing arc at the crossing `k` joins the slots `sl` and `sl'`, if the smoothing `b`
chosen at `k` does. -/
private theorem smoothingTurn_crossing_of_choice {n : ℕ} {w : BraidWord n}
    {s : Fin w.length → Bool} {k : Fin w.length} {b : Bool}
    (hk : w.closure.toPDCode.smoothingChoice s k = b) {sl sl' : Fin 4}
    (hsl : PDCode.slotSmoothing b sl = sl') :
    w.closure.toPDCode.smoothingTurn (w.closure.toPDCode.smoothingChoice s)
        (w.closure.crossing k sl) = w.closure.crossing k sl' := by
  rw [braid_smoothingTurn_crossing, hk, hsl]

/-- Two half-edges at crossings agree only if the crossings and the slots agree. -/
private theorem crossing_closure_inj {n : ℕ} {w : BraidWord n} {k k' : Fin w.length}
    {sl sl' : Fin 4} :
    w.closure.crossing k sl = w.closure.crossing k' sl' ↔ k = k' ∧ sl = sl' := by
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq]

/-- The three local crossings of `x :: y :: z :: v` are in increasing order. -/
private theorem r3_local_lt {α : Type*} (x y z : α) (v : List α) :
    (0 : Fin (x :: y :: z :: v).length) < 1 ∧ (1 : Fin (x :: y :: z :: v).length) < 2 := by
  rw [Fin.lt_def, Fin.lt_def, r3_val_zero_len, r3_val_one_len, r3_val_two_len]
  omega

/-- The last crossing on a strand position is not followed by another crossing on it. -/
private theorem getLast_crossingsAt_ne_of_lt {n : ℕ} {w : BraidWord n} {p : Fin n}
    (hp : w.crossingsAt p ≠ []) {a b : Fin w.length} (hb : b ∈ w.crossingsAt p) (hab : a < b) :
    (w.crossingsAt p).getLast hp ≠ a := by
  intro hlast
  -- Every other crossing on `p` is smaller than the last one.
  have hpw := (w.sortedLT_crossingsAt p).pairwise
  rw [← List.dropLast_append_getLast hp, List.pairwise_append] at hpw
  rw [← List.dropLast_append_getLast hp, List.mem_append, List.mem_singleton, hlast] at hb
  rcases hb with hb | hb
  · have hba := hpw.right.right b hb _ (List.mem_singleton_self _)
    rw [hlast] at hba
    exact lt_asymm hab hba
  · exact hab.ne' hb

/-- In `x :: y :: z :: v` with `x` and `z` of the same letter, a strand position through the
crossing `0` also passes through the crossing `2`. -/
private theorem r3_two_mem_crossingsAt {n : ℕ} {x y z : Fin (n - 1) × ℤˣ} (hxz : x.fst = z.fst)
    (v : BraidWord n) {p : Fin n}
    (h : (0 : Fin (x :: y :: z :: v).length) ∈ BraidWord.crossingsAt (x :: y :: z :: v) p) :
    (2 : Fin (x :: y :: z :: v).length) ∈ BraidWord.crossingsAt (x :: y :: z :: v) p := by
  rw [BraidWord.mem_crossingsAt] at h ⊢
  rw [r3_getElem_two, ← hxz]
  exact h

/-- A strand leaves a crossing at the slot `1` or `2`, never at `0` or `3`. -/
private theorem outgoingSlot_ne_zero_three {n : ℕ} (w : BraidWord n) (k : Fin w.length)
    (p : Fin n) : w.outgoingSlot k p ≠ 0 ∧ w.outgoingSlot k p ≠ 3 := by
  rcases w.outgoingSlot_eq_one_or_two k p with h | h <;> rw [h] <;> decide

/-- A circle through none of the closing half-edges of the braid closure is trivial. -/
private theorem circleEssential_inl_eq_zero {n : ℕ} (w : BraidWord n) {s : Fin w.length → Bool}
    {K : w.closure.toPDCode.CrossingCircle s}
    (hK : ∀ (p : Fin n) (hp : w.crossingsAt p ≠ []),
      (⟦w.closingHalfEdge p hp⟧ : w.closure.toPDCode.CrossingCircle s) ≠ K) :
    (braidAnnularCut w).circleEssential s (.inl K) = 0 := by
  rw [braidAnnularCut_circleEssential_inl w]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : w.crossingsAt p ≠ []
  · rw [dite_eq_left hp, ite_eq_right (hK p hp)]
  · rw [dite_eq_right hp]

/-- Membership in the `(H, V, H)` bigon circle of `r3WordL`: the circle through the half-edge
`(0, 2)` consists of the six half-edges of `r3BigonSetL`. -/
theorem r3BigonL_mem_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordL i j ε v).length → Bool}
    (h0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 2 = false)
    (h : Fin (4 * (r3WordL i j ε v).length)) :
    (⟦h⟧ : (r3WordL i j ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r3WordL i j ε v).closure.crossing 0 2⟧ ↔
      h ∈ r3BigonSetL i j ε v := by
  -- The circle is `(0, 2) ~ (0, 1) - (1, 3) ~ (1, 2) - (2, 0) ~ (2, 3) - (0, 2)`, where `~` is a
  -- smoothing arc and `-` is an arc of the diagram.
  have he23 : (r3WordL i j ε v).closure.edgePair.val ((r3WordL i j ε v).closure.crossing 2 3) =
      (r3WordL i j ε v).closure.crossing 0 2 := by
    rw [← r3WordL_edgePair_0_2 hij ε v, PerfectMatching.apply_apply]
  refine (crossingCircle_mk_eq_iff_of_hexagon
    (smoothingTurn_crossing_of_choice h0 (sl := 2) (sl' := 1)
      (by rw [PDCode.slotSmoothing_false]; rfl))
    (r3WordL_edgePair_0_1 hij ε v)
    (smoothingTurn_crossing_of_choice h1 (sl := 3) (sl' := 2)
      (by rw [PDCode.slotSmoothing_true]; rfl))
    (r3WordL_edgePair_1_2 hij ε v)
    (smoothingTurn_crossing_of_choice h2 (sl := 0) (sl' := 3)
      (by rw [PDCode.slotSmoothing_false]; rfl))
    he23 h).trans ?_
  simp only [r3BigonSetL, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The `(H, V, H)` bigon circle of `r3WordL` is annularly trivial (`circleEssential = 0`): no
strand position has its closing half-edge on it. -/
theorem r3BigonL_circleEssential_zero {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordL i j ε v).length → Bool}
    (h0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 2 = false) :
    (braidAnnularCut (r3WordL i j ε v)).circleEssential s
        (.inl ⟦(r3WordL i j ε v).closure.crossing 0 2⟧) = 0 := by
  refine circleEssential_inl_eq_zero _ fun p hp heq => ?_
  -- The closing half-edge on `p` is `(k, sl)`, where `k` is the last crossing on `p` and `sl` is
  -- the slot `1` or `2` at which `p` leaves it. Suppose that it lies on the small circle.
  have hmem := (r3BigonL_mem_iff hij ε v h0 h1 h2 _).mp heq
  rw [BraidWord.closingHalfEdge_def] at hmem
  simp only [r3BigonSetL, Finset.mem_insert, Finset.mem_singleton, crossing_closure_inj] at hmem
  have hlast_mem := List.getLast_mem hp
  have hslot := outgoingSlot_ne_zero_three (r3WordL i j ε v) (List.getLast _ hp) p
  obtain ⟨h01, h12⟩ := r3_local_lt (i, ε) (j, ε) (i, ε) v
  rcases hmem with ⟨hlast, _⟩ | ⟨hlast, _⟩ | ⟨hlast, hsl⟩ | ⟨_, hsl⟩ | ⟨_, hsl⟩ | ⟨_, hsl⟩
  · -- The crossing `0` is not the last one on `p`, because the crossing `2` has the same letter.
    rw [hlast] at hlast_mem
    exact getLast_crossingsAt_ne_of_lt hp (r3_two_mem_crossingsAt rfl v hlast_mem) (h01.trans h12)
      hlast
  · rw [hlast] at hlast_mem
    exact getLast_crossingsAt_ne_of_lt hp (r3_two_mem_crossingsAt rfl v hlast_mem) (h01.trans h12)
      hlast
  · -- The strand leaving the crossing `1` at the slot `2` is `p₁`, which goes on to the
    -- crossing `2`.
    rw [hlast] at hsl hlast_mem
    have hw := r3WordL_crossingsAt_p1 hij ε v
    have hout : (r3WordL i j ε v).outgoingSlot 1 (BraidGroup.strandSucc i) = 2 := by
      rw [← r3_strand_j hij]
      exact outgoingSlot_strand_of_letter (r3_getElem_one _ _ _ v)
    obtain rfl : p = BraidGroup.strandSucc i :=
      (r3WordL i j ε v).eq_of_outgoingSlot_eq hlast_mem (by rw [hw]; simp) (hsl.trans hout.symm)
    exact getLast_crossingsAt_ne_of_lt hp (b := 2) (by rw [hw]; simp) h12 hlast
  -- The other three half-edges of the circle are in the slots `0` and `3`.
  · exact hslot.right hsl
  · exact hslot.left hsl
  · exact hslot.right hsl

/-- All three bottom crossings of `r3WordL` touch two distinct circles in the `(H, V, H)`
smoothing: the small circle and one other circle. -/
theorem r3BigonL_circlesAt_two {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordL i j ε v).length → Bool}
    (h0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice s 2 = false) :
    #((r3WordL i j ε v).closure.toPDCode.circlesAt s 0) = 2 ∧
    #((r3WordL i j ε v).closure.toPDCode.circlesAt s 1) = 2 ∧
    #((r3WordL i j ε v).closure.toPDCode.circlesAt s 2) = 2 := by
  obtain ⟨h01, h12⟩ := r3_local_lt (i, ε) (j, ε) (i, ε) v
  have h02 := h01.trans h12
  have hbigon := r3BigonL_mem_iff hij ε v h0 h1 h2
  -- At each crossing exactly one of the half-edges in the slots `0` and `2` is on the small circle.
  refine ⟨?_, ?_, ?_⟩ <;> rw [PDCode.card_circlesAt_eq_two_iff] <;> intro heq
  · refine absurd ((hbigon _).mp heq) ?_
    simp [r3BigonSetL, h01.ne, h02.ne]
  · refine absurd ((hbigon _).mp (heq.trans ((hbigon _).mpr ?_))) ?_
    · simp [r3BigonSetL]
    · simp [r3BigonSetL, h01.ne', h12.ne]
  · refine absurd ((hbigon _).mp (heq.symm.trans ((hbigon _).mpr ?_))) ?_
    · simp [r3BigonSetL]
    · simp [r3BigonSetL, h02.ne', h12.ne']

/-- Membership in the `(H, V, H)` bigon circle of `r3WordR`: the circle through the half-edge
`(0, 2)` consists of the six half-edges of `r3BigonSetR`. -/
theorem r3BigonR_mem_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordR i j ε v).length → Bool}
    (h0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 2 = false)
    (h : Fin (4 * (r3WordR i j ε v).length)) :
    (⟦h⟧ : (r3WordR i j ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r3WordR i j ε v).closure.crossing 0 2⟧ ↔
      h ∈ r3BigonSetR i j ε v := by
  -- The circle is `(0, 2) ~ (0, 1) - (2, 0) ~ (2, 3) - (1, 1) ~ (1, 0) - (0, 2)`, where `~` is a
  -- smoothing arc and `-` is an arc of the diagram.
  have he23 : (r3WordR i j ε v).closure.edgePair.val ((r3WordR i j ε v).closure.crossing 2 3) =
      (r3WordR i j ε v).closure.crossing 1 1 := by
    rw [← r3WordR_edgePair_1_1 hij ε v, PerfectMatching.apply_apply]
  have he10 : (r3WordR i j ε v).closure.edgePair.val ((r3WordR i j ε v).closure.crossing 1 0) =
      (r3WordR i j ε v).closure.crossing 0 2 := by
    rw [← r3WordR_edgePair_0_2 hij ε v, PerfectMatching.apply_apply]
  refine (crossingCircle_mk_eq_iff_of_hexagon
    (smoothingTurn_crossing_of_choice h0 (sl := 2) (sl' := 1)
      (by rw [PDCode.slotSmoothing_false]; rfl))
    (r3WordR_edgePair_0_1 hij ε v)
    (smoothingTurn_crossing_of_choice h2 (sl := 0) (sl' := 3)
      (by rw [PDCode.slotSmoothing_false]; rfl))
    he23
    (smoothingTurn_crossing_of_choice h1 (sl := 1) (sl' := 0)
      (by rw [PDCode.slotSmoothing_true]; rfl))
    he10 h).trans ?_
  simp only [r3BigonSetR, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The `(H, V, H)` bigon circle of `r3WordR` is annularly trivial (`circleEssential = 0`): no
strand position has its closing half-edge on it. -/
theorem r3BigonR_circleEssential_zero {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordR i j ε v).length → Bool}
    (h0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 2 = false) :
    (braidAnnularCut (r3WordR i j ε v)).circleEssential s
        (.inl ⟦(r3WordR i j ε v).closure.crossing 0 2⟧) = 0 := by
  refine circleEssential_inl_eq_zero _ fun p hp heq => ?_
  -- The closing half-edge on `p` is `(k, sl)`, where `k` is the last crossing on `p` and `sl` is
  -- the slot `1` or `2` at which `p` leaves it. Suppose that it lies on the small circle.
  have hmem := (r3BigonR_mem_iff hij ε v h0 h1 h2 _).mp heq
  rw [BraidWord.closingHalfEdge_def] at hmem
  simp only [r3BigonSetR, Finset.mem_insert, Finset.mem_singleton, crossing_closure_inj] at hmem
  have hlast_mem := List.getLast_mem hp
  have hslot := outgoingSlot_ne_zero_three (r3WordR i j ε v) (List.getLast _ hp) p
  obtain ⟨h01, h12⟩ := r3_local_lt (j, ε) (i, ε) (j, ε) v
  rcases hmem with ⟨hlast, _⟩ | ⟨hlast, _⟩ | ⟨_, hsl⟩ | ⟨hlast, hsl⟩ | ⟨_, hsl⟩ | ⟨_, hsl⟩
  · -- The crossing `0` is not the last one on `p`, because the crossing `2` has the same letter.
    rw [hlast] at hlast_mem
    exact getLast_crossingsAt_ne_of_lt hp (r3_two_mem_crossingsAt rfl v hlast_mem) (h01.trans h12)
      hlast
  · rw [hlast] at hlast_mem
    exact getLast_crossingsAt_ne_of_lt hp (r3_two_mem_crossingsAt rfl v hlast_mem) (h01.trans h12)
      hlast
  -- The half-edge `(1, 0)` is in an incoming slot.
  · exact hslot.left hsl
  · -- The strand leaving the crossing `1` at the slot `1` is `p₁`, which goes on to the
    -- crossing `2`.
    rw [hlast] at hsl hlast_mem
    have hw := r3WordR_crossingsAt_p1 hij ε v
    have hout : (r3WordR i j ε v).outgoingSlot 1 (BraidGroup.strandSucc i) = 1 :=
      outgoingSlot_strandSucc_of_letter (r3_getElem_one _ _ _ v)
    obtain rfl : p = BraidGroup.strandSucc i :=
      (r3WordR i j ε v).eq_of_outgoingSlot_eq hlast_mem (by rw [hw]; simp) (hsl.trans hout.symm)
    exact getLast_crossingsAt_ne_of_lt hp (b := 2) (by rw [hw]; simp) h12 hlast
  -- The last two half-edges of the circle are in the slots `0` and `3`.
  · exact hslot.left hsl
  · exact hslot.right hsl

/-- All three bottom crossings of `r3WordR` touch two distinct circles in the `(H, V, H)`
smoothing: the small circle and one other circle. -/
theorem r3BigonR_circlesAt_two {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) {s : Fin (r3WordR i j ε v).length → Bool}
    (h0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 1 = true)
    (h2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice s 2 = false) :
    #((r3WordR i j ε v).closure.toPDCode.circlesAt s 0) = 2 ∧
    #((r3WordR i j ε v).closure.toPDCode.circlesAt s 1) = 2 ∧
    #((r3WordR i j ε v).closure.toPDCode.circlesAt s 2) = 2 := by
  obtain ⟨h01, h12⟩ := r3_local_lt (j, ε) (i, ε) (j, ε) v
  have h02 := h01.trans h12
  have hbigon := r3BigonR_mem_iff hij ε v h0 h1 h2
  -- At each crossing exactly one of the half-edges in the slots `0` and `2` is on the small circle.
  refine ⟨?_, ?_, ?_⟩ <;> rw [PDCode.card_circlesAt_eq_two_iff] <;> intro heq
  · refine absurd ((hbigon _).mp heq) ?_
    simp [r3BigonSetR, h01.ne, h02.ne]
  · refine absurd ((hbigon _).mp (heq.symm.trans ((hbigon _).mpr ?_))) ?_
    · simp [r3BigonSetR]
    · simp [r3BigonSetR, h01.ne', h12.ne]
  · refine absurd ((hbigon _).mp (heq.symm.trans ((hbigon _).mpr ?_))) ?_
    · simp [r3BigonSetR]
    · simp [r3BigonSetR, h02.ne', h12.ne']

end Move4RIIICircles

end Papers.arxiv_1505_04484
