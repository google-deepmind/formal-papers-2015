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

/-!
# Matching the resolutions of the two sides of the braid relation

This module compares the circles in the resolutions of the closures of
`r3WordL i j ε v = σ_i^ε σ_j^ε σ_i^ε v` and `r3WordR i j ε v = σ_j^ε σ_i^ε σ_j^ε v`, where
`j = i + 1`. It is part of the proof that the complex of Lemma 1.1 is invariant under the braid
relation (the third Reidemeister move), which is completed in `BraidR3.lean`.

## The local picture

The notation is that of `BraidR3Circles.lean`. The three crossings of the move are the crossings
`0, 1, 2` of either word. Outside them, the two diagrams agree. The three-crossing tangle meets
the rest of the diagram in six ports: the ports `0, 1, 2` are at the bottom of the strand
positions `p₀, p₁, p₂` and the ports `3, 4, 5` are at the top. At each crossing `V` denotes the
smoothing in which both strands run straight up, and `H` the smoothing by a cap below a cup.

A local resolution of either tangle is a word in `V`, `H` for the crossings `0, 1, 2`. If it
contains no closed circle, it consists of three arcs and so pairs up the six ports. Two
resolutions `sL` of `r3WordL` and `sR` of `r3WordR` that agree on the crossings of `v` and induce
the same pairing of the ports have the same circles, with the same positions relative to the
braid axis. This is recorded by a port matching, `R3PortMatch`.

Of the eight local resolutions of each side, `(H, V, H)` contains a small circle and `(H, V, V)`
and `(H, H, H)` are the same tangle as `(H, V, H)` without the small circle. These three
resolutions are removed by delooping and Gaussian elimination in `BraidR3Reduce.lean`. The
remaining five are matched as follows.

| matching    | `r3WordL`   | `r3WordR`   | pairs of ports             |
|-------------|-------------|-------------|----------------------------|
| `r3MatchS1` | `(V, V, V)` | `(V, V, V)` | `{0, 3}`, `{1, 4}`, `{2, 5}`   |
| `r3MatchS3` | `(V, H, V)` | `(V, V, H)` | `{0, 3}`, `{1, 2}`, `{4, 5}`   |
| `r3MatchS4` | `(V, V, H)` | `(V, H, V)` | `{0, 1}`, `{2, 5}`, `{3, 4}`   |
| `r3MatchS5` | `(V, H, H)` | `(H, H, V)` | `{0, 5}`, `{1, 2}`, `{3, 4}`   |
| `r3MatchS6` | `(H, H, V)` | `(V, H, H)` | `{0, 1}`, `{2, 3}`, `{4, 5}`   |

## Main definitions

* `R3PortMatch`: a port matching between a resolution of `r3WordL` and a resolution of `r3WordR`.
  It assigns to each of the twelve half-edges at the local crossings of either word a port on
  the same circle, compatibly with the smoothing arcs, with the arcs inside the tangle and with
  the identification of the ports of the two tangles.
* `r3PortResolvedCircleEquiv`: the bijection between the circles of the two resolutions induced by
  a port matching.
* `r3MatchS1`, `r3MatchS3`, `r3MatchS4`, `r3MatchS5`, `r3MatchS6`: the port matchings of the five
  remaining local resolutions.
* `r3PosSwapLocal`, `r3PosSwapState`: the involution on resolutions that exchanges the two members
  of each row of the table, for positive crossings.

## Main results

* `r3PortResolvedCircleEquiv_inl_sh`, `r3PortResolvedCircleEquiv_inl_port`,
  `r3PortResolvedCircleEquiv_inr`: the bijection fixes the circles through the half-edges at the
  crossings of `v`, matches the circles through corresponding ports, and matches the circles
  without crossings.
* `r3PortResolvedCircleEquiv_circleEssential`: the bijection preserves the property of enclosing
  the braid axis.
* `r3PortResolvedCircleEquiv_saddle`: the bijection commutes with the maps on circles induced by
  changing the smoothing of one crossing.
* `r3PosSwapState_false_card`, `r3Pos_posCount_eq`, `r3Pos_negCount_eq`: the involution preserves
  the number of crossings smoothed by `false`, and for `ε = 1` the two words have the same
  numbers of positive and negative crossings. These facts are used in `BraidR3.lean` to compare
  the degrees of matched resolutions.

## Idea of the construction

Given a port matching, a half-edge of `r3WordL` at a crossing of `v` is sent to the circle of the
same half-edge of `r3WordR`, and a half-edge at a local crossing is sent to the circle of its
port in `r3WordR` (`r3PortFwdHE`). This is constant on circles because it is compatible with
every smoothing arc and with every arc of the diagram; the arcs are those computed in
`BraidR3Circles.lean`. The same construction from `r3WordR` to `r3WordL` gives the inverse.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset

section Move4RIIIPorts

/-! ### Port matchings -/

/-- A port matching between a resolution `sL` of `r3WordL` and a resolution `sR` of `r3WordR`:
the two resolutions agree on the crossings of `v`, and each half-edge at a local crossing of
either word is assigned one of the six ports of the tangle, on the same circle, so that
corresponding ports of the two tangles receive the same port. -/
structure R3PortMatch {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n)
    (sL : Fin (r3WordL i j ε v).length → Bool)
    (sR : Fin (r3WordR i j ε v).length → Bool) where
  /-- Agreement of `sL` and `sR` on all shifted `v`-crossings. -/
  hsh : ∀ k : Fin v.length, sL (r3Sh k) = sR (r3Sh k)
  /-- Boundary port assigned to each local `(crossing, slot)` of `r3WordL`. -/
  toPortL : Fin 3 × Fin 4 → Fin 6
  /-- Boundary port assigned to each local `(crossing, slot)` of `r3WordR`. -/
  toPortR : Fin 3 × Fin 4 → Fin 6
  /-- Each local half-edge of `r3WordL` lies on the circle of its port. -/
  hL_reach : ∀ (a : Fin 3) (sl : Fin 4),
    (⟦(r3WordL i j ε v).closure.crossing (r3LocalIdx a) sl⟧ :
      (r3WordL i j ε v).closure.toPDCode.CrossingCircle sL) =
      ⟦r3PortL i j ε v (toPortL (a, sl))⟧
  /-- The two ends of a smoothing arc of `r3WordL` have the same port. -/
  hL_turn : ∀ (a : Fin 3) (sl : Fin 4),
    toPortL (a, PDCode.slotSmoothing
      ((r3WordL i j ε v).closure.toPDCode.smoothingChoice sL (r3LocalIdx a)) sl) =
      toPortL (a, sl)
  /-- The two ends of the arc of `r3WordL` from `(0, 2)` to `(2, 3)` have the same port. -/
  hL_int02 : toPortL (0, 2) = toPortL (2, 3)
  /-- The two ends of the arc of `r3WordL` from `(0, 1)` to `(1, 3)` have the same port. -/
  hL_int01 : toPortL (0, 1) = toPortL (1, 3)
  /-- The two ends of the arc of `r3WordL` from `(1, 2)` to `(2, 0)` have the same port. -/
  hL_int12 : toPortL (1, 2) = toPortL (2, 0)
  /-- Each local half-edge of `r3WordR` lies on the circle of its port. -/
  hR_reach : ∀ (a : Fin 3) (sl : Fin 4),
    (⟦(r3WordR i j ε v).closure.crossing (r3LocalIdx a) sl⟧ :
      (r3WordR i j ε v).closure.toPDCode.CrossingCircle sR) =
      ⟦r3PortR i j ε v (toPortR (a, sl))⟧
  /-- The two ends of a smoothing arc of `r3WordR` have the same port. -/
  hR_turn : ∀ (a : Fin 3) (sl : Fin 4),
    toPortR (a, PDCode.slotSmoothing
      ((r3WordR i j ε v).closure.toPDCode.smoothingChoice sR (r3LocalIdx a)) sl) =
      toPortR (a, sl)
  /-- The two ends of the arc of `r3WordR` from `(0, 2)` to `(1, 0)` have the same port. -/
  hR_int02 : toPortR (0, 2) = toPortR (1, 0)
  /-- The two ends of the arc of `r3WordR` from `(1, 1)` to `(2, 3)` have the same port. -/
  hR_int11 : toPortR (1, 1) = toPortR (2, 3)
  /-- The two ends of the arc of `r3WordR` from `(0, 1)` to `(2, 0)` have the same port. -/
  hR_int01 : toPortR (0, 1) = toPortR (2, 0)
  /-- The port `b` of `r3WordL` and the port `b` of `r3WordR` are assigned the same port. -/
  hport : ∀ b : Fin 6, toPortL (r3PortCoordL b) = toPortR (r3PortCoordR b)

/-- `1 : Fin (m + 3)` equals `Fin.succ 0`. -/
theorem r3_fin_one_eq {m : ℕ} :
    (1 : Fin (m + 1 + 1 + 1)) = Fin.succ 0 :=
  Fin.ext (by rw [r3_val_one]; rfl)

/-- `2 : Fin (m + 3)` equals `Fin.succ (Fin.succ 0)`. -/
theorem r3_fin_two_eq {m : ℕ} :
    (2 : Fin (m + 1 + 1 + 1)) = Fin.succ (Fin.succ 0) :=
  Fin.ext (by rw [r3_val_two]; rfl)

/-- Matched resolutions choose the same smoothing at every crossing of `v`. -/
private theorem R3PortMatch.smoothingChoice_sh {n : ℕ} {i j : Fin (n - 1)}
    {hij : (j : ℕ) = i + 1} {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (k : Fin v.length) :
    (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL (r3Sh k) =
      (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR (r3Sh k) := by
  have hov : (r3WordL i j ε v).closure.overPair (r3Sh k) =
      (r3WordR i j ε v).closure.overPair (r3Sh k) := by
    simp [r3Sh]
  cases h : sL (r3Sh k)
  · rw [PDCode.smoothingChoice_of_false _ h,
      PDCode.smoothingChoice_of_false _ ((M.hsh k).symm.trans h), hov]
  · rw [PDCode.smoothingChoice_of_true _ h,
      PDCode.smoothingChoice_of_true _ ((M.hsh k).symm.trans h), hov]

/-! ### Functions on half-edges that are constant on circles -/

/-- Every half-edge of a braid closure is the half-edge `(k, sl)` of a crossing `k` and a slot
`sl`. -/
private theorem exists_crossing_eq {n : ℕ} (w : BraidWord n) (x : Fin (4 * w.length)) :
    ∃ (k : Fin w.length) (sl : Fin 4), x = w.closure.crossing k sl := by
  obtain ⟨⟨k, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv w.length).surjective x
  exact ⟨k, sl, (w.crossing_closure k sl).symm⟩

/-- A function on the half-edges of a braid closure is constant on the circles of a resolution,
if it takes the same value at the two ends of every arc leaving a crossing upwards (at the slot
`1` or `2`) and at the two ends of every smoothing arc. -/
private theorem eq_of_eqvGen_circleStep {n : ℕ} {w : BraidWord n} {s : Fin w.length → Bool}
    {β : Type*} {F : Fin (4 * w.length) → β}
    (hedge : ∀ (k : Fin w.length) (sl : Fin 4), sl = 1 ∨ sl = 2 →
      F (w.closure.edgePair.val (w.closure.crossing k sl)) = F (w.closure.crossing k sl))
    (hturn : ∀ (k : Fin w.length) (sl : Fin 4),
      F (w.closure.crossing k (PDCode.slotSmoothing (w.closure.toPDCode.smoothingChoice s k) sl)) =
        F (w.closure.crossing k sl))
    {x y : Fin (4 * w.length)} (h : Relation.EqvGen (w.closure.toPDCode.CircleStep s) x y) :
    F x = F y := by
  have hout : ∀ (k : Fin w.length) (sl : Fin 4),
      w.closure.orientation (w.closure.crossing k sl) = true → sl = 1 ∨ sl = 2 := by
    intro k sl hk
    rw [BraidWord.crossing_closure, BraidWord.orientation_closure] at hk
    simpa using hk
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · -- An arc of the diagram: exactly one of its two ends is outgoing.
      by_cases hx : w.closure.orientation x = true
      · obtain ⟨k, sl, rfl⟩ := exists_crossing_eq w x
        exact (hedge k sl (hout k sl hx)).symm
      · obtain ⟨k, sl, hk⟩ := exists_crossing_eq w (w.closure.edgePair.val x)
        have hy : w.closure.orientation (w.closure.edgePair.val x) = true := by
          rw [w.closure.orientation_edgePair]; simp [Bool.eq_false_iff.mpr hx]
        have hx' : x = w.closure.edgePair.val (w.closure.crossing k sl) := by
          rw [← hk, PerfectMatching.apply_apply]
        rw [hk] at hy ⊢
        rw [hx']
        exact hedge k sl (hout k sl hy)
    · -- A smoothing arc.
      obtain ⟨k, sl, rfl⟩ := exists_crossing_eq w x
      rw [braid_smoothingTurn_crossing]
      exact (hturn k sl).symm

/-- The two ends of an arc of the diagram lie on the same circle. -/
private theorem mk_eq_of_edgePair {n : ℕ} {w : BraidWord n} {s : Fin w.length → Bool}
    {x y : Fin (4 * w.length)} (h : w.closure.edgePair.val x = y) :
    (⟦x⟧ : w.closure.toPDCode.CrossingCircle s) = ⟦y⟧ := by
  rw [← h]
  exact (PDCode.CrossingCircle.mk_edgePair x).symm

/-- A function on the half-edges of a word with three local crossings, defined by its values
`loc a sl` at the local crossings and `far k sl` at the remaining crossings. -/
private def r3CasesHE {m : ℕ} {β : Type*} (loc : Fin 3 → Fin 4 → β) (far : Fin m → Fin 4 → β)
    (h : Fin (4 * (m + 1 + 1 + 1))) : β :=
  let p := (PDCode.crossingSlotEquiv (m + 1 + 1 + 1)).symm h
  Fin.cases (loc 0 p.snd) (Fin.cases (loc 1 p.snd) (Fin.cases (loc 2 p.snd)
    (fun k => far k p.snd))) p.fst

private theorem r3CasesHE_loc {m : ℕ} {β : Type*} (loc : Fin 3 → Fin 4 → β)
    (far : Fin m → Fin 4 → β) (a : Fin 3) (sl : Fin 4) :
    r3CasesHE loc far (PDCode.crossingSlotEquiv (m + 1 + 1 + 1) (r3LocalIdx a, sl)) =
      loc a sl := by
  dsimp only [r3CasesHE]
  rw [Equiv.symm_apply_apply]
  match a with
  | 0 => rfl
  | 1 => dsimp only [r3LocalIdx]; rw [r3_fin_one_eq]; rfl
  | 2 => dsimp only [r3LocalIdx]; rw [r3_fin_two_eq]; rfl

private theorem r3CasesHE_sh {m : ℕ} {β : Type*} (loc : Fin 3 → Fin 4 → β)
    (far : Fin m → Fin 4 → β) (k : Fin m) (sl : Fin 4) :
    r3CasesHE loc far (PDCode.crossingSlotEquiv (m + 1 + 1 + 1) (r3Sh k, sl)) = far k sl := by
  dsimp only [r3CasesHE]
  rw [Equiv.symm_apply_apply]
  rfl

/-! ### The map from the circles of `r3WordL` to the circles of `r3WordR` -/

/-- The map of a port matching on the half-edges of `r3WordL`: a half-edge at a local crossing
is sent to the circle of its port in `r3WordR`, and a half-edge at a crossing of `v` to the
circle of the same half-edge of `r3WordR`. -/
private def r3PortFwdHE {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (h : Fin (4 * (r3WordL i j ε v).length)) :
    (r3WordR i j ε v).closure.toPDCode.CrossingCircle sR :=
  r3CasesHE (fun a sl => ⟦r3PortR i j ε v (M.toPortL (a, sl))⟧)
    (fun k sl => ⟦(r3WordR i j ε v).closure.crossing (r3Sh k) sl⟧) h

private lemma r3PortFwdHE_loc {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (a : Fin 3) (sl : Fin 4) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.crossing (r3LocalIdx a) sl) =
      ⟦r3PortR i j ε v (M.toPortL (a, sl))⟧ := by
  rw [BraidWord.crossing_closure]
  exact r3CasesHE_loc _ _ a sl

private lemma r3PortFwdHE_sh {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (k : Fin v.length) (sl : Fin 4) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.crossing (r3Sh k) sl) =
      ⟦(r3WordR i j ε v).closure.crossing (r3Sh k) sl⟧ := by
  rw [BraidWord.crossing_closure]
  exact r3CasesHE_sh _ _ k sl

/-- The port `b` of `r3WordL` is sent to the circle of the port `b` of `r3WordR`. -/
private lemma r3PortFwdHE_port {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (b : Fin 6) :
    r3PortFwdHE M (r3PortL i j ε v b) = ⟦r3PortR i j ε v b⟧ := by
  -- Unfold `r3PortL` to its crossing and slot.
  change r3PortFwdHE M ((r3WordL i j ε v).closure.crossing _ _) = _
  rw [r3PortFwdHE_loc, M.hport b]
  exact (M.hR_reach (r3PortCoordR b).fst (r3PortCoordR b).snd).symm

/-- `r3PortFwdHE` takes the same value at the two ends of an arc inside the tangle. -/
private lemma r3PortFwdHE_edgePair_loc {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) {a a' : Fin 3} {sl sl' : Fin 4}
    (he : (r3WordL i j ε v).closure.edgePair.val
        ((r3WordL i j ε v).closure.crossing (r3LocalIdx a) sl) =
      (r3WordL i j ε v).closure.crossing (r3LocalIdx a') sl')
    (hport : M.toPortL (a, sl) = M.toPortL (a', sl')) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.edgePair.val
        ((r3WordL i j ε v).closure.crossing (r3LocalIdx a) sl)) =
      r3PortFwdHE M ((r3WordL i j ε v).closure.crossing (r3LocalIdx a) sl) := by
  rw [he, r3PortFwdHE_loc, r3PortFwdHE_loc, hport]

/-- `r3PortFwdHE` takes the same value at the two ends of the arc leaving the tangle at the top
port `a + 3`: in both words this arc ends at the same crossing of `v`, or at the bottom port
`a`. -/
private lemma r3PortFwdHE_edgePair_port {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (a : Fin 3) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.edgePair.val
        (r3PortL i j ε v ⟨a.val + 3, by omega⟩)) =
      r3PortFwdHE M (r3PortL i j ε v ⟨a.val + 3, by omega⟩) := by
  have heL : (r3WordL i j ε v).closure.edgePair.val (r3PortL i j ε v ⟨a.val + 3, by omega⟩) = _ :=
    r3WordL_edgePair_out hij ε v a
  have heR : (r3WordR i j ε v).closure.edgePair.val (r3PortR i j ε v ⟨a.val + 3, by omega⟩) = _ :=
    r3WordR_edgePair_out hij ε v a
  rw [heL, r3PortFwdHE_port, mk_eq_of_edgePair heR]
  split_ifs
  · exact r3PortFwdHE_sh M _ _
  · exact r3PortFwdHE_port M _

/-- `r3PortFwdHE` takes the same value at the two ends of every arc of `r3WordL` leaving a
crossing upwards. -/
private lemma r3PortFwdHE_edge_out {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (k : Fin (r3WordL i j ε v).length) (sl : Fin 4) (hsl : sl = 1 ∨ sl = 2) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.edgePair.val
        ((r3WordL i j ε v).closure.crossing k sl)) =
      r3PortFwdHE M ((r3WordL i j ε v).closure.crossing k sl) := by
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · -- The six arcs leaving the local crossings: three stay inside the tangle and three leave it
    -- at the top ports.
    rcases hsl with rfl | rfl
    · match a with
      | 0 => exact r3PortFwdHE_edgePair_loc M (a' := 1) (r3WordL_edgePair_0_1 hij ε v) M.hL_int01
      | 1 => exact r3PortFwdHE_edgePair_port M 2
      | 2 => exact r3PortFwdHE_edgePair_port M 1
    · match a with
      | 0 => exact r3PortFwdHE_edgePair_loc M (a' := 2) (r3WordL_edgePair_0_2 hij ε v) M.hL_int02
      | 1 => exact r3PortFwdHE_edgePair_loc M (a' := 2) (r3WordL_edgePair_1_2 hij ε v) M.hL_int12
      | 2 => exact r3PortFwdHE_edgePair_port M 0
  · -- An arc leaving a crossing of `v`, along a strand position `p`.
    obtain ⟨p, hk₀, rfl⟩ : ∃ p : Fin n, k₀ ∈ v.crossingsAt p ∧ v.outgoingSlot k₀ p = sl := by
      rcases hsl with rfl | rfl
      · exact ⟨_, v.mem_crossingsAt_strandSucc k₀, v.outgoingSlot_strandSucc k₀⟩
      · exact ⟨_, v.mem_crossingsAt_strand k₀, v.outgoingSlot_strand k₀⟩
    have heR : (r3WordR i j ε v).closure.edgePair.val
        ((r3WordR i j ε v).closure.crossing (r3Sh k₀) (v.outgoingSlot k₀ p)) = _ :=
      r3WordR_edgePair_sh_of_mem hij ε v hk₀
    rw [r3WordL_edgePair_sh_of_mem hij ε v hk₀, r3PortFwdHE_sh, mk_eq_of_edgePair heR]
    split_ifs
    exacts [r3PortFwdHE_port M 0, r3PortFwdHE_port M 1, r3PortFwdHE_port M 2,
      r3PortFwdHE_sh M _ _, r3PortFwdHE_sh M _ _]

/-- `r3PortFwdHE` takes the same value at the two ends of every smoothing arc of `r3WordL`. -/
private lemma r3PortFwdHE_turn {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (k : Fin (r3WordL i j ε v).length) (sl : Fin 4) :
    r3PortFwdHE M ((r3WordL i j ε v).closure.crossing k (PDCode.slotSmoothing
        ((r3WordL i j ε v).closure.toPDCode.smoothingChoice sL k) sl)) =
      r3PortFwdHE M ((r3WordL i j ε v).closure.crossing k sl) := by
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · rw [r3PortFwdHE_loc, r3PortFwdHE_loc, M.hL_turn]
  · rw [r3PortFwdHE_sh, r3PortFwdHE_sh, M.smoothingChoice_sh k₀]
    exact PDCode.CrossingCircle.mk_crossing_slotSmoothing _ _

/-- The map from the circles of `r3WordL` to the circles of `r3WordR` induced by a port
matching. -/
private def r3PortFwdC {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) :
    (r3WordL i j ε v).closure.toPDCode.CrossingCircle sL →
      (r3WordR i j ε v).closure.toPDCode.CrossingCircle sR :=
  Quotient.lift (r3PortFwdHE M) fun _ _ h =>
    eq_of_eqvGen_circleStep (r3PortFwdHE_edge_out M) (r3PortFwdHE_turn M) h

/-! ### The map from the circles of `r3WordR` to the circles of `r3WordL` -/

/-- The map of a port matching on the half-edges of `r3WordR`: a half-edge at a local crossing
is sent to the circle of its port in `r3WordL`, and a half-edge at a crossing of `v` to the
circle of the same half-edge of `r3WordL`. -/
private def r3PortBwdHE {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (h : Fin (4 * (r3WordR i j ε v).length)) :
    (r3WordL i j ε v).closure.toPDCode.CrossingCircle sL :=
  r3CasesHE (fun a sl => ⟦r3PortL i j ε v (M.toPortR (a, sl))⟧)
    (fun k sl => ⟦(r3WordL i j ε v).closure.crossing (r3Sh k) sl⟧) h

private lemma r3PortBwdHE_loc {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (a : Fin 3) (sl : Fin 4) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.crossing (r3LocalIdx a) sl) =
      ⟦r3PortL i j ε v (M.toPortR (a, sl))⟧ := by
  rw [BraidWord.crossing_closure]
  exact r3CasesHE_loc _ _ a sl

private lemma r3PortBwdHE_sh {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (k : Fin v.length) (sl : Fin 4) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.crossing (r3Sh k) sl) =
      ⟦(r3WordL i j ε v).closure.crossing (r3Sh k) sl⟧ := by
  rw [BraidWord.crossing_closure]
  exact r3CasesHE_sh _ _ k sl

/-- The port `b` of `r3WordR` is sent to the circle of the port `b` of `r3WordL`. -/
private lemma r3PortBwdHE_port {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (b : Fin 6) :
    r3PortBwdHE M (r3PortR i j ε v b) = ⟦r3PortL i j ε v b⟧ := by
  -- Unfold `r3PortR` to its crossing and slot.
  change r3PortBwdHE M ((r3WordR i j ε v).closure.crossing _ _) = _
  rw [r3PortBwdHE_loc, ← M.hport b]
  exact (M.hL_reach (r3PortCoordL b).fst (r3PortCoordL b).snd).symm

/-- `r3PortBwdHE` takes the same value at the two ends of an arc inside the tangle. -/
private lemma r3PortBwdHE_edgePair_loc {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) {a a' : Fin 3} {sl sl' : Fin 4}
    (he : (r3WordR i j ε v).closure.edgePair.val
        ((r3WordR i j ε v).closure.crossing (r3LocalIdx a) sl) =
      (r3WordR i j ε v).closure.crossing (r3LocalIdx a') sl')
    (hport : M.toPortR (a, sl) = M.toPortR (a', sl')) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.edgePair.val
        ((r3WordR i j ε v).closure.crossing (r3LocalIdx a) sl)) =
      r3PortBwdHE M ((r3WordR i j ε v).closure.crossing (r3LocalIdx a) sl) := by
  rw [he, r3PortBwdHE_loc, r3PortBwdHE_loc, hport]

/-- `r3PortBwdHE` takes the same value at the two ends of the arc leaving the tangle at the top
port `a + 3`: in both words this arc ends at the same crossing of `v`, or at the bottom port
`a`. -/
private lemma r3PortBwdHE_edgePair_port {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (a : Fin 3) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.edgePair.val
        (r3PortR i j ε v ⟨a.val + 3, by omega⟩)) =
      r3PortBwdHE M (r3PortR i j ε v ⟨a.val + 3, by omega⟩) := by
  have heR : (r3WordR i j ε v).closure.edgePair.val (r3PortR i j ε v ⟨a.val + 3, by omega⟩) = _ :=
    r3WordR_edgePair_out hij ε v a
  have heL : (r3WordL i j ε v).closure.edgePair.val (r3PortL i j ε v ⟨a.val + 3, by omega⟩) = _ :=
    r3WordL_edgePair_out hij ε v a
  rw [heR, r3PortBwdHE_port, mk_eq_of_edgePair heL]
  split_ifs
  · exact r3PortBwdHE_sh M _ _
  · exact r3PortBwdHE_port M _

/-- `r3PortBwdHE` takes the same value at the two ends of every arc of `r3WordR` leaving a
crossing upwards. -/
private lemma r3PortBwdHE_edge_out {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (k : Fin (r3WordR i j ε v).length) (sl : Fin 4) (hsl : sl = 1 ∨ sl = 2) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.edgePair.val
        ((r3WordR i j ε v).closure.crossing k sl)) =
      r3PortBwdHE M ((r3WordR i j ε v).closure.crossing k sl) := by
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · -- The six arcs leaving the local crossings: three stay inside the tangle and three leave it
    -- at the top ports.
    rcases hsl with rfl | rfl
    · match a with
      | 0 => exact r3PortBwdHE_edgePair_loc M (a' := 2) (r3WordR_edgePair_0_1 hij ε v) M.hR_int01
      | 1 => exact r3PortBwdHE_edgePair_loc M (a' := 2) (r3WordR_edgePair_1_1 hij ε v) M.hR_int11
      | 2 => exact r3PortBwdHE_edgePair_port M 2
    · match a with
      | 0 => exact r3PortBwdHE_edgePair_loc M (a' := 1) (r3WordR_edgePair_0_2 hij ε v) M.hR_int02
      | 1 => exact r3PortBwdHE_edgePair_port M 0
      | 2 => exact r3PortBwdHE_edgePair_port M 1
  · -- An arc leaving a crossing of `v`, along a strand position `p`.
    obtain ⟨p, hk₀, rfl⟩ : ∃ p : Fin n, k₀ ∈ v.crossingsAt p ∧ v.outgoingSlot k₀ p = sl := by
      rcases hsl with rfl | rfl
      · exact ⟨_, v.mem_crossingsAt_strandSucc k₀, v.outgoingSlot_strandSucc k₀⟩
      · exact ⟨_, v.mem_crossingsAt_strand k₀, v.outgoingSlot_strand k₀⟩
    have heL : (r3WordL i j ε v).closure.edgePair.val
        ((r3WordL i j ε v).closure.crossing (r3Sh k₀) (v.outgoingSlot k₀ p)) = _ :=
      r3WordL_edgePair_sh_of_mem hij ε v hk₀
    rw [r3WordR_edgePair_sh_of_mem hij ε v hk₀, r3PortBwdHE_sh, mk_eq_of_edgePair heL]
    split_ifs
    exacts [r3PortBwdHE_port M 0, r3PortBwdHE_port M 1, r3PortBwdHE_port M 2,
      r3PortBwdHE_sh M _ _, r3PortBwdHE_sh M _ _]

/-- `r3PortBwdHE` takes the same value at the two ends of every smoothing arc of `r3WordR`. -/
private lemma r3PortBwdHE_turn {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (k : Fin (r3WordR i j ε v).length) (sl : Fin 4) :
    r3PortBwdHE M ((r3WordR i j ε v).closure.crossing k (PDCode.slotSmoothing
        ((r3WordR i j ε v).closure.toPDCode.smoothingChoice sR k) sl)) =
      r3PortBwdHE M ((r3WordR i j ε v).closure.crossing k sl) := by
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · rw [r3PortBwdHE_loc, r3PortBwdHE_loc, M.hR_turn]
  · rw [r3PortBwdHE_sh, r3PortBwdHE_sh, ← M.smoothingChoice_sh k₀]
    exact PDCode.CrossingCircle.mk_crossing_slotSmoothing _ _

/-- The map from the circles of `r3WordR` to the circles of `r3WordL` induced by a port
matching. -/
private def r3PortBwdC {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) :
    (r3WordR i j ε v).closure.toPDCode.CrossingCircle sR →
      (r3WordL i j ε v).closure.toPDCode.CrossingCircle sL :=
  Quotient.lift (r3PortBwdHE M) fun _ _ h =>
    eq_of_eqvGen_circleStep (r3PortBwdHE_edge_out M) (r3PortBwdHE_turn M) h

/-! ### The bijection between circles -/

private lemma r3PortBwdC_fwdHE {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (h : Fin (4 * (r3WordL i j ε v).length)) :
    r3PortBwdC M (r3PortFwdHE M h) = ⟦h⟧ := by
  obtain ⟨k, sl, rfl⟩ := exists_crossing_eq (r3WordL i j ε v) h
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · -- A local half-edge goes to its port and back to its port, which is on its circle.
    rw [r3PortFwdHE_loc]
    exact (r3PortBwdHE_port M _).trans (M.hL_reach a sl).symm
  · rw [r3PortFwdHE_sh]
    exact r3PortBwdHE_sh M k₀ sl

private lemma r3PortFwdC_bwdHE {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (h : Fin (4 * (r3WordR i j ε v).length)) :
    r3PortFwdC M (r3PortBwdHE M h) = ⟦h⟧ := by
  obtain ⟨k, sl, rfl⟩ := exists_crossing_eq (r3WordR i j ε v) h
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · rw [r3PortBwdHE_loc]
    exact (r3PortFwdHE_port M _).trans (M.hR_reach a sl).symm
  · rw [r3PortBwdHE_sh]
    exact r3PortFwdHE_sh M k₀ sl

/-- The bijection between the circles of two resolutions of `r3WordL` and `r3WordR` induced by a
port matching. A circle through a half-edge at a crossing of `v` corresponds to the circle
through the same half-edge, a circle through a port to the circle through the same port, and the
circles without crossings correspond by `r3CrossinglessEquiv`. -/
def r3PortResolvedCircleEquiv {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool}
    {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) :
    (r3WordL i j ε v).closure.toPDCode.ResolvedCircle sL ≃
      (r3WordR i j ε v).closure.toPDCode.ResolvedCircle sR :=
  Equiv.sumCongr
    { toFun := r3PortFwdC M
      invFun := r3PortBwdC M
      left_inv := fun K => Quotient.inductionOn K (r3PortBwdC_fwdHE M)
      right_inv := fun K => Quotient.inductionOn K (r3PortFwdC_bwdHE M) }
    (r3CrossinglessEquiv hij ε v)

/-- `r3PortResolvedCircleEquiv` sends the circle through a half-edge at a crossing of `v` to the
circle through the same half-edge. -/
theorem r3PortResolvedCircleEquiv_inl_sh {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (k : Fin v.length) (sl : Fin 4) :
    r3PortResolvedCircleEquiv M (.inl ⟦(r3WordL i j ε v).closure.crossing (r3Sh k) sl⟧) =
      .inl ⟦(r3WordR i j ε v).closure.crossing (r3Sh k) sl⟧ :=
  congrArg Sum.inl (r3PortFwdHE_sh M k sl)

/-- `r3PortResolvedCircleEquiv` sends the circle through each port of `r3WordL` to the circle
through the same port of `r3WordR`. -/
theorem r3PortResolvedCircleEquiv_inl_port {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (b : Fin 6) :
    r3PortResolvedCircleEquiv M (.inl ⟦r3PortL i j ε v b⟧) =
      .inl ⟦r3PortR i j ε v b⟧ :=
  congrArg Sum.inl (r3PortFwdHE_port M b)

/-- `r3PortResolvedCircleEquiv` matches the circles without crossings by `r3CrossinglessEquiv`. -/
theorem r3PortResolvedCircleEquiv_inr {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (c : Fin (r3WordL i j ε v).closure.toPDCode.crossinglessComponentCount) :
    r3PortResolvedCircleEquiv M (.inr c) = .inr (r3CrossinglessEquiv hij ε v c) := by
  rfl

/-! ### Closing half-edges and position relative to the braid axis

The closing half-edge on a strand position `p` is the half-edge at which `p` leaves its last
crossing. A circle encloses the braid axis exactly when it contains an odd number of closing
half-edges, so it suffices to show that the bijection matches the closing half-edges. -/

/-- On every strand position the crossings of `r3WordL` are some of the crossings `0, 1, 2`,
followed by the crossings of `v`. -/
private theorem r3WordL_crossingsAt_eq_append {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n) (p : Fin n) :
    ∃ T, (r3WordL i j ε v).crossingsAt p = T ++ (v.crossingsAt p).map r3Sh := by
  by_cases hp0 : p = BraidGroup.strand i
  · subst hp0; exact ⟨_, r3WordL_crossingsAt_p0 hij ε v⟩
  by_cases hp1 : p = BraidGroup.strandSucc i
  · subst hp1; exact ⟨_, r3WordL_crossingsAt_p1 hij ε v⟩
  by_cases hp2 : p = BraidGroup.strandSucc j
  · subst hp2; exact ⟨_, r3WordL_crossingsAt_p2 hij ε v⟩
  · exact ⟨[], r3WordL_crossingsAt_other hij ε v hp0 hp1 hp2⟩

/-- On every strand position the crossings of `r3WordR` are some of the crossings `0, 1, 2`,
followed by the crossings of `v`. -/
private theorem r3WordR_crossingsAt_eq_append {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n) (p : Fin n) :
    ∃ T, (r3WordR i j ε v).crossingsAt p = T ++ (v.crossingsAt p).map r3Sh := by
  by_cases hp0 : p = BraidGroup.strand i
  · subst hp0; exact ⟨_, r3WordR_crossingsAt_p0 hij ε v⟩
  by_cases hp1 : p = BraidGroup.strandSucc i
  · subst hp1; exact ⟨_, r3WordR_crossingsAt_p1 hij ε v⟩
  by_cases hp2 : p = BraidGroup.strandSucc j
  · subst hp2; exact ⟨_, r3WordR_crossingsAt_p2 hij ε v⟩
  · exact ⟨[], r3WordR_crossingsAt_other hij ε v hp0 hp1 hp2⟩

/-- Suppose that the crossings of `w` on `p` are a list `T` followed by the crossings of `v` on
`p` shifted by `sh`. If `v` has a crossing on `p`, the closing half-edge of `w` on `p` is the
shifted closing half-edge of `v`. -/
private theorem closingHalfEdge_of_ne_nil {n : ℕ} {w v : BraidWord n}
    {sh : Fin v.length → Fin w.length} (hsh : ∀ k, w[(sh k).val] = v[k.val]) {p : Fin n}
    {T : List (Fin w.length)} (hw : w.crossingsAt p = T ++ (v.crossingsAt p).map sh)
    (hpv : v.crossingsAt p ≠ []) (hp : w.crossingsAt p ≠ []) :
    w.closingHalfEdge p hp = w.closure.crossing (sh ((v.crossingsAt p).getLast hpv))
      (v.outgoingSlot ((v.crossingsAt p).getLast hpv) p) := by
  have hlast : (w.crossingsAt p).getLast hp = sh ((v.crossingsAt p).getLast hpv) := by
    simp [hw, List.getLast_append_of_ne_nil, hpv]
  rw [BraidWord.closingHalfEdge_def, hlast, BraidWord.outgoingSlot_congr (hsh _) p]

/-- Suppose that the crossings of `w` on `p` are a list `T` with last entry `kl`, followed by the
crossings of `v` on `p`. If `v` has no crossing on `p`, the closing half-edge of `w` on `p` is at
the crossing `kl`. -/
private theorem closingHalfEdge_of_nil {n : ℕ} {w v : BraidWord n}
    {sh : Fin v.length → Fin w.length} {p : Fin n} {T : List (Fin w.length)}
    (hw : w.crossingsAt p = T ++ (v.crossingsAt p).map sh) (hnil : v.crossingsAt p = [])
    (hp : w.crossingsAt p ≠ []) (hT : T ≠ []) {kl : Fin w.length} {so : Fin 4}
    (hkl : T.getLast hT = kl) (hso : w.outgoingSlot kl p = so) :
    w.closingHalfEdge p hp = w.closure.crossing kl so := by
  subst hkl hso
  have hlast : (w.crossingsAt p).getLast hp = T.getLast hT := by simp [hw, hnil]
  rw [BraidWord.closingHalfEdge_def, hlast]

/-- If `v` has no crossing on the strand position `r3Strand i j a`, the closing half-edge of
`r3WordL` on it is the top port `a + 3`. -/
private theorem r3WordL_closingHalfEdge_of_nil {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n) (a : Fin 3)
    (hnil : v.crossingsAt (r3Strand i j a) = [])
    (hp : (r3WordL i j ε v).crossingsAt (r3Strand i j a) ≠ []) :
    (r3WordL i j ε v).closingHalfEdge (r3Strand i j a) hp =
      r3PortL i j ε v ⟨a.val + 3, by omega⟩ := by
  match a with
  | 0 =>
    exact closingHalfEdge_of_nil (r3WordL_crossingsAt_p0 hij ε v) hnil hp (by simp)
      (kl := 2) (so := 2) rfl
      (by have h := (r3WordL i j ε v).outgoingSlot_strand 2; rwa [r3_getElem_two] at h)
  | 1 =>
    exact closingHalfEdge_of_nil (r3WordL_crossingsAt_p1 hij ε v) hnil hp (by simp)
      (kl := 2) (so := 1) rfl
      (by have h := (r3WordL i j ε v).outgoingSlot_strandSucc 2; rwa [r3_getElem_two] at h)
  | 2 =>
    exact closingHalfEdge_of_nil (r3WordL_crossingsAt_p2 hij ε v) hnil hp (by simp)
      (kl := 1) (so := 1) rfl
      (by have h := (r3WordL i j ε v).outgoingSlot_strandSucc 1; rwa [r3_getElem_one] at h)

/-- If `v` has no crossing on the strand position `r3Strand i j a`, the closing half-edge of
`r3WordR` on it is the top port `a + 3`. -/
private theorem r3WordR_closingHalfEdge_of_nil {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n) (a : Fin 3)
    (hnil : v.crossingsAt (r3Strand i j a) = [])
    (hp : (r3WordR i j ε v).crossingsAt (r3Strand i j a) ≠ []) :
    (r3WordR i j ε v).closingHalfEdge (r3Strand i j a) hp =
      r3PortR i j ε v ⟨a.val + 3, by omega⟩ := by
  match a with
  | 0 =>
    exact closingHalfEdge_of_nil (r3WordR_crossingsAt_p0 hij ε v) hnil hp (by simp)
      (kl := 1) (so := 2) rfl
      (by have h := (r3WordR i j ε v).outgoingSlot_strand 1; rwa [r3_getElem_one] at h)
  | 1 =>
    exact closingHalfEdge_of_nil (r3WordR_crossingsAt_p1 hij ε v) hnil hp (by simp)
      (kl := 2) (so := 2) rfl
      (by
        have h := (r3WordR i j ε v).outgoingSlot_strand 2
        rwa [r3_getElem_two, r3_strand_j hij] at h)
  | 2 =>
    exact closingHalfEdge_of_nil (r3WordR_crossingsAt_p2 hij ε v) hnil hp (by simp)
      (kl := 2) (so := 1) rfl
      (by have h := (r3WordR i j ε v).outgoingSlot_strandSucc 2; rwa [r3_getElem_two] at h)

/-- `r3PortResolvedCircleEquiv` matches the circles through the closing half-edges of the two
words on every strand position. -/
private lemma r3PortResolvedCircleEquiv_closingHalfEdge {n : ℕ} {i j : Fin (n - 1)}
    {hij : (j : ℕ) = i + 1} {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR) (p : Fin n)
    (hpL : (r3WordL i j ε v).crossingsAt p ≠ [])
    (hpR : (r3WordR i j ε v).crossingsAt p ≠ []) :
    r3PortResolvedCircleEquiv M (.inl ⟦(r3WordL i j ε v).closingHalfEdge p hpL⟧) =
      .inl ⟦(r3WordR i j ε v).closingHalfEdge p hpR⟧ := by
  by_cases hpv : v.crossingsAt p ≠ []
  · -- The last crossing on `p` is a crossing of `v`, the same one in both words.
    obtain ⟨TL, hTL⟩ := r3WordL_crossingsAt_eq_append hij ε v p
    obtain ⟨TR, hTR⟩ := r3WordR_crossingsAt_eq_append hij ε v p
    rw [closingHalfEdge_of_ne_nil (sh := r3Sh) (fun _ => rfl) hTL hpv,
      closingHalfEdge_of_ne_nil (sh := r3Sh) (fun _ => rfl) hTR hpv]
    exact r3PortResolvedCircleEquiv_inl_sh M _ _
  · -- Otherwise `p` is one of `p₀, p₁, p₂`, and both closing half-edges are its top port.
    have hnil : v.crossingsAt p = [] := not_not.mp hpv
    obtain ⟨a, rfl⟩ : ∃ a, p = r3Strand i j a := by
      by_contra h
      exact hpL ((r3WordL_crossingsAt_eq_nil_iff hij ε v p).mpr
        ⟨hnil, fun h0 => h ⟨0, h0⟩, fun h1 => h ⟨1, h1⟩, fun h2 => h ⟨2, h2⟩⟩)
    rw [r3WordL_closingHalfEdge_of_nil hij ε v a hnil,
      r3WordR_closingHalfEdge_of_nil hij ε v a hnil]
    exact r3PortResolvedCircleEquiv_inl_port M _

/-- `r3PortResolvedCircleEquiv` preserves `circleEssential`: corresponding circles are either
both trivial or both essential. -/
theorem r3PortResolvedCircleEquiv_circleEssential {n : ℕ} {i j : Fin (n - 1)}
    {hij : (j : ℕ) = i + 1} {ε : ℤˣ} {v : BraidWord n}
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (M : R3PortMatch hij ε v sL sR)
    (C : (r3WordL i j ε v).closure.toPDCode.ResolvedCircle sL) :
    (braidAnnularCut (r3WordR i j ε v)).circleEssential sR (r3PortResolvedCircleEquiv M C) =
      (braidAnnularCut (r3WordL i j ε v)).circleEssential sL C := by
  cases C with
  | inr c => rfl
  | inl K =>
    -- Both sides count the strand positions whose closing half-edge lies on the circle.
    obtain ⟨KR, hKR⟩ : ∃ KR, r3PortResolvedCircleEquiv M (.inl K) = .inl KR := ⟨_, rfl⟩
    rw [hKR, braidAnnularCut_circleEssential_inl, braidAnnularCut_circleEssential_inl]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hnil : (r3WordL i j ε v).crossingsAt p ≠ [] ↔ (r3WordR i j ε v).crossingsAt p ≠ [] := by
      rw [Ne, Ne, r3WordL_crossingsAt_eq_nil_iff hij ε v p,
        r3WordR_crossingsAt_eq_nil_iff hij ε v p]
    by_cases hpL : (r3WordL i j ε v).crossingsAt p ≠ []
    · have hpR := hnil.mp hpL
      rw [dite_eq_left hpR, dite_eq_left hpL]
      have hiff : ((⟦(r3WordR i j ε v).closingHalfEdge p hpR⟧ :
            (r3WordR i j ε v).closure.toPDCode.CrossingCircle sR) = KR) ↔
          ((⟦(r3WordL i j ε v).closingHalfEdge p hpL⟧ :
            (r3WordL i j ε v).closure.toPDCode.CrossingCircle sL) = K) := by
        rw [← Sum.inl_injective.eq_iff, ← hKR,
          ← r3PortResolvedCircleEquiv_closingHalfEdge M p hpL hpR,
          (r3PortResolvedCircleEquiv M).apply_eq_iff_eq, Sum.inl_injective.eq_iff]
      simp only [hiff]
    · rw [dite_eq_right (mt hnil.mpr hpL), dite_eq_right hpL]

/-- `r3PortResolvedCircleEquiv` commutes with the map on circles induced by changing the smoothing
of one crossing, `cL` in `r3WordL` and `cR` in `r3WordR`. The two crossings need not correspond:
the statement only uses that both maps send the circle of a half-edge to the circle of the same
half-edge. -/
theorem r3PortResolvedCircleEquiv_saddle {n : ℕ} {i j : Fin (n - 1)} {hij : (j : ℕ) = i + 1}
    {ε : ℤˣ} {v : BraidWord n}
    {sLa sLb : Fin (r3WordL i j ε v).length → Bool}
    {sRa sRb : Fin (r3WordR i j ε v).length → Bool}
    {cL : Fin (r3WordL i j ε v).length} {cR : Fin (r3WordR i j ε v).length}
    (Ma : R3PortMatch hij ε v sLa sRa) (Mb : R3PortMatch hij ε v sLb sRb)
    (hsL : ∀ k, k ≠ cL → sLa k = sLb k) (hsR : ∀ k, k ≠ cR → sRa k = sRb k)
    (hbL : #((r3WordL i j ε v).closure.toPDCode.circlesAt sLb cL) = 1)
    (hbR : #((r3WordR i j ε v).closure.toPDCode.circlesAt sRb cR) = 1)
    (C : (r3WordL i j ε v).closure.toPDCode.ResolvedCircle sLa) :
    r3PortResolvedCircleEquiv Mb ((r3WordL i j ε v).closure.toPDCode.saddleResolvedCircleMap
        hsL hbL C) =
      (r3WordR i j ε v).closure.toPDCode.saddleResolvedCircleMap hsR hbR
        (r3PortResolvedCircleEquiv Ma C) := by
  cases C with
  | inr c =>
    rw [PDCode.saddleResolvedCircleMap_inr, r3PortResolvedCircleEquiv_inr,
      r3PortResolvedCircleEquiv_inr, PDCode.saddleResolvedCircleMap_inr]
  | inl K =>
    refine Quotient.inductionOn K fun h => ?_
    obtain ⟨k, sl, rfl⟩ := exists_crossing_eq (r3WordL i j ε v) h
    rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
    · -- A local half-edge: replace it by its port, which lies on the same circle.
      rw [Ma.hL_reach a sl, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
        r3PortResolvedCircleEquiv_inl_port Mb, r3PortResolvedCircleEquiv_inl_port Ma,
        PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]
    · rw [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
        r3PortResolvedCircleEquiv_inl_sh Mb, r3PortResolvedCircleEquiv_inl_sh Ma,
        PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]

/-! ### The port matchings of the five remaining local resolutions

In each of the following definitions, the tables `pL` and `pR` label every strand of the local
resolution by the smaller of the two ports that it joins. The proofs that a half-edge lies on
the circle of its port follow the strand from the half-edge to that port, alternating smoothing
arcs (`hL01 : ⟦(0, 1)⟧ = ⟦(0, 0)⟧`, and so on) with the arcs inside the tangle (`heL02`,
`heL01`, `heL12`, `heR02`, `heR11`, `heR01`). -/

/-- The half-edges in the slots `sl` and `sl'` of a crossing lie on the same circle, if the
smoothing chosen at the crossing joins these two slots. -/
theorem r3_mk_eq_of_turn {n : ℕ} (w : BraidWord n) (s : Fin w.length → Bool)
    (k : Fin w.length) (sl sl' : Fin 4)
    (h : PDCode.slotSmoothing (w.closure.toPDCode.smoothingChoice s k) sl = sl') :
    (⟦w.closure.crossing k sl⟧ : w.closure.toPDCode.CrossingCircle s) =
      ⟦w.closure.crossing k sl'⟧ := by
  rw [← h]
  exact (PDCode.CrossingCircle.mk_crossing_slotSmoothing k sl).symm

/-- A port table `f` is constant along the smoothing arcs at the three local crossings, if it is
so for the explicit smoothings `b₀, b₁, b₂` chosen there. -/
private theorem r3_toPort_turn {m : ℕ} {c : Fin (m + 1 + 1 + 1) → Bool} {b₀ b₁ b₂ : Bool}
    (h₀ : c 0 = b₀) (h₁ : c 1 = b₁) (h₂ : c 2 = b₂) (f : Fin 3 × Fin 4 → Fin 6)
    (hf : ∀ sl, f (0, PDCode.slotSmoothing b₀ sl) = f (0, sl) ∧
      f (1, PDCode.slotSmoothing b₁ sl) = f (1, sl) ∧
      f (2, PDCode.slotSmoothing b₂ sl) = f (2, sl))
    (a : Fin 3) (sl : Fin 4) :
    f (a, PDCode.slotSmoothing (c (r3LocalIdx a)) sl) = f (a, sl) := by
  match a with
  | 0 => rw [show c (r3LocalIdx 0) = b₀ from h₀]; exact (hf sl).left
  | 1 => rw [show c (r3LocalIdx 1) = b₁ from h₁]; exact (hf sl).right.left
  | 2 => rw [show c (r3LocalIdx 2) = b₂ from h₂]; exact (hf sl).right.right

/-- Proves the hypothesis `hf` of `r3_toPort_turn` for an explicit port table and explicit
smoothings, by evaluating the table at the four slots of each crossing. -/
local macro "r3_slots" : tactic =>
  `(tactic| (intro sl; refine ⟨?_, ?_, ?_⟩ <;>
      (first | rw [PDCode.slotSmoothing_true] | rw [PDCode.slotSmoothing_false]) <;>
      (match sl with | 0 | 1 | 2 | 3 => rfl)))

/-- The resolution `(V, V, V)` of `r3WordL` matches the resolution `(V, V, V)` of `r3WordR`: both
are the identity tangle, which joins the ports `{0, 3}`, `{1, 4}` and `{2, 5}`. -/
def r3MatchS1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n)
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (hsh : ∀ k, sL (r3Sh k) = sR (r3Sh k))
    (hL0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 0 = true)
    (hL1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 1 = true)
    (hL2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 2 = true)
    (hR0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 0 = true)
    (hR1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 1 = true)
    (hR2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 2 = true) :
    R3PortMatch hij ε v sL sR := by
  let wL := r3WordL i j ε v
  let wR := r3WordR i j ε v
  let pL : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (1, 2) | (1, 3) | (2, 0) | (2, 1) => 1
    | (0, 2) | (0, 3) | (2, 2) | (2, 3) => 0
    | (1, 0) | (1, 1) => 2
  let pR : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (2, 0) | (2, 1) => 2
    | (0, 2) | (0, 3) | (1, 0) | (1, 1) | (2, 2) | (2, 3) => 1
    | (1, 2) | (1, 3) => 0
  have heL02 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_2 hij ε v)
  have heL01 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_1 hij ε v)
  have heL12 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_1_2 hij ε v)
  have heR02 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_2 hij ε v)
  have heR11 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_1_1 hij ε v)
  have heR01 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_1 hij ε v)
  have hL01 := r3_mk_eq_of_turn wL sL 0 1 0 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL02 := r3_mk_eq_of_turn wL sL 0 2 3 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL11 := r3_mk_eq_of_turn wL sL 1 1 0 (by rw [hL1, PDCode.slotSmoothing_true]; decide)
  have hL12 := r3_mk_eq_of_turn wL sL 1 2 3 (by rw [hL1, PDCode.slotSmoothing_true]; decide)
  have hL21 := r3_mk_eq_of_turn wL sL 2 1 0 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hL22 := r3_mk_eq_of_turn wL sL 2 2 3 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hR01 := r3_mk_eq_of_turn wR sR 0 1 0 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR02 := r3_mk_eq_of_turn wR sR 0 2 3 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR11 := r3_mk_eq_of_turn wR sR 1 1 0 (by rw [hR1, PDCode.slotSmoothing_true]; decide)
  have hR12 := r3_mk_eq_of_turn wR sR 1 2 3 (by rw [hR1, PDCode.slotSmoothing_true]; decide)
  have hR21 := r3_mk_eq_of_turn wR sR 2 1 0 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  have hR22 := r3_mk_eq_of_turn wR sR 2 2 3 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  refine
    { hsh := hsh, toPortL := pL, toPortR := pR
      hL_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hL01
        | 0, 2 => exact hL02
        | 0, 3 => rfl
        | 1, 0 => rfl
        | 1, 1 => exact hL11
        | 1, 2 => exact hL12.trans (heL01.symm.trans hL01)
        | 1, 3 => exact heL01.symm.trans hL01
        | 2, 0 => exact heL12.symm.trans (hL12.trans (heL01.symm.trans hL01))
        | 2, 1 => exact hL21.trans (heL12.symm.trans (hL12.trans (heL01.symm.trans hL01)))
        | 2, 2 => exact hL22.trans (heL02.symm.trans hL02)
        | 2, 3 => exact heL02.symm.trans hL02
      hL_turn := r3_toPort_turn hL0 hL1 hL2 pL (by r3_slots)
      hL_int02 := rfl, hL_int01 := rfl, hL_int12 := rfl
      hR_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hR01
        | 0, 2 => exact hR02
        | 0, 3 => rfl
        | 1, 0 => exact heR02.symm.trans hR02
        | 1, 1 => exact hR11.trans (heR02.symm.trans hR02)
        | 1, 2 => exact hR12
        | 1, 3 => rfl
        | 2, 0 => exact heR01.symm.trans hR01
        | 2, 1 => exact hR21.trans (heR01.symm.trans hR01)
        | 2, 2 => exact hR22.trans (heR11.symm.trans (hR11.trans (heR02.symm.trans hR02)))
        | 2, 3 => exact heR11.symm.trans (hR11.trans (heR02.symm.trans hR02))
      hR_turn := r3_toPort_turn hR0 hR1 hR2 pR (by r3_slots)
      hR_int02 := rfl, hR_int11 := rfl, hR_int01 := rfl
      hport := fun b => by match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl }

/-- The resolution `(V, H, V)` of `r3WordL` matches the resolution `(V, V, H)` of `r3WordR`: both
are a cap below a cup on the positions `p₁, p₂`, joining the ports `{0, 3}`, `{1, 2}` and
`{4, 5}`. -/
def r3MatchS3 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n)
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (hsh : ∀ k, sL (r3Sh k) = sR (r3Sh k))
    (hL0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 0 = true)
    (hL1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 1 = false)
    (hL2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 2 = true)
    (hR0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 0 = true)
    (hR1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 1 = true)
    (hR2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 2 = false) :
    R3PortMatch hij ε v sL sR := by
  let wL := r3WordL i j ε v
  let wR := r3WordR i j ε v
  let pL : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (1, 0) | (1, 3) => 1
    | (0, 2) | (0, 3) | (2, 2) | (2, 3) => 0
    | (1, 1) | (1, 2) | (2, 0) | (2, 1) => 4
  let pR : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (0, 2) | (0, 3) | (1, 0) | (1, 1) | (2, 0) | (2, 3) => 1
    | (1, 2) | (1, 3) => 0
    | (2, 1) | (2, 2) => 4
  have heL02 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_2 hij ε v)
  have heL01 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_1 hij ε v)
  have heL12 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_1_2 hij ε v)
  have heR02 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_2 hij ε v)
  have heR11 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_1_1 hij ε v)
  have heR01 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_1 hij ε v)
  have hL01 := r3_mk_eq_of_turn wL sL 0 1 0 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL02 := r3_mk_eq_of_turn wL sL 0 2 3 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL10 := r3_mk_eq_of_turn wL sL 1 0 3 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL11 := r3_mk_eq_of_turn wL sL 1 1 2 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL20 := r3_mk_eq_of_turn wL sL 2 0 1 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hL22 := r3_mk_eq_of_turn wL sL 2 2 3 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hR00 := r3_mk_eq_of_turn wR sR 0 0 1 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR02 := r3_mk_eq_of_turn wR sR 0 2 3 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR11 := r3_mk_eq_of_turn wR sR 1 1 0 (by rw [hR1, PDCode.slotSmoothing_true]; decide)
  have hR12 := r3_mk_eq_of_turn wR sR 1 2 3 (by rw [hR1, PDCode.slotSmoothing_true]; decide)
  have hR20 := r3_mk_eq_of_turn wR sR 2 0 3 (by rw [hR2, PDCode.slotSmoothing_false]; decide)
  have hR21 := r3_mk_eq_of_turn wR sR 2 1 2 (by rw [hR2, PDCode.slotSmoothing_false]; decide)
  have hR23 : (⟦wR.closure.crossing 2 3⟧ : wR.closure.toPDCode.CrossingCircle sR) =
      ⟦wR.closure.crossing 0 3⟧ := heR11.symm.trans (hR11.trans (heR02.symm.trans hR02))
  refine
    { hsh := hsh, toPortL := pL, toPortR := pR
      hL_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hL01
        | 0, 2 => exact hL02
        | 0, 3 => rfl
        | 1, 0 => exact hL10.trans (heL01.symm.trans hL01)
        | 1, 1 => exact hL11.trans (heL12.trans hL20)
        | 1, 2 => exact heL12.trans hL20
        | 1, 3 => exact heL01.symm.trans hL01
        | 2, 0 => exact hL20
        | 2, 1 => rfl
        | 2, 2 => exact hL22.trans (heL02.symm.trans hL02)
        | 2, 3 => exact heL02.symm.trans hL02
      hL_turn := r3_toPort_turn hL0 hL1 hL2 pL (by r3_slots)
      hL_int02 := rfl, hL_int01 := rfl, hL_int12 := rfl
      hR_reach := fun a sl => by
        match a, sl with
        | 0, 0 => exact hR00.trans (heR01.trans (hR20.trans hR23))
        | 0, 1 => exact heR01.trans (hR20.trans hR23)
        | 0, 2 => exact hR02
        | 0, 3 => rfl
        | 1, 0 => exact heR02.symm.trans hR02
        | 1, 1 => exact hR11.trans (heR02.symm.trans hR02)
        | 1, 2 => exact hR12
        | 1, 3 => rfl
        | 2, 0 => exact hR20.trans hR23
        | 2, 1 => exact hR21
        | 2, 2 => rfl
        | 2, 3 => exact hR23
      hR_turn := r3_toPort_turn hR0 hR1 hR2 pR (by r3_slots)
      hR_int02 := rfl, hR_int11 := rfl, hR_int01 := rfl
      hport := fun b => by match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl }

/-- The resolution `(V, V, H)` of `r3WordL` matches the resolution `(V, H, V)` of `r3WordR`: both
are a cap below a cup on the positions `p₀, p₁`, joining the ports `{0, 1}`, `{2, 5}` and
`{3, 4}`. -/
def r3MatchS4 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n)
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (hsh : ∀ k, sL (r3Sh k) = sR (r3Sh k))
    (hL0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 0 = true)
    (hL1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 1 = true)
    (hL2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 2 = false)
    (hR0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 0 = true)
    (hR1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 1 = false)
    (hR2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 2 = true) :
    R3PortMatch hij ε v sL sR := by
  let wL := r3WordL i j ε v
  let wR := r3WordR i j ε v
  let pL : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (0, 2) | (0, 3) | (1, 2) | (1, 3) | (2, 0) | (2, 3) => 0
    | (1, 0) | (1, 1) => 2
    | (2, 1) | (2, 2) => 3
  let pR : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (2, 0) | (2, 1) => 2
    | (0, 2) | (0, 3) | (1, 0) | (1, 3) => 0
    | (1, 1) | (1, 2) | (2, 2) | (2, 3) => 3
  have heL02 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_2 hij ε v)
  have heL01 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_1 hij ε v)
  have heL12 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_1_2 hij ε v)
  have heR02 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_2 hij ε v)
  have heR11 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_1_1 hij ε v)
  have heR01 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_1 hij ε v)
  have hL00 := r3_mk_eq_of_turn wL sL 0 0 1 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL02 := r3_mk_eq_of_turn wL sL 0 2 3 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL11 := r3_mk_eq_of_turn wL sL 1 1 0 (by rw [hL1, PDCode.slotSmoothing_true]; decide)
  have hL13 := r3_mk_eq_of_turn wL sL 1 3 2 (by rw [hL1, PDCode.slotSmoothing_true]; decide)
  have hL20 := r3_mk_eq_of_turn wL sL 2 0 3 (by rw [hL2, PDCode.slotSmoothing_false]; decide)
  have hL21 := r3_mk_eq_of_turn wL sL 2 1 2 (by rw [hL2, PDCode.slotSmoothing_false]; decide)
  have hL23 : (⟦wL.closure.crossing 2 3⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 0 3⟧ := heL02.symm.trans hL02
  have hL12 : (⟦wL.closure.crossing 1 2⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 0 3⟧ := heL12.trans (hL20.trans hL23)
  have hR01 := r3_mk_eq_of_turn wR sR 0 1 0 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR03 := r3_mk_eq_of_turn wR sR 0 3 2 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR10 := r3_mk_eq_of_turn wR sR 1 0 3 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR11 := r3_mk_eq_of_turn wR sR 1 1 2 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR21 := r3_mk_eq_of_turn wR sR 2 1 0 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  have hR22 := r3_mk_eq_of_turn wR sR 2 2 3 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  refine
    { hsh := hsh, toPortL := pL, toPortR := pR
      hL_reach := fun a sl => by
        match a, sl with
        | 0, 0 => exact hL00.trans (heL01.trans (hL13.trans hL12))
        | 0, 1 => exact heL01.trans (hL13.trans hL12)
        | 0, 2 => exact hL02
        | 0, 3 => rfl
        | 1, 0 => rfl
        | 1, 1 => exact hL11
        | 1, 2 => exact hL12
        | 1, 3 => exact hL13.trans hL12
        | 2, 0 => exact hL20.trans hL23
        | 2, 1 => exact hL21
        | 2, 2 => rfl
        | 2, 3 => exact hL23
      hL_turn := r3_toPort_turn hL0 hL1 hL2 pL (by r3_slots)
      hL_int02 := rfl, hL_int01 := rfl, hL_int12 := rfl
      hR_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hR01
        | 0, 2 => exact heR02.trans hR10
        | 0, 3 => exact hR03.trans (heR02.trans hR10)
        | 1, 0 => exact hR10
        | 1, 1 => exact hR11
        | 1, 2 => rfl
        | 1, 3 => rfl
        | 2, 0 => exact heR01.symm.trans hR01
        | 2, 1 => exact hR21.trans (heR01.symm.trans hR01)
        | 2, 2 => exact hR22.trans (heR11.symm.trans hR11)
        | 2, 3 => exact heR11.symm.trans hR11
      hR_turn := r3_toPort_turn hR0 hR1 hR2 pR (by r3_slots)
      hR_int02 := rfl, hR_int11 := rfl, hR_int01 := rfl
      hport := fun b => by match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl }

/-- The resolution `(V, H, H)` of `r3WordL` matches the resolution `(H, H, V)` of `r3WordR`: both
join the ports `{0, 5}`, `{1, 2}` and `{3, 4}`. -/
def r3MatchS5 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n)
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (hsh : ∀ k, sL (r3Sh k) = sR (r3Sh k))
    (hL0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 0 = true)
    (hL1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 1 = false)
    (hL2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 2 = false)
    (hR0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 0 = false)
    (hR1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 1 = false)
    (hR2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 2 = true) :
    R3PortMatch hij ε v sL sR := by
  let wL := r3WordL i j ε v
  let wR := r3WordR i j ε v
  let pL : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 1) | (1, 0) | (1, 3) => 1
    | (0, 2) | (0, 3) | (1, 1) | (1, 2) | (2, 0) | (2, 3) => 0
    | (2, 1) | (2, 2) => 3
  let pR : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 3) => 1
    | (0, 1) | (0, 2) | (1, 0) | (1, 3) | (2, 0) | (2, 1) => 0
    | (1, 1) | (1, 2) | (2, 2) | (2, 3) => 3
  have heL02 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_2 hij ε v)
  have heL01 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_1 hij ε v)
  have heL12 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_1_2 hij ε v)
  have heR02 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_2 hij ε v)
  have heR11 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_1_1 hij ε v)
  have heR01 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_1 hij ε v)
  have hL01 := r3_mk_eq_of_turn wL sL 0 1 0 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL02 := r3_mk_eq_of_turn wL sL 0 2 3 (by rw [hL0, PDCode.slotSmoothing_true]; decide)
  have hL10 := r3_mk_eq_of_turn wL sL 1 0 3 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL11 := r3_mk_eq_of_turn wL sL 1 1 2 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL20 := r3_mk_eq_of_turn wL sL 2 0 3 (by rw [hL2, PDCode.slotSmoothing_false]; decide)
  have hL21 := r3_mk_eq_of_turn wL sL 2 1 2 (by rw [hL2, PDCode.slotSmoothing_false]; decide)
  have hL23 : (⟦wL.closure.crossing 2 3⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 0 3⟧ := heL02.symm.trans hL02
  have hR00 := r3_mk_eq_of_turn wR sR 0 0 3 (by rw [hR0, PDCode.slotSmoothing_false]; decide)
  have hR01 := r3_mk_eq_of_turn wR sR 0 1 2 (by rw [hR0, PDCode.slotSmoothing_false]; decide)
  have hR10 := r3_mk_eq_of_turn wR sR 1 0 3 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR11 := r3_mk_eq_of_turn wR sR 1 1 2 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR21 := r3_mk_eq_of_turn wR sR 2 1 0 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  have hR22 := r3_mk_eq_of_turn wR sR 2 2 3 (by rw [hR2, PDCode.slotSmoothing_true]; decide)
  have hR02 : (⟦wR.closure.crossing 0 2⟧ : wR.closure.toPDCode.CrossingCircle sR) =
      ⟦wR.closure.crossing 1 3⟧ := heR02.trans hR10
  refine
    { hsh := hsh, toPortL := pL, toPortR := pR
      hL_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hL01
        | 0, 2 => exact hL02
        | 0, 3 => rfl
        | 1, 0 => exact hL10.trans (heL01.symm.trans hL01)
        | 1, 1 => exact hL11.trans (heL12.trans (hL20.trans hL23))
        | 1, 2 => exact heL12.trans (hL20.trans hL23)
        | 1, 3 => exact heL01.symm.trans hL01
        | 2, 0 => exact hL20.trans hL23
        | 2, 1 => exact hL21
        | 2, 2 => rfl
        | 2, 3 => exact hL23
      hL_turn := r3_toPort_turn hL0 hL1 hL2 pL (by r3_slots)
      hL_int02 := rfl, hL_int01 := rfl, hL_int12 := rfl
      hR_reach := fun a sl => by
        match a, sl with
        | 0, 0 => exact hR00
        | 0, 1 => exact hR01.trans hR02
        | 0, 2 => exact hR02
        | 0, 3 => rfl
        | 1, 0 => exact hR10
        | 1, 1 => exact hR11
        | 1, 2 => rfl
        | 1, 3 => rfl
        | 2, 0 => exact heR01.symm.trans (hR01.trans hR02)
        | 2, 1 => exact hR21.trans (heR01.symm.trans (hR01.trans hR02))
        | 2, 2 => exact hR22.trans (heR11.symm.trans hR11)
        | 2, 3 => exact heR11.symm.trans hR11
      hR_turn := r3_toPort_turn hR0 hR1 hR2 pR (by r3_slots)
      hR_int02 := rfl, hR_int11 := rfl, hR_int01 := rfl
      hport := fun b => by match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl }

/-- The resolution `(H, H, V)` of `r3WordL` matches the resolution `(V, H, H)` of `r3WordR`: both
join the ports `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
def r3MatchS6 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ) (v : BraidWord n)
    {sL : Fin (r3WordL i j ε v).length → Bool} {sR : Fin (r3WordR i j ε v).length → Bool}
    (hsh : ∀ k, sL (r3Sh k) = sR (r3Sh k))
    (hL0 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 0 = false)
    (hL1 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 1 = false)
    (hL2 : (r3WordL i j ε v).closure.toPDCode.smoothingChoice sL 2 = true)
    (hR0 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 0 = true)
    (hR1 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 1 = false)
    (hR2 : (r3WordR i j ε v).closure.toPDCode.smoothingChoice sR 2 = false) :
    R3PortMatch hij ε v sL sR := by
  let wL := r3WordL i j ε v
  let wR := r3WordR i j ε v
  let pL : Fin 3 × Fin 4 → Fin 6
    | (0, 0) | (0, 3) => 0
    | (0, 1) | (0, 2) | (1, 0) | (1, 3) | (2, 2) | (2, 3) => 2
    | (1, 1) | (1, 2) | (2, 0) | (2, 1) => 4
  let pR : Fin 3 × Fin 4 → Fin 6
    | (0, 2) | (0, 3) | (1, 0) | (1, 3) => 0
    | (0, 0) | (0, 1) | (1, 1) | (1, 2) | (2, 0) | (2, 3) => 2
    | (2, 1) | (2, 2) => 4
  have heL02 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_2 hij ε v)
  have heL01 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_0_1 hij ε v)
  have heL12 := mk_eq_of_edgePair (s := sL) (r3WordL_edgePair_1_2 hij ε v)
  have heR02 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_2 hij ε v)
  have heR11 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_1_1 hij ε v)
  have heR01 := mk_eq_of_edgePair (s := sR) (r3WordR_edgePair_0_1 hij ε v)
  have hL00 := r3_mk_eq_of_turn wL sL 0 0 3 (by rw [hL0, PDCode.slotSmoothing_false]; decide)
  have hL02 := r3_mk_eq_of_turn wL sL 0 2 1 (by rw [hL0, PDCode.slotSmoothing_false]; decide)
  have hL11 := r3_mk_eq_of_turn wL sL 1 1 2 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL13 := r3_mk_eq_of_turn wL sL 1 3 0 (by rw [hL1, PDCode.slotSmoothing_false]; decide)
  have hL20 := r3_mk_eq_of_turn wL sL 2 0 1 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hL22 := r3_mk_eq_of_turn wL sL 2 2 3 (by rw [hL2, PDCode.slotSmoothing_true]; decide)
  have hL01 : (⟦wL.closure.crossing 0 1⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 1 0⟧ := heL01.trans hL13
  have hR01 := r3_mk_eq_of_turn wR sR 0 1 0 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR03 := r3_mk_eq_of_turn wR sR 0 3 2 (by rw [hR0, PDCode.slotSmoothing_true]; decide)
  have hR10 := r3_mk_eq_of_turn wR sR 1 0 3 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR12 := r3_mk_eq_of_turn wR sR 1 2 1 (by rw [hR1, PDCode.slotSmoothing_false]; decide)
  have hR21 := r3_mk_eq_of_turn wR sR 2 1 2 (by rw [hR2, PDCode.slotSmoothing_false]; decide)
  have hR23 := r3_mk_eq_of_turn wR sR 2 3 0 (by rw [hR2, PDCode.slotSmoothing_false]; decide)
  have hR20 : (⟦wR.closure.crossing 2 0⟧ : wR.closure.toPDCode.CrossingCircle sR) =
      ⟦wR.closure.crossing 0 0⟧ := heR01.symm.trans hR01
  refine
    { hsh := hsh, toPortL := pL, toPortR := pR
      hL_reach := fun a sl => by
        match a, sl with
        | 0, 0 => exact hL00
        | 0, 1 => exact hL01
        | 0, 2 => exact hL02.trans hL01
        | 0, 3 => rfl
        | 1, 0 => rfl
        | 1, 1 => exact hL11.trans (heL12.trans hL20)
        | 1, 2 => exact heL12.trans hL20
        | 1, 3 => exact hL13
        | 2, 0 => exact hL20
        | 2, 1 => rfl
        | 2, 2 => exact hL22.trans (heL02.symm.trans (hL02.trans hL01))
        | 2, 3 => exact heL02.symm.trans (hL02.trans hL01)
      hL_turn := r3_toPort_turn hL0 hL1 hL2 pL (by r3_slots)
      hL_int02 := rfl, hL_int01 := rfl, hL_int12 := rfl
      hR_reach := fun a sl => by
        match a, sl with
        | 0, 0 => rfl
        | 0, 1 => exact hR01
        | 0, 2 => exact heR02.trans hR10
        | 0, 3 => exact hR03.trans (heR02.trans hR10)
        | 1, 0 => exact hR10
        | 1, 1 => exact heR11.trans (hR23.trans hR20)
        | 1, 2 => exact hR12.trans (heR11.trans (hR23.trans hR20))
        | 1, 3 => rfl
        | 2, 0 => exact hR20
        | 2, 1 => exact hR21
        | 2, 2 => rfl
        | 2, 3 => exact hR23.trans hR20
      hR_turn := r3_toPort_turn hR0 hR1 hR2 pR (by r3_slots)
      hR_int02 := rfl, hR_int11 := rfl, hR_int01 := rfl
      hport := fun b => by match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl }

/-- Values of the port tables of `r3MatchS1` at the slots `0` and `2` of the local crossings. -/
theorem r3MatchS1_ports {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ)
    (v : BraidWord n) {sL sR} (hsh hL0 hL1 hL2 hR0 hR1 hR2) :
    let M := r3MatchS1 hij ε v (sL := sL) (sR := sR) hsh hL0 hL1 hL2 hR0 hR1 hR2
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) ∧
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Values of the port tables of `r3MatchS3` at the slots `0` and `2` of the local crossings. -/
theorem r3MatchS3_ports {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ)
    (v : BraidWord n) {sL sR} (hsh hL0 hL1 hL2 hR0 hR1 hR2) :
    let M := r3MatchS3 hij ε v (sL := sL) (sR := sR) hsh hL0 hL1 hL2 hR0 hR1 hR2
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) ∧
    M.toPortL (0, 0) = M.toPortR (1, 0) ∧ M.toPortL (0, 2) = M.toPortR (1, 2) ∧
    M.toPortL (2, 0) = 4 ∧ M.toPortL (2, 2) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Values of the port tables of `r3MatchS4` at the slots `0` and `2` of the local crossings. -/
theorem r3MatchS4_ports {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ)
    (v : BraidWord n) {sL sR} (hsh hL0 hL1 hL2 hR0 hR1 hR2) :
    let M := r3MatchS4 hij ε v (sL := sL) (sR := sR) hsh hL0 hL1 hL2 hR0 hR1 hR2
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) ∧
    M.toPortL (1, 0) = M.toPortR (0, 0) ∧ M.toPortL (1, 2) = M.toPortR (0, 2) ∧
    M.toPortR (2, 0) = 2 ∧ M.toPortR (2, 2) = 3 ∧ M.toPortR (r3PortCoordR 4) = 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Values of the port tables of `r3MatchS5` at the slots `0` and `2` of the local crossings. -/
theorem r3MatchS5_ports {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ)
    (v : BraidWord n) {sL sR} (hsh hL0 hL1 hL2 hR0 hR1 hR2) :
    let M := r3MatchS5 hij ε v (sL := sL) (sR := sR) hsh hL0 hL1 hL2 hR0 hR1 hR2
    M.toPortL (1, 0) = M.toPortR (0, 0) ∧ M.toPortL (1, 2) = M.toPortR (0, 2) ∧
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Values of the port tables of `r3MatchS6` at the slots `0` and `2` of the local crossings. -/
theorem r3MatchS6_ports {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (ε : ℤˣ)
    (v : BraidWord n) {sL sR} (hsh hL0 hL1 hL2 hR0 hR1 hR2) :
    let M := r3MatchS6 hij ε v (sL := sL) (sR := sR) hsh hL0 hL1 hL2 hR0 hR1 hR2
    M.toPortL (0, 0) = M.toPortR (1, 0) ∧ M.toPortL (0, 2) = M.toPortR (1, 2) ∧
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) := by
  exact ⟨rfl, rfl, rfl, rfl⟩


/-! ### The involution on resolutions and the crossing signs, for positive crossings -/

/-- The involution on the local resolutions of three positive crossings that sends a resolution of
`r3WordL` to the matching resolution of `r3WordR`. Here `true` is the smoothing `V` and `false`
is `H`. The involution fixes `(V, V, V)` (`r3MatchS1`), exchanges `(V, H, V)` with `(V, V, H)`
(`r3MatchS3`, `r3MatchS4`) and `(V, H, H)` with `(H, H, V)` (`r3MatchS5`, `r3MatchS6`), and
fixes the other three resolutions. -/
@[expose] def r3PosSwapLocal (b0 b1 b2 : Bool) : Bool × Bool × Bool :=
  match b0, b1, b2 with
  | true, false, true => (true, true, false)
  | true, true, false => (true, false, true)
  | true, false, false => (false, false, true)
  | false, false, true => (true, false, false)
  | _, _, _ => (b0, b1, b2)

/-- The involution on resolutions that applies `r3PosSwapLocal` at the crossings `0, 1, 2` and
changes nothing at the crossings of `v`. -/
@[expose] def r3PosSwapState {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    Fin (m + 1 + 1 + 1) → Bool :=
  let t := r3PosSwapLocal (s 0) (s 1) (s 2)
  Fin.cases t.fst (Fin.cases t.snd.fst (Fin.cases t.snd.snd (fun k => s (r3Sh k))))

/-- Value of `r3PosSwapState` at crossing `0`. -/
theorem r3PosSwapState_0 {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    r3PosSwapState s 0 = (r3PosSwapLocal (s 0) (s 1) (s 2)).fst := by rfl

/-- Value of `r3PosSwapState` at crossing `1`. -/
theorem r3PosSwapState_1 {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    r3PosSwapState s 1 = (r3PosSwapLocal (s 0) (s 1) (s 2)).snd.fst := by
  rw [r3_fin_one_eq]; rfl

/-- Value of `r3PosSwapState` at crossing `2`. -/
theorem r3PosSwapState_2 {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    r3PosSwapState s 2 = (r3PosSwapLocal (s 0) (s 1) (s 2)).snd.snd := by
  rw [r3_fin_two_eq]; rfl

/-- `r3PosSwapState` changes nothing at the crossings of `v`. -/
theorem r3PosSwapState_sh {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) (k : Fin m) :
    r3PosSwapState s (r3Sh k) = s (r3Sh k) := by rfl

/-- `r3PosSwapState` is an involution. -/
theorem r3PosSwapState_invol {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    r3PosSwapState (r3PosSwapState s) = s := by
  funext k
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl))) k
  · rw [r3PosSwapState_0, r3PosSwapState_0, r3PosSwapState_1, r3PosSwapState_2]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> rfl
  · rw [← r3_fin_one_eq, r3PosSwapState_1, r3PosSwapState_0, r3PosSwapState_1, r3PosSwapState_2]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> rfl
  · rw [← r3_fin_two_eq, r3PosSwapState_2, r3PosSwapState_0, r3PosSwapState_1, r3PosSwapState_2]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> rfl

/-- `r3PosSwapState` preserves the set of resolutions whose local part is not one of `(H, V, V)`,
`(H, V, H)`, `(H, H, H)`. -/
theorem r3PosSwapState_surv {m : ℕ} {s : Fin (m + 1 + 1 + 1) → Bool}
    (h : ¬(s 0 = false ∧ s 1 = true ∧ s 2 = true) ∧
         ¬(s 0 = false ∧ s 1 = true ∧ s 2 = false) ∧
         ¬(s 0 = false ∧ s 1 = false ∧ s 2 = false)) :
    ¬(r3PosSwapState s 0 = false ∧ r3PosSwapState s 1 = true ∧ r3PosSwapState s 2 = true) ∧
    ¬(r3PosSwapState s 0 = false ∧ r3PosSwapState s 1 = true ∧ r3PosSwapState s 2 = false) ∧
    ¬(r3PosSwapState s 0 = false ∧ r3PosSwapState s 1 = false ∧ r3PosSwapState s 2 = false) := by
  rw [r3PosSwapState_0, r3PosSwapState_1, r3PosSwapState_2]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> simp_all [r3PosSwapLocal]

/-- `r3PosSwapLocal` preserves the number of crossings smoothed by `false`. -/
private lemma r3PosSwapLocal_false_count (b0 b1 b2 : Bool) :
    (if (r3PosSwapLocal b0 b1 b2).fst = false then 1 else 0) +
      ((if (r3PosSwapLocal b0 b1 b2).snd.fst = false then 1 else 0) +
        (if (r3PosSwapLocal b0 b1 b2).snd.snd = false then 1 else 0)) =
    (if b0 = false then 1 else 0) +
      ((if b1 = false then 1 else 0) + (if b2 = false then 1 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- `r3PosSwapState` preserves the number of crossings smoothed by `false` that satisfy a
condition `R`, provided that `R` holds at the three local crossings. -/
private lemma r3PosSwapState_false_card_of {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool)
    (R : Fin (m + 1 + 1 + 1) → Prop) [DecidablePred R] (h0 : R 0) (h1 : R 1) (h2 : R 2) :
    #{k : Fin (m + 1 + 1 + 1) | r3PosSwapState s k = false ∧ R k} =
      #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ R k} := by
  -- Split off the three local crossings; the remaining summands agree term by term.
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [← r3_fin_one_eq, ← r3_fin_two_eq, r3PosSwapState_0, r3PosSwapState_1,
    r3PosSwapState_2, r3PosSwapState_sh, r3Sh, h0, h1, h2, and_true]
  have hloc := r3PosSwapLocal_false_count (s 0) (s 1) (s 2)
  omega

/-- `r3PosSwapState` preserves the number of crossings smoothed by `false`. -/
theorem r3PosSwapState_false_card {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    #{k : Fin (m + 1 + 1 + 1) | r3PosSwapState s k = false} =
      #{k : Fin (m + 1 + 1 + 1) | s k = false} := by
  simpa using r3PosSwapState_false_card_of s (fun _ => True) trivial trivial trivial

/-- `r3PosSwapState` preserves the number of crossings smoothed by `false` that come before a
given crossing of `v`. -/
theorem r3PosSwapState_false_lt_sh {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) (c : Fin m) :
    #{k : Fin (m + 1 + 1 + 1) | r3PosSwapState s k = false ∧ k < r3Sh c} =
      #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ k < r3Sh c} :=
  r3PosSwapState_false_card_of s (· < r3Sh c)
    (Fin.lt_def.mpr (by rw [r3_val_zero]; simp)) (Fin.lt_def.mpr (by rw [r3_val_one]; simp))
    (Fin.lt_def.mpr (by rw [r3_val_two]; simp))

/-- For `ε = 1` the two words have the same sign at every crossing. -/
theorem r3Pos_crossingSign_eq {n : ℕ} {i j : Fin (n - 1)} (v : BraidWord n)
    (k : Fin (v.length + 1 + 1 + 1)) :
    (r3WordL i j 1 v).closure.crossingSign k = (r3WordR i j 1 v).closure.crossingSign k := by
  rw [BraidWord.crossingSign_closure, BraidWord.crossingSign_closure]
  refine Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl))) k
  · rw [← r3_fin_one_eq, r3_getElem_one, r3_getElem_one]
  · rw [← r3_fin_two_eq, r3_getElem_two, r3_getElem_two]

/-- For `ε = 1` the two closures have the same number of positive crossings. -/
theorem r3Pos_posCount_eq {n : ℕ} {i j : Fin (n - 1)} (v : BraidWord n) :
    (r3WordL i j 1 v).closure.positiveCrossingCount =
      (r3WordR i j 1 v).closure.positiveCrossingCount := by
  rw [OrientedPDCode.positiveCrossingCount_def, OrientedPDCode.positiveCrossingCount_def]
  congr 1; ext k; rw [Finset.mem_filter, Finset.mem_filter, r3Pos_crossingSign_eq]

/-- For `ε = 1` the two closures have the same number of negative crossings. -/
theorem r3Pos_negCount_eq {n : ℕ} {i j : Fin (n - 1)} (v : BraidWord n) :
    (r3WordL i j 1 v).closure.negativeCrossingCount =
      (r3WordR i j 1 v).closure.negativeCrossingCount := by
  have hL := (r3WordL i j 1 v).closure.positiveCrossingCount_add_negativeCrossingCount
  have hR := (r3WordR i j 1 v).closure.positiveCrossingCount_add_negativeCrossingCount
  have hpos := r3Pos_posCount_eq (i := i) (j := j) v
  change _ + _ = v.length + 1 + 1 + 1 at hL hR -- unfold `length`
  omega

end Move4RIIIPorts

end Papers.arxiv_1505_04484
