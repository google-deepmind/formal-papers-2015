module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1508_07526.Defs
public import Papers.arxiv_1508_07526.JoinGDefs
public import Papers.arxiv_1508_07526.Wheel5

import Mathlib.Tactic.FinCases
import Papers.arxiv_1508_07526.ColoringUtils
import Papers.arxiv_1508_07526.DiscHelpers
import Papers.arxiv_1508_07526.JoinG3
import Papers.arxiv_1508_07526.JoinG4
import Papers.arxiv_1508_07526.JoinQuotients
import Papers.arxiv_1508_07526.RingChain

/-!
# Concrete Examples, Joint Non-Vacuity, and Discrepancy Counterexamples

Instantiates the four constructions of Zhou (`arXiv:1508.07526v2`) on concrete 4-critical planar
base graphs (`K₄ = ⊤ : SimpleGraph (Fin 4)` and `W₅ = SimpleGraph.wheelGraph 5`) and exhibits
genuine-carrier counterexamples for the four compiled source discrepancies documented under
`## Formalization Notes` in `Papers/arxiv-1508.07526/README.md`.

## Main declarations

- `example1_k4_ringJoin3`, `example2_k4_ringJoin5`, `example3_k4_joinG3`,
  `example4_k4_w5_joinG4`
- `erratum1_literal_ringJoin3_colorable3`, `erratum1_literal_ringJoin3_not_critical`
- `erratum2_ringJoinCycle_zero_colorable3`, `erratum2_ringJoinCycle_zero_not_critical`
- `erratum3_joinG4_u3v3_clash`, `erratum4_joinG4_u2u3_clash`, `erratum4_joinG4_other_clash`

## Source correspondence

- Example 1 (`\label{example1}`, lines 179--188): `example1_k4_ringJoin3`.
- Example 2 (`\label{example2}`, lines 190--199): `example2_k4_ringJoin5`.
- Example 3 (`\label{example3}`, lines 351--358): `example3_k4_joinG3`.
- Example 4 (`\label{example4}`, lines 473--484): `example4_k4_w5_joinG4`.

## Formalization notes witnesses

- Disproof witnesses corresponding to lines 52, 242--255, 503, 511, and 513 of
  `arXiv:1508.07526v2`: `erratum1_literal_ringJoin3_colorable3`,
  `erratum1_literal_ringJoin3_not_critical`, `erratum2_ringJoinCycle_zero_colorable3`,
  `erratum2_ringJoinCycle_zero_not_critical`, `erratum3_joinG4_u3v3_clash`,
  `erratum4_joinG4_u2u3_clash`, and `erratum4_joinG4_other_clash`.
-/

public section

namespace Papers.arxiv_1508_07526

open SimpleGraph

/-! ### 1. Concrete examples and joint non-vacuity (`example1`–`example4`) -/

section ConcreteExamples

/-- Three-graph ring join `K₄ ∘ K₄ ∘ K₄` is 4-edge-chromatic-critical and topologically planar. -/
theorem example1_k4_ringJoin3 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    (ringJoin3 K4 K4 K4 0 1 2 0 1 2 0 1 2).IsEdgeChromaticCritical 4 ∧
      (ringJoin3 K4 K4 K4 0 1 2 0 1 2 0 1 2).IsTopologicallyPlanar :=
  ringJoin3_isEdgeChromaticCritical_and_planar ⊤ ⊤ ⊤ 0 1 2 0 1 2 0 1 2
    completeGraph4_isEdgeChromaticCritical
    completeGraph4_isEdgeChromaticCritical
    completeGraph4_isEdgeChromaticCritical
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    completeGraph4_hasBoundaryDiscDrawing
    completeGraph4_hasBoundaryDiscDrawing
    completeGraph4_hasBoundaryDiscDrawing

/-- Five-graph ring join `K₄ ∘ K₄ ∘ K₄ ∘ K₄ ∘ K₄` is 4-edge-chromatic-critical and topologically
planar. -/
theorem example2_k4_ringJoin5 :
    let G := fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 4))
    (ringJoinCycle G (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)).IsEdgeChromaticCritical 4 ∧
      (ringJoinCycle G (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)).IsTopologicallyPlanar :=
  ringJoinCycle_isEdgeChromaticCritical_and_planar (k := 2) (by decide)
    (fun _ ↦ ⊤) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ completeGraph4_isEdgeChromaticCritical)
    (fun _ ↦ by decide) (fun _ ↦ by decide)
    (fun _ ↦ completeGraph4_hasBoundaryDiscDrawing)

/-- Join operation `g₃(K₄, K₄)` is 4-edge-chromatic-critical and topologically planar. -/
theorem example3_k4_joinG3 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    (joinG3 K4 K4 0 1 2 0 1 2).IsEdgeChromaticCritical 4 ∧
      (joinG3 K4 K4 0 1 2 0 1 2).IsTopologicallyPlanar :=
  joinG3_isEdgeChromaticCritical_and_planar
    completeGraph4_isEdgeChromaticCritical completeGraph4_isEdgeChromaticCritical
    (by decide) (by decide) (by decide) (by decide)
    completeGraph4_hasBoundaryDiscDrawing completeGraph4_hasBoundaryDiscDrawing

/-- Join operation `g₄(K₄, W₅)` is 4-edge-chromatic-critical and topologically planar. -/
theorem example4_k4_w5_joinG4 :
    (joinG4 (⊤ : SimpleGraph (Fin 4)) (wheelGraph 5)
        0 1 2 (some 0) (some 1) (some 2)).IsEdgeChromaticCritical 4 ∧
      (joinG4 (⊤ : SimpleGraph (Fin 4)) (wheelGraph 5)
        0 1 2 (some 0) (some 1) (some 2)).IsTopologicallyPlanar :=
  joinG4_isEdgeChromaticCritical_and_planar
    (⊤ : SimpleGraph (Fin 4)) (wheelGraph 5) 0 1 2 (some 0) (some 1) (some 2)
    completeGraph4_isEdgeChromaticCritical wheelGraph5_isEdgeChromaticCritical
    (by decide) (by decide)
    ((wheelGraph_adj_some_some 5 0 1).mpr (by decide))
    ((wheelGraph_adj_some_some 5 1 2).mpr (by decide))
    completeGraph4_hasBoundaryDiscDrawing wheelGraph5_hasBoundaryDiscDrawing

end ConcreteExamples

/-! ### 2. Counterexamples for compiled source discrepancies (`arXiv:1508.07526v2`) -/

section DiscrepancyCounterexamples

/-- Under the literal identification `v₁ = w₁` of line 52 in `arXiv:1508.07526v2`, applying the
operation to three copies of `K₄` produces a 3-colorable graph. -/
theorem erratum1_literal_ringJoin3_colorable3 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    (ringJoin3Literal K4 K4 K4 0 1 2 0 1 2 0 1 2).Colorable 3 := by
  let f₁ : Fin 4 → Fin 3 := ![1, 0, 0, 2]
  let f₂ : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let f₃ : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let col : RingJoin3LiteralVertex (0 : Fin 4) 2 (0 : Fin 4) (0 : Fin 4) 2 → Fin 3 :=
    Quotient.lift (Option.elim · (2 : Fin 3) (Sum.elim f₁ (Sum.elim f₂ f₃))) <| by
      intro a b hab
      induction hab with
      | rel _ _ h => cases h <;> decide
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨Coloring.mk col fun {x y} hxy ↦ ?_⟩
  simp only [ringJoin3Literal_def, fromEdgeSet_adj, Set.mem_union, Set.mem_image,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hxy
  rcases hxy with ⟨((⟨e, he, heq⟩ | ⟨e, he, heq⟩) | ⟨e, he, heq⟩) | h, _⟩
  · induction e using Sym2.ind with | _ a b =>
    have h1 := congrArg (Sym2.map col) heq
    simp only [Sym2.map_mk] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
  · induction e using Sym2.ind with | _ a b =>
    have h1 := congrArg (Sym2.map col) heq
    simp only [Sym2.map_mk] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
  · induction e using Sym2.ind with | _ a b =>
    have h1 := congrArg (Sym2.map col) heq
    simp only [Sym2.map_mk] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
    · rw [← ha, ← hb]
      have hadj : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}).Adj a b := (mem_edgeSet _).mp he
      fin_cases a <;> fin_cases b <;> revert hadj <;> decide
  · rcases h with h | h | h <;>
    · have h1 := congrArg (Sym2.map col) h
      simp only [Sym2.map_mk] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · rw [hx, hy]; decide

/-- The literal Construction 1 graph on `K₄, K₄, K₄` is not 4-edge-chromatic-critical. -/
theorem erratum1_literal_ringJoin3_not_critical :
    let K4 : SimpleGraph (Fin 4) := ⊤
    ¬ (ringJoin3Literal K4 K4 K4 0 1 2 0 1 2 0 1 2).IsEdgeChromaticCritical 4 := by
  intro K4 hcrit
  exact (isEdgeChromaticCritical_four_iff.mp hcrit).1 erratum1_literal_ringJoin3_colorable3

/-- When `k = 0` (`n = 2 * 0 + 1 = 1`), `ringJoinCycle` applied to `K₄` is 3-colorable,
showing why `1 ≤ k` is required in the odd-cycle ring-join theorem. -/
theorem erratum2_ringJoinCycle_zero_colorable3 :
    (ringJoinCycle (n := 2 * 0 + 1)
      (fun _ ↦ (⊤ : SimpleGraph (Fin 4))) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)).Colorable 3 := by
  let f : ∀ _ : Fin (2 * 0 + 1), Fin 4 → Fin 3 := fun _ ↦ ![0, 1, 0, 2]
  let col := ringJoinCycleLift (p₁ := fun _ ↦ (0 : Fin 4)) (p₃ := fun _ ↦ (2 : Fin 4))
    f (2 : Fin 3) fun i ↦ by fin_cases i; rfl
  refine ⟨Coloring.mk col fun {x y} hxy ↦ ?_⟩
  rcases (ringJoinCycle_adj_iff _ _ _ _).mp hxy with ⟨hne, ⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩⟩
  · fin_cases i
    have h02 : ringJoinCycleIn (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ ↦ (2 : Fin 4)) 0 2 =
        ringJoinCycleIn (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ ↦ (2 : Fin 4)) 0 0 :=
      ringJoinCycleIn_end_eq (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ ↦ (2 : Fin 4)) 0
    have hne_02 : ¬ (a = 0 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 0) := by
      constructor <;> rintro ⟨rfl, rfl⟩ <;>
      · dsimp only at heq
        erw [h02] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hne (hx.symm.trans hy)
        · exact hne (hy.symm.trans hx)
    have h1 := congrArg (Sym2.map col) heq
    dsimp only [col] at h1 ⊢
    simp only [Sym2.map_mk, ringJoinCycleLift_in] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · rw [← ha, ← hb]
      fin_cases a <;> fin_cases b <;> revert hab hne_02 <;> decide
  · fin_cases i
    have h1 := congrArg (Sym2.map col) heq
    dsimp only [col] at h1 ⊢
    simp only [Sym2.map_mk, ringJoinCycleLift_center, ringJoinCycleLift_in] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    · rw [← hx, ← hy]; decide

/-- At `k = 0`, `ringJoinCycle` applied to `K₄` is not 4-edge-chromatic-critical. -/
theorem erratum2_ringJoinCycle_zero_not_critical :
    ¬ (ringJoinCycle (n := 2 * 0 + 1)
      (fun _ ↦ (⊤ : SimpleGraph (Fin 4))) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ 2)).IsEdgeChromaticCritical 4 := by
  intro hcrit
  exact (isEdgeChromaticCritical_four_iff.mp hcrit).1 erratum2_ringJoinCycle_zero_colorable3

/-- Counterexample for line 503 of `arXiv:1508.07526v2` (`e = u₃v₃` in Construction 4): the stated
3-colorings `(0, 0, 1)` on `G₁ - u₁u₂` and `(0, 0, 1)` on `G₂ - v₁v₂` (1-based `(1, 1, 2)`) match on
the surviving edge `u₁v₁` in `g₄(K₄, K₄) - u₃v₃`. -/
theorem erratum3_joinG4_u3v3_clash :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let G := joinG4 K4 K4 0 1 2 0 1 2
    ∃ (C₁ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3))
      (C₂ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3)),
      C₁ 0 = 0 ∧ C₁ 1 = 0 ∧ C₁ 2 = 1 ∧
      C₂ 0 = 0 ∧ C₂ 1 = 0 ∧ C₂ 2 = 1 ∧
      (G.deleteEdges {s(Sum.inl 2, Sum.inr 2)}).Adj (Sum.inl 0) (Sum.inr 0) ∧
      Sum.elim C₁ C₂ (Sum.inl 0) = Sum.elim C₁ C₂ (Sum.inr 0) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  let C₁ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3) :=
    Coloring.mk ![0, 0, 1, 2] fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine ⟨C₁, C₁, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  rw [deleteEdges_adj, Set.mem_singleton_iff, joinG4_adj_inl_inr]
  exact ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩

/-- Counterexample for line 511 of `arXiv:1508.07526v2` (`e = u₂u₃` in Construction 4): the stated
3-colorings `(1, 0, 0)` on `G₁ - u₂u₃` (1-based `(2, 1, 1)`) and `(0, 0, 1)` on `G₂ - v₁v₂`
(1-based `(1, 1, 2)`) match on the surviving edge `u₃v₂` in `g₄(K₄, K₄) - u₂u₃`. -/
theorem erratum4_joinG4_u2u3_clash :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let G := joinG4 K4 K4 0 1 2 0 1 2
    ∃ (C₁ : (K4.deleteEdges {s(1, 2)}).Coloring (Fin 3))
      (C₂ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3)),
      C₁ 0 = 1 ∧ C₁ 1 = 0 ∧ C₁ 2 = 0 ∧
      C₂ 0 = 0 ∧ C₂ 1 = 0 ∧ C₂ 2 = 1 ∧
      (G.deleteEdges {s(Sum.inl 1, Sum.inl 2)}).Adj (Sum.inl 2) (Sum.inr 1) ∧
      Sum.elim C₁ C₂ (Sum.inl 2) = Sum.elim C₁ C₂ (Sum.inr 1) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  let C₁ : (K4.deleteEdges {s(1, 2)}).Coloring (Fin 3) :=
    Coloring.mk ![1, 0, 0, 2] fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
  let C₂ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3) :=
    Coloring.mk ![0, 0, 1, 2] fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine ⟨C₁, C₂, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  rw [deleteEdges_adj, Set.mem_singleton_iff, joinG4_adj_inl_inr]
  exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp⟩

/-- Counterexample for line 513 of `arXiv:1508.07526v2` (`e ≠ u₂u₃` in Construction 4): for
`e = u₁u₃` in `K₄`, the stated 3-colorings `(0, 1, 0)` on `G₁ - u₁u₃` and `(0, 0, 1)` on
`G₂ - v₁v₂` (1-based `(1, 2, 1)` and `(1, 1, 2)`) clash on both `u₁v₁` and `u₂v₃`. -/
theorem erratum4_joinG4_other_clash :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let G := joinG4 K4 K4 0 1 2 0 1 2
    ∃ (C₁ : (K4.deleteEdges {s(0, 2)}).Coloring (Fin 3))
      (C₂ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3)),
      C₁ 0 = 0 ∧ C₁ 1 = 1 ∧ C₁ 2 = 0 ∧
      C₂ 0 = 0 ∧ C₂ 1 = 0 ∧ C₂ 2 = 1 ∧
      (G.deleteEdges {s(Sum.inl 0, Sum.inl 2)}).Adj (Sum.inl 0) (Sum.inr 0) ∧
      Sum.elim C₁ C₂ (Sum.inl 0) = Sum.elim C₁ C₂ (Sum.inr 0) ∧
      (G.deleteEdges {s(Sum.inl 0, Sum.inl 2)}).Adj (Sum.inl 1) (Sum.inr 2) ∧
      Sum.elim C₁ C₂ (Sum.inl 1) = Sum.elim C₁ C₂ (Sum.inr 2) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  let C₁ : (K4.deleteEdges {s(0, 2)}).Coloring (Fin 3) :=
    Coloring.mk ![0, 1, 0, 2] fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
  let C₂ : (K4.deleteEdges {s(0, 1)}).Coloring (Fin 3) :=
    Coloring.mk ![0, 0, 1, 2] fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine ⟨C₁, C₂, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · rw [deleteEdges_adj, Set.mem_singleton_iff, joinG4_adj_inl_inr]
    exact ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩
  · rw [deleteEdges_adj, Set.mem_singleton_iff, joinG4_adj_inl_inr]
    exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simp⟩

end DiscrepancyCounterexamples

end Papers.arxiv_1508_07526

end
