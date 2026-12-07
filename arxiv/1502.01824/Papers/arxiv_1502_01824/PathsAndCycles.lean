module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, Sunny Joseph
   Kalayathankal, "Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of
   a Simple Connected Graph", arXiv:1502.01824, https://arxiv.org/abs/1502.01824. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1502_01824.GrogAlgorithm
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Grog Numbers of Paths and Cycles

This module formalizes the degree-two framework and Grog-number results for path graphs `P_n`
(`SimpleGraph.pathGraph n`) and cycle graphs `C_n` (`SimpleGraph.cycleGraph n`), including
Proposition 2.4 (end-extension branch and sharp squeezing repair), Corollary 2.5, Proposition 2.7,
and Corollary 2.8 (disproof and sharp dichotomy) under standard Lean axioms.

## Main declarations

- `isPathEndpoint`, `pathGraph_degree_le_two`, `pathGraph_degree_eq_one_of_isPathEndpoint`,
  `pathGraph_degree_eq_two_of_not_isPathEndpoint`, `pathGraph_card_edgeFinset`
- `pathGraph_exit_arcCount`, `pathGraph_exit_residualPop`, `pathGraph_orientedGrogNumber`
- `path_end_extension_residualPop`, `path_squeeze_extension_residualPop`,
  `grogNumber_pathGraph`, `grogNumber_pathGraph_succ`
- `cycleGraph_degree_eq_two`, `cycleGraph_card_edgeFinset`, `cycleGraph_exit_residualPop`,
  `cycleGraph_orientedGrogNumber`, `grogNumber_cycleGraph`, `cycle_extension_residualPop`,
  `not_cycle_from_path_minus_two`, `cycle_from_path_residualPop_repaired`

## Source correspondence

- `main.tex` lines 135–239, 283–301 (`arXiv:1502.01824v2`):
  - Proposition 2.4 (lines 136–231): `path_end_extension_residualPop` (end-extension branch) and
    `path_squeeze_extension_residualPop` (repaired squeezing branch).
  - Corollary 2.5 (lines 232–239): `grogNumber_pathGraph`, `grogNumber_pathGraph_succ`.
  - Proposition 2.7 (lines 283–295): `cycle_extension_residualPop`.
  - Corollary 2.8 (lines 296–301): `not_cycle_from_path_minus_two`,
    `cycle_from_path_residualPop_repaired`.
-/

namespace Papers.arxiv_1502_01824

public section

open Finset

section DegreeTwoFramework

private theorem two_mul_pred_le_tri {n : ℕ} (hn : 2 ≤ n) :
    2 * (n - 1) ≤ n * (n + 1) / 2 := by
  have h4 : 4 * (n - 1) ≤ n * (n + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    nlinarith
  omega

private theorem tri_succ_sub_tri {n : ℕ} :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem degree_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ #G.edgeFinset := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w ↦ s(v, w))
    (fun w hw ↦ by
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (SimpleGraph.mem_neighborFinset G v w).mp hw)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hne : v ≠ w₁ := ((SimpleGraph.mem_neighborFinset G v w₁).mp hw₁).ne
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hne)

private theorem subgraph_degree_lt_of_missing_adj {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {u w : V} (hG : G.Adj u w) (hnH : ¬ H.Adj u w) :
    H.degree u < G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨w, ?_, ?_⟩)
  · exact (SimpleGraph.mem_neighborFinset G u x).mpr
      (hHG ((SimpleGraph.mem_neighborFinset H u x).mp hx))
  · exact (SimpleGraph.mem_neighborFinset G u w).mpr hG
  · intro hw; exact hnH ((SimpleGraph.mem_neighborFinset H u w).mp hw)

private theorem deg_le_two_sSup_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    (ι : V ≃ Fin (Fintype.card V)) (hcard : 0 < Fintype.card V)
    (hv1_pos : 1 ≤ G.degree (ι.symm ⟨0, hcard⟩)) :
    sSup {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v, (H.neighborSet v).ncard ≤ initPop ι v) ∧ H.edgeSet.ncard = k} =
      #G.edgeFinset - (G.degree (ι.symm ⟨0, hcard⟩) - 1) := by
  classical
  let v₁ : V := ι.symm ⟨0, hcard⟩
  have hv₁_pop : initPop ι v₁ = 1 := by simp [v₁]
  have hv₁_other : ∀ v ≠ v₁, 2 ≤ initPop ι v := by
    intro v hne
    have h0 : (ι v).val ≠ 0 := by
      intro hval
      apply hne
      apply ι.injective
      ext
      simpa [v₁] using hval
    rw [initPop_apply]
    omega
  set S : Set ℕ := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
    (∀ v, (H.neighborSet v).ncard ≤ initPop ι v) ∧ H.edgeSet.ncard = k}
  have hS_ne : S.Nonempty := ⟨0, ⊥, bot_le, fun _ ↦ by simp, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨#G.edgeFinset, ?_⟩
    rintro k ⟨H, hHG, _, rfl⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hHG)
  refine le_antisymm (csSup_le hS_ne ?_) (le_csSup hS_bdd ?_)
  · rintro k ⟨H, hHG, hHdeg, rfl⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hH1 : H.degree v₁ ≤ 1 := by
      rw [← SimpleGraph.ncard_neighborSet]
      exact (hHdeg v₁).trans_eq hv₁_pop
    have hdiff_le : #(G.neighborFinset v₁ \ H.neighborFinset v₁) ≤
        #(G.edgeFinset \ H.edgeFinset) := by
      refine Finset.card_le_card_of_injOn (fun w ↦ s(v₁, w)) ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hw ⊢
        exact hw
      · intro w₁ hw₁ w₂ _ heq
        rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw₁
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h.symm hw₁.1.ne
    have hsub_deg : H.neighborFinset v₁ ⊆ G.neighborFinset v₁ := fun w hw ↦
      (SimpleGraph.mem_neighborFinset G v₁ w).mpr
        (hHG ((SimpleGraph.mem_neighborFinset H v₁ w).mp hw))
    have hsub_edge : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
    rw [Finset.card_sdiff_of_subset hsub_deg, Finset.card_sdiff_of_subset hsub_edge,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      at hdiff_le
    have hcard_H : #H.edgeFinset ≤ #G.edgeFinset := Finset.card_le_card hsub_edge
    have hdeg_edge := degree_le_card_edgeFinset G v₁
    change #H.edgeFinset ≤ #G.edgeFinset - (G.degree v₁ - 1)
    omega
  · by_cases hdeg1 : G.degree v₁ = 1
    · refine ⟨G, le_rfl, fun v ↦ ?_, ?_⟩
      · rw [SimpleGraph.ncard_neighborSet]
        by_cases hv : v = v₁
        · subst hv; rw [hdeg1, hv₁_pop]
        · exact (hdeg v).trans (hv₁_other v hv)
      · change G.edgeSet.ncard = #G.edgeFinset - (G.degree v₁ - 1)
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hdeg1]; simp
    · have h1 : 1 ≤ G.degree v₁ := hv1_pos
      have h2 := hdeg v₁
      have hdeg2 : G.degree v₁ = 2 := by omega
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v₁).mp (by omega)
      let sdel : Finset (Sym2 V) := {s(v₁, w)}
      let H : SimpleGraph V := G.deleteEdges (sdel : Set (Sym2 V))
      refine ⟨H, SimpleGraph.deleteEdges_le _, fun v ↦ ?_, ?_⟩
      · rw [SimpleGraph.ncard_neighborSet]
        by_cases hv : v = v₁
        · subst hv
          have hneigh : H.neighborFinset v₁ = (G.neighborFinset v₁).erase w := by
            ext x
            simp only [H, sdel, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
              Finset.mem_coe, Finset.mem_singleton, Finset.mem_erase, ne_eq]
            constructor
            · rintro ⟨hGx, hne⟩
              exact ⟨fun hx ↦ hne (by rw [hx]), hGx⟩
            · rintro ⟨hx, hGx⟩
              refine ⟨hGx, fun heq ↦ ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, hxw⟩ | ⟨hx1, _⟩
              · exact hx hxw
              · exact absurd hx1 hw.ne
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v₁ w).mpr hw),
            SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hv₁_pop]
        · exact (SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)).trans
            ((hdeg v).trans (hv₁_other v hv))
      · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        have heq : H.edgeFinset = G.edgeFinset \ sdel :=
          SimpleGraph.edgeFinset_deleteEdges (G := G) sdel
        have hmem : s(v₁, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hw
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem)]
        change #G.edgeFinset - sdel.card = #G.edgeFinset - (G.degree v₁ - 1)
        simp [sdel, hdeg2]

private theorem deg_le_two_orientedGrogNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    {D : Digraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) (hcard : 0 < Fintype.card V)
    (hv1_pos : 1 ≤ G.degree (ι.symm ⟨0, hcard⟩)) :
    orientedGrogNumber D ι =
      Fintype.card V * (Fintype.card V + 1) / 2 -
        2 * (#G.edgeFinset - (G.degree (ι.symm ⟨0, hcard⟩) - 1)) := by
  rw [orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph hD ι, sum_initPop_eq,
    deg_le_two_sSup_eq G hdeg ι hcard hv1_pos]

private theorem deg_le_two_exit_arcCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    {D : Digraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) (hcard : 0 < Fintype.card V)
    (hv1_pos : 1 ≤ G.degree (ι.symm ⟨0, hcard⟩))
    {P : Digraph V} (hP : IsValidExitArcSet D ι P) :
    P.arcCount = #G.edgeFinset - (G.degree (ι.symm ⟨0, hcard⟩) - 1) := by
  classical
  have hP' := (isValidExitArcSet_iff D ι P).mp hP
  have hPArc := (isValidArcSet_iff D ι P).mp hP'.1
  let v₁ : V := ι.symm ⟨0, hcard⟩
  have hv₁_pop : initPop ι v₁ = 1 := by simp [v₁]
  have hv₁_other : ∀ v ≠ v₁, 2 ≤ initPop ι v := by
    intro v hne
    have h0 : (ι v).val ≠ 0 := by
      intro hval
      apply hne
      apply ι.injective
      ext
      simpa [v₁] using hval
    rw [initPop_apply]
    omega
  let H : SimpleGraph V := P.toSimpleGraphInclusive
  have hHG : H ≤ G := fun u v huv ↦
    hD.2 ▸ ⟨huv.1, huv.2.elim (fun h ↦ .inl (hPArc.1 h)) (fun h ↦ .inr (hPArc.1 h))⟩
  have hPor : P.IsOrientationOf H := ⟨hD.1.anti hPArc.1, rfl⟩
  have hP_deg_eq : ∀ v, P.outDegree v + P.inDegree v = H.degree v :=
    fun v ↦ hPor.outDegree_add_inDegree v
  have hHdeg_bound : ∀ v, H.degree v ≤ initPop ι v := fun v ↦ by
    rw [← hP_deg_eq v]
    exact hPArc.2 v
  have hParc : P.arcCount = #H.edgeFinset := hPor.arcCount_eq_card_edgeFinset
  have hnot_adj_P : ∀ x y, ¬ H.Adj x y → ¬ P.Adj x y := fun x y hnH hPxy ↦
    hnH (hPor.adj_of_adj hPxy)
  have hsat_eq_v1 : ∀ x, H.degree x < G.degree x → H.degree x = initPop ι x → x = v₁ := by
    intro x hlt hsat
    have h1 : H.degree x ≤ 1 := by have := hdeg x; omega
    by_contra hne
    have := hv₁_other x hne
    omega
  have hmissing_inc : ∀ u w, G.Adj u w → ¬ H.Adj u w → u = v₁ ∨ w = v₁ := by
    intro u w hGuw hnHuw
    have hHu_lt := subgraph_degree_lt_of_missing_adj hHG hGuw hnHuw
    have hHw_lt := subgraph_degree_lt_of_missing_adj hHG hGuw.symm (fun h ↦ hnHuw h.symm)
    rcases hD.adj_or_adj_of_adj hGuw with hDuw | hDwu
    · rcases hP'.2 u w hDuw (hnot_adj_P u w hnHuw) with hu | hw
      · left; exact hsat_eq_v1 u hHu_lt (by rw [← hP_deg_eq u, hu])
      · right; exact hsat_eq_v1 w hHw_lt (by rw [← hP_deg_eq w, hw])
    · rcases hP'.2 w u hDwu (hnot_adj_P w u (fun h ↦ hnHuw h.symm)) with hw | hu
      · right; exact hsat_eq_v1 w hHw_lt (by rw [← hP_deg_eq w, hw])
      · left; exact hsat_eq_v1 u hHu_lt (by rw [← hP_deg_eq u, hu])
  have hdiff_eq : #(G.edgeFinset \ H.edgeFinset) = G.degree v₁ - H.degree v₁ := by
    have hsub_deg : H.neighborFinset v₁ ⊆ G.neighborFinset v₁ := fun w hw ↦
      (SimpleGraph.mem_neighborFinset G v₁ w).mpr
        (hHG ((SimpleGraph.mem_neighborFinset H v₁ w).mp hw))
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_sdiff_of_subset hsub_deg]
    refine (Finset.card_bij (fun w _ ↦ s(v₁, w)) ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at hw ⊢
      exact hw
    · intro w₁ hw₁ w₂ _ heq
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw₁
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hw₁.1.ne
    · intro e he
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
      induction e with
      | h u w =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at he
        rcases hmissing_inc u w he.1 he.2 with rfl | rfl
        · refine ⟨w, ?_, rfl⟩
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact he
        · refine ⟨u, ?_, Sym2.eq_swap⟩
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨he.1.symm, fun h ↦ he.2 h.symm⟩
  have hHv₁_eq : H.degree v₁ = 1 := by
    have hHle1 : H.degree v₁ ≤ 1 := (hHdeg_bound v₁).trans_eq hv₁_pop
    by_contra hne
    have hH0 : H.degree v₁ = 0 := by omega
    have hv1_pos' : 1 ≤ G.degree v₁ := by convert hv1_pos
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v₁).mp hv1_pos'
    have hnH : ¬ H.Adj v₁ w := fun h ↦ by
      have := h.degree_pos_left; omega
    have hHw_lt := subgraph_degree_lt_of_missing_adj hHG hw.symm (fun h ↦ hnH h.symm)
    have hw_ne : w ≠ v₁ := hw.ne.symm
    rcases hD.adj_or_adj_of_adj hw with hDvw | hDwv
    · rcases hP'.2 v₁ w hDvw (hnot_adj_P v₁ w hnH) with h1 | h2
      · rw [hP_deg_eq v₁, hv₁_pop, hH0] at h1; omega
      · exact hw_ne (hsat_eq_v1 w hHw_lt (by rw [← hP_deg_eq w, h2]))
    · rcases hP'.2 w v₁ hDwv (hnot_adj_P w v₁ (fun h ↦ hnH h.symm)) with h2 | h1
      · exact hw_ne (hsat_eq_v1 w hHw_lt (by rw [← hP_deg_eq w, h2]))
      · rw [hP_deg_eq v₁, hv₁_pop, hH0] at h1; omega
  have hsub_edge : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
  rw [Finset.card_sdiff_of_subset hsub_edge, hHv₁_eq] at hdiff_eq
  have hcard_H : #H.edgeFinset ≤ #G.edgeFinset := Finset.card_le_card hsub_edge
  have hdeg_edge := degree_le_card_edgeFinset G v₁
  rw [hParc]
  change #H.edgeFinset = #G.edgeFinset - (G.degree v₁ - 1)
  omega

private theorem deg_le_two_exit_residualPop {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    {D : Digraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) (hcard : 0 < Fintype.card V)
    (hv1_pos : 1 ≤ G.degree (ι.symm ⟨0, hcard⟩))
    {strat : List (V × Finset V)} (hstrat : IsValidStrategy D ι strat) :
    residualPop D ι strat =
      Fintype.card V * (Fintype.card V + 1) / 2 -
        2 * (#G.edgeFinset - (G.degree (ι.symm ⟨0, hcard⟩) - 1)) := by
  obtain ⟨s', hrun, hex⟩ := (isValidStrategy_iff D ι strat).mp hstrat
  have hP := isValidExitArcSet_of_isValidStrategy hD.isLoopless hrun hex
  have harc := deg_le_two_exit_arcCount hdeg hD ι hcard hv1_pos hP
  rw [residualPop_eq hrun, sum_pop_eq_of_runMoves hD.isLoopless hrun, sum_initPop_eq, harc]

end DegreeTwoFramework

section Paths

/-- Predicate recognizing the two endpoint positions (`0` and `n - 1`) of `pathGraph n`. -/
def isPathEndpoint {n : ℕ} (v : Fin n) : Prop :=
  v.val = 0 ∨ v.val + 1 = n

/-- Definitional unfolding of `isPathEndpoint`. -/
lemma isPathEndpoint_def {n : ℕ} (v : Fin n) :
    isPathEndpoint v = (v.val = 0 ∨ v.val + 1 = n) := by rfl

/-- Characterization of `isPathEndpoint`. -/
@[simp, grind =]
theorem isPathEndpoint_iff {n : ℕ} (v : Fin n) :
    isPathEndpoint v ↔ v.val = 0 ∨ v.val + 1 = n := .rfl

/-- Decidability instance for `isPathEndpoint`. -/
instance instDecidableIsPathEndpoint {n : ℕ} (v : Fin n) : Decidable (isPathEndpoint v) :=
  decidable_of_iff (v.val = 0 ∨ v.val + 1 = n) (isPathEndpoint_iff v).symm

/-- Every vertex of `SimpleGraph.pathGraph n` has degree at most `2`. -/
theorem pathGraph_degree_le_two {n : ℕ} (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v ⊆
      ({v.val - 1, v.val + 1} : Finset ℕ).image
        (fun m ↦ if hm : m < n then ⟨m, hm⟩ else v) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    rw [Finset.mem_image]
    rcases hw with h | h
    · refine ⟨v.val + 1, by simp, ?_⟩
      have hlt : v.val + 1 < n := by rw [h]; exact w.isLt
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext h
    · refine ⟨v.val - 1, by simp, ?_⟩
      have hlt : v.val - 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_le_two)

/-- Every endpoint of `SimpleGraph.pathGraph n` (`2 ≤ n`) has degree `1`. -/
theorem pathGraph_degree_eq_one_of_isPathEndpoint {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n} (hv : isPathEndpoint v) :
    (SimpleGraph.pathGraph n).degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases (isPathEndpoint_iff v).mp hv with hv0 | hvn
  · have hneigh : (SimpleGraph.pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hneigh, Finset.card_singleton]
  · have hneigh : (SimpleGraph.pathGraph n).neighborFinset v = {⟨v.val - 1, by omega⟩} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hneigh, Finset.card_singleton]

/-- Every internal vertex of `SimpleGraph.pathGraph n` has degree `2`. -/
theorem pathGraph_degree_eq_two_of_not_isPathEndpoint {n : ℕ} {v : Fin n}
    (hv : ¬ isPathEndpoint v) :
    (SimpleGraph.pathGraph n).degree v = 2 := by
  rw [isPathEndpoint_iff, not_or] at hv
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hneigh : (SimpleGraph.pathGraph n).neighborFinset v =
      {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hneigh, Finset.card_pair]
  intro heq
  have hval := congrArg Fin.val heq
  dsimp at hval
  omega

/-- Every vertex of `SimpleGraph.pathGraph n` (`2 ≤ n`) has degree at least `1`. -/
theorem pathGraph_degree_pos {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    1 ≤ (SimpleGraph.pathGraph n).degree v := by
  by_cases hv : isPathEndpoint v
  · rw [pathGraph_degree_eq_one_of_isPathEndpoint hn hv]
  · rw [pathGraph_degree_eq_two_of_not_isPathEndpoint hv]; omega

/-- Characterization of degree-`1` vertices in `SimpleGraph.pathGraph n` (`2 ≤ n`). -/
theorem pathGraph_degree_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v = 1 ↔ isPathEndpoint v := by
  constructor
  · intro hdeg
    by_contra hv
    rw [pathGraph_degree_eq_two_of_not_isPathEndpoint hv] at hdeg
    omega
  · exact pathGraph_degree_eq_one_of_isPathEndpoint hn

/-- The edge count of `SimpleGraph.pathGraph n` (`1 ≤ n`) is `n - 1`. -/
theorem pathGraph_card_edgeFinset {n : ℕ} (hn : 1 ≤ n) :
    #(SimpleGraph.pathGraph n).edgeFinset = n - 1 := by
  have hcard : #(Finset.univ : Finset (Fin (n - 1))) = n - 1 := by simp
  rw [← hcard]
  refine (Finset.card_bij
    (fun i _ ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_).symm
  · intro i _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    exact .inl rfl
  · intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have ha := congrArg Fin.val h1
      have hb := congrArg Fin.val h2
      dsimp at ha hb
      omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      rcases he with h | h
      · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [show (⟨u.val, by omega⟩ : Fin n) = u from rfl,
          show (⟨u.val + 1, by omega⟩ : Fin n) = v from Fin.ext h]
      · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [show (⟨v.val, by omega⟩ : Fin n) = v from rfl,
          show (⟨v.val + 1, by omega⟩ : Fin n) = u from Fin.ext h, Sym2.eq_swap]

/-- Exact arc count of every valid exit arc set on an orientation of `SimpleGraph.pathGraph n`. -/
theorem pathGraph_exit_arcCount {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n))) {P : Digraph (Fin n)}
    (hP : IsValidExitArcSet D ι P) :
    P.arcCount =
      if isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) then n - 1 else n - 2 := by
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let v₁ := ι.symm ⟨0, hcard⟩
  have h0 := deg_le_two_exit_arcCount pathGraph_degree_le_two hD ι hcard
    (pathGraph_degree_pos (by omega) v₁) hP
  rw [h0, pathGraph_card_edgeFinset (by omega)]
  change n - 1 - ((SimpleGraph.pathGraph n).degree v₁ - 1) =
    if isPathEndpoint v₁ then n - 1 else n - 2
  split_ifs with hv₁
  · rw [pathGraph_degree_eq_one_of_isPathEndpoint (by omega) hv₁]; omega
  · rw [pathGraph_degree_eq_two_of_not_isPathEndpoint hv₁]; omega

/-- Exact predator-arc count of every valid strategy on an orientation of
`SimpleGraph.pathGraph n`. -/
theorem pathGraph_strategy_arcCount {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat) :
    (predatorArcs strat).arcCount =
      if isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) then n - 1 else n - 2 := by
  obtain ⟨_, hrun, hex⟩ := (isValidStrategy_iff D ι strat).mp hstrat
  exact pathGraph_exit_arcCount hn hD ι
    (isValidExitArcSet_of_isValidStrategy hD.isLoopless hrun hex)

/-- Exact residual population of every valid strategy on an orientation of
`SimpleGraph.pathGraph n`. -/
theorem pathGraph_exit_residualPop {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat) :
    residualPop D ι strat =
      if isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩)
      then n * (n + 1) / 2 - 2 * (n - 1)
      else n * (n + 1) / 2 - 2 * (n - 2) := by
  obtain ⟨s', hrun, hex⟩ := (isValidStrategy_iff D ι strat).mp hstrat
  have harc := pathGraph_exit_arcCount hn hD ι
    (isValidExitArcSet_of_isValidStrategy hD.isLoopless hrun hex)
  have hsum : ∑ v : Fin n, initPop ι v = n * (n + 1) / 2 := by
    simpa using sum_initPop_eq ι
  rw [residualPop_eq hrun, sum_pop_eq_of_runMoves hD.isLoopless hrun, hsum, harc]
  split_ifs <;> rfl

/-- Exact oriented grog number of any orientation and indexing of `SimpleGraph.pathGraph n`
(`2 ≤ n`), derived via `orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph`. -/
theorem pathGraph_orientedGrogNumber {n : ℕ} (hn : 2 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n))) :
    orientedGrogNumber D ι =
      if isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩)
      then n * (n + 1) / 2 - 2 * (n - 1)
      else n * (n + 1) / 2 - 2 * (n - 2) := by
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let v₁ := ι.symm ⟨0, hcard⟩
  have h0 := deg_le_two_orientedGrogNumber pathGraph_degree_le_two hD ι hcard
    (pathGraph_degree_pos hn v₁)
  have hcf : Fintype.card (Fin n) * (Fintype.card (Fin n) + 1) / 2 = n * (n + 1) / 2 := by simp
  rw [hcf, pathGraph_card_edgeFinset (by omega)] at h0
  rw [h0]
  change n * (n + 1) / 2 - 2 * (n - 1 - ((SimpleGraph.pathGraph n).degree v₁ - 1)) =
    if isPathEndpoint v₁ then n * (n + 1) / 2 - 2 * (n - 1) else n * (n + 1) / 2 - 2 * (n - 2)
  split_ifs with hv₁
  · rw [pathGraph_degree_eq_one_of_isPathEndpoint hn hv₁]; simp
  · rw [pathGraph_degree_eq_two_of_not_isPathEndpoint hv₁]; omega

private theorem sum_degree_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    ∑ v : Fin n, (SimpleGraph.pathGraph n).degree v = 2 * (n - 1) := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, pathGraph_card_edgeFinset hn]

private theorem finset_sum_eq_sum_iff_of_le {α : Type*} (s : Finset α) {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x ↔ ∀ x ∈ s, f x = g x := by
  refine ⟨fun heq x hx ↦ ?_, fun heq ↦ Finset.sum_congr rfl heq⟩
  by_contra hne
  have hlt : f x < g x := lt_of_le_of_ne (hle x hx) hne
  have hsum_lt := Finset.sum_lt_sum hle ⟨x, hx, hlt⟩
  omega

/-- **End-extension formula for paths**: extending an oriented path `P_n` (`3 ≤ n`) to
`P_{n+1}` by attaching the new vertex `v_{n+1}` to an endpoint `v_s` increases the residual
population by `n + 1` if and only if `v_s = v_1`, and by `n - 1` otherwise. -/
theorem path_end_extension_residualPop {n : ℕ} (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat)
    {D' : Digraph (Fin (n + 1))} (hD' : D'.IsOrientationOf (SimpleGraph.pathGraph (n + 1)))
    (ι' : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    {strat' : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hstrat' : IsValidStrategy D' ι' strat')
    (e : Fin n ↪ Fin (n + 1)) {v_s : Fin n} (hv_s : isPathEndpoint v_s)
    (hv_new_end : isPathEndpoint (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩))
    (hadj_new : (SimpleGraph.pathGraph (n + 1)).Adj
      (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_s))
    (hne_new : ∀ u, e u ≠ ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩)
    (hadj_map : ∀ u v, (SimpleGraph.pathGraph n).Adj u v →
      (SimpleGraph.pathGraph (n + 1)).Adj (e u) (e v))
    (hι_compat : ∀ u, (ι' (e u)).val = (ι u).val) :
    (residualPop D' ι' strat' = residualPop D ι strat + (n + 1) ↔
        v_s = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) ∧
      (residualPop D' ι' strat' = residualPop D ι strat + (n - 1) ↔
        v_s ≠ ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
  let v_new := ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩
  have hdeg_le : ∀ u : Fin n,
      (SimpleGraph.pathGraph n).degree u + (if u = v_s then 1 else 0) ≤
        (SimpleGraph.pathGraph (n + 1)).degree (e u) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : ((SimpleGraph.pathGraph n).neighborFinset u).map e ⊆
        (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) := by
      intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hadj_map u w hw
    by_cases hus : u = v_s
    · subst hus
      have hvnew_mem : v_new ∈ (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_new.symm
      have hvnew_not : v_new ∉ ((SimpleGraph.pathGraph n).neighborFinset u).map e := by
        rw [Finset.mem_map]
        rintro ⟨w, _, hw⟩
        exact hne_new w hw
      have hssub : insert v_new (((SimpleGraph.pathGraph n).neighborFinset u).map e) ⊆
          (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) :=
        Finset.insert_subset_iff.mpr ⟨hvnew_mem, himg⟩
      have hle := Finset.card_le_card hssub
      rw [Finset.card_insert_of_notMem hvnew_not, Finset.card_map] at hle
      simpa using hle
    · have hle := Finset.card_le_card himg
      rw [Finset.card_map] at hle
      simpa [hus] using hle
  have himg_univ : Finset.univ.image e = Finset.univ.erase v_new := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨u, _, rfl⟩ := hy
      exact Finset.mem_erase.mpr ⟨hne_new u, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_image_of_injective _ e.injective, Finset.card_fin, Finset.card_fin]
      omega
  have hsum_rhs : ∑ u : Fin n, (SimpleGraph.pathGraph (n + 1)).degree (e u) = 2 * n - 1 := by
    have hsum_all := sum_degree_pathGraph (n := n + 1) (by omega)
    have hsplit : ∑ x : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).degree x =
        (SimpleGraph.pathGraph (n + 1)).degree v_new +
          ∑ x ∈ Finset.univ.erase v_new, (SimpleGraph.pathGraph (n + 1)).degree x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_new)]
    have hdeg_new : (SimpleGraph.pathGraph (n + 1)).degree v_new = 1 :=
      pathGraph_degree_eq_one_of_isPathEndpoint (by omega) hv_new_end
    have hsum_img : ∑ x ∈ Finset.univ.erase v_new, (SimpleGraph.pathGraph (n + 1)).degree x =
        ∑ u : Fin n, (SimpleGraph.pathGraph (n + 1)).degree (e u) := by
      rw [← himg_univ, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
    omega
  have hsum_lhs : ∑ u : Fin n,
      ((SimpleGraph.pathGraph n).degree u + (if u = v_s then 1 else 0)) = 2 * n - 1 := by
    rw [Finset.sum_add_distrib, sum_degree_pathGraph (by omega), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    omega
  have hdeg_eq : ∀ u : Fin n,
      (SimpleGraph.pathGraph (n + 1)).degree (e u) =
        (SimpleGraph.pathGraph n).degree u + (if u = v_s then 1 else 0) := fun u ↦
    ((finset_sum_eq_sum_iff_of_le Finset.univ fun x _ ↦ hdeg_le x).mp
      (hsum_lhs.trans hsum_rhs.symm) u (Finset.mem_univ u)).symm
  let u₁ : Fin n := ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
  let u₁' : Fin (n + 1) := ι'.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hu₁_eq : e u₁ = u₁' := by
    apply ι'.injective
    ext
    simpa [u₁, u₁'] using hι_compat u₁
  have hres_n := pathGraph_exit_residualPop hn hD ι hstrat
  have hres_n1 := pathGraph_exit_residualPop (n := n + 1) (by omega) hD' ι' hstrat'
  change residualPop D ι strat = if isPathEndpoint u₁ then _ else _ at hres_n
  change residualPop D' ι' strat' = if isPathEndpoint u₁' then _ else _ at hres_n1
  rw [← hu₁_eq] at hres_n1
  have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := tri_succ_sub_tri
  have htri_le := two_mul_pred_le_tri (n := n) (by omega)
  have hequiv : isPathEndpoint (e u₁) ↔ isPathEndpoint u₁ ∧ u₁ ≠ v_s := by
    rw [← pathGraph_degree_eq_one_iff (by omega), hdeg_eq u₁,
      ← pathGraph_degree_eq_one_iff (by omega)]
    have hpos := pathGraph_degree_pos (by omega) u₁
    split_ifs with hus <;> omega
  by_cases hus : v_s = u₁
  · have h_end_u₁ : isPathEndpoint u₁ := hus ▸ hv_s
    have h_not_eu₁ : ¬ isPathEndpoint (e u₁) := fun h ↦ (hequiv.mp h).2 hus.symm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h_end_u₁ h)] at hres_n
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h_not_eu₁)] at hres_n1
    rw [hres_n, hres_n1, htri]
    have heq1 : n * (n + 1) / 2 + (n + 1) - 2 * (n + 1 - 2) =
        n * (n + 1) / 2 - 2 * (n - 1) + (n + 1) := by omega
    exact ⟨⟨fun _ ↦ hus, fun _ ↦ heq1⟩, ⟨fun h ↦ by omega, fun hne ↦ absurd hus hne⟩⟩
  · by_cases h_end_u₁ : isPathEndpoint u₁
    · have h_end_eu₁ : isPathEndpoint (e u₁) := hequiv.mpr ⟨h_end_u₁, Ne.symm hus⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h_end_u₁ h)] at hres_n
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h_end_eu₁ h)] at hres_n1
      rw [hres_n, hres_n1, htri]
      have heq1 : n * (n + 1) / 2 + (n + 1) - 2 * (n + 1 - 1) =
          n * (n + 1) / 2 - 2 * (n - 1) + (n - 1) := by omega
      exact ⟨⟨fun h ↦ by omega, fun h ↦ absurd h hus⟩, ⟨fun _ ↦ hus, fun _ ↦ heq1⟩⟩
    · have h_not_eu₁ : ¬ isPathEndpoint (e u₁) := fun h ↦ h_end_u₁ (hequiv.mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h_end_u₁)] at hres_n
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h_not_eu₁)] at hres_n1
      rw [hres_n, hres_n1, htri]
      have heq1 : n * (n + 1) / 2 + (n + 1) - 2 * (n + 1 - 2) =
          n * (n + 1) / 2 - 2 * (n - 2) + (n - 1) := by omega
      exact ⟨⟨fun h ↦ by omega, fun h ↦ absurd h hus⟩, ⟨fun _ ↦ hus, fun _ ↦ heq1⟩⟩

/-- **Squeezing-extension formula for paths**: whenever `v_{n+1}` is squeezed between two
adjacent vertices `v_p` and `v_q` of `P_n` (`3 ≤ n`), becoming an internal vertex of `P_{n+1}`,
the residual population increases unconditionally by `n - 1`. -/
theorem path_squeeze_extension_residualPop {n : ℕ} (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat)
    {D' : Digraph (Fin (n + 1))} (hD' : D'.IsOrientationOf (SimpleGraph.pathGraph (n + 1)))
    (ι' : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    {strat' : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hstrat' : IsValidStrategy D' ι' strat')
    (e : Fin n ↪ Fin (n + 1)) {v_p v_q : Fin n}
    (hvpq : (SimpleGraph.pathGraph n).Adj v_p v_q)
    (hv_new_int : ¬ isPathEndpoint (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩))
    (hadj_p : (SimpleGraph.pathGraph (n + 1)).Adj
      (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_p))
    (hadj_q : (SimpleGraph.pathGraph (n + 1)).Adj
      (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_q))
    (hne_new : ∀ u, e u ≠ ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩)
    (hadj_other : ∀ u v, (SimpleGraph.pathGraph n).Adj u v → s(u, v) ≠ s(v_p, v_q) →
      (SimpleGraph.pathGraph (n + 1)).Adj (e u) (e v))
    (hι_compat : ∀ u, (ι' (e u)).val = (ι u).val) :
    residualPop D' ι' strat' = residualPop D ι strat + (n - 1) := by
  let v_new := ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩
  have hdeg_le : ∀ u : Fin n,
      (SimpleGraph.pathGraph n).degree u ≤ (SimpleGraph.pathGraph (n + 1)).degree (e u) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hup : u = v_p
    · subst hup
      have hsub : (((SimpleGraph.pathGraph n).neighborFinset u).erase v_q).map e ⊆
          (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) := by
        intro y hy
        rw [Finset.mem_map] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        rw [SimpleGraph.mem_neighborFinset]
        refine hadj_other u w hw.2 ?_
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hw.1 h
        · exact hvpq.ne h
      have hvnew_mem : v_new ∈ (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_p.symm
      have hvnew_not : v_new ∉
          (((SimpleGraph.pathGraph n).neighborFinset u).erase v_q).map e := by
        rw [Finset.mem_map]
        rintro ⟨w, _, hw⟩
        exact hne_new w hw
      have hssub := Finset.insert_subset_iff.mpr ⟨hvnew_mem, hsub⟩
      have hle := Finset.card_le_card hssub
      rw [Finset.card_insert_of_notMem hvnew_not, Finset.card_map,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvpq)] at hle
      have hpos : 0 < ((SimpleGraph.pathGraph n).neighborFinset u).card :=
        Finset.card_pos.mpr ⟨v_q, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvpq⟩
      omega
    · by_cases huq : u = v_q
      · subst huq
        have hsub : (((SimpleGraph.pathGraph n).neighborFinset u).erase v_p).map e ⊆
            (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) := by
          intro y hy
          rw [Finset.mem_map] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
          rw [SimpleGraph.mem_neighborFinset]
          refine hadj_other u w hw.2 ?_
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hvpq.ne.symm h
          · exact hw.1 h
        have hvnew_mem : v_new ∈ (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_q.symm
        have hvnew_not : v_new ∉
            (((SimpleGraph.pathGraph n).neighborFinset u).erase v_p).map e := by
          rw [Finset.mem_map]
          rintro ⟨w, _, hw⟩
          exact hne_new w hw
        have hssub := Finset.insert_subset_iff.mpr ⟨hvnew_mem, hsub⟩
        have hle := Finset.card_le_card hssub
        rw [Finset.card_insert_of_notMem hvnew_not, Finset.card_map,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvpq.symm)] at hle
        have hpos : 0 < ((SimpleGraph.pathGraph n).neighborFinset u).card :=
          Finset.card_pos.mpr ⟨v_p, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvpq.symm⟩
        omega
      · have hsub : ((SimpleGraph.pathGraph n).neighborFinset u).map e ⊆
            (SimpleGraph.pathGraph (n + 1)).neighborFinset (e u) := by
          intro y hy
          rw [Finset.mem_map] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          refine hadj_other u w hw ?_
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hup h
          · exact huq h
        exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  have himg_univ : Finset.univ.image e = Finset.univ.erase v_new := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨u, _, rfl⟩ := hy
      exact Finset.mem_erase.mpr ⟨hne_new u, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_image_of_injective _ e.injective, Finset.card_fin, Finset.card_fin]
      omega
  have hsum_rhs : ∑ u : Fin n, (SimpleGraph.pathGraph (n + 1)).degree (e u) = 2 * (n - 1) := by
    have hsum_all := sum_degree_pathGraph (n := n + 1) (by omega)
    have hsplit : ∑ x : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).degree x =
        (SimpleGraph.pathGraph (n + 1)).degree v_new +
          ∑ x ∈ Finset.univ.erase v_new, (SimpleGraph.pathGraph (n + 1)).degree x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_new)]
    have hdeg_new : (SimpleGraph.pathGraph (n + 1)).degree v_new = 2 :=
      pathGraph_degree_eq_two_of_not_isPathEndpoint hv_new_int
    have hsum_img : ∑ x ∈ Finset.univ.erase v_new, (SimpleGraph.pathGraph (n + 1)).degree x =
        ∑ u : Fin n, (SimpleGraph.pathGraph (n + 1)).degree (e u) := by
      rw [← himg_univ, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
    omega
  have hdeg_eq : ∀ u : Fin n,
      (SimpleGraph.pathGraph (n + 1)).degree (e u) = (SimpleGraph.pathGraph n).degree u := fun u ↦
    ((finset_sum_eq_sum_iff_of_le Finset.univ fun x _ ↦ hdeg_le x).mp
      ((sum_degree_pathGraph (by omega)).trans hsum_rhs.symm) u (Finset.mem_univ u)).symm
  let u₁ : Fin n := ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
  let u₁' : Fin (n + 1) := ι'.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hu₁_eq : e u₁ = u₁' := by
    apply ι'.injective
    ext
    simpa [u₁, u₁'] using hι_compat u₁
  have hequiv : isPathEndpoint (e u₁) ↔ isPathEndpoint u₁ := by
    rw [← pathGraph_degree_eq_one_iff (by omega), hdeg_eq u₁,
      pathGraph_degree_eq_one_iff (by omega)]
  have hres_n := pathGraph_exit_residualPop hn hD ι hstrat
  have hres_n1 := pathGraph_exit_residualPop (n := n + 1) (by omega) hD' ι' hstrat'
  change residualPop D ι strat = if isPathEndpoint u₁ then _ else _ at hres_n
  change residualPop D' ι' strat' = if isPathEndpoint u₁' then _ else _ at hres_n1
  rw [← hu₁_eq] at hres_n1
  have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := tri_succ_sub_tri
  have htri_le := two_mul_pred_le_tri (n := n) (by omega)
  by_cases h1 : isPathEndpoint u₁
  · have h2 : isPathEndpoint (e u₁) := hequiv.mpr h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hres_n
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hres_n1
    rw [hres_n, hres_n1, htri]; omega
  · have h2 : ¬ isPathEndpoint (e u₁) := fun h ↦ h1 (hequiv.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)] at hres_n
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hres_n1
    rw [hres_n, hres_n1, htri]; omega

/-- **Closed formula for path grog numbers**: for `2 ≤ n`, the grog number of `P_n` equals
`n * (n + 1) / 2 - 2 * (n - 1)`. -/
theorem grogNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    grogNumber (SimpleGraph.pathGraph n) = n * (n + 1) / 2 - 2 * (n - 1) := by
  rw [grogNumber_def]
  obtain ⟨D₀, hD₀⟩ := (SimpleGraph.pathGraph n).exists_isOrientationOf
  let ι₀ : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hv₁ : isPathEndpoint (ι₀.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
    left; simp [ι₀]
  have hmem : n * (n + 1) / 2 - 2 * (n - 1) ∈
      {g : ℕ | ∃ (D : Digraph (Fin n)) (ι : Fin n ≃ Fin (Fintype.card (Fin n))),
        D.IsOrientationOf (SimpleGraph.pathGraph n) ∧ orientedGrogNumber D ι = g} := by
    refine ⟨D₀, ι₀, hD₀, ?_⟩
    rw [pathGraph_orientedGrogNumber hn hD₀ ι₀, ite_eq_left_iff.mpr (fun h ↦ absurd hv₁ h)]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro g ⟨D, ι, hD, rfl⟩
  rw [pathGraph_orientedGrogNumber hn hD ι]
  split_ifs
  · exact le_rfl
  · omega

/-- **Recurrence for path grog numbers**: `g(P_{n+1}) = g(P_n) + (n - 1)` for `3 ≤ n`. -/
theorem grogNumber_pathGraph_succ {n : ℕ} (hn : 3 ≤ n) :
    grogNumber (SimpleGraph.pathGraph (n + 1)) =
      grogNumber (SimpleGraph.pathGraph n) + (n - 1) := by
  rw [grogNumber_pathGraph (by omega), grogNumber_pathGraph (by omega), tri_succ_sub_tri]
  have htri_le := two_mul_pred_le_tri (n := n) (by omega)
  omega

end Paths

section Cycles

/-- Every vertex of `SimpleGraph.cycleGraph n` (`3 ≤ n`) has degree `2`. -/
theorem cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact SimpleGraph.cycleGraph_degree_three_le

/-- The edge count of `SimpleGraph.cycleGraph n` (`3 ≤ n`) is `n`. -/
theorem cycleGraph_card_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    #(SimpleGraph.cycleGraph n).edgeFinset = n := by
  have hsum := (SimpleGraph.cycleGraph n).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin n, (SimpleGraph.cycleGraph n).degree v = 2 * n := by
    rw [Finset.sum_congr rfl fun v _ ↦ cycleGraph_degree_eq_two hn v]
    simp [mul_comm]
  omega

/-- Exact arc count of every valid exit arc set on an orientation of `SimpleGraph.cycleGraph n`
(`3 ≤ n`). -/
theorem cycleGraph_exit_arcCount {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.cycleGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n))) {P : Digraph (Fin n)}
    (hP : IsValidExitArcSet D ι P) :
    P.arcCount = n - 1 := by
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let v₁ := ι.symm ⟨0, hcard⟩
  have h0 := deg_le_two_exit_arcCount (fun v ↦ (cycleGraph_degree_eq_two hn v).le) hD ι hcard
    (by rw [cycleGraph_degree_eq_two hn v₁]; omega) hP
  rw [h0, cycleGraph_card_edgeFinset hn, cycleGraph_degree_eq_two hn v₁]

/-- Exact residual population of every valid strategy on an orientation of
`SimpleGraph.cycleGraph n` (`3 ≤ n`), independent of orientation, indexing, and strategy. -/
theorem cycleGraph_exit_residualPop {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.cycleGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat) :
    residualPop D ι strat = n * (n + 1) / 2 - 2 * (n - 1) := by
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let v₁ := ι.symm ⟨0, hcard⟩
  have h0 := deg_le_two_exit_residualPop (fun v ↦ (cycleGraph_degree_eq_two hn v).le) hD ι hcard
    (by rw [cycleGraph_degree_eq_two hn v₁]; omega) hstrat
  rw [cycleGraph_card_edgeFinset hn, cycleGraph_degree_eq_two hn v₁] at h0
  rw [Fintype.card_fin] at h0
  exact h0

/-- Exact oriented grog number of any orientation and indexing of `SimpleGraph.cycleGraph n`
(`3 ≤ n`), derived via `orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph`. -/
theorem cycleGraph_orientedGrogNumber {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.cycleGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n))) :
    orientedGrogNumber D ι = n * (n + 1) / 2 - 2 * (n - 1) := by
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let v₁ := ι.symm ⟨0, hcard⟩
  have h0 := deg_le_two_orientedGrogNumber (fun v ↦ (cycleGraph_degree_eq_two hn v).le) hD ι hcard
    (by rw [cycleGraph_degree_eq_two hn v₁]; omega)
  rw [cycleGraph_card_edgeFinset hn, cycleGraph_degree_eq_two hn v₁] at h0
  rw [Fintype.card_fin] at h0
  exact h0

/-- Closed formula for the grog number of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem grogNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    grogNumber (SimpleGraph.cycleGraph n) = n * (n + 1) / 2 - 2 * (n - 1) := by
  rw [grogNumber_def]
  obtain ⟨D₀, hD₀⟩ := (SimpleGraph.cycleGraph n).exists_isOrientationOf
  let ι₀ : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hmem : n * (n + 1) / 2 - 2 * (n - 1) ∈
      {g : ℕ | ∃ (D : Digraph (Fin n)) (ι : Fin n ≃ Fin (Fintype.card (Fin n))),
        D.IsOrientationOf (SimpleGraph.cycleGraph n) ∧ orientedGrogNumber D ι = g} :=
    ⟨D₀, ι₀, hD₀, cycleGraph_orientedGrogNumber hn hD₀ ι₀⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro g ⟨D, ι, hD, rfl⟩
  exact (cycleGraph_orientedGrogNumber hn hD ι).ge

/-- **Extension formula for cycles**: extending any oriented cycle `C_n` (`3 ≤ n`) to `C_{n+1}`
increases the residual population unconditionally by `n - 1`. -/
theorem cycle_extension_residualPop {n : ℕ} (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf (SimpleGraph.cycleGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat : List (Fin n × Finset (Fin n))} (hstrat : IsValidStrategy D ι strat)
    {D' : Digraph (Fin (n + 1))} (hD' : D'.IsOrientationOf (SimpleGraph.cycleGraph (n + 1)))
    (ι' : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    {strat' : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hstrat' : IsValidStrategy D' ι' strat') :
    residualPop D' ι' strat' = residualPop D ι strat + (n - 1) := by
  rw [cycleGraph_exit_residualPop (by omega) hD' ι' hstrat',
    cycleGraph_exit_residualPop hn hD ι hstrat, tri_succ_sub_tri]
  have htri_le := two_mul_pred_le_tri (n := n) (by omega)
  omega

/-- Disproof of the unrestricted `- 2` path-to-cycle closing formula: for `n = 3` and `ι = id`,
closing an oriented `P_3` into an oriented `C_3` leaves `residualPop = 2 ≠ 2 - 2` for every valid
strategy `strat_C`. -/
theorem not_cycle_from_path_minus_two :
    ¬ ∀ (n : ℕ), 3 ≤ n → ∀ (D_P D_C : Digraph (Fin n))
      (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
      (strat_P : List (Fin n × Finset (Fin n))),
      D_P.IsOrientationOf (SimpleGraph.pathGraph n) →
      D_C.IsOrientationOf (SimpleGraph.cycleGraph n) →
      D_P ≤ D_C →
      IsValidStrategy D_P ι strat_P →
      ∃ strat_C : List (Fin n × Finset (Fin n)),
        IsValidStrategy D_C ι strat_C ∧
          residualPop D_C ι strat_C = residualPop D_P ι strat_P - 2 := by
  intro h
  let D_P : Digraph (Fin 3) := ⟨fun u v ↦ (SimpleGraph.pathGraph 3).Adj u v ∧ u < v⟩
  let D_C : Digraph (Fin 3) := ⟨fun u v ↦ (SimpleGraph.cycleGraph 3).Adj u v ∧ u < v⟩
  have hDP : D_P.IsOrientationOf (SimpleGraph.pathGraph 3) := by
    refine ⟨fun u v huv hvu ↦ lt_asymm huv.2 hvu.2, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D_P]
    exact ⟨fun ⟨_, hor⟩ ↦ hor.elim And.left fun h1 ↦ h1.1.symm,
      fun huv ↦ ⟨huv.ne, (lt_or_gt_of_ne huv.ne).elim
        (fun hlt ↦ .inl ⟨huv, hlt⟩) (fun hgt ↦ .inr ⟨huv.symm, hgt⟩)⟩⟩
  have hDC : D_C.IsOrientationOf (SimpleGraph.cycleGraph 3) := by
    refine ⟨fun u v huv hvu ↦ lt_asymm huv.2 hvu.2, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D_C]
    exact ⟨fun ⟨_, hor⟩ ↦ hor.elim And.left fun h1 ↦ h1.1.symm,
      fun huv ↦ ⟨huv.ne, (lt_or_gt_of_ne huv.ne).elim
        (fun hlt ↦ .inl ⟨huv, hlt⟩) (fun hgt ↦ .inr ⟨huv.symm, hgt⟩)⟩⟩
  have hle : D_P ≤ D_C := fun u v huv ↦ ⟨SimpleGraph.pathGraph_le_cycleGraph huv.1, huv.2⟩
  let ι : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  obtain ⟨strat_P, hstrat_P⟩ := exists_validStrategy D_P ι
  obtain ⟨strat_C, hstrat_C, heq⟩ :=
    h 3 (by omega) D_P D_C ι strat_P hDP hDC hle hstrat_P
  have hP_val := pathGraph_exit_residualPop (n := 3) (by omega) hDP ι hstrat_P
  have hC_val := cycleGraph_exit_residualPop (n := 3) (by omega) hDC ι hstrat_C
  have hv1 : isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
    left; simp [ι]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv1 h)] at hP_val
  omega

/-- **Sharp path-to-cycle closing dichotomy**: closing an oriented `P_n` (`3 ≤ n`) into an
oriented `C_n` with the same vertex indexing `ι` keeps the residual population unchanged when
`v_1` is an endpoint of `P_n`, and decreases it by `2` when `v_1` is internal. -/
theorem cycle_from_path_residualPop_repaired {n : ℕ} (hn : 3 ≤ n)
    {D_P D_C : Digraph (Fin n)}
    (hDP : D_P.IsOrientationOf (SimpleGraph.pathGraph n))
    (hDC : D_C.IsOrientationOf (SimpleGraph.cycleGraph n))
    (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
    {strat_P strat_C : List (Fin n × Finset (Fin n))}
    (hP : IsValidStrategy D_P ι strat_P) (hC : IsValidStrategy D_C ι strat_C) :
    residualPop D_C ι strat_C =
      if isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩)
      then residualPop D_P ι strat_P
      else residualPop D_P ι strat_P - 2 := by
  rw [cycleGraph_exit_residualPop hn hDC ι hC, pathGraph_exit_residualPop hn hDP ι hP]
  have htri_le := two_mul_pred_le_tri (n := n) (by omega)
  split_ifs <;> omega

end Cycles

end

end Papers.arxiv_1502_01824
