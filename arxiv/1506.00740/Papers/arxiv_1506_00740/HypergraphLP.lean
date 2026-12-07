module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Gabrys, Han Mao Kiah, Olgica
   Milenkovic, "Asymmetric Lee Distance Codes for DNA-Based Storage", arXiv:1506.00740 (v5),
   https://arxiv.org/abs/1506.00740. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1506_00740.BallVolumes
public import PaperLib.Combinatorics.Hypergraph.FractionalPacking
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Lee Distance Hypergraph and Linear-Programming Upper Bounds

This module formalizes Section 3 of Gabrys–Kiah–Milenkovic (`arXiv:1506.00740v5`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **ALD ball hypergraph (`aldHypergraph`, `aldConfusionMatrix`)**: the hypergraph
   `ℋ_{(r, λ), n}` on `𝔽_2^n × 𝔽_2^n` whose hyperedges are radius-`r` ALD balls, and its
   fractional transversal LP (Eq. (5)).
2. **Matching–transversal bound (Lemma 5)**: a counterexample showing the paper's claimed
   equality `A_λ(n, 2r + 1) = ν(ℋ_{(r, λ), n})` fails already at `n = r = λ = 1`
   (`lem_kk_eq_counterexample`), together with the valid sharp repair
   `A_λ(n, 2r + 1) ≤ ν(ℋ_{(r, λ), n}) ≤ τ*(ℋ_{(r, λ), n})`.
3. **Confusion-digraph automorphism reduction (Theorem 6)**: `IsConfusionAut`,
   `aldConfusionAutSubgroup`, orbit quotient matrix `aldOrbitMatrix`, exact LP invariance
   `th_kkbound_eq`, attainment, and code-size bound `aldMaxSize_le_of_orbitWeight`.
4. **ALD symmetry subgroup and weight-class LP (Eqs. (6)–(7))**: `aldSymmEquiv`,
   `aldSymmGroup`, orbit identification with Hamming weight `Fin (n + 1)` via `aldSymmOrbitEquiv`,
   orbit cardinalities `2 ^ n * n.choose k`, and `eq_constraint_bound`.
5. **Explicit upper bounds**: the ball-monotonicity bound `th_naivew` (Theorem 7), exact
   unit-radius fractional optimum `prop_optimal1_tauStar` and `prop_optimal1` (Proposition 8),
   and the Class-1 sphere-packing bound `prop_simple` (Proposition 9).

## Main declarations

* `Papers.arxiv_1506_00740.aldHypergraph`, `Papers.arxiv_1506_00740.aldConfusionMatrix`.
* `Papers.arxiv_1506_00740.lem_kk_eq_counterexample`,
  `Papers.arxiv_1506_00740.aldMaxSize_le_matchingNum`,
  `Papers.arxiv_1506_00740.aldMaxSize_le_fracVertexCoverNum`.
* `Papers.arxiv_1506_00740.IsConfusionAut`,
  `Papers.arxiv_1506_00740.aldConfusionAutSubgroup`,
  `Papers.arxiv_1506_00740.orbitSet`, `Papers.arxiv_1506_00740.aldOrbitMatrix`,
  `Papers.arxiv_1506_00740.th_kkbound_eq`,
  `Papers.arxiv_1506_00740.aldMaxSize_le_of_orbitWeight`.
* `Papers.arxiv_1506_00740.aldSymmEquiv`, `Papers.arxiv_1506_00740.aldSymmGroup`,
  `Papers.arxiv_1506_00740.aldSymmOrbitEquiv`,
  `Papers.arxiv_1506_00740.eq_constraint_bound`.
* `Papers.arxiv_1506_00740.th_naivew`, `Papers.arxiv_1506_00740.prop_optimal1_tauStar`,
  `Papers.arxiv_1506_00740.prop_optimal1`, `Papers.arxiv_1506_00740.prop_simple`.

## Source correspondence

* `ALD-Olgica.tex` lines 612–803 (Section 3):
  - Lines 631–656 (Eq. (5)): `aldHypergraph`, `aldConfusionMatrix`,
    `isFracVertexCover_aldHypergraph_iff`.
  - Lines 637–639 (Lemma 5): `lem_kk_eq_counterexample`, `aldMaxSize_le_matchingNum`,
    `aldMaxSize_le_fracVertexCoverNum`.
  - Lines 658–680 (Theorem 6): `IsConfusionAut`, `aldConfusionAutSubgroup`, `orbitSet`,
    `aldOrbitMatrix`, `th_kkbound_eq`, `exists_orbitWeight_eq_fracVertexCoverNum`,
    `aldMaxSize_le_of_orbitWeight`.
  - Lines 684–725 (Eqs. (6)–(7)): `aldSymmEquiv`, `aldSymmGroup`,
    `aldSymmGroup_le_aldConfusionAutSubgroup`, `aldSymmOrbitEquiv`, `card_orbitSet_aldSymmGroup`,
    `eq_constraint_eq`, `eq_constraint_bound`.
  - Lines 746–769 (Theorem 7): `th_naivew`.
  - Lines 784–792 (Proposition 8): `prop_optimal1_tauStar`, `prop_optimal1`.
  - Lines 796–803 (Proposition 9): `prop_simple`.

## Formalization notes

* **Lemma 5 (`ALD-Olgica.tex` line 637)**: the paper states `A_λ(n, 2r + 1) = ν(ℋ_{(r, λ), n})`.
  The equality fails already at `n = 1, r = 1, λ = 1` (`lem_kk_eq_counterexample`), where the
  three disjoint radius-`1` balls `{(0; 0)}`, `{(1; 1)}`, and `{(0; 1), (1; 0)}` give
  `ν(ℋ_{(1, 1), 1}) = 3`, whereas `d_1((0; 0), (0; 1)) = 2 < 3` limits `A_1(1, 3)` to `2`.
  The valid bound `A_λ(n, 2r + 1) ≤ ν(ℋ_{(r, λ), n}) ≤ τ*(ℋ_{(r, λ), n})`
  (`aldMaxSize_le_matchingNum`, `aldMaxSize_le_fracVertexCoverNum`) suffices for every downstream
  LP bound.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators Matrix

section HypergraphDefinition

/-- The ALD ball hypergraph `ℋ_{(r, λ), n}` on `𝔽_2^n × 𝔽_2^n` whose hyperedges are the closed
radius-`r` ALD balls `ℬ_{(r, λ)}(x)`. -/
def aldHypergraph (n r lam : ℕ) : Hypergraph ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Hypergraph.ofFinsetFamily Finset.univ (Set.range fun x ↦ aldBall n r lam x)

theorem aldHypergraph_def (n r lam : ℕ) :
    aldHypergraph n r lam =
      Hypergraph.ofFinsetFamily Finset.univ (Set.range fun x ↦ aldBall n r lam x) := by rfl

@[simp]
theorem aldHypergraph_vertexSet (n r lam : ℕ) : (aldHypergraph n r lam).vertexSet = Set.univ := by
  rw [aldHypergraph_def, Hypergraph.ofFinsetFamily_vertexSet, Finset.coe_univ]

@[simp]
theorem mem_aldHypergraph_edgeSet_iff {n r lam : ℕ}
    {e : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    e ∈ (aldHypergraph n r lam).edgeSet ↔ ∃ x, (aldBall n r lam x : Set _) = e := by
  rw [aldHypergraph_def, Hypergraph.mem_ofFinsetFamily_edgeSet_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨aldBall n r lam x, ⟨x, rfl⟩, Finset.subset_univ _, hx⟩⟩
  rintro ⟨_, ⟨x, rfl⟩, -, rfl⟩
  exact ⟨x, rfl⟩

theorem coe_mem_aldHypergraph_edgeSet_iff {n r lam : ℕ}
    {E : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    (E : Set _) ∈ (aldHypergraph n r lam).edgeSet ↔ ∃ x, aldBall n r lam x = E := by
  rw [mem_aldHypergraph_edgeSet_iff]
  simp only [Finset.coe_inj]

theorem hasNonemptyEdges_aldHypergraph (n r lam : ℕ) :
    (aldHypergraph n r lam).HasNonemptyEdges := by
  rw [aldHypergraph_def]
  refine Hypergraph.hasNonemptyEdges_ofFinsetFamily ?_
  rintro _ ⟨x, rfl⟩
  exact aldBall_nonempty n r lam x

theorem sUnion_edgeSet_aldHypergraph (n r lam : ℕ) :
    ⋃₀ (aldHypergraph n r lam).edgeSet = (aldHypergraph n r lam).vertexSet := by
  rw [aldHypergraph_def]
  refine Hypergraph.sUnion_edgeSet_ofFinsetFamily_eq fun v _ ↦
    ⟨aldBall n r lam v, ⟨v, rfl⟩, Finset.subset_univ _, self_mem_aldBall n r lam v⟩

/-- Adjacency matrix `A_{(r, λ)}` of the ALD `r`-confusion digraph on `𝔽_2^n × 𝔽_2^n`, with
`(x, y)` entry `1` if `x ∈ ℬ_{(r, λ)}(y)` and `0` otherwise. -/
noncomputable def aldConfusionMatrix (n r lam : ℕ) :
    Matrix ((Fin n → ZMod 2) × (Fin n → ZMod 2))
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ℝ :=
  Matrix.of fun x y ↦ if x ∈ aldBall n r lam y then 1 else 0

theorem aldConfusionMatrix_def (n r lam : ℕ) :
    aldConfusionMatrix n r lam = Matrix.of fun x y ↦ if x ∈ aldBall n r lam y then 1 else 0 := by
  rfl

@[simp]
theorem aldConfusionMatrix_apply (n r lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldConfusionMatrix n r lam x y = if x ∈ aldBall n r lam y then 1 else 0 := by rfl

theorem aldConfusionMatrix_transpose_mulVec_apply (n r lam : ℕ)
    (w : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ((aldConfusionMatrix n r lam)ᵀ *ᵥ w) y = ∑ x ∈ aldBall n r lam y, w x := by
  rw [Matrix.mulVec, dotProduct]
  calc ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2), (aldConfusionMatrix n r lam)ᵀ y x * w x
      = ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          if x ∈ aldBall n r lam y then w x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.transpose_apply, aldConfusionMatrix_apply]
        split_ifs <;> simp
    _ = ∑ x ∈ aldBall n r lam y, w x := by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp

theorem isFracVertexCover_aldHypergraph_iff {n r lam : ℕ}
    {w : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} :
    (aldHypergraph n r lam).IsFracVertexCover w ↔
      (∀ x, 0 ≤ w x) ∧ ∀ x, 1 ≤ ∑ y ∈ aldBall n r lam x, w y := by
  classical
  rw [Hypergraph.isFracVertexCover_iff_sum_toFinset]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h e he ↦ ?_⟩
  · have hx : (aldBall n r lam x : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ∈
        (aldHypergraph n r lam).edgeSet := mem_aldHypergraph_edgeSet_iff.mpr ⟨x, rfl⟩
    have hfin : (Set.toFinite (aldBall n r lam x : Set _)).toFinset = aldBall n r lam x := by
      ext y; simp
    simpa only [hfin] using h (aldBall n r lam x : Set _) hx
  · obtain ⟨x, rfl⟩ := mem_aldHypergraph_edgeSet_iff.mp he
    have hfin : (Set.toFinite (aldBall n r lam x : Set _)).toFinset = aldBall n r lam x := by
      ext y; simp
    simpa only [hfin] using h x

theorem isFracVertexCover_aldHypergraph_iff_matrix {n r lam : ℕ}
    {w : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} :
    (aldHypergraph n r lam).IsFracVertexCover w ↔
      (∀ x, 0 ≤ w x) ∧ ∀ x, 1 ≤ ((aldConfusionMatrix n r lam)ᵀ *ᵥ w) x := by
  rw [isFracVertexCover_aldHypergraph_iff]
  simp_rw [aldConfusionMatrix_transpose_mulVec_apply]

end HypergraphDefinition

section LemmaKK

private def pairFin1 (a b : ZMod 2) : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) :=
  (fun _ ↦ a, fun _ ↦ b)

private lemma pairFin1_inj (a b c d : ZMod 2) :
    pairFin1 a b = pairFin1 c d ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨congrArg (fun p ↦ p.1 0) h, congrArg (fun p ↦ p.2 0) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

private lemma zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide

private lemma pairFin1_cases (x : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :
    x = pairFin1 0 0 ∨ x = pairFin1 1 1 ∨ x = pairFin1 0 1 ∨ x = pairFin1 1 0 := by
  have hx : x = pairFin1 (x.1 0) (x.2 0) :=
    Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)
  rw [hx]
  rcases zmod2_cases (x.1 0) with h1 | h1 <;> rcases zmod2_cases (x.2 0) with h2 | h2 <;>
    simp [h1, h2]

private lemma aldDist_pairFin1_eval (a b c d : ZMod 2) :
    aldDist 1 (pairFin1 a b) (pairFin1 c d) =
      if a = c ∧ b = d then 0 else
        if a ≠ b ∧ c ≠ d then 1 else if a = b ∧ c = d then 4 else 2 := by
  simp [aldDist_def, pairFin1, aldCoord_eq_ite, Prod.ext_iff]

/-- At `n = 1, λ = 1, d = 3`, the maximum ALD code size equals `2`. -/
theorem aldMaxSize_one_one_three : aldMaxSize 1 1 3 = 2 := by
  refine le_antisymm ?_ (two_le_aldMaxSize_of_le_four_mul (by decide) Nat.zero_lt_one)
  rw [aldMaxSize_le_iff]
  intro C hC
  rw [isALDCode_iff] at hC
  have hbound : ∀ (a b : ZMod 2) (ha : a ≠ b) (y : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)),
      aldDist 1 (pairFin1 a b) y ≤ 2 := fun a b ha y ↦ by
    rcases pairFin1_cases y with rfl | rfl | rfl | rfl <;>
      simp [aldDist_pairFin1_eval, ha] <;> split_ifs <;> omega
  by_cases h01 : pairFin1 0 1 ∈ C
  · have hsub : C ⊆ {pairFin1 0 1} := fun y hy ↦ Finset.mem_singleton.mpr <| by
      by_contra hne
      have hd := hC _ h01 y hy (Ne.symm hne)
      have hle := hbound 0 1 (by decide) y
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases h10 : pairFin1 1 0 ∈ C
    · have hsub : C ⊆ {pairFin1 1 0} := fun y hy ↦ Finset.mem_singleton.mpr <| by
        by_contra hne
        have hd := hC _ h10 y hy (Ne.symm hne)
        have hle := hbound 1 0 (by decide) y
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : C ⊆ {pairFin1 0 0, pairFin1 1 1} := fun y hy ↦ by
        rcases pairFin1_cases y with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hy h01
        · exact absurd hy h10
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma aldBall_pairFin1 (a b : ZMod 2) :
    aldBall 1 1 1 (pairFin1 a b) =
      if a = b then {pairFin1 a b} else {pairFin1 0 1, pairFin1 1 0} := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext y
  rw [mem_aldBall]
  rcases pairFin1_cases y with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [aldDist_pairFin1_eval, pairFin1_inj, h01, h01.symm]

/-- At `n = 1, r = 1, λ = 1`, the hypergraph `aldHypergraph 1 1 1` has matching number `3`. -/
theorem matchingNum_aldHypergraph_one_one_one : (aldHypergraph 1 1 1).matchingNum = 3 := by
  let V1 := (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)
  let b00 : Finset V1 := aldBall 1 1 1 (pairFin1 0 0)
  let b11 : Finset V1 := aldBall 1 1 1 (pairFin1 1 1)
  let b01 : Finset V1 := aldBall 1 1 1 (pairFin1 0 1)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hb00 : b00 = {pairFin1 0 0} := by simp [b00, aldBall_pairFin1]
  have hb11 : b11 = {pairFin1 1 1} := by simp [b11, aldBall_pairFin1]
  have hb01 : b01 = {pairFin1 0 1, pairFin1 1 0} := by simp [b01, aldBall_pairFin1, h01]
  have hb10 : aldBall 1 1 1 (pairFin1 1 0) = b01 := by
    simp [b01, aldBall_pairFin1, h01, h01.symm]
  have hE : (aldHypergraph 1 1 1).edgeSet ⊆
      {(b00 : Set V1), (b11 : Set V1), (b01 : Set V1)} := by
    intro e he
    obtain ⟨x, rfl⟩ := mem_aldHypergraph_edgeSet_iff.mp he
    rcases pairFin1_cases x with rfl | rfl | rfl | rfl <;> simp [b00, b11, b01, hb10]
  have hd01 : Disjoint (b00 : Set V1) (b11 : Set V1) := by
    rw [hb00, hb11, Finset.disjoint_coe]; simp [pairFin1_inj, h01]
  have hd02 : Disjoint (b00 : Set V1) (b01 : Set V1) := by
    rw [hb00, hb01, Finset.disjoint_coe]; simp [pairFin1_inj, h01]
  have hd12 : Disjoint (b11 : Set V1) (b01 : Set V1) := by
    rw [hb11, hb01, Finset.disjoint_coe]; simp [pairFin1_inj, h01.symm]
  have hne01 : b00 ≠ b11 := fun h ↦
    Set.disjoint_left.mp hd01 (by simp [hb00] : pairFin1 0 0 ∈ (b00 : Set V1))
      (by rw [← h, hb00]; simp)
  have hne02 : b00 ≠ b01 := fun h ↦
    Set.disjoint_left.mp hd02 (by simp [hb00] : pairFin1 0 0 ∈ (b00 : Set V1))
      (by rw [← h, hb00]; simp)
  have hne12 : b11 ≠ b01 := fun h ↦
    Set.disjoint_left.mp hd12 (by simp [hb11] : pairFin1 1 1 ∈ (b11 : Set V1))
      (by rw [← h, hb11]; simp)
  refine le_antisymm ?_ ?_
  · rw [Hypergraph.matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    calc M.encard
        ≤ ({(b00 : Set V1), (b11 : Set V1), (b01 : Set V1)} : Set (Set V1)).encard :=
          Set.encard_le_encard (hM.1.trans hE)
      _ ≤ ({(b11 : Set V1), (b01 : Set V1)} : Set (Set V1)).encard + 1 :=
          Set.encard_insert_le _ _
      _ ≤ ({(b01 : Set V1)} : Set (Set V1)).encard + 1 + 1 := by
          gcongr; exact Set.encard_insert_le _ _
      _ = 3 := by rw [Set.encard_singleton]; rfl
  · have hM : (aldHypergraph 1 1 1).IsMatching
        {(b00 : Set V1), (b11 : Set V1), (b01 : Set V1)} := by
      refine ⟨fun e he ↦ ?_, ?_⟩
      · rcases he with rfl | rfl | rfl <;> exact mem_aldHypergraph_edgeSet_iff.mpr ⟨_, rfl⟩
      · rw [Set.pairwise_insert_of_symm]
        refine ⟨?_, fun f hf _ ↦ ?_⟩
        · rw [Set.pairwise_insert_of_symm]
          exact ⟨Set.pairwise_singleton _ _, fun f hf _ ↦ by
            rw [Set.mem_singleton_iff] at hf; subst hf; exact hd12⟩
        · rcases hf with rfl | rfl <;> [exact hd01; exact hd02]
    have hcard : ({(b00 : Set V1), (b11 : Set V1), (b01 : Set V1)} : Set (Set V1)).encard =
        3 := by
      rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
      · rfl
      · simp [hne12]
      · simp [hne01, hne02]
    exact hcard ▸ hM.encard_le_matchingNum

/-- Counterexample to the literal equality in Lemma 5: `A_1(1, 3) < ν(ℋ_{(1, 1), 1})`. -/
theorem lem_kk_eq_counterexample :
    (aldMaxSize 1 1 3 : ℕ∞) < (aldHypergraph 1 1 1).matchingNum := by
  rw [aldMaxSize_one_one_three, matchingNum_aldHypergraph_one_one_one]
  decide

private lemma code_ball_matching {n r lam : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : IsALDCode lam (2 * r + 1) C) :
    let f : (Fin n → ZMod 2) × (Fin n → ZMod 2) →
        Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := fun x ↦ (aldBall n r lam x : Set _)
    let M := f '' (C : Set _)
    (aldHypergraph n r lam).IsMatching M ∧ M.encard = C.card ∧ M.ncard = C.card := by
  intro f M
  have hinj : Set.InjOn f (C : Set _) := by
    intro x hx y hy hxy
    by_contra hne
    have hd := (isALDCode_iff.mp hC) x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
    have hx_mem : x ∈ aldBall n r lam y := by
      have : x ∈ f x := self_mem_aldBall n r lam x
      rw [hxy] at this
      exact Finset.mem_coe.mp this
    rw [mem_aldBall, aldDist_comm] at hx_mem
    omega
  have hM : (aldHypergraph n r lam).IsMatching M := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact mem_aldHypergraph_edgeSet_iff.mpr ⟨x, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
      have hd := (isALDCode_iff.mp hC) x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Finset.mem_coe, mem_aldBall] at hzx hzy
      have htri := aldDist_triangle lam x z y
      rw [aldDist_comm lam z y] at htri
      omega
  have henc : M.encard = C.card := by
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  refine ⟨hM, henc, ?_⟩
  rw [Set.ncard_def, henc, ENat.toNat_natCast]

/-- Sharp repair of Lemma 5: `A_λ(n, 2r + 1) ≤ ν(ℋ_{(r, λ), n})`. -/
theorem aldMaxSize_le_matchingNum (lam n r : ℕ) :
    (aldMaxSize lam n (2 * r + 1) : ℕ∞) ≤ (aldHypergraph n r lam).matchingNum := by
  obtain ⟨C, hC, hcard⟩ := exists_isALDCode_card_eq_aldMaxSize lam n (2 * r + 1)
  obtain ⟨hM, hencard, -⟩ := code_ball_matching hC
  rw [← hcard, ← hencard]
  exact hM.encard_le_matchingNum

/-- Sharp fractional repair of Lemma 5: `A_λ(n, 2r + 1) ≤ τ*(ℋ_{(r, λ), n})`. -/
theorem aldMaxSize_le_fracVertexCoverNum (lam n r : ℕ) :
    (aldMaxSize lam n (2 * r + 1) : ℝ) ≤ (aldHypergraph n r lam).fracVertexCoverNum := by
  obtain ⟨C, hC, hcard⟩ := exists_isALDCode_card_eq_aldMaxSize lam n (2 * r + 1)
  obtain ⟨hM, -, hncard⟩ := code_ball_matching hC
  have hne := hasNonemptyEdges_aldHypergraph n r lam
  rw [← hcard, ← hncard, ← Hypergraph.fracMatchingNum_eq_fracVertexCoverNum hne]
  exact hM.ncard_le_fracMatchingNum hne

end LemmaKK

section ConfusionAutomorphisms

/-- A permutation of `𝔽_2^n × 𝔽_2^n` is an automorphism of the ALD `r`-confusion digraph
`𝒢_{(r, λ)}` if it preserves membership in closed radius-`r` ALD balls. -/
def IsConfusionAut (n r lam : ℕ)
    (π : Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Prop :=
  ∀ x y, π y ∈ aldBall n r lam (π x) ↔ y ∈ aldBall n r lam x

theorem isConfusionAut_def (n r lam : ℕ)
    (π : Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    IsConfusionAut n r lam π ↔
      ∀ x y, π y ∈ aldBall n r lam (π x) ↔ y ∈ aldBall n r lam x := by rfl

@[simp]
theorem isConfusionAut_iff {n r lam : ℕ}
    {π : Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    IsConfusionAut n r lam π ↔
      ∀ x y, π y ∈ aldBall n r lam (π x) ↔ y ∈ aldBall n r lam x := by rfl

/-- Automorphism subgroup `Aut(𝒢_{(r, λ)})` of the ALD `r`-confusion digraph. -/
def aldConfusionAutSubgroup (n r lam : ℕ) :
    Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))) where
  carrier := { π | IsConfusionAut n r lam π }
  one_mem' _ _ := Iff.rfl
  mul_mem' h₁ h₂ x y := (h₁ _ _).trans (h₂ x y)
  inv_mem' {π} h x y := by
    have hxy := h (π⁻¹ x) (π⁻¹ y)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hxy ⊢
    exact hxy.symm

@[simp]
theorem mem_aldConfusionAutSubgroup_iff {n r lam : ℕ}
    {π : Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    π ∈ aldConfusionAutSubgroup n r lam ↔ IsConfusionAut n r lam π := by rfl

/-- The finite vertex subset `V_{H, i}` corresponding to an orbit `i` of `H ≤ Sym(V)`. -/
noncomputable def orbitSet {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) (i : MulAction.orbitRel.Quotient H V) : Finset V :=
  @Finset.filter V (fun x ↦ Quotient.mk (MulAction.orbitRel H V) x = i)
    (Classical.decPred _) Finset.univ

theorem orbitSet_def {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) (i : MulAction.orbitRel.Quotient H V) :
    orbitSet H i = @Finset.filter V (fun x ↦ Quotient.mk (MulAction.orbitRel H V) x = i)
      (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_orbitSet_iff {V : Type*} [Fintype V]
    {H : Subgroup (Equiv.Perm V)} {i : MulAction.orbitRel.Quotient H V} {x : V} :
    x ∈ orbitSet H i ↔ Quotient.mk (MulAction.orbitRel H V) x = i := by
  rw [orbitSet_def]; simp [@Finset.mem_filter _ _ (Classical.decPred _)]

theorem orbitSet_nonempty {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) (i : MulAction.orbitRel.Quotient H V) :
    (orbitSet H i).Nonempty :=
  Quotient.inductionOn' i fun x ↦ ⟨x, mem_orbitSet_iff.mpr rfl⟩

theorem orbitSet_card_pos {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) (i : MulAction.orbitRel.Quotient H V) :
    0 < (orbitSet H i).card :=
  Finset.card_pos.mpr (orbitSet_nonempty H i)

theorem mem_orbitSet_perm_iff {V : Type*} [Fintype V]
    {H : Subgroup (Equiv.Perm V)} {π : Equiv.Perm V} (hπ : π ∈ H)
    {i : MulAction.orbitRel.Quotient H V} {x : V} :
    π x ∈ orbitSet H i ↔ x ∈ orbitSet H i := by
  simp only [mem_orbitSet_iff]
  have hsmul : Quotient.mk (MulAction.orbitRel H V) (π x) =
      Quotient.mk (MulAction.orbitRel H V) x := Quotient.sound ⟨⟨π, hπ⟩, rfl⟩
  rw [hsmul]

theorem exists_perm_eq_of_mem_orbitSet {V : Type*} [Fintype V]
    {H : Subgroup (Equiv.Perm V)} {i : MulAction.orbitRel.Quotient H V} {x y : V}
    (hx : x ∈ orbitSet H i) (hy : y ∈ orbitSet H i) :
    ∃ π ∈ H, π x = y := by
  rw [mem_orbitSet_iff] at hx hy
  obtain ⟨⟨π, hπ⟩, hpx⟩ := Quotient.exact (hy.trans hx.symm)
  exact ⟨π, hπ, hpx⟩

theorem sum_orbitSet_eq_sum_univ {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) [Fintype (MulAction.orbitRel.Quotient H V)] (f : V → ℝ) :
    ∑ i : MulAction.orbitRel.Quotient H V, ∑ x ∈ orbitSet H i, f x = ∑ x : V, f x := by
  classical
  calc ∑ i : MulAction.orbitRel.Quotient H V, ∑ x ∈ orbitSet H i, f x
      = ∑ i : MulAction.orbitRel.Quotient H V,
          ∑ x ∈ Finset.univ.filter (fun x ↦ Quotient.mk (MulAction.orbitRel H V) x = i), f x :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; ext x; simp
    _ = ∑ x : V, f x := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

/-- Orbit-reduced confusion matrix `A_{H, (r, λ)}` indexed by orbits of `H`. -/
noncomputable def aldOrbitMatrix (n r lam : ℕ)
    (H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))) :
    Matrix (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
      (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ℝ :=
  Matrix.of fun i j ↦
    (((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card : ℝ) /
      ((orbitSet H j).card : ℝ)

theorem aldOrbitMatrix_def (n r lam : ℕ)
    (H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))) :
    aldOrbitMatrix n r lam H = Matrix.of fun i j ↦
      (((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card : ℝ) /
        ((orbitSet H j).card : ℝ) := by rfl

@[simp]
theorem aldOrbitMatrix_apply (n r lam : ℕ)
    (H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    (i j : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    aldOrbitMatrix n r lam H i j =
      (((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card : ℝ) /
        ((orbitSet H j).card : ℝ) := by rfl

private lemma card_orbit_ball_fiber_left {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    (i j : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    {x₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx₀ : x₀ ∈ orbitSet H j) :
    ((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card =
      (orbitSet H j).card * ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card := by
  have hfiber : ∀ x ∈ orbitSet H j,
      ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x).card =
        ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := exists_perm_eq_of_mem_orbitSet hx₀ hx
    have hπ_aut : IsConfusionAut n r lam π := mem_aldConfusionAutSubgroup_iff.mp (hH hπ)
    refine Finset.card_bij (fun y _ ↦ π⁻¹ y) ?_ (fun _ _ _ _ h ↦ π⁻¹.injective h) ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨(mem_orbitSet_perm_iff (H.inv_mem hπ)).mpr hy.1, ?_⟩
      have hmem := (hπ_aut x₀ (π⁻¹ y)).mp
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hmem ⊢
      exact hmem hy.2
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨π y, Finset.mem_filter.mpr ⟨(mem_orbitSet_perm_iff hπ).mpr hy.1,
        (hπ_aut x₀ y).mpr hy.2⟩, ?_⟩
      simp [Equiv.Perm.inv_def]
  calc ((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card
      = ∑ x ∈ orbitSet H j, ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_product]
    _ = ∑ _ ∈ orbitSet H j, ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card :=
        Finset.sum_congr rfl hfiber
    _ = (orbitSet H j).card * ((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma card_orbit_ball_fiber_right {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    (i j : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    {y₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hy₀ : y₀ ∈ orbitSet H i) :
    ((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card =
      (orbitSet H i).card * ((orbitSet H j).filter fun x ↦ y₀ ∈ aldBall n r lam x).card := by
  have hfiber : ∀ y ∈ orbitSet H i,
      ((orbitSet H j).filter fun x ↦ y ∈ aldBall n r lam x).card =
        ((orbitSet H j).filter fun x ↦ y₀ ∈ aldBall n r lam x).card := by
    intro y hy
    obtain ⟨π, hπ, rfl⟩ := exists_perm_eq_of_mem_orbitSet hy₀ hy
    have hπ_aut : IsConfusionAut n r lam π := mem_aldConfusionAutSubgroup_iff.mp (hH hπ)
    refine Finset.card_bij (fun x _ ↦ π⁻¹ x) ?_ (fun _ _ _ _ h ↦ π⁻¹.injective h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨(mem_orbitSet_perm_iff (H.inv_mem hπ)).mpr hx.1, ?_⟩
      have hmem := (hπ_aut (π⁻¹ x) y₀).mp
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hmem ⊢
      exact hmem hx.2
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨π x, Finset.mem_filter.mpr ⟨(mem_orbitSet_perm_iff hπ).mpr hx.1,
        (hπ_aut x y₀).mpr hx.2⟩, ?_⟩
      simp [Equiv.Perm.inv_def]
  calc ((orbitSet H j ×ˢ orbitSet H i).filter fun p ↦ p.2 ∈ aldBall n r lam p.1).card
      = ∑ y ∈ orbitSet H i, ((orbitSet H j).filter fun x ↦ y ∈ aldBall n r lam x).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_product_right]
    _ = ∑ _ ∈ orbitSet H i, ((orbitSet H j).filter fun x ↦ y₀ ∈ aldBall n r lam x).card :=
        Finset.sum_congr rfl hfiber
    _ = (orbitSet H i).card * ((orbitSet H j).filter fun x ↦ y₀ ∈ aldBall n r lam x).card := by
        rw [Finset.sum_const, smul_eq_mul]

theorem aldOrbitMatrix_apply_eq_of_mem_orbitSet {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    {i j : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    {x₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx₀ : x₀ ∈ orbitSet H j) :
    aldOrbitMatrix n r lam H i j =
      (((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card : ℝ) := by
  rw [aldOrbitMatrix_apply, card_orbit_ball_fiber_left hH i j hx₀, Nat.cast_mul]
  have hpos : ((orbitSet H j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitSet_card_pos H j).ne'
  field_simp [hpos]

theorem aldOrbitMatrix_transpose_mulVec_eq {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    (w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ)
    {j : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    {x₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx₀ : x₀ ∈ orbitSet H j) :
    ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j =
      ∑ y ∈ aldBall n r lam x₀, w (Quotient.mk (MulAction.orbitRel H _) y) := by
  rw [Matrix.mulVec, dotProduct]
  calc ∑ i : MulAction.orbitRel.Quotient H _, (aldOrbitMatrix n r lam H)ᵀ j i * w i
      = ∑ i : MulAction.orbitRel.Quotient H _,
          (((orbitSet H i).filter fun y ↦ y ∈ aldBall n r lam x₀).card : ℝ) * w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply, aldOrbitMatrix_apply_eq_of_mem_orbitSet hH hx₀]
    _ = ∑ i : MulAction.orbitRel.Quotient H _,
          ∑ y ∈ orbitSet H i,
            if y ∈ aldBall n r lam x₀ then w (Quotient.mk (MulAction.orbitRel H _) y) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [mem_orbitSet_iff.mp hy]
        split_ifs <;> simp
    _ = ∑ y : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          if y ∈ aldBall n r lam x₀ then w (Quotient.mk (MulAction.orbitRel H _) y) else 0 :=
        sum_orbitSet_eq_sum_univ H _
    _ = ∑ y ∈ aldBall n r lam x₀, w (Quotient.mk (MulAction.orbitRel H _) y) := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp

private lemma orbit_lift_isFracVertexCover {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    {w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) :
    let u : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ :=
      fun x ↦ w (Quotient.mk (MulAction.orbitRel H _) x)
    (aldHypergraph n r lam).IsFracVertexCover u ∧
      Hypergraph.fracVertexCoverCost u = ∑ i, ((orbitSet H i).card : ℝ) * w i := by
  intro u
  refine ⟨isFracVertexCover_aldHypergraph_iff.mpr ⟨fun x ↦ hw0 _, fun x ↦ ?_⟩, ?_⟩
  · rw [← aldOrbitMatrix_transpose_mulVec_eq hH w (mem_orbitSet_iff.mpr rfl)]
    exact hw1 _
  · rw [Hypergraph.fracVertexCoverCost_def, ← sum_orbitSet_eq_sum_univ H u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ x ∈ orbitSet H i, u x
        = ∑ _ ∈ orbitSet H i, w i := Finset.sum_congr rfl fun x hx ↦ by
          dsimp only [u]; rw [mem_orbitSet_iff.mp hx]
      _ = ((orbitSet H i).card : ℝ) * w i := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma orbit_average_feasible {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    {u : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hu : (aldHypergraph n r lam).IsFracVertexCover u) :
    ∃ w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) ∧
        ∑ i, ((orbitSet H i).card : ℝ) * w i = Hypergraph.fracVertexCoverCost u := by
  let w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ :=
    fun i ↦ (∑ y ∈ orbitSet H i, u y) / ((orbitSet H i).card : ℝ)
  obtain ⟨hu0, hu1⟩ := isFracVertexCover_aldHypergraph_iff.mp hu
  refine ⟨w, fun i ↦ div_nonneg (Finset.sum_nonneg fun y _ ↦ hu0 y) (Nat.cast_nonneg _),
    fun j ↦ ?_, ?_⟩
  · have hVj_pos : (0 : ℝ) < ((orbitSet H j).card : ℝ) :=
      Nat.cast_pos.mpr (orbitSet_card_pos H j)
    have hsum_ge : ((orbitSet H j).card : ℝ) ≤
        ∑ x ∈ orbitSet H j, ∑ y ∈ aldBall n r lam x, u y := by
      calc ((orbitSet H j).card : ℝ) = ∑ _ ∈ orbitSet H j, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ orbitSet H j, ∑ y ∈ aldBall n r lam x, u y :=
            Finset.sum_le_sum fun x _ ↦ hu1 x
    have hsum_eq : ∑ x ∈ orbitSet H j, ∑ y ∈ aldBall n r lam x, u y =
        ((orbitSet H j).card : ℝ) * ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j := by
      calc ∑ x ∈ orbitSet H j, ∑ y ∈ aldBall n r lam x, u y
          = ∑ x ∈ orbitSet H j, ∑ y : (Fin n → ZMod 2) × (Fin n → ZMod 2),
              if y ∈ aldBall n r lam x then u y else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext y; simp
        _ = ∑ y : (Fin n → ZMod 2) × (Fin n → ZMod 2),
              u y * (((orbitSet H j).filter fun x ↦ y ∈ aldBall n r lam x).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ i : MulAction.orbitRel.Quotient H _, ∑ y ∈ orbitSet H i,
              u y * (((orbitSet H j).filter fun x ↦ y ∈ aldBall n r lam x).card : ℝ) :=
            (sum_orbitSet_eq_sum_univ H _).symm
        _ = ∑ i : MulAction.orbitRel.Quotient H _,
              (((orbitSet H j ×ˢ orbitSet H i).filter
                fun p ↦ p.2 ∈ aldBall n r lam p.1).card : ℝ) * w i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hVi_ne : ((orbitSet H i).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (orbitSet_card_pos H i).ne'
            calc ∑ y ∈ orbitSet H i,
                  u y * (((orbitSet H j).filter fun x ↦ y ∈ aldBall n r lam x).card : ℝ)
                = ∑ y ∈ orbitSet H i, u y * ((((orbitSet H j ×ˢ orbitSet H i).filter
                    fun p ↦ p.2 ∈ aldBall n r lam p.1).card : ℝ) /
                      ((orbitSet H i).card : ℝ)) :=
                  Finset.sum_congr rfl fun y hy ↦ by
                    rw [card_orbit_ball_fiber_right hH i j hy, Nat.cast_mul]; field_simp [hVi_ne]
              _ = _ := by rw [← Finset.sum_mul]; dsimp only [w]; ring
        _ = ((orbitSet H j).card : ℝ) * ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.transpose_apply, aldOrbitMatrix_apply]
            have hVj_ne : ((orbitSet H j).card : ℝ) ≠ 0 := hVj_pos.ne'
            field_simp [hVj_ne]
    rw [hsum_eq] at hsum_ge
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hsum_ge) hVj_pos
  · rw [Hypergraph.fracVertexCoverCost_def, ← sum_orbitSet_eq_sum_univ H u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : ((orbitSet H i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitSet_card_pos H i).ne'
    dsimp only [w]; field_simp [hpos]

/-- Theorem 6 (`ALD-Olgica.tex` lines 675–680): for any subgroup `H ≤ Aut(𝒢_{(r, λ)})`,
`τ*(ℋ_{(r, λ), n})` equals the optimum of the orbit-reduced LP on `A_{H, (r, λ)}`. -/
theorem th_kkbound_eq {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam) :
    (aldHypergraph n r lam).fracVertexCoverNum =
      sInf { c : ℝ | ∃ w :
          MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) ∧
          ∑ i, ((orbitSet H i).card : ℝ) * w i = c } := by
  obtain ⟨u₀, hu₀, hcost₀⟩ := Hypergraph.exists_isFracVertexCover_eq_fracVertexCoverNum
    (hasNonemptyEdges_aldHypergraph n r lam)
  obtain ⟨w₀, hw0₀, hw1₀, hwc₀⟩ := orbit_average_feasible hH hu₀
  have hbdd_orbit : BddBelow { c : ℝ |
      ∃ w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) ∧
          ∑ i, ((orbitSet H i).card : ℝ) * w i = c } :=
    ⟨0, fun _ ⟨w, hw0, _, hc⟩ ↦ hc ▸ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hw0 i)⟩
  have hbdd_cov : BddBelow { c : ℝ |
      ∃ u : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ,
        (aldHypergraph n r lam).IsFracVertexCover u ∧ Hypergraph.fracVertexCoverCost u = c } :=
    ⟨0, fun _ ⟨u, hu, hc⟩ ↦ hc ▸ hu.fracVertexCoverCost_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, w₀, hw0₀, hw1₀, hwc₀⟩ ?_
    rintro _ ⟨w, hw0, hw1, rfl⟩
    obtain ⟨hu, hcu⟩ := orbit_lift_isFracVertexCover hH hw0 hw1
    rw [Hypergraph.fracVertexCoverNum_def]
    exact (csInf_le hbdd_cov ⟨_, hu, rfl⟩).trans_eq hcu
  · rw [← hcost₀, ← hwc₀]
    exact csInf_le hbdd_orbit ⟨w₀, hw0₀, hw1₀, rfl⟩

/-- Attainment of `τ*(ℋ_{(r, λ), n})` in the orbit-reduced LP. -/
theorem exists_orbitWeight_eq_fracVertexCoverNum {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam) :
    ∃ w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) ∧
        ∑ i, ((orbitSet H i).card : ℝ) * w i = (aldHypergraph n r lam).fracVertexCoverNum := by
  obtain ⟨u, hu, hcost⟩ := Hypergraph.exists_isFracVertexCover_eq_fracVertexCoverNum
    (hasNonemptyEdges_aldHypergraph n r lam)
  obtain ⟨w, hw0, hw1, hwc⟩ := orbit_average_feasible hH hu
  exact ⟨w, hw0, hw1, hwc.trans hcost⟩

/-- Every feasible weight vector `w` for the orbit-reduced LP bounds `A_λ(n, 2r + 1)`. -/
theorem aldMaxSize_le_of_orbitWeight {n r lam : ℕ}
    {H : Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)))}
    [Fintype (MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (hH : H ≤ aldConfusionAutSubgroup n r lam)
    {w : MulAction.orbitRel.Quotient H ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ j, 1 ≤ ((aldOrbitMatrix n r lam H)ᵀ *ᵥ w) j) :
    (aldMaxSize lam n (2 * r + 1) : ℝ) ≤ ∑ i, ((orbitSet H i).card : ℝ) * w i := by
  obtain ⟨hu, hcu⟩ := orbit_lift_isFracVertexCover hH hw0 hw1
  have hbdd : BddBelow { c : ℝ |
      ∃ u : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ,
        (aldHypergraph n r lam).IsFracVertexCover u ∧ Hypergraph.fracVertexCoverCost u = c } :=
    ⟨0, fun _ ⟨u', hu', hc⟩ ↦ hc ▸ hu'.fracVertexCoverCost_nonneg⟩
  have htau : (aldHypergraph n r lam).fracVertexCoverNum ≤
      ∑ i, ((orbitSet H i).card : ℝ) * w i := by
    rw [Hypergraph.fracVertexCoverNum_def]
    exact (csInf_le hbdd ⟨_, hu, rfl⟩).trans_eq hcu
  exact (aldMaxSize_le_fracVertexCoverNum lam n r).trans htau

end ConfusionAutomorphisms

section SymmetrySubgroup

private lemma zmod2_add_self_cancel' (a b : ZMod 2) : a + b + b = a := by
  revert a b; decide

private lemma zmod2_add_cancel_left' (a b : ZMod 2) : a + (a + b) = b := by
  revert a b; decide

/-- Permutation `π_{σ, z}` of `𝔽_2^n × 𝔽_2^n` (Eq. (6)), permuting coordinates by `σ` and
simultaneously complementing bit pairs where `z_i = 1`. -/
def aldSymmEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2) :
    Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun := aldSymmApply σ z
  invFun := aldSymmApply σ.symm (fun i ↦ z (σ.symm i))
  left_inv x := Prod.ext
    (funext fun i ↦ by
      simp only [aldSymmApply_fst, Equiv.apply_symm_apply]; exact zmod2_add_self_cancel' _ _)
    (funext fun i ↦ by
      simp only [aldSymmApply_snd, Equiv.apply_symm_apply]; exact zmod2_add_self_cancel' _ _)
  right_inv y := Prod.ext
    (funext fun i ↦ by
      simp only [aldSymmApply_fst, Equiv.symm_apply_apply]; exact zmod2_add_self_cancel' _ _)
    (funext fun i ↦ by
      simp only [aldSymmApply_snd, Equiv.symm_apply_apply]; exact zmod2_add_self_cancel' _ _)

theorem aldSymmEquiv_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2) :
    (aldSymmEquiv σ z : _ → _) = aldSymmApply σ z := by rfl

@[simp]
theorem aldSymmEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldSymmEquiv σ z x = aldSymmApply σ z x := by rfl

@[simp]
theorem aldSymmEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldSymmEquiv σ z).symm x = aldSymmApply σ.symm (fun i ↦ z (σ.symm i)) x := by rfl

private lemma aldSymmEquiv_one (n : ℕ) : aldSymmEquiv (1 : Equiv.Perm (Fin n)) 0 = 1 := by
  ext x i <;> simp

private lemma aldSymmEquiv_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (z₁ z₂ : Fin n → ZMod 2) :
    aldSymmEquiv σ₁ z₁ * aldSymmEquiv σ₂ z₂ =
      aldSymmEquiv (σ₂ * σ₁) (fun i ↦ z₂ (σ₁ i) + z₁ i) := by
  ext x i <;> simp [Equiv.Perm.mul_apply, add_assoc]

private lemma aldSymmEquiv_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2) :
    (aldSymmEquiv σ z)⁻¹ = aldSymmEquiv σ⁻¹ (fun i ↦ z (σ⁻¹ i)) := by
  ext x i <;> rfl

/-- The ALD symmetry subgroup `H = { π_{σ, z} : σ ∈ S_n, z ∈ 𝔽_2^n }`. -/
def aldSymmGroup (n : ℕ) :
    Subgroup (Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))) where
  carrier := { π | ∃ (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2), π = aldSymmEquiv σ z }
  one_mem' := ⟨1, 0, (aldSymmEquiv_one n).symm⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, z₁, rfl⟩ ⟨σ₂, z₂, rfl⟩
    exact ⟨σ₂ * σ₁, fun i ↦ z₂ (σ₁ i) + z₁ i, aldSymmEquiv_mul σ₁ σ₂ z₁ z₂⟩
  inv_mem' := by
    rintro _ ⟨σ, z, rfl⟩
    exact ⟨σ⁻¹, fun i ↦ z (σ⁻¹ i), aldSymmEquiv_inv σ z⟩

@[simp]
theorem mem_aldSymmGroup_iff {n : ℕ}
    {π : Equiv.Perm ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    π ∈ aldSymmGroup n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2), π = aldSymmEquiv σ z := by rfl

theorem aldSymmGroup_le_aldConfusionAutSubgroup (n r lam : ℕ) :
    aldSymmGroup n ≤ aldConfusionAutSubgroup n r lam := by
  rintro π hπ
  obtain ⟨σ, z, rfl⟩ := mem_aldSymmGroup_iff.mp hπ
  intro x y
  simp [mem_aldBall, aldDist_aldSymmApply]

theorem hammingDist_pair_le {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    hammingDist x.1 x.2 ≤ n := by
  rw [hammingDist]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

/-- Equivalence between orbits of `aldSymmGroup n` and Hamming weights `Fin (n + 1)`. -/
noncomputable def aldSymmOrbitEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient (aldSymmGroup n) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃
      Fin (n + 1) where
  toFun := Quotient.lift
      (fun x ↦ ⟨hammingDist x.1 x.2, Nat.lt_succ_of_le (hammingDist_pair_le x)⟩)
    fun x y h ↦ by
      obtain ⟨⟨π, hπ⟩, rfl⟩ := h
      obtain ⟨σ, z, rfl⟩ := mem_aldSymmGroup_iff.mp hπ
      ext; exact hammingDist_aldSymmApply σ z y
  invFun ℓ := Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) (canonPair n ℓ.1)
  left_inv q := by
    refine Quotient.inductionOn' q fun x ↦ ?_
    change Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _)
        (canonPair n (hammingDist x.1 x.2)) =
      Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) x
    apply Quotient.sound
    have hw : hammingDist x.1 x.2 =
        hammingDist (canonPair n (hammingDist x.1 x.2)).1
          (canonPair n (hammingDist x.1 x.2)).2 :=
      (hammingDist_canonPair (hammingDist_pair_le x)).symm
    obtain ⟨σ, z, hsz⟩ := exists_aldSymmApply_eq_of_hammingDist_eq hw
    exact ⟨⟨aldSymmEquiv σ z, mem_aldSymmGroup_iff.mpr ⟨σ, z, rfl⟩⟩, hsz⟩
  right_inv ℓ := by ext; exact hammingDist_canonPair (Nat.le_of_lt_succ ℓ.2)

@[simp]
theorem aldSymmOrbitEquiv_mk (n : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldSymmOrbitEquiv n (Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) x) : ℕ) =
      hammingDist x.1 x.2 := by
  dsimp [aldSymmOrbitEquiv]

@[simp]
theorem aldSymmOrbitEquiv_symm_apply (n : ℕ) (ℓ : Fin (n + 1)) :
    (aldSymmOrbitEquiv n).symm ℓ =
      Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) (canonPair n ℓ.1) := by
  dsimp [aldSymmOrbitEquiv]

private lemma zmod2_ne_iff_add_ne_zero (a b : ZMod 2) : a ≠ b ↔ a + b ≠ 0 := by
  revert a b; decide

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

/-- Number of pairs `(a, b) ∈ 𝔽_2^n × 𝔽_2^n` with `d_H(a, b) = k` equals `2^n * C(n, k)`. -/
theorem card_pair_hammingDist_eq (n k : ℕ) :
    (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      hammingDist x.1 x.2 = k).card = 2 ^ n * n.choose k := by
  let W : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun c ↦ (Finset.univ.filter fun i ↦ c i ≠ 0).card = k
  let S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    (Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ W
  have h1 : (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      hammingDist x.1 x.2 = k).card = S.card := by
    refine Finset.card_bij (fun x _ ↦ (x.1, fun i ↦ x.1 i + x.2 i)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hx.2, hammingDist]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (zmod2_ne_iff_add_ne_zero _ _).symm
    · intro x₁ _ x₂ _ h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      refine Prod.ext h1 (funext fun i ↦ ?_)
      have hi := congrFun h2 i
      dsimp only at hi; rw [h1] at hi; exact add_left_cancel hi
    · intro p hp
      obtain ⟨-, hpW⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_filter] at hpW
      refine ⟨(p.1, fun i ↦ p.1 i + p.2 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← hpW.2, hammingDist]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (by decide : ∀ u v : ZMod 2, u ≠ u + v ↔ v ≠ 0) _ _
      · exact Prod.ext rfl (funext fun i ↦ zmod2_add_cancel_left' (p.1 i) (p.2 i))
  have hW : W.card = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun c _ ↦ Finset.univ.filter fun i ↦ c i ≠ 0) ?_ ?_ ?_
    · intro c hc; rw [Finset.mem_filter] at hc
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.2⟩
    · intro c₁ _ c₂ _ h
      ext i
      by_cases h1 : c₁ i = 0
      · have hi1 : i ∉ Finset.univ.filter (fun i ↦ c₁ i ≠ 0) := by simp [h1]
        rw [h] at hi1; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi1
        exact h1.trans hi1.symm
      · have hi1 : i ∈ Finset.univ.filter (fun i ↦ c₁ i ≠ 0) := by simp [h1]
        rw [h] at hi1; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
        exact ((zmod2_ne_zero_iff_eq_one _).mp h1).trans
          ((zmod2_ne_zero_iff_eq_one _).mp hi1).symm
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      let c : Fin n → ZMod 2 := fun i ↦ if i ∈ A then 1 else 0
      have hsupp : Finset.univ.filter (fun i ↦ c i ≠ 0) = A := by
        ext i; simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        split_ifs with hi
        · exact iff_of_true (by decide) hi
        · exact iff_of_false (by simp) hi
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsupp, hA.2]⟩, hsupp⟩
  rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, hW, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_orbitSet_aldSymmGroup (n : ℕ) (ℓ : Fin (n + 1)) :
    (orbitSet (aldSymmGroup n) ((aldSymmOrbitEquiv n).symm ℓ)).card = 2 ^ n * n.choose ℓ.1 := by
  rw [← card_pair_hammingDist_eq n ℓ.1]
  congr 1; ext x
  simp only [mem_orbitSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h' := congrArg (fun q ↦ (aldSymmOrbitEquiv n q : ℕ)) h
    simpa only [aldSymmOrbitEquiv_mk, Equiv.apply_symm_apply] using h'
  · intro h
    apply (aldSymmOrbitEquiv n).injective
    ext
    simp [h, hammingDist_canonPair (Nat.le_of_lt_succ ℓ.2)]

theorem aldOrbitMatrix_aldSymmGroup_transpose_mulVec {n r lam : ℕ}
    [Fintype (MulAction.orbitRel.Quotient (aldSymmGroup n) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (w : Fin (n + 1) → ℝ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ((aldOrbitMatrix n r lam (aldSymmGroup n))ᵀ *ᵥ (w ∘ aldSymmOrbitEquiv n))
        (Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) x) =
      ∑ y ∈ aldBall n r lam x,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
  rw [aldOrbitMatrix_transpose_mulVec_eq (aldSymmGroup_le_aldConfusionAutSubgroup n r lam)
    (w ∘ aldSymmOrbitEquiv n) (mem_orbitSet_iff.mpr rfl)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1

private lemma sum_orbitSet_aldSymmGroup {n : ℕ}
    [Fintype (MulAction.orbitRel.Quotient (aldSymmGroup n) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))]
    (w : Fin (n + 1) → ℝ) :
    ∑ i, ((orbitSet (aldSymmGroup n) i).card : ℝ) * (w ∘ aldSymmOrbitEquiv n) i =
      (2 ^ n : ℝ) * ∑ ℓ : Fin (n + 1), (n.choose ℓ.1 : ℝ) * w ℓ := by
  rw [← Fintype.sum_equiv (aldSymmOrbitEquiv n).symm _
    (fun i ↦ ((orbitSet (aldSymmGroup n) i).card : ℝ) * (w ∘ aldSymmOrbitEquiv n) i)
    (fun _ ↦ rfl)]
  simp_rw [card_orbitSet_aldSymmGroup, Function.comp_apply, Equiv.apply_symm_apply,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  rw [← Finset.mul_sum]

/-- Weight-class LP formulation (Eq. (7), `ALD-Olgica.tex` lines 703–707). -/
theorem eq_constraint_eq (n r lam : ℕ) :
    (aldHypergraph n r lam).fracVertexCoverNum =
      sInf { c : ℝ | ∃ w : Fin (n + 1) → ℝ, (∀ ℓ, 0 ≤ w ℓ) ∧
        (∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          1 ≤ ∑ y ∈ aldBall n r lam x,
            w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩) ∧
        (2 ^ n : ℝ) * ∑ ℓ : Fin (n + 1), (n.choose ℓ.1 : ℝ) * w ℓ = c } := by
  let : Fintype (MulAction.orbitRel.Quotient (aldSymmGroup n)
      ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :=
    Fintype.ofEquiv (Fin (n + 1)) (aldSymmOrbitEquiv n).symm
  rw [th_kkbound_eq (aldSymmGroup_le_aldConfusionAutSubgroup n r lam)]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨w ∘ (aldSymmOrbitEquiv n).symm, fun ℓ ↦ hw0 _, fun x ↦ ?_, ?_⟩
    · have hx := hw1 (Quotient.mk (MulAction.orbitRel (aldSymmGroup n) _) x)
      have heq : (w ∘ (aldSymmOrbitEquiv n).symm) ∘ aldSymmOrbitEquiv n = w := by
        ext q; simp
      have hmv := aldOrbitMatrix_aldSymmGroup_transpose_mulVec
        (n := n) (r := r) (lam := lam) (w ∘ (aldSymmOrbitEquiv n).symm) x
      rw [heq] at hmv
      exact hx.trans_eq hmv
    · rw [← sum_orbitSet_aldSymmGroup (w ∘ (aldSymmOrbitEquiv n).symm)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨w ∘ aldSymmOrbitEquiv n, fun i ↦ hw0 _, fun j ↦ ?_,
      sum_orbitSet_aldSymmGroup w⟩
    refine Quotient.inductionOn' j fun x ↦ ?_
    rw [aldOrbitMatrix_aldSymmGroup_transpose_mulVec]
    exact hw1 x

/-- Weight-class LP upper bound on `A_λ(n, 2r + 1)` (Eq. (7)). -/
theorem eq_constraint_bound {n r lam : ℕ} {w : Fin (n + 1) → ℝ}
    (hw0 : ∀ ℓ, 0 ≤ w ℓ)
    (hw1 : ∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      1 ≤ ∑ y ∈ aldBall n r lam x,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩) :
    (aldMaxSize lam n (2 * r + 1) : ℝ) ≤
      (2 ^ n : ℝ) * ∑ ℓ : Fin (n + 1), (n.choose ℓ.1 : ℝ) * w ℓ := by
  let : Fintype (MulAction.orbitRel.Quotient (aldSymmGroup n)
      ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :=
    Fintype.ofEquiv (Fin (n + 1)) (aldSymmOrbitEquiv n).symm
  have hle := aldMaxSize_le_of_orbitWeight (aldSymmGroup_le_aldConfusionAutSubgroup n r lam)
    (w := w ∘ aldSymmOrbitEquiv n) (fun i ↦ hw0 _) (fun j ↦ by
      refine Quotient.inductionOn' j fun x ↦ ?_
      rw [aldOrbitMatrix_aldSymmGroup_transpose_mulVec]
      exact hw1 x)
  exact hle.trans_eq (sum_orbitSet_aldSymmGroup w)

end SymmetrySubgroup

section NaiveWeightBound

/-- For `w ≤ n`, the ALD ball volume `𝒱_λ(n, w, r)` is strictly positive. -/
theorem aldBallCount_pos {n w r lam : ℕ} (hw : w ≤ n) : 0 < aldBallCount n w r lam := by
  rw [← card_aldBall_eq_aldBallCount hw (hammingDist_canonPair hw)]
  exact Finset.card_pos.mpr (aldBall_nonempty n r lam (canonPair n w))

/-- Monotonicity of `𝒱_λ(n, w, r)` in `w` (Corollary 4 extended to arbitrary `a ≤ b ≤ n`). -/
theorem aldBallCount_le_of_le {n a b r lam : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    aldBallCount n a r lam ≤ aldBallCount n b r lam := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
        (aldBallCount_mono Nat.succ_pos' hb)

/-- Any pair `y` in the `r`-ball around `x` has Hamming weight at most `w(x) + ⌊r / (1 + λ)⌋`. -/
theorem hammingDist_le_add_of_mem_aldBall {n r lam : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hy : y ∈ aldBall n r lam x) :
    hammingDist y.1 y.2 ≤ hammingDist x.1 x.2 + r / (1 + lam) := by
  rw [mem_aldBall] at hy
  have hsplit : hammingDist y.1 y.2 ≤ hammingDist x.1 x.2 + class2Count x y := by
    have hsub : (Finset.univ.filter fun i : Fin n ↦ y.1 i ≠ y.2 i) ⊆
        (Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ x.2 i) ∪
          (Finset.univ.filter fun i : Fin n ↦
            (x.1 i = x.2 i ∧ y.1 i ≠ y.2 i) ∨ (x.1 i ≠ x.2 i ∧ y.1 i = y.2 i)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hx : x.1 i = x.2 i
      · right; exact ⟨Finset.mem_univ _, Or.inl ⟨hx, hi.2⟩⟩
      · left; exact ⟨Finset.mem_univ _, hx⟩
    rw [hammingDist, hammingDist, class2Count_def]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmul : class2Count x y * (1 + lam) ≤ r := by
    have hd := aldDist_eq_class_counts lam x y
    nlinarith
  have hdiv : class2Count x y ≤ r / (1 + lam) :=
    (Nat.le_div_iff_mul_le (Nat.add_pos_left Nat.zero_lt_one lam)).mpr hmul
  omega

/-- Theorem 7 (`ALD-Olgica.tex` lines 746–755), using `ℕ` subtraction `i - μ` matching
the convention `𝒱_λ(n, w, r) = 𝒱_λ(n, 0, r)` for `w < 0`. -/
theorem th_naivew (n r lam : ℕ) :
    (aldMaxSize lam n (2 * r + 1) : ℝ) ≤
      (2 ^ n : ℝ) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) / (aldBallCount n (i - r / (1 + lam)) r lam : ℝ) := by
  let μ : ℕ := r / (1 + lam)
  let w : Fin (n + 1) → ℝ := fun ℓ ↦ (1 : ℝ) / (aldBallCount n (ℓ.1 - μ) r lam : ℝ)
  have hw0 : ∀ ℓ, 0 ≤ w ℓ := fun ℓ ↦ by positivity
  have hw1 : ∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      1 ≤ ∑ y ∈ aldBall n r lam x,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
    intro x
    have hball_pos : (0 : ℝ) < ((aldBall n r lam x).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (aldBall_nonempty n r lam x))
    have hterm : ∀ y ∈ aldBall n r lam x,
        (1 : ℝ) / ((aldBall n r lam x).card : ℝ) ≤
          w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
      intro y hy
      have hdist : hammingDist y.1 y.2 - μ ≤ hammingDist x.1 x.2 := by
        have hle := hammingDist_le_add_of_mem_aldBall hy; dsimp only [μ]; omega
      have hcnt : aldBallCount n (hammingDist y.1 y.2 - μ) r lam ≤ (aldBall n r lam x).card := by
        rw [card_aldBall_eq_aldBallCount (hammingDist_pair_le x) rfl]
        exact aldBallCount_le_of_le hdist (hammingDist_pair_le x)
      have hpos : (0 : ℝ) < (aldBallCount n (hammingDist y.1 y.2 - μ) r lam : ℝ) :=
        Nat.cast_pos.mpr (aldBallCount_pos (hdist.trans (hammingDist_pair_le x)))
      exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr hcnt)
    calc (1 : ℝ) = ((aldBall n r lam x).card : ℝ) * ((1 : ℝ) / ((aldBall n r lam x).card : ℝ)) :=
          by field_simp [hball_pos.ne']
      _ = ∑ _ ∈ aldBall n r lam x, (1 : ℝ) / ((aldBall n r lam x).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ aldBall n r lam x,
            w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ :=
          Finset.sum_le_sum hterm
  refine (eq_constraint_bound hw0 hw1).trans_eq ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (n.choose i : ℝ) *
    ((1 : ℝ) / (aldBallCount n (i - μ) r lam : ℝ)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

end NaiveWeightBound

section OptimalUnitRadiusBound

private lemma eq_or_flip_of_aldCoord_le {lam : ℕ} (hlam : 0 < lam) {a b c d : ZMod 2}
    (h : aldCoord lam (a, b) (c, d) ≤ lam) :
    (c, d) = (a, b) ∨ (a ≠ b ∧ c = b ∧ d = a) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [aldCoord_eq_ite] at h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    simp [Prod.ext_iff, h01, h01.symm] at h ⊢ <;> omega

/-- For `r = λ > 0`, `y ∈ ℬ_{(λ, λ)}(x)` iff `y = x` or `y` differs from `x` by a single Class 1
flip `(0; 1) ↔ (1; 0)`. -/
theorem mem_aldBall_same_radius_iff {n lam : ℕ} (hlam : 0 < lam)
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    y ∈ aldBall n lam lam x ↔
      y = x ∨ ∃ i : Fin n, x.1 i ≠ x.2 i ∧
        y = (Function.update x.1 i (x.2 i), Function.update x.2 i (x.1 i)) := by
  constructor
  · intro hy
    rw [mem_aldBall, aldDist_def] at hy
    have hcoord : ∀ i : Fin n, (y.1 i, y.2 i) = (x.1 i, x.2 i) ∨
        (x.1 i ≠ x.2 i ∧ y.1 i = x.2 i ∧ y.2 i = x.1 i) := fun i ↦
      eq_or_flip_of_aldCoord_le hlam ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hy)
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (y.1 i, y.2 i) ≠ (x.1 i, x.2 i)
    have hS_val : ∀ i ∈ S, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) = lam := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      rcases hcoord i with heq | ⟨hne, hy1, hy2⟩
      · exact absurd heq hi.2
      · rw [hy1, hy2, aldCoord_eq_ite]
        simp [Prod.ext_iff, hne, hne.symm]
    have hS_card : S.card ≤ 1 := by
      have hmul : S.card * lam ≤ 1 * lam := by
        calc S.card * lam = ∑ _ ∈ S, lam := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ i ∈ S, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) :=
              Finset.sum_congr rfl fun i hi ↦ (hS_val i hi).symm
          _ ≤ ∑ i : Fin n, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ ≤ 1 * lam := by simpa using hy
      exact Nat.le_of_mul_le_mul_right hmul hlam
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_card with h0 | h1
    · left
      rw [Finset.card_eq_zero] at h0
      have hi : ∀ i, (y.1 i, y.2 i) = (x.1 i, x.2 i) := fun i ↦ by
        have hnot : i ∉ S := h0 ▸ Finset.notMem_empty i
        simpa [S] using hnot
      exact Prod.ext (funext fun i ↦ congrArg Prod.fst (hi i))
        (funext fun i ↦ congrArg Prod.snd (hi i))
    · right
      rw [Finset.card_eq_one] at h1
      obtain ⟨i₀, hi₀⟩ := h1
      have hi₀_mem : i₀ ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hne_i₀ : (y.1 i₀, y.2 i₀) ≠ (x.1 i₀, x.2 i₀) := (Finset.mem_filter.mp hi₀_mem).2
      have hflip : x.1 i₀ ≠ x.2 i₀ ∧ y.1 i₀ = x.2 i₀ ∧ y.2 i₀ = x.1 i₀ :=
        (hcoord i₀).resolve_left hne_i₀
      have hrest : ∀ j ≠ i₀, (y.1 j, y.2 j) = (x.1 j, x.2 j) := fun j hj ↦ by
        have hjS : j ∉ S := by rw [hi₀, Finset.mem_singleton]; exact hj
        simpa [S] using hjS
      refine ⟨i₀, hflip.1, Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
        by_cases hj : j = i₀
      · subst hj; simpa [Function.update_self] using hflip.2.1
      · dsimp only; rw [Function.update_of_ne hj]; exact congrArg Prod.fst (hrest j hj)
      · subst hj; simpa [Function.update_self] using hflip.2.2
      · dsimp only; rw [Function.update_of_ne hj]; exact congrArg Prod.snd (hrest j hj)
  · rintro (hy_eq | ⟨i₀, hi₀, hy_eq⟩)
    · rw [hy_eq]; exact self_mem_aldBall n lam lam x
    · rw [hy_eq, mem_aldBall, aldDist_def]
      calc ∑ i : Fin n,
            aldCoord lam (x.1 i, x.2 i)
              (Function.update x.1 i₀ (x.2 i₀) i, Function.update x.2 i₀ (x.1 i₀) i)
          = aldCoord lam (x.1 i₀, x.2 i₀) (x.2 i₀, x.1 i₀) := by
            have h := Finset.sum_eq_single i₀
              (f := fun i ↦ aldCoord lam (x.1 i, x.2 i)
                (Function.update x.1 i₀ (x.2 i₀) i, Function.update x.2 i₀ (x.1 i₀) i))
              (fun i _ hi ↦ by simp [Function.update_of_ne hi])
              (fun h ↦ absurd (Finset.mem_univ i₀) h)
            simpa [Function.update_self] using h
        _ ≤ lam := by
            rw [aldCoord_eq_ite]; simp [Prod.ext_iff, hi₀, hi₀.symm]

theorem hammingDist_eq_of_mem_aldBall_same_radius {n lam : ℕ} (hlam : 0 < lam)
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hy : y ∈ aldBall n lam lam x) :
    hammingDist y.1 y.2 = hammingDist x.1 x.2 := by
  rcases (mem_aldBall_same_radius_iff hlam).mp hy with rfl | ⟨i₀, hi₀, rfl⟩
  · rfl
  · rw [hammingDist, hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases hi : i = i₀
    · subst hi; simp [Function.update_self, hi₀, hi₀.symm]
    · simp [Function.update_of_ne hi]

theorem card_aldBall_same_radius {n lam : ℕ} (hlam : 0 < lam)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldBall n lam lam x).card = hammingDist x.1 x.2 + 1 := by
  let flip : Fin n → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    fun i ↦ (Function.update x.1 i (x.2 i), Function.update x.2 i (x.1 i))
  have hball : aldBall n lam lam x = insert x ((suppPair x.1 x.2).image flip) := by
    ext y; rw [mem_aldBall_same_radius_iff hlam, Finset.mem_insert, Finset.mem_image]
    simp only [mem_suppPair, flip]; tauto
  have hnot : x ∉ (suppPair x.1 x.2).image flip := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, heq⟩
    have h1 := congrArg (fun p ↦ p.1 i) heq
    simp only [flip, Function.update_self] at h1
    exact (mem_suppPair.mp hi) h1.symm
  have hinj : Set.InjOn flip (suppPair x.1 x.2 : Set (Fin n)) := by
    intro i hi j hj heq
    by_contra hij
    have h1 := congrArg (fun p ↦ p.1 i) heq
    simp only [flip, Function.update_self, Function.update_of_ne hij] at h1
    exact (mem_suppPair.mp (Finset.mem_coe.mp hi)) h1.symm
  rw [hball, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, card_suppPair]

/-- Fractional optimum `τ*(ℋ_{(λ, λ), n})` equals `2^n * ∑ ℓ, C(n, ℓ) / (ℓ + 1)`. -/
theorem prop_optimal1_tauStar_sum {n lam : ℕ} (hlam : 0 < lam) :
    (aldHypergraph n lam lam).fracVertexCoverNum =
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
  classical
  let V := (Fin n → ZMod 2) × (Fin n → ZMod 2)
  let H := aldHypergraph n lam lam
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite H.vertexSet)).toFinset
  let w : V → ℝ := fun x ↦ 1 / ((hammingDist x.1 x.2 : ℝ) + 1)
  let f : Set V → ℝ := fun e ↦
    if e ∈ H.edgeSet then
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ (aldBall n lam lam x : Set V) = e), w x
    else 0
  have hmap : ∀ x ∈ (Finset.univ : Finset V), (aldBall n lam lam x : Set V) ∈ E₀ :=
    fun x _ ↦ (Set.Finite.mem_toFinset _).mpr (mem_aldHypergraph_edgeSet_iff.mpr ⟨x, rfl⟩)
  have hcost_sum : ∑ x : V, w x =
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
      (t := Finset.range (n + 1)) (g := fun x : V ↦ hammingDist x.1 x.2)
      (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingDist_pair_le x))) w
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    calc ∑ x ∈ Finset.univ.filter (fun x : V ↦ hammingDist x.1 x.2 = ℓ), w x
        = ∑ _ ∈ Finset.univ.filter (fun x : V ↦ hammingDist x.1 x.2 = ℓ),
            ((1 : ℝ) / ((ℓ : ℝ) + 1)) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [w, (Finset.mem_filter.mp hx).2]
      _ = ((Finset.univ.filter (fun x : V ↦ hammingDist x.1 x.2 = ℓ)).card : ℝ) *
            ((1 : ℝ) / ((ℓ : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ n : ℝ) * ((n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1)) := by
          rw [card_pair_hammingDist_eq]; push_cast; ring
  have hw_cov : H.IsFracVertexCover w := by
    refine isFracVertexCover_aldHypergraph_iff.mpr ⟨fun x ↦ by positivity, fun x ↦ ?_⟩
    have hpos : (hammingDist x.1 x.2 : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (1 : ℝ) = ∑ y ∈ aldBall n lam lam x, w y := by
      calc (1 : ℝ)
          = ((aldBall n lam lam x).card : ℝ) * (1 / ((hammingDist x.1 x.2 : ℝ) + 1)) := by
            rw [card_aldBall_same_radius hlam x]; push_cast; field_simp [hpos]
        _ = ∑ y ∈ aldBall n lam lam x, w y := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun y hy ↦ by
              simp only [w, hammingDist_eq_of_mem_aldBall_same_radius hlam hy]
    exact h1.le
  have hf_match : H.IsFracMatching f := by
    refine ⟨fun e ↦ ?_, fun e he ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm he, fun v _ ↦ ?_⟩
    · dsimp only [f]; split_ifs
      · exact Finset.sum_nonneg fun x _ ↦ by positivity
      · exact le_rfl
    · have hpos : (hammingDist v.1 v.2 : ℝ) + 1 ≠ 0 := by positivity
      calc ∑ e ∈ E₀, e.indicator (fun _ ↦ f e) v
          = ∑ e ∈ E₀, ∑ x ∈ Finset.univ.filter (fun x : V ↦ (aldBall n lam lam x : Set V) = e),
              (if v ∈ aldBall n lam lam x then w x else 0) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have heE : e ∈ H.edgeSet := (Set.Finite.mem_toFinset _).mp he
            by_cases hve : v ∈ e
            · rw [Set.indicator_of_mem hve]
              simp only [f, ite_eq_left_iff.mpr (fun h ↦ absurd heE h)]
              exact Finset.sum_congr rfl fun x hx ↦
                (ite_eq_left_iff.mpr fun hm ↦
                  absurd (Finset.mem_coe.mp ((Finset.mem_filter.mp hx).2 ▸ hve)) hm).symm
            · rw [Set.indicator_of_notMem hve, Finset.sum_eq_zero]
              intro x hx
              have hvx : v ∉ aldBall n lam lam x := fun hm ↦
                hve ((Finset.mem_filter.mp hx).2 ▸ Finset.mem_coe.mpr hm)
              exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hvx
        _ = ∑ x : V, (if v ∈ aldBall n lam lam x then w x else 0) :=
            Finset.sum_fiberwise_of_maps_to hmap _
        _ = ∑ x ∈ aldBall n lam lam v, w x := by
            rw [← Finset.sum_filter]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_aldBall_comm]
        _ = ((aldBall n lam lam v).card : ℝ) * (1 / ((hammingDist v.1 v.2 : ℝ) + 1)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun x hx ↦ by
              simp only [w, hammingDist_eq_of_mem_aldBall_same_radius hlam hx]
        _ = 1 := by rw [card_aldBall_same_radius hlam v]; push_cast; field_simp [hpos]
        _ ≤ 1 := le_rfl
  have hf_cost : H.fracMatchingCost f = ∑ x : V, w x := by
    rw [Hypergraph.fracMatchingCost_def]
    calc ∑ e ∈ E₀, f e
        = ∑ e ∈ E₀, ∑ x ∈ Finset.univ.filter (fun x : V ↦ (aldBall n lam lam x : Set V) = e),
            w x := Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦
              absurd ((Set.Finite.mem_toFinset _).mp he) h
      _ = ∑ x : V, w x := Finset.sum_fiberwise_of_maps_to hmap w
  have hbddM : BddAbove { c : ℝ |
      ∃ g : Set V → ℝ, H.IsFracMatching g ∧ H.fracMatchingCost g = c } :=
    ⟨Hypergraph.fracVertexCoverCost w, fun _ ⟨g, hg, hc⟩ ↦
      hc ▸ hg.fracMatchingCost_le_fracVertexCoverCost hw_cov⟩
  have hbddT : BddBelow { c : ℝ |
      ∃ u : V → ℝ, H.IsFracVertexCover u ∧ Hypergraph.fracVertexCoverCost u = c } :=
    ⟨0, fun _ ⟨u, hu, hc⟩ ↦ hc ▸ hu.fracVertexCoverCost_nonneg⟩
  have hle : H.fracVertexCoverNum ≤ ∑ x : V, w x := by
    rw [Hypergraph.fracVertexCoverNum_def]
    exact csInf_le hbddT ⟨w, hw_cov, rfl⟩
  have hge : ∑ x : V, w x ≤ H.fracVertexCoverNum := by
    rw [← Hypergraph.fracMatchingNum_eq_fracVertexCoverNum
        (hasNonemptyEdges_aldHypergraph n lam lam),
      Hypergraph.fracMatchingNum_def, ← hf_cost]
    exact le_csSup hbddM ⟨f, hf_match, rfl⟩
  exact (le_antisymm hle hge).trans hcost_sum

private lemma sum_choose_div_add_one (n : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1) =
      ((2 : ℝ) ^ (n + 1) - 1) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hn]
  calc (∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1)) * ((n : ℝ) + 1)
      = ∑ ℓ ∈ Finset.range (n + 1),
          ((n.choose ℓ : ℝ) * ((n : ℝ) + 1)) / ((ℓ : ℝ) + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ = ∑ ℓ ∈ Finset.range (n + 1), ((n + 1).choose (ℓ + 1) : ℝ) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hℓ : (ℓ : ℝ) + 1 ≠ 0 := by positivity
        have hcast : ((n.choose ℓ : ℝ) * ((n : ℝ) + 1)) =
            ((n + 1).choose (ℓ + 1) : ℝ) * ((ℓ : ℝ) + 1) := by
          exact_mod_cast (mul_comm (n.choose ℓ) (n + 1)).trans (Nat.add_one_mul_choose_eq n ℓ)
        rw [hcast, mul_div_cancel_right₀ _ hℓ]
    _ = (2 : ℝ) ^ (n + 1) - 1 := by
        have hsum := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose (n + 1))
        push_cast at hsum
        rw [Finset.sum_range_succ'] at hsum
        simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
        linarith

/-- Closed-form value of `τ*(ℋ_{(λ, λ), n})` (Proposition 8). -/
theorem prop_optimal1_tauStar_closed {n lam : ℕ} (hlam : 0 < lam) :
    (aldHypergraph n lam lam).fracVertexCoverNum =
      (2 ^ n * (2 ^ (n + 1) - 1) : ℝ) / ((n : ℝ) + 1) := by
  rw [prop_optimal1_tauStar_sum hlam, sum_choose_div_add_one]; ring

/-- Proposition 8 (`ALD-Olgica.tex` lines 784–787), sum and closed-form identities
for `τ*(ℋ_{(λ, λ), n})`. -/
theorem prop_optimal1_tauStar {n lam : ℕ} (hlam : 0 < lam) :
    (aldHypergraph n lam lam).fracVertexCoverNum =
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / ((ℓ : ℝ) + 1) ∧
    (aldHypergraph n lam lam).fracVertexCoverNum =
      (2 ^ n * (2 ^ (n + 1) - 1) : ℝ) / ((n : ℝ) + 1) :=
  ⟨prop_optimal1_tauStar_sum hlam, prop_optimal1_tauStar_closed hlam⟩

/-- Proposition 8: `A_λ(n, 2λ + 1) ≤ 2^n (2^{n + 1} - 1) / (n + 1)`. -/
theorem prop_optimal1 {n lam : ℕ} (hlam : 0 < lam) :
    (aldMaxSize lam n (2 * lam + 1) : ℝ) ≤
      (2 ^ n * (2 ^ (n + 1) - 1) : ℝ) / ((n : ℝ) + 1) := by
  rw [← prop_optimal1_tauStar_closed hlam]
  exact aldMaxSize_le_fracVertexCoverNum lam n lam

end OptimalUnitRadiusBound

section SimpleWeightBound

private lemma card_class1_ball_ge {n r lam : ℕ}
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ∃ B : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      B ⊆ aldBall n r lam x ∧
      (∀ y ∈ B, hammingDist y.1 y.2 = hammingDist x.1 x.2) ∧
      B.card = ∑ j ∈ Finset.range (r / lam + 1), (hammingDist x.1 x.2).choose j := by
  let ℰ : Finset (Finset (Fin n)) :=
    (Finset.range (r / lam + 1)).biUnion fun j ↦ (suppPair x.1 x.2).powersetCard j
  let flipSet : Finset (Fin n) → (Fin n → ZMod 2) × (Fin n → ZMod 2) := fun S ↦
    (fun i ↦ if i ∈ S then x.2 i else x.1 i, fun i ↦ if i ∈ S then x.1 i else x.2 i)
  have hdisj : (Finset.range (r / lam + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (suppPair x.1 x.2).powersetCard j) := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hℰ_card : ℰ.card =
      ∑ j ∈ Finset.range (r / lam + 1), (hammingDist x.1 x.2).choose j := by
    dsimp only [ℰ]; rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, card_suppPair]
  have mem_sub : ∀ {U}, U ∈ ℰ → ∀ i ∈ U, x.1 i ≠ x.2 i := fun hU i hiU ↦ by
    obtain ⟨j, -, hUj⟩ := Finset.mem_biUnion.mp hU
    exact mem_suppPair.mp ((Finset.mem_powersetCard.mp hUj).1 hiU)
  have hinj : Set.InjOn flipSet (ℰ : Set (Finset (Fin n))) := fun S hS T hT heq ↦ by
    ext i; constructor <;> intro hi
    · have hne := mem_sub (Finset.mem_coe.mp hS) i hi
      have h1 := congrArg (fun p ↦ p.1 i) heq
      dsimp only [flipSet] at h1; simp only [hi, ↓reduceIte] at h1
      by_contra hi'; simp only [hi', ↓reduceIte] at h1; exact hne h1.symm
    · have hne := mem_sub (Finset.mem_coe.mp hT) i hi
      have h1 := congrArg (fun p ↦ p.1 i) heq
      dsimp only [flipSet] at h1; simp only [hi, ↓reduceIte] at h1
      by_contra hi'; simp only [hi', ↓reduceIte] at h1; exact hne h1
  refine ⟨ℰ.image flipSet, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, hSj⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSj
    rw [mem_aldBall, aldDist_def]
    calc ∑ i : Fin n, aldCoord lam (x.1 i, x.2 i) ((flipSet S).1 i, (flipSet S).2 i)
        = ∑ i ∈ S, aldCoord lam (x.1 i, x.2 i) (x.2 i, x.1 i) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
          have hz : ∑ i ∈ Finset.univ.filter (· ∉ S),
              aldCoord lam (x.1 i, x.2 i) ((flipSet S).1 i, (flipSet S).2 i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [flipSet, (Finset.mem_filter.mp hi).2]
          rw [hz, add_zero, (by ext i; simp : Finset.univ.filter (· ∈ S) = S)]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [flipSet, hi]
      _ = S.card * lam := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun i hi ↦ by
            have hne := mem_suppPair.mp (hSsub hi)
            rw [aldCoord_eq_ite]; simp [Prod.ext_iff, hne, hne.symm]
      _ ≤ (r / lam) * lam := Nat.mul_le_mul_right lam (by
          rw [hScard]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ ≤ r := Nat.div_mul_le_self r lam
  · intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    rw [hammingDist, hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, flipSet]
    by_cases hi : i ∈ S
    · have hne := mem_sub hS i hi; simp [hi, hne, hne.symm]
    · simp [hi]
  · rw [Finset.card_image_of_injOn hinj, hℰ_card]

/-- Proposition 9 (`ALD-Olgica.tex` lines 796–799): Class-1 sphere-packing upper
bound on `A_λ(n, 2r + 1)` (stated for all `n, r, λ : ℕ`, including positive `r, λ`). -/
theorem prop_simple (n r lam : ℕ) :
    (aldMaxSize lam n (2 * r + 1) : ℝ) ≤
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range (r / lam + 1), (ℓ.choose j : ℝ)) := by
  let denom : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.range (r / lam + 1), (ℓ.choose j : ℝ)
  have hdenom_pos : ∀ ℓ : ℕ, 0 < denom ℓ := fun ℓ ↦ zero_lt_one.trans_le <|
    (by simp : (1 : ℝ) ≤ (ℓ.choose 0 : ℝ)).trans (Finset.single_le_sum
      (f := fun j ↦ (ℓ.choose j : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  let w : Fin (n + 1) → ℝ := fun ℓ ↦ (1 : ℝ) / denom ℓ.1
  have hw0 : ∀ ℓ, 0 ≤ w ℓ := fun ℓ ↦ by positivity
  have hw1 : ∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      1 ≤ ∑ y ∈ aldBall n r lam x,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
    intro x
    obtain ⟨B, hBsub, hBw, hBcard⟩ := card_class1_ball_ge (r := r) (lam := lam) x
    have hden_eq : (B.card : ℝ) = denom (hammingDist x.1 x.2) := by
      dsimp only [denom]; rw [hBcard]; push_cast; rfl
    have hsum_B : ∑ y ∈ B,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ = 1 := by
      have hpos : denom (hammingDist x.1 x.2) ≠ 0 := (hdenom_pos _).ne'
      calc ∑ y ∈ B, w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩
          = ∑ _ ∈ B, ((1 : ℝ) / denom (hammingDist x.1 x.2)) :=
            Finset.sum_congr rfl fun y hy ↦ by simp only [w, hBw y hy]
        _ = (B.card : ℝ) * (1 / denom (hammingDist x.1 x.2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by rw [hden_eq]; field_simp [hpos]
    exact hsum_B.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ ↦ hw0 _)
  refine (eq_constraint_bound hw0 hw1).trans_eq ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ (n.choose ℓ : ℝ) * ((1 : ℝ) / denom ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring

end SimpleWeightBound

end Papers.arxiv_1506_00740
