module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen,
"An introduction to coding sequences of graphs", arXiv:1505.04602 (2015-05-18),
https://arxiv.org/abs/1505.04602v4. Copyright © 2015 Shamik Ghosh, Raibatak Sen Gupta, and M. K.
Sen.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_1505_04602.Defs

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coding Sequence Characterizations of Graph Classes

Formalization of Section 2 graph-theoretic characterizations from Shamik Ghosh, Raibatak Sen Gupta,
and M. K. Sen, *An introduction to coding sequences of graphs* (`arXiv:1505.04602v4`), in Lean 4
under standard Lean axioms.

Starting from the consecutive $1$'s property on $\mathbb{Z}_2^{n - 1}$, we characterize $3$-cycles
and $k$-cycles in $\tilde{G}(S)$ via reduced zero-sum subsets, and deduce characterizations of
Hamiltonian, acyclic, Eulerian, bipartite, tree, connected, and spanning-tree graphs in terms of
their coding sequences $\beta(G, n)$ and linear algebra over $\mathbb{Z}_2$.

## Main declarations

* `Papers.arxiv_1505_04602.IsCycleGraph`: predicate stating that a graph on a finite vertex
  type of cardinality $k$ is isomorphic to `SimpleGraph.cycleGraph k` (with $k \ge 3$).
* `Papers.arxiv_1505_04602.isCycleGraph_three_tildeGraph_iff`,
  `Papers.arxiv_1505_04602.isCycleGraph_tildeGraph_iff`: characterizations of $3$-cycles and
  $k$-cycles in $\tilde{G}(S)$ as reduced zero-sum sets in $C(n - 1)$.
* `Papers.arxiv_1505_04602.isHamiltonian_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isAcyclic_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isEulerian_iff_forall_codingFinset_of_subsingleton_nontrivial`,
  `Papers.arxiv_1505_04602.isEulerian_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isBipartite_iff_forall_codingFinset`: characterizations of
  Hamiltonian, acyclic, Eulerian (at most one nontrivial connected component), and bipartite
  graphs via coding sequences.
* `Papers.arxiv_1505_04602.isTree_iff_forall_codingFinset_basis`,
  `Papers.arxiv_1505_04602.connected_iff_forall_codingFinset_span_eq_top`,
  `Papers.arxiv_1505_04602.isSpanningTree_of_codingFinset_subset_iff_basis`,
  `Papers.arxiv_1505_04602.isSpanningTree_graphOfCode_iff_basis`: characterizations of trees,
  connected graphs, and spanning trees via $\mathbb{Z}_2$-bases and linear span in
  $\mathbb{Z}_2^{n - 1}$.

## Source correspondence

* Section 2, Proposition 1 (`code_sg_lncs.tex`, lines 228–257):
  `Papers.arxiv_1505_04602.isCycleGraph_three_tildeGraph_iff`,
  `Papers.arxiv_1505_04602.tildeGraph_three_isCycleGraph_of_sum_eq_zero`,
  `Papers.arxiv_1505_04602.sum_eq_zero_of_isCycleGraph_three_tildeGraph`.
* Section 2, Lemma 1 (`code_sg_lncs.tex`, lines 263–288):
  `Papers.arxiv_1505_04602.isCycleGraph_tildeGraph_iff`.
* Section 2, Corollary 1 (`code_sg_lncs.tex`, lines 293–295):
  `Papers.arxiv_1505_04602.isHamiltonian_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isHamiltonian_iff_codingFinset`.
* Section 2, Corollary 2 (`code_sg_lncs.tex`, lines 297–299):
  `Papers.arxiv_1505_04602.isAcyclic_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isAcyclic_iff_codingFinset`,
  `Papers.arxiv_1505_04602.isAcyclic_iff_codingFinset_sum_ne_zero`.
* Section 2, Corollary 3 (`code_sg_lncs.tex`, lines 301–307):
  `Papers.arxiv_1505_04602.isEulerian_iff_forall_codingFinset_of_subsingleton_nontrivial`,
  `Papers.arxiv_1505_04602.isEulerian_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isEulerian_iff_codingFinset`.
* Section 2, Corollary 4 (`code_sg_lncs.tex`, lines 309–315):
  `Papers.arxiv_1505_04602.isBipartite_iff_forall_codingFinset`,
  `Papers.arxiv_1505_04602.isBipartite_iff_codingFinset`,
  `Papers.arxiv_1505_04602.isBipartite_iff_codingFinset_reduced`.
* Section 2, Theorem 1 (`code_sg_lncs.tex`, lines 317–326):
  `Papers.arxiv_1505_04602.isTree_iff_forall_codingFinset_basis`,
  `Papers.arxiv_1505_04602.isTree_iff_codingFinset_basis`.
* Section 2, Corollary 5 (`code_sg_lncs.tex`, lines 328–337):
  `Papers.arxiv_1505_04602.connected_iff_forall_codingFinset_span_eq_top`,
  `Papers.arxiv_1505_04602.connected_iff_codingFinset_span_eq_top`.
* Section 2, Corollary 6 (`code_sg_lncs.tex`, lines 339–341):
  `Papers.arxiv_1505_04602.isSpanningTree_of_codingFinset_subset_iff_basis`,
  `Papers.arxiv_1505_04602.isSpanningTree_graphOfCode_iff_basis`,
  `Papers.arxiv_1505_04602.isSpanningTree_iff_codingFinset_basis`.
-/

public section

namespace Papers.arxiv_1505_04602
open scoped Papers.arxiv_1505_04602
open SimpleGraph (Walk)
section CycleCharacterizations

/-- A simple graph `H` on `W` is a $k$-cycle graph ($k \ge 3$) if `W` is finite of cardinality `k`
and `H` is isomorphic to `SimpleGraph.cycleGraph k`. -/
def IsCycleGraph {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k ∧ Nonempty (H ≃g SimpleGraph.cycleGraph k)

/-- Definitional unfolding of `IsCycleGraph`. -/
theorem isCycleGraph_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    IsCycleGraph H k ↔
      3 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k ∧ Nonempty (H ≃g SimpleGraph.cycleGraph k) :=
  Iff.rfl

@[grind =]
theorem isCycleGraph_iff {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    IsCycleGraph H k ↔
      3 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k ∧ Nonempty (H ≃g SimpleGraph.cycleGraph k) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsCycleGraph`. -/
theorem Iso.isCycleGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} : IsCycleGraph G k ↔ IsCycleGraph H k := by
  refine ⟨fun ⟨hk, inst, hcard, ⟨ψ⟩⟩ ↦ ?_, fun ⟨hk, inst, hcard, ⟨ψ⟩⟩ ↦ ?_⟩
  · let _ : Fintype W := Fintype.ofEquiv V φ.toEquiv
    exact ⟨hk, inferInstance, (Fintype.card_congr φ.toEquiv.symm).trans hcard, ⟨φ.symm.trans ψ⟩⟩
  · let _ : Fintype V := Fintype.ofEquiv W φ.toEquiv.symm
    exact ⟨hk, inferInstance, (Fintype.card_congr φ.toEquiv).trans hcard, ⟨φ.trans ψ⟩⟩

private lemma pairCodeVec_eq_pairCodeVec_iff {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    pairCodeVec n a b = pairCodeVec n c d ↔ s(a, b) = s(c, d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact edgeCodeVec_injOn_offDiag (Equiv.refl (Fin n))
      (Sym2.mk_isDiag_iff.not.mpr hab) (Sym2.mk_isDiag_iff.not.mpr hcd) h
  · rw [pairCodeVec_def, pairCodeVec_def, h]

private lemma pairCodeVec_triangle_add {n : ℕ} (a b c : Fin n) :
    pairCodeVec n a b + pairCodeVec n b c + pairCodeVec n a c = 0 := by
  apply toIncidenceVec_injective n; rw [map_zero, map_add, map_add]
  rcases eq_or_ne a b with rfl | hab
  · simp only [pairCodeVec_self_eq_zero, map_zero, zero_add]
    ext k; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
  rcases eq_or_ne b c with rfl | hbc
  · simp only [pairCodeVec_self_eq_zero, map_zero, add_zero]
    ext k; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
  rcases eq_or_ne a c with rfl | hac
  · simp only [pairCodeVec_self_eq_zero, map_zero, add_zero]; rw [pairCodeVec_comm n a b]
    ext k; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
  ext k; simp only [Pi.add_apply, Pi.zero_apply, toIncidenceVec_pairCodeVec hab,
    toIncidenceVec_pairCodeVec hbc, toIncidenceVec_pairCodeVec hac]
  by_cases ha : k = a <;> by_cases hb : k = b <;> by_cases hc : k = c
  · exact (hab (ha.symm.trans hb)).elim
  · exact (hab (ha.symm.trans hb)).elim
  · exact (hac (ha.symm.trans hc)).elim
  · simp only [ha, hab, hac, or_self, ↓reduceIte, add_zero]
    exact CharTwo.add_self_eq_zero 1
  · exact (hbc (hb.symm.trans hc)).elim
  · simp only [hb, hab.symm, hbc, or_self, ↓reduceIte, add_zero]
    exact CharTwo.add_self_eq_zero 1
  · simp only [hc, hac.symm, hbc.symm, or_self, ↓reduceIte, zero_add]
    exact CharTwo.add_self_eq_zero 1
  · simp only [ha, hb, hc, or_self, ↓reduceIte, add_zero]

private lemma walk_mem_edges_iff_exists_getVert {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (e : Sym2 W) :
    e ∈ p.edges ↔ ∃ t < p.length, s(p.getVert t, p.getVert (t + 1)) = e := by
  induction p with
  | nil => simp
  | @cons a b w hab p ih =>
    rw [Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, hteq⟩)
      · refine ⟨0, by simp, ?_⟩; simp
      · exact ⟨t + 1, by simp [ht], by simpa [Walk.getVert_cons_succ] using hteq⟩
    · rintro ⟨t, ht, hteq⟩
      cases t with
      | zero => exact Or.inl (by simpa using hteq.symm)
      | succ t' =>
        exact Or.inr ⟨t', by simpa using ht, by simpa [Walk.getVert_cons_succ] using hteq⟩

private lemma isCycleGraph_iff_exists_isCycle_and_edgeSet_eq {W : Type*} [Fintype W]
    (H : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k) :
    IsCycleGraph H k ↔
      Fintype.card W = k ∧ ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ c.length = k ∧
        c.edgeSet = H.edgeSet := by
  classical
  constructor
  · rintro ⟨_, inst, hcard, ⟨φ⟩⟩
    have hcard' : Fintype.card W = k := by convert hcard
    refine ⟨?_, ?_⟩
    · convert hcard'
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    let c₀ : (SimpleGraph.cycleGraph (m + 3)).Walk 0 0 := SimpleGraph.cycleGraph.cycle m
    let c : H.Walk (φ.symm 0) (φ.symm 0) := c₀.map φ.symm.toHom
    have hc : c.IsCycle := SimpleGraph.cycleGraph.isCycle_cycle.map φ.symm.injective
    have hlen : c.length = m + 3 := by simp [c, c₀]
    have hedge : c.edgeSet = H.edgeSet := by
      have hc_card : c.edgeSet.ncard = m + 3 := by
        have hfin : c.edges.toFinset.card = c.length :=
          c.length_edges ▸ List.toFinset_card_of_nodup hc.isTrail.edges_nodup
        have hcoe : (c.edges.toFinset : Set (Sym2 W)) = c.edgeSet := by
          ext x; simp [SimpleGraph.Walk.edgeSet]
        rw [← hcoe, Set.ncard_coe_finset, hfin, hlen]
      have hH_card : H.edgeSet.ncard = m + 3 := by
        have hcyc_edges : (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
          have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges
            (G := SimpleGraph.cycleGraph (m + 3))
          have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 :=
            fun v ↦ SimpleGraph.cycleGraph_degree_three_le
          simp only [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h2; omega
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hcyc_edges
        have hbij : H.edgeSet =
            (fun x ↦ Sym2.map φ.symm x) '' (SimpleGraph.cycleGraph (m + 3)).edgeSet := by
          ext x; constructor
          · intro hx; refine ⟨Sym2.map φ x, ?_, by simp [Sym2.map_map]⟩
            induction x using Sym2.ind with | _ a b => exact φ.map_rel_iff.mpr hx
          · rintro ⟨y, hy, rfl⟩
            induction y using Sym2.ind with | _ a b => exact φ.symm.map_rel_iff.mpr hy
        rw [hbij, Set.ncard_image_of_injective _ (Sym2.map.injective φ.symm.injective), hcyc_edges]
      exact Set.eq_of_subset_of_ncard_le c.edgeSet_subset_edgeSet (by rw [hc_card, hH_card])
        (Set.toFinite _)
    exact ⟨φ.symm 0, c, hc, hlen, hedge⟩
  · rintro ⟨hcard, u, c, hc, hlen, hedge⟩
    refine ⟨hk, inferInstance, hcard, ?_⟩
    let f : Fin k → W := fun i ↦ c.getVert i.val
    have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <|
      hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq, hlen]; omega)
        (by simp only [Set.mem_ofPred_eq, hlen]; omega) hij
    let e : Fin k ≃ W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)
    have hadj_fwd : ∀ {i j : Fin k}, (SimpleGraph.cycleGraph k).Adj i j → H.Adj (e i) (e j) := by
      have key : ∀ {a b : Fin k}, (b - a).val = 1 → H.Adj (e a) (e b) := fun {a b} h ↦ by
        rcases Nat.lt_or_ge b.val a.val with hab | hab
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)] at h
          have ha : a.val = k - 1 := by have := a.isLt; have := b.isLt; omega
          have hb : b.val = 0 := by have := a.isLt; have := b.isLt; omega
          change H.Adj (c.getVert a.val) (c.getVert b.val)
          rw [ha, hb, ← hlen, Walk.getVert_zero]; exact c.adj_penultimate hc.not_nil
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)] at h
          have hb : b.val = a.val + 1 := by omega
          change H.Adj (c.getVert a.val) (c.getVert b.val)
          rw [hb]; exact c.adj_getVert_succ (by rw [hlen]; omega)
      intro i j hij
      exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun h ↦ (key h).symm) key
    have hadj_bwd : ∀ {i j : Fin k}, H.Adj (e i) (e j) → (SimpleGraph.cycleGraph k).Adj i j := by
      intro i j hij
      have he_mem : s(e i, e j) ∈ c.edges := Walk.mem_edgeSet.mp (hedge ▸ hij)
      obtain ⟨t, ht, hteq⟩ := (walk_mem_edges_iff_exists_getVert c s(e i, e j)).mp he_mem
      have hsucc : ∀ a b : Fin k, c.getVert t = c.getVert a.val →
          c.getVert (t + 1) = c.getVert b.val → (SimpleGraph.cycleGraph k).Adj a b :=
        fun a b ha hb ↦ by
        have hta : t = a.val := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq, hlen]; omega) ha
        rw [SimpleGraph.cycleGraph_adj']; right
        by_cases htlast : t + 1 = k
        · have hb0 : b.val = 0 := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq, hlen]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)
            (hb.symm.trans (by rw [htlast, ← hlen, Walk.getVert_length, Walk.getVert_zero]))
          rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def, hb0, ← hta]; omega), hb0, ← hta]; omega
        · have hb1 : b.val = t + 1 := hc.getVert_injOn'
            (by simp only [Set.mem_ofPred_eq, hlen]; omega)
            (by simp only [Set.mem_ofPred_eq, hlen]; omega) hb.symm
          rw [Fin.sub_val_of_le (by rw [Fin.le_def]; omega)]; omega
      rcases Sym2.eq_iff.mp hteq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsucc i j h1 h2
      · exact (hsucc j i h1 h2).symm
    exact ⟨(⟨e, fun {i j} ↦ ⟨hadj_bwd, hadj_fwd⟩⟩ : SimpleGraph.cycleGraph k ≃g H).symm⟩

private lemma tildeGraph_card_edgeFinset_eq {n : ℕ} {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1))
    [Fintype (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).edgeSet] :
    (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).edgeFinset.card = S.card := by
  classical
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let T := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  have hbij : T.edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, tildeGraph_adj] at he
        exact SimpleGraph.mem_edgeFinset.mpr he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hi : i ∈ G.support := ⟨j, he⟩
        have hj : j ∈ G.support := ⟨i, he.symm⟩
        refine ⟨s(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, tildeGraph_adj]
        exact he
  rw [hbij]
  have hsub : S ⊆ consecutiveOnesFinset (n - 1) := by
    rwa [← Finset.coe_subset, coe_consecutiveOnesFinset]
  have hcode : codingFinset G (Equiv.refl (Fin n)) = S := codingFinset_graphOfCode hsub
  have hcard_code : (codingFinset G (Equiv.refl (Fin n))).card = S.card :=
    congrArg Finset.card hcode
  rw [← hcard_code]
  convert (card_codingFinset G (Equiv.refl (Fin n))).symm

private lemma tildeGraph_sum_eq_zero_iff_even_degree {n : ℕ} {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1))
    [DecidableRel (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).Adj] :
    ∑ e ∈ S, e = 0 ↔
      ∀ v : (graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))).support,
        Even ((tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).degree v) := by
  classical
  rw [sum_eq_zero_iff_forall_even_degree_graphOfCode hS]
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let T := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  have hdeg_eq : ∀ v : G.support, T.degree v = G.degree v.1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj] at hw
      exact (G.mem_neighborFinset v.1 w.1).mpr hw
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, v.1, hw.symm⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]
      exact hw
  constructor
  · intro hev v; rw [hdeg_eq v]; exact hev v.1
  · intro hev k
    by_cases hk : k ∈ G.support
    · rw [← hdeg_eq ⟨k, hk⟩]; exact hev ⟨k, hk⟩
    · have hzero : G.degree k = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hk ⟨w, (G.mem_neighborFinset k w).mp hw⟩
      rw [hzero]; exact Even.zero

/-- If $S \subseteq C(n - 1)$ has cardinality $3$ and $\sum_{e \in S} e = 0$, then $\tilde{G}(S)$
is a $3$-cycle graph. -/
theorem tildeGraph_three_isCycleGraph_of_sum_eq_zero {n : ℕ}
    {S : Finset (Fin (n - 1) → ZMod 2)} (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆
      consecutiveOnesSet (n - 1))
    (hcard : S.card = 3) (hsum : ∑ e ∈ S, e = 0) :
    IsCycleGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) 3 := by
  classical
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let T := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  have hev : ∀ v : G.support, Even (T.degree v) :=
    (tildeGraph_sum_eq_zero_iff_even_degree hS).mp hsum
  have hpos : ∀ v : G.support, 2 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := v.2; have hw_adj : G.Adj v.1 w := hw
    have h1 : 0 < T.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨⟨w, v.1, hw_adj.symm⟩,
        by rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]; exact hw_adj⟩
    obtain ⟨k, hk⟩ := hev v; omega
  have hE3 : T.edgeFinset.card = 3 := (tildeGraph_card_edgeFinset_eq hS).trans hcard
  have hsum_deg := T.sum_degrees_eq_twice_card_edges; rw [hE3] at hsum_deg
  have h2card : 2 * Fintype.card G.support ≤ 6 := calc
    2 * Fintype.card G.support = ∑ _v : G.support, 2 := by simp [mul_comm]
    _ ≤ ∑ v : G.support, T.degree v := Finset.sum_le_sum fun v _ ↦ hpos v
    _ = 6 := hsum_deg
  have hT_nonempty : T.edgeFinset.Nonempty := by rw [← Finset.card_pos, hE3]; omega
  obtain ⟨e₀, _⟩ := hT_nonempty
  induction e₀ using Sym2.ind with
  | _ u₀ w₀ =>
    have hu₀_deg : 2 ≤ T.degree u₀ := hpos u₀
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hu₀_deg
    have hcard_ge3 : 3 ≤ Fintype.card G.support := by
      have hle := Finset.card_le_card (Finset.subset_univ (insert u₀ (T.neighborFinset u₀)))
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ] at hle
      change (T.neighborFinset u₀).card + 1 ≤ Fintype.card G.support at hle
      omega
    have hV3 : Fintype.card G.support = 3 := le_antisymm (by omega) hcard_ge3
    have hdeg_le2 : ∀ v : G.support, T.degree v ≤ 2 := fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : T.neighborFinset v ⊆ Finset.univ.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨(T.mem_neighborFinset _ _).mp hx |>.ne', Finset.mem_univ _⟩
      calc (T.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = Fintype.card G.support - 1 := by simp [Finset.card_erase_of_mem]
        _ = 2 := by omega
    have hreg : T.IsRegularOfDegree 2 := fun v ↦ le_antisymm (hdeg_le2 v) (hpos v)
    have htop : T = ⊤ := by
      ext x y; refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩; by_contra hnot
      have hsub : T.neighborFinset x ⊆ (Finset.univ.erase x).erase y := fun z hz ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hz
        exact Finset.mem_erase.mpr ⟨fun hzy ↦ hnot (hzy ▸ hz),
          Finset.mem_erase.mpr ⟨hz.ne', Finset.mem_univ _⟩⟩
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV3] at hle; omega
    obtain ⟨f⟩ := (⟨(Fintype.equivFinOfCardEq hV3).symm⟩ : Nonempty (Fin 3 ≃ G.support))
    exact ⟨le_rfl, inferInstance, hV3, ⟨⟨f.symm, fun {x y} ↦ by
      change (SimpleGraph.cycleGraph 3).Adj (f.symm x) (f.symm y) ↔ T.Adj x y
      rw [htop, SimpleGraph.cycleGraph_three_eq_top]; simp [SimpleGraph.top_adj]⟩⟩⟩

/-- If $S \subseteq C(n - 1)$ has cardinality $3$ and $\tilde{G}(S)$ is a $3$-cycle graph, then
$\sum_{e \in S} e = 0$. -/
theorem sum_eq_zero_of_isCycleGraph_three_tildeGraph {n : ℕ}
    {S : Finset (Fin (n - 1) → ZMod 2)} (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆
      consecutiveOnesSet (n - 1))
    (hcyc : IsCycleGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) 3) :
    ∑ e ∈ S, e = 0 := by
  classical
  rw [tildeGraph_sum_eq_zero_iff_even_degree hS]
  rcases hcyc with ⟨_, inst, _, ⟨φ⟩⟩
  intro v
  have hdeg := φ.degree_eq v
  change (SimpleGraph.cycleGraph 3).degree (φ v) =
    (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).degree v at hdeg
  rw [SimpleGraph.cycleGraph_degree_three_le (n := 0)] at hdeg
  convert even_two
  convert hdeg.symm

/-- A $3$-element subset $S \subseteq C(n - 1)$ induces a $3$-cycle graph $\tilde{G}(S)$ if and
only if $\sum_{e \in S} e = 0$ in $\mathbb{Z}_2^{n - 1}$. -/
theorem isCycleGraph_three_tildeGraph_iff {n : ℕ} {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1)) (hcard : S.card = 3) :
    IsCycleGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) 3 ↔ ∑ e ∈ S, e = 0 :=
  ⟨sum_eq_zero_of_isCycleGraph_three_tildeGraph hS,
    tildeGraph_three_isCycleGraph_of_sum_eq_zero hS hcard⟩

private lemma exists_cycle_of_forall_even_degree_tildeGraph {n : ℕ}
    {S : Finset (Fin (n - 1) → ZMod 2)} (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆
      consecutiveOnesSet (n - 1)) (hSne : S.Nonempty) (hsum : ∑ e ∈ S, e = 0) :
    ∃ (u₀ : (graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))).support)
      (c : (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))).Walk u₀ u₀), c.IsCycle := by
  classical
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let T := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  have hev : ∀ v : G.support, Even (T.degree v) :=
    (tildeGraph_sum_eq_zero_iff_even_degree hS).mp hsum
  have hT_nonempty : T.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, tildeGraph_card_edgeFinset_eq hS, Finset.card_pos]
    exact hSne
  obtain ⟨e₀, _⟩ := hT_nonempty
  have hsupp_ne : Nonempty G.support := by
    induction e₀ using Sym2.ind with | _ u₀ w₀ => exact ⟨u₀⟩
  by_contra hno
  push Not at hno
  have hacyc : T.IsAcyclic := fun v c hc ↦ hno v c hc
  have htree : (T.connectedComponentMk hsupp_ne.some).toSimpleGraph.IsTree :=
    hacyc.isTree_connectedComponent _
  have hnt_comp : Nontrivial (T.connectedComponentMk hsupp_ne.some).supp := by
    let v_base := hsupp_ne.some
    obtain ⟨w_base, hw_base⟩ := v_base.2
    have hw_adj : G.Adj v_base.1 w_base := hw_base
    have hadj_base : T.Adj v_base ⟨w_base, v_base.1, hw_adj.symm⟩ := hw_adj
    have hv_mem : v_base ∈ (T.connectedComponentMk v_base).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hw_mem : ⟨w_base, v_base.1, hw_adj.symm⟩ ∈ (T.connectedComponentMk v_base).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound ⟨hadj_base.symm.toWalk⟩)
    exact ⟨⟨⟨v_base, hv_mem⟩, ⟨⟨w_base, v_base.1, hw_adj.symm⟩, hw_mem⟩,
      fun h ↦ T.ne_of_adj hadj_base (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv_deg1⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hdeg_v : T.degree v.1 = 1 := by
    have hbij_deg : T.degree v.1 =
        (T.connectedComponentMk hsupp_ne.some).toSimpleGraph.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : G.support) hw ↦
        ⟨w, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          ((SimpleGraph.ConnectedComponent.sound
            ⟨((T.mem_neighborFinset _ _).mp hw).symm.toWalk⟩).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v.2))⟩) ?_ ?_ ?_
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
      · intro w₁ _ w₂ _ h
        exact congrArg (fun (z : (T.connectedComponentMk hsupp_ne.some).supp) ↦ z.1) h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨w.1, (T.mem_neighborFinset _ _).mpr hw, Subtype.ext rfl⟩
    exact hbij_deg.trans hv_deg1
  obtain ⟨r, hr⟩ := hev v.1
  omega

/-- For any $S \subseteq C(n - 1)$ with $|S| = k \ge 3$, $\tilde{G}(S)$ is a $k$-cycle graph if
and only if $S$ is reduced and $\sum_{e \in S} e = 0$. -/
theorem isCycleGraph_tildeGraph_iff {n k : ℕ} {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1))
    (hcard : S.card = k) (hk : 3 ≤ k) :
    IsCycleGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) k ↔
      IsReduced S ∧ ∑ e ∈ S, e = 0 := by
  classical
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let T := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  have hedge_card : T.edgeFinset.card = k := (tildeGraph_card_edgeFinset_eq hS).trans hcard
  have h_edge_subset_supp : ∀ {A : Finset (Fin (n - 1) → ZMod 2)}, A ⊆ S →
      ∀ v : (graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))).support, v.1 ∈ G.support := by
    intro A hAS v
    obtain ⟨w, hw⟩ := v.2
    have hadj : (graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))).Adj v.1 w := hw
    rw [graphOfCode_def] at hadj
    exact ⟨w, (graphOfCode_def n _ _ _).mpr ⟨hadj.1, hAS hadj.2⟩⟩
  constructor
  · intro hcyc
    have hT_deg2 : ∀ v : G.support, T.degree v = 2 := by
      rcases hcyc with ⟨_, inst, _, ⟨φ⟩⟩
      intro v
      have hdeg := φ.degree_eq v
      change (SimpleGraph.cycleGraph k).degree (φ v) = T.degree v at hdeg
      obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      subst hm
      rw [SimpleGraph.cycleGraph_degree_three_le] at hdeg
      convert hdeg.symm
    have hev : ∀ v : G.support, Even (T.degree v) := fun v ↦ by rw [hT_deg2 v]; exact even_two
    have hsum : ∑ e ∈ S, e = 0 := (tildeGraph_sum_eq_zero_iff_even_degree hS).mpr hev
    have hnonzero : ∀ e ∈ S, e ≠ 0 := fun e he ↦ (mem_consecutiveOnesSet.mp (hS he)).1
    refine ⟨isReduced_iff.mpr ⟨Finset.card_pos.mp (by omega), hnonzero,
      fun A hAS hAne hAsum ↦ ?_⟩, hsum⟩
    have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      Set.Subset.trans (Finset.coe_subset.mpr hAS.le) hS
    have hA_ev := (tildeGraph_sum_eq_zero_iff_even_degree hA_sub).mp hAsum
    let GA := graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))
    let TA := tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))
    have hTA_pos : TA.edgeFinset.Nonempty := by
      rw [← Finset.card_pos, tildeGraph_card_edgeFinset_eq hA_sub, Finset.card_pos]
      exact hAne
    obtain ⟨e₀, _⟩ := hTA_pos
    induction e₀ using Sym2.ind with
    | _ u₀ w₀ =>
      have hTA_le_T : ∀ v : GA.support,
          TA.degree v ≤ T.degree ⟨v.1, h_edge_subset_supp hAS.le v⟩ := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun w ↦ ⟨w.1, h_edge_subset_supp hAS.le w⟩)
          (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ Subtype.ext (by
            have h' : (⟨w₁.1, _⟩ : G.support).1 = (⟨w₂.1, _⟩ : G.support).1 :=
              congrArg Subtype.val h
            exact h'))
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, tildeGraph_adj] at hw ⊢
        exact ⟨hw.1, hAS.le hw.2⟩
      have hTA_eq_2 : ∀ v : GA.support, TA.degree v = 2 := fun v ↦ by
        have hpos_v : 0 < TA.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
          obtain ⟨w, hw⟩ := v.2
          have hw_adj : GA.Adj v.1 w := hw
          exact ⟨⟨w, v.1, hw_adj.symm⟩,
            by rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]; exact hw_adj⟩
        obtain ⟨r, hr⟩ := hA_ev v
        have hle := (hTA_le_T v).trans_eq (hT_deg2 ⟨v.1, h_edge_subset_supp hAS.le v⟩)
        change TA.degree v = r + r at hr
        omega
      have hT_conn : T.Connected := by
        rcases hcyc with ⟨_, _, _, ⟨φ⟩⟩
        obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        subst hm
        exact φ.symm.connected_iff.mp SimpleGraph.connected_cycleGraph_add_one
      have hTA_nbr_eq : ∀ v : GA.support,
          ∀ x : G.support, T.Adj ⟨v.1, h_edge_subset_supp hAS.le v⟩ x →
            ∃ y : GA.support, y.1 = x.1 ∧ TA.Adj v y := by
        intro v x hx
        let f : TA.neighborFinset v → T.neighborFinset ⟨v.1, h_edge_subset_supp hAS.le v⟩ :=
          fun w ↦ ⟨⟨w.1.1, h_edge_subset_supp hAS.le w.1⟩, by
            have hw := (TA.mem_neighborFinset _ _).mp w.2
            rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]
            exact ⟨hw.1, hAS.le hw.2⟩⟩
        have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
        have hf_card : Fintype.card (TA.neighborFinset v) =
            Fintype.card (T.neighborFinset ⟨v.1, h_edge_subset_supp hAS.le v⟩) := by
          simp only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree,
            hTA_eq_2 v, hT_deg2 ⟨v.1, h_edge_subset_supp hAS.le v⟩]
        have hf_surj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, hf_card⟩ |>.2
        obtain ⟨⟨y, hy⟩, hy_eq⟩ := hf_surj ⟨x, (T.mem_neighborFinset _ _).mpr hx⟩
        exact ⟨y, congrArg (fun z ↦ z.1.1) hy_eq, (TA.mem_neighborFinset _ _).mp hy⟩
      have hreach_all : ∀ x : G.support, x.1 ∈ GA.support := by
        intro x
        let v₀ : G.support := ⟨u₀.1, h_edge_subset_supp hAS.le u₀⟩
        obtain ⟨p⟩ := hT_conn v₀ x
        have hp_mem :
            ∀ {a b : G.support}, T.Walk a b → a.1 ∈ GA.support → b.1 ∈ GA.support := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | @cons a₁ b₁ c₁ hab _ ih =>
            obtain ⟨y, hy_eq, _⟩ := hTA_nbr_eq ⟨a₁.1, ha⟩ b₁ hab
            exact ih (hy_eq ▸ y.2)
        exact hp_mem p u₀.2
      have hTA_edges_eq : S ⊆ A := by
        intro e he
        obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq (hS he)
        induction pair using Sym2.ind with
        | _ i j =>
          rw [Sym2.mk_isDiag_iff] at hdiag
          have hadj_G : G.Adj i j := ⟨hdiag, by rw [pairCodeVec_def, heq]; exact he⟩
          have hi : i ∈ G.support := ⟨j, hadj_G⟩
          have hj : j ∈ G.support := ⟨i, hadj_G.symm⟩
          have hiA : i ∈ GA.support := hreach_all ⟨i, hi⟩
          obtain ⟨y, hy_eq, hy_adj⟩ := hTA_nbr_eq ⟨i, hiA⟩ ⟨j, hj⟩ hadj_G
          rw [tildeGraph_adj] at hy_adj
          have hp_eq : pairCodeVec n i j = e := by rw [pairCodeVec_def, heq]
          rw [← hp_eq]
          change pairCodeVec n i j ∈ A
          have hy_eq' : y.1 = j := hy_eq
          rw [← hy_eq']
          exact hy_adj.2
      exact hAS.2 hTA_edges_eq
  · rintro ⟨hredS, hsum⟩
    obtain ⟨hne, _, hred⟩ := isReduced_iff.mp hredS
    obtain ⟨u₀, c, hc⟩ := exists_cycle_of_forall_even_degree_tildeGraph hS hne hsum
    let A : Finset (Fin (n - 1) → ZMod 2) :=
      c.edges.toFinset.image (fun e ↦ edgeCodeVec (Equiv.refl (Fin n)) (Sym2.map Subtype.val e))
    have hAS : A ⊆ S := fun x hx ↦ by
      obtain ⟨e, he_c, rfl⟩ := Finset.mem_image.mp hx
      have he_T : e ∈ T.edgeSet := c.edges_subset_edgeSet (List.mem_toFinset.mp he_c)
      induction e using Sym2.ind with
      | _ a b => rw [SimpleGraph.mem_edgeSet, tildeGraph_adj] at he_T; exact he_T.2
    have hAne : A.Nonempty := by
      obtain ⟨e, he⟩ := c.edges.exists_mem_of_ne_nil (by simp [hc.not_nil])
      exact ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)⟩
    have hAsum : ∑ e ∈ A, e = 0 := by
      have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
        Set.Subset.trans (Finset.coe_subset.mpr hAS) hS
      rw [tildeGraph_sum_eq_zero_iff_even_degree hA_sub]; intro v
      let GA := graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))
      let TA := tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))
      have hv_supp : v.1 ∈ G.support := h_edge_subset_supp hAS v
      have hdeg_TA : TA.degree v =
          (c.edges.toFinset.filter (fun e ↦ (⟨v.1, hv_supp⟩ : G.support) ∈ e)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun w _ ↦ s(⟨v.1, hv_supp⟩, ⟨w.1, h_edge_subset_supp hAS w⟩)) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj] at hw
          rw [Finset.mem_filter, List.mem_toFinset]
          refine ⟨?_, by simp⟩
          obtain ⟨e, he_c, he_eq⟩ := Finset.mem_image.mp hw.2
          rw [List.mem_toFinset] at he_c
          have he_T : e ∈ T.edgeSet := c.edges_subset_edgeSet he_c
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet, tildeGraph_adj] at he_T
            have he_pair : s(a.1, b.1) = s(v.1, w.1) := by
              rw [← pairCodeVec_eq_pairCodeVec_iff he_T.1 hw.1]
              simpa [pairCodeVec_def] using he_eq
            have he_eq_T : s(a, b) = s(⟨v.1, hv_supp⟩, ⟨w.1, h_edge_subset_supp hAS w⟩) := by
              rcases Sym2.eq_iff.mp he_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Subtype.ext (a1 := a) (a2 := ⟨v.1, hv_supp⟩) h1,
                  Subtype.ext (a1 := b) (a2 := ⟨w.1, h_edge_subset_supp hAS w⟩) h2]
              · rw [Subtype.ext (a1 := a) (a2 := ⟨w.1, h_edge_subset_supp hAS w⟩) h1,
                  Subtype.ext (a1 := b) (a2 := ⟨v.1, hv_supp⟩) h2, Sym2.eq_swap]
            rwa [← he_eq_T]
        · intro w₁ _ w₂ hw₂ h
          have h1 := congrArg (Sym2.map Subtype.val) h
          change s(v.1, w₁.1) = s(v.1, w₂.1) at h1
          rcases Sym2.eq_iff.mp h1 with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Subtype.ext hb
          · exact absurd (Subtype.ext ha.symm) ((TA.mem_neighborFinset v w₂).mp hw₂).ne'
        · intro e he
          rw [Finset.mem_filter, List.mem_toFinset] at he; rcases he with ⟨he_c, hv_e⟩
          have he_T : e ∈ T.edgeSet := c.edges_subset_edgeSet he_c
          induction e using Sym2.ind with
          | _ a b =>
            have hv_ab : (⟨v.1, hv_supp⟩ : G.support) = a ∨ (⟨v.1, hv_supp⟩ : G.support) = b := by
              simpa using hv_e
            rw [SimpleGraph.mem_edgeSet, tildeGraph_adj] at he_T
            have haA : a.1 ∈ GA.support :=
              ⟨b.1, he_T.1, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he_c)⟩
            have hbA : b.1 ∈ GA.support := ⟨a.1, he_T.1.symm, by
              rw [pairCodeVec_comm]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he_c)⟩
            rcases hv_ab with h_va | h_vb
            · refine ⟨⟨b.1, hbA⟩, ?_, congrArg (fun x ↦ s(x, b)) h_va⟩
              rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]
              have hva' : v.1 = a.1 := congrArg Subtype.val h_va
              refine ⟨hva' ▸ he_T.1, ?_⟩
              rw [hva']; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he_c)
            · refine ⟨⟨a.1, haA⟩, ?_, by rw [Sym2.eq_swap]; exact congrArg (fun x ↦ s(a, x)) h_vb⟩
              rw [SimpleGraph.mem_neighborFinset, tildeGraph_adj]
              have hvb' : v.1 = b.1 := congrArg Subtype.val h_vb
              refine ⟨hvb' ▸ he_T.1.symm, ?_⟩
              rw [hvb', pairCodeVec_comm]
              exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he_c)
      rw [hdeg_TA]
      have hcount := hc.isTrail.even_countP_edges_iff (⟨v.1, hv_supp⟩ : G.support)
      have hev_p : Even (c.edges.countP fun e ↦ (⟨v.1, hv_supp⟩ : G.support) ∈ e) :=
        hcount.mpr (fun hne ↦ (hne rfl).elim)
      have hcard_eq : (c.edges.toFinset.filter (fun e ↦ (⟨v.1, hv_supp⟩ : G.support) ∈ e)).card =
          c.edges.countP fun e ↦ (⟨v.1, hv_supp⟩ : G.support) ∈ e := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
          (hc.isTrail.edges_nodup.filter _)]
        congr 1; ext e; simp [Finset.mem_filter]
      rwa [hcard_eq]
    have hA_eq_S : A = S := by
      by_contra hne_S
      exact hred A (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hne_S⟩) hAne hAsum
    have hc_len : c.length = k := by
      have hc_card : c.edges.toFinset.card = c.length :=
        c.length_edges ▸ List.toFinset_card_of_nodup hc.isTrail.edges_nodup
      have hA_card : A.card ≤ c.edges.toFinset.card := Finset.card_image_le
      rw [hA_eq_S, hcard, hc_card] at hA_card
      have hc_le : c.length ≤ T.edgeFinset.card := hc.isTrail.length_le_card_edgeFinset
      rw [hedge_card] at hc_le; omega
    have hT_edge_eq : c.edgeSet = T.edgeSet := by
      have hc_card : c.edgeSet.ncard = k := by
        have hfin : c.edges.toFinset.card = c.length :=
          c.length_edges ▸ List.toFinset_card_of_nodup hc.isTrail.edges_nodup
        have hcoe : (c.edges.toFinset : Set (Sym2 G.support)) = c.edgeSet := by
          ext x; simp only [Finset.mem_coe, List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet]
        rw [← hcoe, Set.ncard_coe_finset, hfin, hc_len]
      have hT_card : T.edgeSet.ncard = k := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hedge_card]
      exact Set.eq_of_subset_of_ncard_le c.edgeSet_subset_edgeSet (by rw [hc_card, hT_card])
        (Set.toFinite _)
    have hc_supp_card : Fintype.card G.support = k := by
      have hbij : c.support.tail.toFinset = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true, List.mem_toFinset]; by_contra hv_not
        obtain ⟨w, hw⟩ := v.2; have hw_adj : G.Adj v.1 w := hw
        have hadj : T.Adj v ⟨w, v.1, hw_adj.symm⟩ := hw_adj
        have he_mem : s(v, ⟨w, v.1, hw_adj.symm⟩) ∈ c.edges := by
          rw [← SimpleGraph.Walk.mem_edgeSet, hT_edge_eq]; exact hadj
        have hv_supp_c : v ∈ c.support := c.fst_mem_support_of_mem_edges he_mem
        cases hs : c.support with
        | nil => exact absurd hs c.support_ne_nil
        | cons a l =>
          have ha : a = u₀ := by simpa [hs] using c.head_support
          have hv_eq_u₀ : v = u₀ := by
            rw [hs, List.mem_cons] at hv_supp_c
            exact ha ▸ hv_supp_c.resolve_right (by rwa [hs, List.tail_cons] at hv_not)
          have hl_ne : l ≠ [] := fun hnil ↦ by
            have hlen1 : c.support.length = 1 := by simp [hs, hnil]
            rw [SimpleGraph.Walk.length_support] at hlen1; have := hc.three_le_length; omega
          have hlast_eq : l.getLast hl_ne = u₀ := by
            have h1 : c.support.getLast c.support_ne_nil = u₀ := c.getLast_support
            simpa [hs, List.getLast_cons hl_ne] using h1
          exact hv_not (by rw [hv_eq_u₀, hs, List.tail_cons, ← hlast_eq]; exact List.getLast_mem _)
      have hcard_tail : c.support.tail.toFinset.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
          SimpleGraph.Walk.length_support]; omega
      rw [← Finset.card_univ, ← hbij, hcard_tail, hc_len]
    exact (isCycleGraph_iff_exists_isCycle_and_edgeSet_eq T hk).mpr
      ⟨hc_supp_card, u₀, c, hc, hc_len, hT_edge_eq⟩

private lemma codingFinset_subset_consecutiveOnes {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (σ : V ≃ Fin n) :
    ((codingFinset G σ : Finset (Fin (n - 1) → ZMod 2)) : Set (Fin (n - 1) → ZMod 2)) ⊆
      consecutiveOnesSet (n - 1) := by
  rw [coe_codingFinset]
  exact codingSet_subset_consecutiveOnesSet G σ

private lemma graphOfCode_adj_to_graph {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (σ : V ≃ Fin n) {A : Finset (Fin (n - 1) → ZMod 2)} (hAS : A ⊆ codingFinset G σ)
    {x y : Fin n} (hxy : (graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))).Adj x y) :
    G.Adj (σ.symm x) (σ.symm y) := by
  rw [graphOfCode_def] at hxy
  obtain ⟨e, he, he_eq⟩ := mem_codingFinset.mp (hAS hxy.2)
  induction e using Sym2.ind with
  | _ a b =>
    have hpair : s(a, b) = s(σ.symm x, σ.symm y) := by
      apply edgeCodeVec_injOn_offDiag σ (G.not_isDiag_of_mem_edgeSet he)
      · change ¬ s(σ.symm x, σ.symm y).IsDiag
        rw [Sym2.mk_isDiag_iff]; exact fun h ↦ hxy.1 (by simpa using congrArg σ h)
      · change edgeCodeVec σ s(a, b) = pairCodeVec n (σ (σ.symm x)) (σ (σ.symm y))
        simpa [pairCodeVec_def] using he_eq
    change s(σ.symm x, σ.symm y) ∈ G.edgeSet; rwa [← hpair]

private lemma codingFinset_isCycleGraph_iff_exists_walk_isCycle {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n)
    {A : Finset (Fin (n - 1) → ZMod 2)} (hAS : A ⊆ codingFinset G σ) (hk : 3 ≤ A.card) :
    IsCycleGraph (tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))) A.card ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = A.card ∧
        c.edges.toFinset.image (edgeCodeVec σ) = A := by
  classical
  have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
    Set.Subset.trans (Finset.coe_subset.mpr hAS) (codingFinset_subset_consecutiveOnes σ)
  let GA := graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))
  let TA := tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))
  constructor
  · intro hcyc
    obtain ⟨_, u₀, cT, hcT, hcT_len, hcT_edge⟩ :=
      (isCycleGraph_iff_exists_isCycle_and_edgeSet_eq TA hk).mp hcyc
    let toG : TA →g G := ⟨fun v ↦ σ.symm v.1, fun hvw ↦ graphOfCode_adj_to_graph σ hAS hvw⟩
    let cG : G.Walk (σ.symm u₀.1) (σ.symm u₀.1) := cT.map toG
    refine ⟨σ.symm u₀.1, cG, hcT.map (σ.symm.injective.comp Subtype.val_injective),
      by simpa [cG] using hcT_len, ?_⟩
    ext v; rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [List.mem_toFinset, Walk.edges_map] at he
      obtain ⟨eT, heT, rfl⟩ := List.mem_map.mp he
      have heT_edge : eT ∈ TA.edgeSet := cT.edges_subset_edgeSet heT
      induction eT using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, tildeGraph_adj] at heT_edge
        have heq : edgeCodeVec σ s(toG a, toG b) = pairCodeVec n a.1 b.1 := by
          change edgeCodeVec σ s(σ.symm a.1, σ.symm b.1) = pairCodeVec n a.1 b.1
          rw [edgeCodeVec_mk_eq_pairCodeVec, σ.apply_symm_apply, σ.apply_symm_apply]
        change edgeCodeVec σ s(toG a, toG b) ∈ A; rw [heq]; exact heT_edge.2
    · intro hv
      obtain ⟨eG, heG_in, heG_eq⟩ := mem_codingFinset.mp (hAS hv)
      induction eG using Sym2.ind with
      | _ a b =>
        have hadj_GA : GA.Adj (σ a) (σ b) := ⟨σ.injective.ne (G.ne_of_adj heG_in), by
          change edgeCodeVec σ s(a, b) ∈ A; rwa [heG_eq]⟩
        have he_T : s(⟨σ a, ⟨σ b, hadj_GA⟩⟩, ⟨σ b, ⟨σ a, hadj_GA.symm⟩⟩) ∈ cT.edges := by
          rw [← Walk.mem_edgeSet, hcT_edge]; exact hadj_GA
        refine ⟨s(a, b), ?_, heG_eq⟩
        rw [List.mem_toFinset, Walk.edges_map, List.mem_map]
        exact ⟨s(⟨σ a, ⟨σ b, hadj_GA⟩⟩, ⟨σ b, ⟨σ a, hadj_GA.symm⟩⟩), he_T, by simp [toG]⟩
  · rintro ⟨u, c, hc, hc_len, hc_img⟩
    let σTop : G →g (⊤ : SimpleGraph (Fin n)) := ⟨σ, fun {_ _} hab ↦ σ.injective.ne hab.ne⟩
    have hmem_GA : ∀ e ∈ (c.map σTop).edges, e ∈ GA.edgeSet := by
      intro e he; rw [Walk.edges_map] at he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      induction e₀ using Sym2.ind with
      | _ a b =>
        change GA.Adj (σ a) (σ b)
        refine ⟨σ.injective.ne (c.edges_subset_edgeSet he₀).ne, ?_⟩
        rw [← hc_img]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he₀)
    let cGA : GA.Walk (σ u) (σ u) := (c.map σTop).transfer GA hmem_GA
    have hcGA : cGA.IsCycle := by rw [Walk.isCycle_transfer]; exact hc.map σ.injective
    have hcGA_len : cGA.length = A.card := by simp [cGA, hc_len]
    have hmem_supp : ∀ x : Fin n, x ∈ cGA.support → x ∈ GA.support := by
      intro x hx
      have _hlen_cGA : 3 ≤ cGA.length := hcGA.three_le_length
      obtain ⟨t, hxt, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      rcases eq_or_lt_of_le ht with rfl | htlt
      · refine ⟨cGA.getVert (cGA.length - 1), ?_⟩
        have h1 := cGA.adj_getVert_succ (by omega : cGA.length - 1 < cGA.length)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ cGA.length), Walk.getVert_length] at h1
        rw [← hxt, Walk.getVert_length]; exact h1.symm
      · exact ⟨cGA.getVert (t + 1), hxt ▸ cGA.adj_getVert_succ htlt⟩
    have hsupp_eq : ∀ x : Fin n, x ∈ GA.support ↔ x ∈ cGA.support := fun x ↦ by
      refine ⟨?_, hmem_supp x⟩
      rintro ⟨y, hxy⟩; have hxy' : GA.Adj x y := hxy; rw [graphOfCode_def] at hxy'
      have hmem_img : pairCodeVec n x y ∈ c.edges.toFinset.image (edgeCodeVec σ) := by
        rw [hc_img]; exact hxy'.2
      obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.mem_image.mp hmem_img
      rw [List.mem_toFinset] at he₀
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hpair : s(a, b) = s(σ.symm x, σ.symm y) := by
          apply edgeCodeVec_injOn_offDiag σ
          · change ¬ s(a, b).IsDiag
            rw [Sym2.mk_isDiag_iff]; exact (c.edges_subset_edgeSet he₀).ne
          · change ¬ s(σ.symm x, σ.symm y).IsDiag
            rw [Sym2.mk_isDiag_iff]; exact fun h ↦ hxy'.1 (by simpa using congrArg σ h)
          · change edgeCodeVec σ s(a, b) = pairCodeVec n (σ (σ.symm x)) (σ (σ.symm y))
            simpa [pairCodeVec_def] using he₀_eq
        have hx_mem : σ.symm x ∈ c.support := by
          rcases Sym2.eq_iff.mp hpair with ⟨ha, _⟩ | ⟨_, hb⟩
          · rw [← ha]; exact c.fst_mem_support_of_mem_edges he₀
          · rw [← hb]; exact c.snd_mem_support_of_mem_edges he₀
        simpa [cGA, Walk.support_transfer, Walk.support_map, List.mem_map] using
          ⟨σ.symm x, hx_mem, σ.apply_symm_apply x⟩
    have hcard_supp : Fintype.card GA.support = A.card := by
      have hcard_tail : cGA.support.tail.toFinset.card = cGA.length := by
        rw [List.toFinset_card_of_nodup hcGA.support_nodup, List.length_tail,
          Walk.length_support]; omega
      let g : Fin n → GA.support := fun x ↦
        if hx : x ∈ GA.support then ⟨x, hx⟩ else ⟨σ u, hmem_supp _ cGA.start_mem_support⟩
      have huniv : cGA.support.tail.toFinset.image g = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true, Finset.mem_image, List.mem_toFinset]
        refine ⟨v.1, ?_, by simp [g, v.2]⟩
        have hv_cGA : v.1 ∈ cGA.support := (hsupp_eq v.1).mp v.2
        cases hs : cGA.support with
        | nil => exact absurd hs cGA.support_ne_nil
        | cons a l =>
          have ha : a = σ u := by
            have hhead : cGA.support.head cGA.support_ne_nil = σ u := cGA.head_support
            simpa [hs] using hhead
          rw [List.tail_cons]
          rcases eq_or_ne v.1 (σ u) with h_eq | hne
          · have hl_ne : l ≠ [] := fun hnil ↦ by
              have hlen1 : cGA.support.length = 1 := by simp [hs, hnil]
              rw [Walk.length_support] at hlen1; have := hcGA.three_le_length; omega
            have hlast_eq : l.getLast hl_ne = σ u := by
              have h1 : cGA.support.getLast cGA.support_ne_nil = σ u := cGA.getLast_support
              simpa [hs, List.getLast_cons hl_ne] using h1
            rw [h_eq, ← hlast_eq]; exact List.getLast_mem hl_ne
          · rw [hs, List.mem_cons] at hv_cGA; exact hv_cGA.resolve_left (ha ▸ hne)
      have hinj_g : Set.InjOn g (cGA.support.tail.toFinset : Set (Fin n)) := fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe, List.mem_toFinset] at hx hy
        simp only [g, hmem_supp x (List.mem_of_mem_tail hx),
          hmem_supp y (List.mem_of_mem_tail hy), ↓reduceDIte] at hxy
        exact congrArg Subtype.val hxy
      rw [← Finset.card_univ, ← huniv, Finset.card_image_of_injOn hinj_g, hcard_tail, hcGA_len]
    let emb : TA ↪g GA :=
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_rel_iff' := Iff.rfl }
    have hex_cTA : ∃ cTA : TA.Walk ⟨σ u, hmem_supp (σ u) cGA.start_mem_support⟩
        ⟨σ u, hmem_supp (σ u) cGA.start_mem_support⟩, cTA.map emb.toHom = cGA := by
      have lift_walk : ∀ {a b : Fin n} (q : GA.Walk a b)
          (ha : a ∈ GA.support) (hb : b ∈ GA.support), (∀ x ∈ q.support, x ∈ GA.support) →
          ∃ qT : TA.Walk ⟨a, ha⟩ ⟨b, hb⟩, qT.map emb.toHom = q := by
        intro a b q ha hb hq; induction q with
        | nil => exact ⟨Walk.nil, rfl⟩
        | @cons a₁ b₁ _ hab _ ih =>
          have hb₁ : b₁ ∈ GA.support := hq b₁ (by simp [Walk.support_cons])
          obtain ⟨qT', hqT'⟩ := ih hb₁ hb (fun x hx ↦ hq x (by simp [Walk.support_cons, hx]))
          exact ⟨Walk.cons (show TA.Adj ⟨a₁, ha⟩ ⟨b₁, hb₁⟩ from hab) qT', by simp [hqT']⟩
      exact lift_walk cGA (hmem_supp _ cGA.start_mem_support)
        (hmem_supp _ cGA.start_mem_support) hmem_supp
    obtain ⟨cTA, hcTA_map⟩ := hex_cTA
    have hcTA : cTA.IsCycle :=
      (show (cTA.map emb.toHom).IsCycle by rw [hcTA_map]; exact hcGA).of_map
    have hcTA_len : cTA.length = A.card := by
      have hlen : (cTA.map emb.toHom).length = cTA.length := Walk.length_map _ _
      rw [hcTA_map, hcGA_len] at hlen; exact hlen.symm
    have hcTA_edge : cTA.edgeSet = TA.edgeSet := by
      have hcTA_card : cTA.edgeSet.ncard = A.card := by
        have hfin : cTA.edges.toFinset.card = cTA.length :=
          cTA.length_edges ▸ List.toFinset_card_of_nodup hcTA.isTrail.edges_nodup
        have hcoe : (cTA.edges.toFinset : Set (Sym2 GA.support)) = cTA.edgeSet := by
          ext x; simp only [Finset.mem_coe, List.mem_toFinset, Walk.mem_edgeSet]
        rw [← hcoe, Set.ncard_coe_finset, hfin, hcTA_len]
      have hTA_card : TA.edgeSet.ncard = A.card := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
          tildeGraph_card_edgeFinset_eq hA_sub]
      exact Set.eq_of_subset_of_ncard_le cTA.edgeSet_subset_edgeSet
        (by rw [hcTA_card, hTA_card]) (Set.toFinite _)
    exact (isCycleGraph_iff_exists_isCycle_and_edgeSet_eq TA hk).mpr
      ⟨hcard_supp, ⟨σ u, hmem_supp _ cGA.start_mem_support⟩, cTA, hcTA, hcTA_len, hcTA_edge⟩

private lemma exists_subset_of_walk_isCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ}
    (σ : V ≃ Fin n) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ A : Finset (Fin (n - 1) → ZMod 2),
      A ⊆ codingFinset G σ ∧ A.card = c.length ∧ IsReduced A ∧ ∑ e ∈ A, e = 0 := by
  classical
  let A : Finset (Fin (n - 1) → ZMod 2) := c.edges.toFinset.image (edgeCodeVec σ)
  have hAS : A ⊆ codingFinset G σ := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨e, he, rfl⟩ := hv
    rw [List.mem_toFinset] at he
    rw [mem_codingFinset]
    exact ⟨e, c.edges_subset_edgeSet he, rfl⟩
  have hcard : A.card = c.length := by
    have hinj : Set.InjOn (edgeCodeVec σ) (c.edges.toFinset : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
      exact edgeCodeVec_injOn_edgeSet G σ (c.edges_subset_edgeSet he₁)
        (c.edges_subset_edgeSet he₂)
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
      Walk.length_edges]
  have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
    Set.Subset.trans (Finset.coe_subset.mpr hAS) (codingFinset_subset_consecutiveOnes σ)
  have hcyc : IsCycleGraph (tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))) A.card :=
    (codingFinset_isCycleGraph_iff_exists_walk_isCycle σ hAS (hcard ▸ hc.three_le_length)).mpr
      ⟨u, c, hc, hcard.symm, rfl⟩
  obtain ⟨hred, hsum⟩ :=
    (isCycleGraph_tildeGraph_iff hA_sub rfl (hcard ▸ hc.three_le_length)).mp hcyc
  exact ⟨A, hAS, hcard, hred, hsum⟩

end CycleCharacterizations

section GraphClassCharacterizations

/-- A finite simple graph $G$ on $n \ge 3$ vertices with coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$ is Hamiltonian if and only if there exists a reduced subset
$A \subseteq \beta(G, n)$ of cardinality $n$ whose sum is $0$. -/
theorem isHamiltonian_iff_codingFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (σ : V ≃ Fin n) :
    G.IsHamiltonian ↔
      ∃ A ⊆ codingFinset G σ, A.card = n ∧ IsReduced A ∧ ∑ e ∈ A, e = 0 := by
  classical
  have hcardV : Fintype.card V = n := by simpa [Fintype.card_fin] using Fintype.card_congr σ
  have hne1 : Fintype.card V ≠ 1 := by omega
  constructor
  · intro hham
    obtain ⟨u, c, hc⟩ := hham hne1
    obtain ⟨A, hAS, hcard, hred, hsum⟩ := exists_subset_of_walk_isCycle σ hc.isCycle
    exact ⟨A, hAS, hcard.trans (hc.length_eq.trans hcardV), hred, hsum⟩
  · rintro ⟨A, hAS, hcard, hred, hsum⟩
    have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      Set.Subset.trans (Finset.coe_subset.mpr hAS) (codingFinset_subset_consecutiveOnes σ)
    have hcyc : IsCycleGraph (tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))) A.card :=
      (isCycleGraph_tildeGraph_iff hA_sub rfl (by omega)).mpr ⟨hred, hsum⟩
    obtain ⟨u, c, hc, hclen, _⟩ :=
      (codingFinset_isCycleGraph_iff_exists_walk_isCycle σ hAS (by omega)).mp hcyc
    have hc_ham : c.IsHamiltonianCycle :=
      SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hc, hclen.trans (hcard.trans hcardV.symm)⟩
    exact hc_ham.isHamiltonian

/-- A finite simple graph $G$ on $n \ge 3$ vertices is Hamiltonian if and only if every coding set
$\beta(G, n)$ contains a reduced subset $A$ of cardinality $n$ summing to $0$. -/
theorem isHamiltonian_iff_forall_codingFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (hcardV : Fintype.card V = n) :
    G.IsHamiltonian ↔
      ∀ σ : V ≃ Fin n,
        ∃ A ⊆ codingFinset G σ, A.card = n ∧ IsReduced A ∧ ∑ e ∈ A, e = 0 := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  exact ⟨fun h σ ↦ (isHamiltonian_iff_codingFinset hn σ).mp h,
    fun h ↦ (isHamiltonian_iff_codingFinset hn hσ₀.some).mpr (h hσ₀.some)⟩

/-- A finite simple graph $G$ with coding bijection $\sigma : V \simeq \mathrm{Fin}\, n$ is acyclic
if and only if $\beta(G, n)$ contains no nonempty subset summing to $0$. -/
theorem isAcyclic_iff_codingFinset_sum_ne_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    G.IsAcyclic ↔
      ∀ A ⊆ codingFinset G σ, A.Nonempty → ∑ e ∈ A, e ≠ 0 := by
  classical
  constructor
  · intro hacyc A hAS hAne hAsum
    have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      Set.Subset.trans (Finset.coe_subset.mpr hAS) (codingFinset_subset_consecutiveOnes σ)
    let TA := tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))
    obtain ⟨u₀, cT, hcT⟩ := exists_cycle_of_forall_even_degree_tildeGraph hA_sub hAne hAsum
    let toG : TA →g G := ⟨fun v ↦ σ.symm v.1, fun hvw ↦ graphOfCode_adj_to_graph σ hAS hvw⟩
    exact hacyc (cT.map toG) (hcT.map (σ.symm.injective.comp Subtype.val_injective))
  · intro hno_zero u c hc
    obtain ⟨A, hAS, hcard, _, hAsum⟩ := exists_subset_of_walk_isCycle σ hc
    exact hno_zero A hAS (Finset.card_pos.mp (by have := hc.three_le_length; omega)) hAsum

private lemma codingFinset_linearIndependent_iff_sum_ne_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    LinearIndependent (ZMod 2) (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) ↔
      ∀ A ⊆ codingFinset G σ, A.Nonempty → ∑ e ∈ A, e ≠ 0 := by
  classical
  rw [linearIndependent_iff']
  constructor
  · intro hli A hAS hAne hAsum
    let c : codingFinset G σ → ZMod 2 := fun x ↦ if x.1 ∈ A then 1 else 0
    have hcz : (∑ x : codingFinset G σ, c x • x.1) = 0 := by
      have h1 : (∑ x : codingFinset G σ, c x • x.1) =
          ∑ x ∈ (codingFinset G σ).attach, (if x.1 ∈ A then x.1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [c]; split_ifs <;> simp
      rw [h1, ← Finset.sum_filter]
      have h3 : (∑ x ∈ (codingFinset G σ).attach.filter (fun x ↦ x.1 ∈ A), x.1) = ∑ e ∈ A, e := by
        refine Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, hAS he⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h3, hAsum]
    have hzero := hli Finset.univ c (by simpa using hcz)
    obtain ⟨a, ha⟩ := hAne
    have hca := hzero ⟨a, hAS ha⟩ (Finset.mem_univ _)
    simp [c, ha] at hca
  · intro hno s g hg i hi
    let A : Finset (Fin (n - 1) → ZMod 2) := (s.filter (fun x ↦ g x ≠ 0)).image Subtype.val
    have hAS : A ⊆ codingFinset G σ := fun v hv ↦ by
      rw [Finset.mem_image] at hv; obtain ⟨x, _, rfl⟩ := hv; exact x.2
    have hAsum : ∑ e ∈ A, e = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      have hsum_eq : ∑ x ∈ s.filter (fun x ↦ g x ≠ 0), x.1 = ∑ x ∈ s, g x • x.1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hZ2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hZ2 (g x) with hc | hc <;> simp [hc]
      rw [hsum_eq]; exact hg
    by_contra hgi
    exact hno A hAS ⟨i.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hgi⟩)⟩ hAsum

/-- A finite simple graph $G$ with coding bijection $\sigma : V \simeq \mathrm{Fin}\, n$ is acyclic
if and only if $\beta(G, n)$ is linearly independent over $\mathbb{Z}_2$. -/
theorem isAcyclic_iff_codingFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    G.IsAcyclic ↔
      LinearIndependent (ZMod 2) (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) :=
  (isAcyclic_iff_codingFinset_sum_ne_zero σ).trans
    (codingFinset_linearIndependent_iff_sum_ne_zero σ).symm

/-- A finite simple graph $G$ on $n$ vertices is acyclic if and only if for every coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$, $\beta(G, n)$ is linearly independent over $\mathbb{Z}_2$. -/
theorem isAcyclic_iff_forall_codingFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hcardV : Fintype.card V = n) :
    G.IsAcyclic ↔
      ∀ σ : V ≃ Fin n,
        LinearIndependent (ZMod 2) (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  exact ⟨fun h σ ↦ (isAcyclic_iff_codingFinset σ).mp h,
    fun h ↦ (isAcyclic_iff_codingFinset hσ₀.some).mpr (h hσ₀.some)⟩

private lemma sum_codingFinset_eq_zero_iff_forall_even_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (σ : V ≃ Fin n) :
    ∑ e ∈ codingFinset G σ, e = 0 ↔ ∀ v : V, Even (G.degree v) := by
  classical
  let S := codingFinset G σ
  have hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
    codingFinset_subset_consecutiveOnes σ
  rw [sum_eq_zero_iff_forall_even_degree_graphOfCode hS]
  let H := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ H.Adj (σ u) (σ v) := fun u v ↦ by
    rw [graphOfCode_def]
    refine ⟨fun huv ↦ ⟨σ.injective.ne huv.ne, mem_codingFinset.mpr ⟨s(u, v), huv, rfl⟩⟩,
      fun ⟨hne, hmem⟩ ↦ ?_⟩
    obtain ⟨e, he, heq⟩ := mem_codingFinset.mp hmem
    induction e using Sym2.ind with
    | _ a b =>
      have hpair : s(a, b) = s(u, v) := by
        apply edgeCodeVec_injOn_offDiag σ (G.not_isDiag_of_mem_edgeSet he)
        · change ¬ s(u, v).IsDiag
          rw [Sym2.mk_isDiag_iff]; exact fun h ↦ hne (congrArg σ h)
        · rw [heq, ← edgeCodeVec_mk_eq_pairCodeVec]
      change s(u, v) ∈ G.edgeSet; rwa [← hpair]
  have hdeg_eq : ∀ v : V, H.degree (σ v) = G.degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun k _ ↦ σ.symm k) ?_ ?_ ?_
    · intro k hk; rw [SimpleGraph.mem_neighborFinset] at hk ⊢
      exact (hadj_iff v (σ.symm k)).mpr (by simpa using hk)
    · intro k₁ _ k₂ _ h; exact σ.symm.injective h
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨σ w, (H.mem_neighborFinset _ _).mpr ((hadj_iff v w).mp hw), σ.symm_apply_apply w⟩
  exact ⟨fun hev v ↦ hdeg_eq v ▸ hev (σ v), fun hev k ↦ by
    have hk := hev (σ.symm k); rwa [← hdeg_eq (σ.symm k), σ.apply_symm_apply] at hk⟩

/-- A finite simple graph $G$ with coding bijection $\sigma : V \simeq \mathrm{Fin}\, n$ has a
closed Eulerian trail if and only if $G$ is nonempty, actively connected, and
$\sum_{e \in \beta(G, n)} e = 0$. -/
theorem isEulerian_iff_codingFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    (∃ u : V, ∃ p : G.Walk u u, p.IsEulerian) ↔
      Nonempty V ∧ G.IsActiveConnected ∧ ∑ e ∈ codingFinset G σ, e = 0 := by
  classical
  rw [SimpleGraph.exists_vertex_closed_isEulerian_iff,
    sum_codingFinset_eq_zero_iff_forall_even_degree σ]

/-- A finite simple graph $G$ on $n$ vertices has a closed Eulerian trail if and only if $G$ is
nonempty, actively connected, and $\sum_{e \in \beta(G, n)} e = 0$ for every coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$. -/
theorem isEulerian_iff_forall_codingFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hcardV : Fintype.card V = n) :
    (∃ u : V, ∃ p : G.Walk u u, p.IsEulerian) ↔
      Nonempty V ∧ G.IsActiveConnected ∧
        ∀ σ : V ≃ Fin n, ∑ e ∈ codingFinset G σ, e = 0 := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  refine ⟨fun h ↦ ?_, fun ⟨hne, hact, hsum⟩ ↦ ?_⟩
  · exact ⟨((isEulerian_iff_codingFinset hσ₀.some).mp h).1,
      ((isEulerian_iff_codingFinset hσ₀.some).mp h).2.1,
      fun σ ↦ ((isEulerian_iff_codingFinset σ).mp h).2.2⟩
  · exact (isEulerian_iff_codingFinset hσ₀.some).mpr ⟨hne, hact, hsum hσ₀.some⟩

private lemma isActiveConnected_of_subsingleton_nontrivial {V : Type*} {G : SimpleGraph V}
    (hsub : Subsingleton {C : G.ConnectedComponent // C.supp.Nontrivial}) :
    G.IsActiveConnected := by
  rw [SimpleGraph.isActiveConnected_iff]; intro u v hu hv
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, G.Adj u w₁ := by_contra fun h ↦ hu fun w hw ↦ h ⟨w, hw⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, G.Adj v w₂ := by_contra fun h ↦ hv fun w hw ↦ h ⟨w, hw⟩
  have hnt₁ : (G.connectedComponentMk u).supp.Nontrivial :=
    ⟨u, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
     w₁, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
       (SimpleGraph.ConnectedComponent.sound ⟨hw₁.symm.toWalk⟩), G.ne_of_adj hw₁⟩
  have hnt₂ : (G.connectedComponentMk v).supp.Nontrivial :=
    ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
     w₂, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
       (SimpleGraph.ConnectedComponent.sound ⟨hw₂.symm.toWalk⟩), G.ne_of_adj hw₂⟩
  exact SimpleGraph.ConnectedComponent.exact
    (congrArg Subtype.val (hsub.elim ⟨_, hnt₁⟩ ⟨_, hnt₂⟩))

/-- A finite simple graph $G$ on $n \ge 1$ vertices with at most one nontrivial connected component
has a closed Eulerian trail if and only if $\sum_{e \in \beta(G, n)} e = 0$ for every coding
bijection $\sigma : V \simeq \mathrm{Fin}\, n$. -/
theorem isEulerian_iff_forall_codingFinset_of_subsingleton_nontrivial
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hcardV : Fintype.card V = n)
    (hcomp : Subsingleton {C : G.ConnectedComponent // C.supp.Nontrivial}) :
    (∃ u : V, ∃ p : G.Walk u u, p.IsEulerian) ↔
      ∀ σ : V ≃ Fin n, ∑ e ∈ codingFinset G σ, e = 0 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [isEulerian_iff_forall_codingFinset hcardV, and_iff_right hne,
    and_iff_right (isActiveConnected_of_subsingleton_nontrivial hcomp)]

/-- A finite simple graph $G$ with coding bijection $\sigma : V \simeq \mathrm{Fin}\, n$ is
bipartite if and only if $\sum_{e \in A} e \ne 0$ for every odd-cardinality subset
$A \subseteq \beta(G, n)$. -/
theorem isBipartite_iff_codingFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    G.IsBipartite ↔
      ∀ A ⊆ codingFinset G σ, Odd A.card → ∑ e ∈ A, e ≠ 0 := by
  classical
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
  constructor
  · intro hno A hAS hodd hAsum
    have hA_sub : (A : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      Set.Subset.trans (Finset.coe_subset.mpr hAS) (codingFinset_subset_consecutiveOnes σ)
    let GA := graphOfCode n (A : Set (Fin (n - 1) → ZMod 2))
    let TA := tildeGraph n (A : Set (Fin (n - 1) → ZMod 2))
    have hev : ∀ v : GA.support, Even (TA.degree v) :=
      (tildeGraph_sum_eq_zero_iff_even_degree hA_sub).mp hAsum
    have hTA_bip : TA.IsBipartite := by
      have hTA_not : ¬ ∃ (u : GA.support) (c : TA.Walk u u), c.IsCycle ∧ Odd c.length := by
        rintro ⟨u, c, hc, hc_odd⟩
        let toG : TA →g G := ⟨fun v ↦ σ.symm v.1, fun hvw ↦ graphOfCode_adj_to_graph σ hAS hvw⟩
        exact hno ⟨σ.symm u.1, c.map toG, hc.map (σ.symm.injective.comp Subtype.val_injective),
          by simpa using hc_odd⟩
      exact SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mpr hTA_not
    have hTA_even_edges : Even TA.edgeFinset.card := by
      rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith] at hTA_bip
      obtain ⟨V₁, V₂, hpart⟩ := hTA_bip
      let S₁ : Finset GA.support := Set.Finite.toFinset (Set.toFinite V₁)
      let S₂ : Finset GA.support := Set.Finite.toFinset (Set.toFinite V₂)
      have hpartF : TA.IsBipartiteWith (S₁ : Set GA.support) (S₂ : Set GA.support) := by
        simpa [S₁, S₂] using hpart
      rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hpartF]
      exact Finset.even_sum (f := fun v ↦ TA.degree v) (fun v _ ↦ hev v)
    rw [tildeGraph_card_edgeFinset_eq hA_sub] at hTA_even_edges
    exact (Nat.not_even_iff_odd.mpr hodd) hTA_even_edges
  · intro hno_odd ⟨u, c, hc, hodd⟩
    obtain ⟨A, hAS, hcard, _, hAsum⟩ := exists_subset_of_walk_isCycle σ hc
    exact hno_odd A hAS (hcard ▸ hodd) hAsum

/-- A finite simple graph $G$ with coding bijection $\sigma : V \simeq \mathrm{Fin}\, n$ is
bipartite if and only if every nonempty reduced subset $A \subseteq \beta(G, n)$ with
$\sum_{e \in A} e = 0$ has even cardinality. -/
theorem isBipartite_iff_codingFinset_reduced {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    G.IsBipartite ↔
      ∀ A ⊆ codingFinset G σ, A.Nonempty → IsReduced A → ∑ e ∈ A, e = 0 → Even A.card := by
  classical
  rw [isBipartite_iff_codingFinset σ]
  refine ⟨fun hno A hAS _ _ hAsum ↦ by_contra fun hodd ↦ hno A hAS (Nat.not_even_iff_odd.mp hodd)
    hAsum, fun hev ↦ ?_⟩
  have key : ∀ m : ℕ, ∀ A ⊆ codingFinset G σ, A.card = m → Odd A.card → ∑ e ∈ A, e ≠ 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro A hAS rfl hodd hAsum
      have hAne : A.Nonempty := Finset.card_pos.mp (by obtain ⟨t, ht⟩ := hodd; omega)
      have hnz : ∀ e ∈ A, e ≠ 0 := fun e he ↦
        (mem_consecutiveOnesSet.mp ((codingFinset_subset_consecutiveOnes σ) (hAS he))).1
      by_cases hred : IsReduced A
      · exact (Nat.not_even_iff_odd.mpr hodd) (hev A hAS hAne hred hAsum)
      · have hnot : ¬ ∀ B ⊂ A, B.Nonempty → ∑ e ∈ B, e ≠ 0 :=
          fun hall ↦ hred (isReduced_iff.mpr ⟨hAne, hnz, hall⟩)
        push Not at hnot; obtain ⟨B, hBA, hBne, hBsum⟩ := hnot
        have hB_lt : B.card < A.card := Finset.card_lt_card hBA
        rcases Nat.even_or_odd B.card with hBev | hBodd
        · let C := A \ B
          have hC_card : C.card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA.le
          have hC_lt : C.card < A.card := by
            have hBpos : 0 < B.card := Finset.card_pos.mpr hBne; omega
          have hC_odd : Odd C.card := by
            obtain ⟨r, hr⟩ := hBev; obtain ⟨s, hs⟩ := hodd; refine ⟨s - r, ?_⟩; omega
          have hCsum : ∑ e ∈ C, e = 0 := by
            have hsplit := Finset.sum_sdiff hBA.le (f := id)
            change ∑ e ∈ C, e + ∑ e ∈ B, e = ∑ e ∈ A, e at hsplit
            rw [hBsum, hAsum, add_zero] at hsplit; exact hsplit
          exact ih C.card hC_lt C (Finset.sdiff_subset.trans hAS) rfl hC_odd hCsum
        · exact ih B.card hB_lt B (hBA.le.trans hAS) rfl hBodd hBsum
  exact fun A hAS hodd hAsum ↦ key A.card A hAS rfl hodd hAsum

/-- A finite simple graph $G$ on $n$ vertices is bipartite if and only if for every coding
bijection $\sigma : V \simeq \mathrm{Fin}\, n$, $\sum_{e \in A} e \ne 0$ for every odd-cardinality
subset $A \subseteq \beta(G, n)$. -/
theorem isBipartite_iff_forall_codingFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hcardV : Fintype.card V = n) :
    G.IsBipartite ↔
      ∀ σ : V ≃ Fin n, ∀ A ⊆ codingFinset G σ, Odd A.card → ∑ e ∈ A, e ≠ 0 := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  exact ⟨fun h σ ↦ (isBipartite_iff_codingFinset σ).mp h,
    fun h ↦ (isBipartite_iff_codingFinset hσ₀.some).mpr (h hσ₀.some)⟩

end GraphClassCharacterizations

section LinearAlgebraCharacterizations

private lemma finrank_fin_sub_one_zmod_two (n : ℕ) :
    Module.finrank (ZMod 2) (Fin (n - 1) → ZMod 2) = n - 1 := by
  rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]

/-- A finite simple graph $G$ on $n \ge 1$ vertices with coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$ is a tree if and only if $\beta(G, n)$ is a basis for
$\mathbb{Z}_2^{n - 1}$ over $\mathbb{Z}_2$ (linearly independent and spanning
$\mathbb{Z}_2^{n - 1}$). -/
theorem isTree_iff_codingFinset_basis {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (σ : V ≃ Fin n) :
    G.IsTree ↔
      LinearIndependent (ZMod 2) (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) ∧
        Submodule.span (ZMod 2) (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  classical
  have hcardV : Fintype.card V = n := by simpa [Fintype.card_fin] using Fintype.card_congr σ
  have hfinrank : Module.finrank (ZMod 2) (Fin (n - 1) → ZMod 2) = n - 1 :=
    finrank_fin_sub_one_zmod_two n
  have hrange : Set.range (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) =
      (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) := Subtype.range_coe
  constructor
  · intro htree
    have hli : LinearIndependent (ZMod 2)
        (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) :=
      (isAcyclic_iff_codingFinset σ).mp htree.isAcyclic
    have hcard_edges : (codingFinset G σ).card = n - 1 := by
      rw [card_codingFinset G σ]; have := htree.card_edgeFinset; omega
    have hspan : Submodule.span (ZMod 2) (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
      have hcard' : Module.finrank (ZMod 2) (Fin (n - 1) → ZMod 2) =
          Fintype.card (codingFinset G σ) := by rw [hfinrank, Fintype.card_coe, hcard_edges]
      have hli' : LinearIndependent (ZMod 2)
          (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) := hli
      rw [← hrange]; exact hli'.span_eq_top_of_card_eq_finrank' hcard'.symm
    exact ⟨hli, hspan⟩
  · rintro ⟨hli, hspan⟩
    have hacyc : G.IsAcyclic := (isAcyclic_iff_codingFinset σ).mpr hli
    have hcard_le : (codingFinset G σ).card ≤ n - 1 := by
      have h1 := hli.fintype_card_le_finrank; rw [Fintype.card_coe, hfinrank] at h1; exact h1
    have hcard_ge : n - 1 ≤ (codingFinset G σ).card := by
      have hfin := finrank_span_le_ncard (R := ZMod 2)
        (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) (Finset.finite_toSet _)
      rw [hspan, finrank_top, hfinrank, Set.ncard_coe_finset] at hfin; exact hfin
    have hncard_edges : G.edgeSet.ncard + 1 = Nat.card V := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        ← card_codingFinset G σ, Nat.card_eq_fintype_card, hcardV]
      have _hce : (codingFinset G σ).card = n - 1 := le_antisymm hcard_le hcard_ge; omega
    exact SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      ⟨hacyc, hncard_edges⟩

/-- A finite simple graph $G$ on $n \ge 1$ vertices is a tree if and only if for every coding
bijection $\sigma : V \simeq \mathrm{Fin}\, n$, $\beta(G, n)$ is a $\mathbb{Z}_2$-basis of
$\mathbb{Z}_2^{n - 1}$. -/
theorem isTree_iff_forall_codingFinset_basis {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) :
    G.IsTree ↔
      ∀ σ : V ≃ Fin n,
        LinearIndependent (ZMod 2) (Subtype.val : codingFinset G σ → (Fin (n - 1) → ZMod 2)) ∧
          Submodule.span (ZMod 2) (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  exact ⟨fun h σ ↦ (isTree_iff_codingFinset_basis hn σ).mp h,
    fun h ↦ (isTree_iff_codingFinset_basis hn hσ₀.some).mpr (h hσ₀.some)⟩

/-- Given a finite simple graph $G$ on $n \ge 1$ vertices with coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$ and $T \subseteq G.\mathrm{edgeSet}$ with coding image $B$,
$T$ is a spanning tree of $G$ if and only if $B$ is a $\mathbb{Z}_2$-basis of
$\mathbb{Z}_2^{n - 1}$. -/
theorem isSpanningTree_iff_codingFinset_basis {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (σ : V ≃ Fin n) (T : Finset (Sym2 V))
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.IsSpanningTree T ↔
      LinearIndependent (ZMod 2)
          (Subtype.val : (T.image (edgeCodeVec σ)) → (Fin (n - 1) → ZMod 2)) ∧
        Submodule.span (ZMod 2) ((T.image (edgeCodeVec σ)) : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  have hHT_eq : H.edgeSet = (T : Set (Sym2 V)) := by
    ext e; simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.not_isDiag_of_mem_edgeSet (hTG h)⟩⟩
  have hcode_H : codingFinset H σ = T.image (edgeCodeVec σ) := by
    ext v; rw [mem_codingFinset, Finset.mem_image]
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, Finset.mem_coe.mp (hHT_eq ▸ he), h⟩,
      fun ⟨e, he, h⟩ ↦ ⟨e, hHT_eq ▸ (Finset.mem_coe.mpr he), h⟩⟩
  rw [← hcode_H, ← isTree_iff_codingFinset_basis hn σ, SimpleGraph.isSpanningTree_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTG, h⟩⟩

/-- For a connected finite simple graph $G$ with coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$ and subset $B \subseteq \beta(G, n)$, the edge set of $G$
encoded by $B$ forms a spanning tree of $G$ if and only if $B$ is a $\mathbb{Z}_2$-basis of
$\mathbb{Z}_2^{n - 1}$. -/
theorem isSpanningTree_of_codingFinset_subset_iff_basis {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n)
    (hG : G.Connected) {B : Finset (Fin (n - 1) → ZMod 2)} (hBG : B ⊆ codingFinset G σ) :
    G.IsSpanningTree {e ∈ G.edgeSet | edgeCodeVec σ e ∈ B} ↔
      LinearIndependent (ZMod 2) (Subtype.val : B → (Fin (n - 1) → ZMod 2)) ∧
        Submodule.span (ZMod 2) (B : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  classical
  have hn : 1 ≤ n := by
    have hpos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.nonempty
    have hcard : Fintype.card V = n := by simpa [Fintype.card_fin] using Fintype.card_congr σ
    omega
  let T : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ edgeCodeVec σ e ∈ B)
  have hT_coe : (T : Set (Sym2 V)) = {e ∈ G.edgeSet | edgeCodeVec σ e ∈ B} := by ext e; simp [T]
  have hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ (hT_coe ▸ he).1
  have hT_img : T.image (edgeCodeVec σ) = B := by
    ext v; rw [Finset.mem_image]
    refine ⟨fun ⟨e, he, h⟩ ↦ h ▸ (Finset.mem_filter.mp he).2, fun hv ↦ ?_⟩
    obtain ⟨e, he, he_eq⟩ := mem_codingFinset.mp (hBG hv)
    exact ⟨e, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, he_eq ▸ hv⟩, he_eq⟩
  rw [← hT_coe, isSpanningTree_iff_codingFinset_basis hn σ T hTG, hT_img]

/-- For $S \subseteq C(n - 1)$ with $n \ge 1$ and $B \subseteq S$, the edge set corresponding to
$B$ forms a spanning tree of `graphOfCode n S` if and only if $B$ is a $\mathbb{Z}_2$-basis of
$\mathbb{Z}_2^{n - 1}$. -/
theorem isSpanningTree_graphOfCode_iff_basis {n : ℕ} (hn : 1 ≤ n)
    {S B : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1)) (hBS : B ⊆ S) :
    (graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))).IsSpanningTree
        (graphOfCode n (B : Set (Fin (n - 1) → ZMod 2))).edgeSet ↔
      LinearIndependent (ZMod 2) (Subtype.val : B → (Fin (n - 1) → ZMod 2)) ∧
        Submodule.span (ZMod 2) (B : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  classical
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let H := graphOfCode n (B : Set (Fin (n - 1) → ZMod 2))
  have hB_fin : B ⊆ consecutiveOnesFinset (n - 1) := by
    have : (B : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      Set.Subset.trans (Finset.coe_subset.mpr hBS) hS
    rwa [← Finset.coe_subset, coe_consecutiveOnesFinset]
  have hcode_H : codingFinset H (Equiv.refl (Fin n)) = B := codingFinset_graphOfCode hB_fin
  have hHG : H.edgeSet ⊆ G.edgeSet := by
    intro e he; induction e using Sym2.ind with
    | _ i j =>
      have hadj : H.Adj i j := he; rw [graphOfCode_def] at hadj
      exact (graphOfCode_def n _ i j).mpr ⟨hadj.1, hBS hadj.2⟩
  have hiso : G.IsSpanningTree H.edgeSet ↔ H.IsTree := by
    rw [SimpleGraph.isSpanningTree_iff, SimpleGraph.fromEdgeSet_edgeSet]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hHG, h⟩⟩
  rw [hiso, isTree_iff_codingFinset_basis hn (Equiv.refl (Fin n)), hcode_H]

/-- A finite simple graph $G$ on $n \ge 1$ vertices with coding bijection
$\sigma : V \simeq \mathrm{Fin}\, n$ is connected if and only if
$\mathrm{span}_{\mathbb{Z}_2}(\beta(G, n)) = \mathbb{Z}_2^{n - 1}$. -/
theorem connected_iff_codingFinset_span_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (σ : V ≃ Fin n) :
    G.Connected ↔
      Submodule.span (ZMod 2) (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  classical
  constructor
  · intro hconn
    obtain ⟨T, hT_base⟩ := G.graphicMatroid.exists_isBase
    have hT_span : G.IsSpanningTree T := hconn.graphicMatroid_isBase_iff_isSpanningTree.mp hT_base
    have hT_fin : T.Finite := Set.toFinite T
    let Tf : Finset (Sym2 V) := hT_fin.toFinset
    have hTf_coe : (Tf : Set (Sym2 V)) = T := Set.Finite.coe_toFinset hT_fin
    have hTf_sub : (Tf : Set (Sym2 V)) ⊆ G.edgeSet := hTf_coe ▸ hT_span.1
    have hspan_Tf :=
      (isSpanningTree_iff_codingFinset_basis hn σ Tf hTf_sub).mp (hTf_coe ▸ hT_span) |>.2
    have hTf_img : Tf.image (edgeCodeVec σ) ⊆ codingFinset G σ := fun v hv ↦ by
      rw [Finset.mem_image] at hv; obtain ⟨e, he, rfl⟩ := hv
      exact mem_codingFinset.mpr ⟨e, hTf_sub (Finset.mem_coe.mpr he), rfl⟩
    rw [eq_top_iff, ← hspan_Tf]
    exact Submodule.span_mono (Finset.coe_subset.mpr hTf_img)
  · intro hspan
    obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent (ZMod 2)
      (codingFinset G σ : Set (Fin (n - 1) → ZMod 2))
    let B : Finset (Fin (n - 1) → ZMod 2) := (s.toFinite).toFinset
    have hBS : B ⊆ codingFinset G σ := fun v hv ↦ hs_sub ((Set.Finite.mem_toFinset _).mp hv)
    have hB_coe : (B : Set (Fin (n - 1) → ZMod 2)) = s := Set.Finite.coe_toFinset _
    have hli_B : LinearIndependent (ZMod 2) (Subtype.val : B → (Fin (n - 1) → ZMod 2)) := by
      rwa [← hB_coe] at hli_s
    have hspan_B : Submodule.span (ZMod 2) (B : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
      have : Submodule.span (ZMod 2) s = Submodule.span (ZMod 2)
          (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) := hspan_s
      rw [hB_coe, this, hspan]
    let T : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ edgeCodeVec σ e ∈ B)
    have hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
      G.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
    have hT_img : T.image (edgeCodeVec σ) = B := by
      ext v; rw [Finset.mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2
      · intro hv
        obtain ⟨e, he, he_eq⟩ := mem_codingFinset.mp (hBS hv)
        exact ⟨e, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, he_eq ▸ hv⟩, he_eq⟩
    have hT_span : G.IsSpanningTree T := by
      rw [isSpanningTree_iff_codingFinset_basis hn σ T hTG, hT_img]
      exact ⟨hli_B, hspan_B⟩
    exact hT_span.connected_graph

/-- A finite simple graph $G$ on $n \ge 1$ vertices is connected if and only if for every coding
bijection $\sigma : V \simeq \mathrm{Fin}\, n$,
$\mathrm{span}_{\mathbb{Z}_2}(\beta(G, n)) = \mathbb{Z}_2^{n - 1}$. -/
theorem connected_iff_forall_codingFinset_span_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) :
    G.Connected ↔
      ∀ σ : V ≃ Fin n,
        Submodule.span (ZMod 2) (codingFinset G σ : Set (Fin (n - 1) → ZMod 2)) = ⊤ := by
  have hσ₀ : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  exact ⟨fun h σ ↦ (connected_iff_codingFinset_span_eq_top hn σ).mp h,
    fun h ↦ (connected_iff_codingFinset_span_eq_top hn hσ₀.some).mpr (h hσ₀.some)⟩

end LinearAlgebraCharacterizations

section SanityWitnesses

private def c3CodingFinset : Finset (Fin 2 → ZMod 2) := {![1, 1], ![0, 1], ![1, 0]}

private lemma c3CodingFinset_subset :
    (c3CodingFinset : Set (Fin 2 → ZMod 2)) ⊆ consecutiveOnesSet 2 := by
  intro v hv
  simp only [c3CodingFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl <;> rw [mem_consecutiveOnesSet] <;> decide

/-- Positive witness: `{![1, 1], ![0, 1], ![1, 0]} ⊆ C(2)` induces a `3`-cycle graph. -/
theorem isCycleGraph_three_tildeGraph_c3CodingFinset :
    IsCycleGraph (tildeGraph 3 ({![1, 1], ![0, 1], ![1, 0]} : Set (Fin 2 → ZMod 2))) 3 := by
  have heq : ({![1, 1], ![0, 1], ![1, 0]} : Set (Fin 2 → ZMod 2)) = c3CodingFinset := by
    simp [c3CodingFinset]
  rw [heq]; exact tildeGraph_three_isCycleGraph_of_sum_eq_zero (n := 3) c3CodingFinset_subset
    (by decide) (by decide)

/-- Positive witness: `pathGraph 3` is a tree and its coding set is a basis of `Fin 2 → ZMod 2`. -/
theorem isTree_pathGraph_three :
    (SimpleGraph.pathGraph 3).IsTree ∧
      LinearIndependent (ZMod 2)
        (Subtype.val : codingFinset (SimpleGraph.pathGraph 3) (Equiv.refl (Fin 3)) →
          (Fin 2 → ZMod 2)) ∧
      Submodule.span (ZMod 2)
        (codingFinset (SimpleGraph.pathGraph 3) (Equiv.refl (Fin 3)) :
          Set (Fin 2 → ZMod 2)) = ⊤ := by
  have htree : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  exact ⟨htree, (isTree_iff_codingFinset_basis (by decide) (Equiv.refl (Fin 3))).mp htree⟩

/-- Negative witness: `cycleGraph 3` is not bipartite and not acyclic. -/
theorem not_isBipartite_and_not_isAcyclic_cycleGraph_three :
    ¬ (SimpleGraph.cycleGraph 3).IsBipartite ∧ ¬ (SimpleGraph.cycleGraph 3).IsAcyclic := by
  have hsub : c3CodingFinset ⊆
      codingFinset (SimpleGraph.cycleGraph 3) (Equiv.refl (Fin 3)) := by
    intro v hv; rw [mem_codingFinset]
    simp only [c3CodingFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine ⟨s(0, 2), by decide, ?_⟩; rw [edgeCodeVec_mk_eq_pairCodeVec]; decide
    · refine ⟨s(0, 1), by decide, ?_⟩; rw [edgeCodeVec_mk_eq_pairCodeVec]; decide
    · refine ⟨s(1, 2), by decide, ?_⟩; rw [edgeCodeVec_mk_eq_pairCodeVec]; decide
  exact ⟨fun hbip ↦ (isBipartite_iff_codingFinset (Equiv.refl (Fin 3))).mp hbip
      c3CodingFinset hsub (by decide) (by decide),
    fun hacyc ↦ (isAcyclic_iff_codingFinset_sum_ne_zero (Equiv.refl (Fin 3))).mp hacyc
      c3CodingFinset hsub (by decide) (by decide)⟩

end SanityWitnesses

end Papers.arxiv_1505_04602
