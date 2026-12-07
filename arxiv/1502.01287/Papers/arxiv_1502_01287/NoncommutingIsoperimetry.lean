module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Nardulli, Francesco G. Russo, "Two
   bounds on the noncommuting graph", arXiv:1502.01287 (arXiv:1502.01287v1),
   https://arxiv.org/abs/1502.01287, DOI: https://doi.org/10.1515/math-2015-0027. Original paper
   copyright (c) 2015 Stefano Nardulli, Francesco G. Russo, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import «Papers».arxiv_1502_01287.PropertyP

/-!
# Isoperimetric Inequality on the Noncommuting Graph and $Q_8$ / $S_3$ Benchmarks

This module formalizes the first main isoperimetric theorem for the noncommuting graph $\Gamma_G$
and its concrete group-theoretic evaluations from Section 2 of Stefano Nardulli and Francesco G.
Russo, *"Two bounds on the noncommuting graph"*, `arXiv:1502.01287v1` (*Central European Journal of
Mathematics* **13** (2015), 273–282), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Isoperimetric inequality for $\Gamma_G$**: defines the explicit constant
   `noncommutingIsoConst` matching line 153 of `arXiv:1502.01287v1`, proves the equivalence between
   $\Omega \ne V$ and $\mu(\Omega) \le \mu(V) - \omega$, establishes
   $|\partial\Omega| \ge c (\sum_{x \in \Omega} \deg(x))^{1 - 1/\nu_2}$ for every proper subset
   $\Omega \subsetneq G \setminus Z(G)$ of every finite non-commutative group $G$, and proves
   failure at $\Omega = V$.
2. **Explicit benchmarks on $Q_8$ and $S_3$**: proves Wagner planarity of $\Gamma_{Q_8}$, computes
   $\omega = \nu_2 = 4$, $c(Q_8) = 4^{3/4} / (4^8 e^8)$, inward weights $\mu^i_j = 1$ and
   $\mu^i_{-i} = 4$, and $\nu_3 = 1 \ne 4 = \nu_2$ on `QuaternionGroup 2` ($Q_8$), and evaluates
   $\omega = \nu_2 = 3$ and proper-subset isoperimetry on `Equiv.Perm (Fin 3)` ($S_3$).

## Main declarations

All declarations live in `namespace Papers.arxiv_1502_01287`:

- **Isoperimetric bound on $\Gamma_G$**: `noncommutingIsoConst`, `noncommutingIsoConst_pos`,
  `ne_univ_iff_vertexMeasure_le_sub_minDegree`, `card_edgeBoundaryFinset_noncommutingGraph_ge`,
  `isoperimetric_noncommutingGraph`, `isoperimetric_noncommutingGraph_of_vertexMeasure_le`,
  `not_isoperimetric_noncommutingGraph_univ`.
- **Benchmarks on `QuaternionGroup 2` ($Q_8$) and `Equiv.Perm (Fin 3)` ($S_3$)**: `q8I`, `q8NegI`,
  `q8J`, `isWagnerPlanar_noncommutingGraph_quaternionGroup_two`,
  `noncommutingMinDegree_quaternionGroup_two`, `noncommutingRelIsoDimTwo_quaternionGroup_two`,
  `noncommutingIsoConst_quaternionGroup_two`, `inwardWeight_q8I_q8J`, `inwardWeight_q8I_q8NegI`,
  `relIsoDim_three_quaternionGroup_two`, `relIsoDim_three_ne_two_quaternionGroup_two`,
  `q8_isoConst_mul_twentyFour_rpow_le_twelve`, `not_isoperimetric_quaternionGroup_two_univ`,
  `isoperimetric_quaternionGroup_two`, `noncommutingMinDegree_perm_fin3`,
  `noncommutingRelIsoDimTwo_perm_fin3`, `isoperimetric_perm_fin3`.

## Source correspondence

- `main.tex` (`arXiv:1502.01287v1`):
  - Section 2, Lemma 2.4 (line 138, $\nu_3$ vs. $\nu_2$):
    `relIsoDim_three_quaternionGroup_two`, `relIsoDim_three_ne_two_quaternionGroup_two`.
  - Section 2, Theorem 2.6 (`main.tex:150–157`): `noncommutingIsoConst`,
    `card_edgeBoundaryFinset_noncommutingGraph_ge`, `isoperimetric_noncommutingGraph`,
    `isoperimetric_noncommutingGraph_of_vertexMeasure_le`.
  - Section 2, Example 2.7 (lines 161–164, $Q_8$ planarity, regularity, $\nu_2 = 4$, and constant
    evaluation) and $S_3$ benchmark: `isWagnerPlanar_noncommutingGraph_quaternionGroup_two`,
    `noncommutingRelIsoDimTwo_quaternionGroup_two`, `noncommutingIsoConst_quaternionGroup_two`,
    `inwardWeight_q8I_q8J`, `inwardWeight_q8I_q8NegI`, `q8_isoConst_mul_twentyFour_rpow_le_twelve`,
    `isoperimetric_quaternionGroup_two`, `isoperimetric_perm_fin3`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full discussion:

1. **Lemma 2.4 (line 138)**: Because strict geodesic balls $B_\xi(r) = \{\rho_\xi < r\}$ include
   distance-$2$ vertices at $r = 3$ but not at $r = 2$, on $Q_8$ one has $\nu_3 = 1 \ne 4 = \nu_2$
   (`relIsoDim_three_ne_two_quaternionGroup_two`).
2. **Theorem 2.6 (lines 150–154) and Example 2.7 (lines 161–164)**: At $\Omega = V = G \setminus
   Z(G)$, $|\partial V| = 0$ violates the inequality (`not_isoperimetric_noncommutingGraph_univ`;
   Example 2.7 line 163 writes $|E| = 12$ in place of $|\partial V| = 0$), while for all proper
   subsets $\Omega \subsetneq G \setminus Z(G)$ the inequality holds with the printed constant $c$
   (`isoperimetric_noncommutingGraph`). On $Q_8$, $\mu^i_j = 1$ (rather than $0$) and
   $\mu^i_{-i} = 4$ (rather than $1$), leaving $\nu_2 = 4$ unchanged (`inwardWeight_q8I_q8J`,
   `inwardWeight_q8I_q8NegI`).
-/

public section

namespace Papers.arxiv_1502_01287

open PaperLib

/-! ### Section 2: First Main Result — Isoperimetric Inequality for $\Gamma_G$ -/

section NoncommutingIsoperimetry

/-- The explicit isoperimetric constant
$c(G) = \frac{\omega^{1 - 1 / \nu_2}}{4^{\nu_2 + 3} \nu_2 e^{2 \nu_2}}$ of the noncommuting graph
$\Gamma_G$. -/
noncomputable def noncommutingIsoConst (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] : ℝ :=
  (noncommutingMinDegree G) ^ (1 - 1 / noncommutingRelIsoDimTwo G) /
    (4 ^ (noncommutingRelIsoDimTwo G + 3) * noncommutingRelIsoDimTwo G *
      Real.exp (2 * noncommutingRelIsoDimTwo G))

lemma noncommutingIsoConst_def (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    noncommutingIsoConst G =
      (noncommutingMinDegree G) ^ (1 - 1 / noncommutingRelIsoDimTwo G) /
        (4 ^ (noncommutingRelIsoDimTwo G + 3) * noncommutingRelIsoDimTwo G *
          Real.exp (2 * noncommutingRelIsoDimTwo G)) := by
  rfl

/-- For every finite non-commutative group $G$ with locally finite noncommuting graph,
`noncommutingIsoConst G` is strictly positive. -/
theorem noncommutingIsoConst_pos {G : Type*} [Group G] [Finite G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    0 < noncommutingIsoConst G := by
  have hω : 0 < noncommutingMinDegree G :=
    lt_of_lt_of_le (by norm_num) (three_le_noncommutingMinDegree hG)
  have hν : 0 < noncommutingRelIsoDimTwo G :=
    lt_of_lt_of_le (by norm_num) (three_le_noncommutingRelIsoDimTwo hG)
  rw [noncommutingIsoConst_def]; exact div_pos (Real.rpow_pos_of_pos hω _) (by positivity)

/-- On a finite non-commutative group $G$, a subset $\Omega \subseteq G \setminus Z(G)$ is proper
($\Omega \ne V$) if and only if $\mu(\Omega) \le \mu(V) - \omega$. -/
theorem ne_univ_iff_vertexMeasure_le_sub_minDegree {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G)) :
    Ω ≠ Finset.univ ↔
      WeightedGraph.vertexMeasure (noncommutingWeight G) Ω ≤
        WeightedGraph.vertexMeasure (noncommutingWeight G) Finset.univ -
          noncommutingMinDegree G := by
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  refine ⟨fun hne ↦ ?_, fun hle heq ↦ by subst heq; linarith [three_le_noncommutingMinDegree hG]⟩
  have hex : ∃ z : Group.Noncentral G, z ∉ Ω := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨z, hz⟩ := hex
  have hins := WeightedGraph.vertexMeasure_mono hb (Finset.subset_univ (insert z Ω))
  rw [WeightedGraph.vertexMeasure_insert b hz, weightedDegree_noncommutingWeight] at hins
  linarith [noncommutingMinDegree_le_degree z]

private lemma exists_crossing_edge_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Ω : Finset V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ Ω) (hv : v ∉ Ω) :
    (G.edgeBoundaryFinset Ω).Nonempty := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons w₁ w₂ _ hadj p' ih =>
    exact if hw₂ : w₂ ∈ Ω then ih hw₂ hv
      else ⟨s(w₁, w₂), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hu, hw₂⟩⟩⟩

/-- **Theorem 2.6** (`main.tex:150–157`, label: `spec1`, combinatorial form): for every finite
non-commutative group $G$ and every proper subset $\Omega \subsetneq G \setminus Z(G)$,
$c(G) (\sum_{x \in \Omega} \deg(x))^{1 - 1 / \nu_2} \le |\partial \Omega|$. -/
theorem card_edgeBoundaryFinset_noncommutingGraph_ge {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G))
    (hΩ : Ω ≠ Finset.univ) :
    noncommutingIsoConst G *
        (∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (1 - 1 / noncommutingRelIsoDimTwo G) ≤
      (((Group.noncommutingGraph G).edgeBoundaryFinset Ω).card : ℝ) := by
  let Γ := Group.noncommutingGraph G
  let ν := noncommutingRelIsoDimTwo G
  have hν_eq : noncommutingMinDegree G = ν := (noncommutingRelIsoDimTwo_eq_minDegree hG).symm
  have hν3 : 3 ≤ ν := three_le_noncommutingRelIsoDimTwo hG
  have hν_pos : 0 < ν := by linarith
  have hexp_pos : 0 < 1 - 1 / ν := by linarith [one_div_le_one_div_of_le (by norm_num) hν3]
  have hexp_le_one : 1 - 1 / ν ≤ 1 := by linarith [show 0 ≤ 1 / ν by positivity]
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    rw [Finset.sum_empty, Real.zero_rpow hexp_pos.ne', mul_zero]; exact Nat.cast_nonneg _
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hΩ_empty
    have hex_v : ∃ v : Group.Noncentral G, v ∉ Ω := by
      by_contra hall; push Not at hall; exact hΩ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hex_v
    obtain ⟨p⟩ := Group.connected_noncommutingGraph hG u v
    have hcard_ge_one : (1 : ℝ) ≤ ((Γ.edgeBoundaryFinset Ω).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (exists_crossing_edge_of_walk p hu hv)
    obtain ⟨x₀, hx₀⟩ := exists_degree_eq_noncommutingMinDegree hG
    have hcard_lt : (Fintype.card (Group.Noncentral G) : ℝ) < 2 * ν := by
      have hlt_nat := Group.card_noncentral_lt_two_mul_degree_noncommutingGraph x₀
      rw [Nat.card_eq_fintype_card] at hlt_nat
      have hlt_real : (Fintype.card (Group.Noncentral G) : ℝ) < 2 * (Γ.degree x₀ : ℝ) := by
        exact_mod_cast hlt_nat
      rwa [hx₀, hν_eq] at hlt_real
    have hsum_le : ∑ x ∈ Ω, (Γ.degree x : ℝ) ≤ 4 * ν ^ 2 := by
      have hdeg_le : ∀ x ∈ Ω, (Γ.degree x : ℝ) ≤ 2 * ν := fun x _ ↦ by
        linarith [show (Γ.degree x : ℝ) ≤ (Fintype.card (Group.Noncentral G) : ℝ) by
          exact_mod_cast (Γ.degree_lt_card_verts x).le]
      have hΩ_le : (Ω.card : ℝ) ≤ 2 * ν := by
        linarith [show (Ω.card : ℝ) ≤ (Fintype.card (Group.Noncentral G) : ℝ) by
          exact_mod_cast Ω.card_le_univ]
      calc ∑ x ∈ Ω, (Γ.degree x : ℝ) ≤ ∑ _x ∈ Ω, (2 * ν) := Finset.sum_le_sum hdeg_le
        _ = (Ω.card : ℝ) * (2 * ν) := by simp
        _ ≤ (2 * ν) * (2 * ν) := mul_le_mul_of_nonneg_right hΩ_le (by positivity)
        _ = 4 * ν ^ 2 := by ring
    have hsum_nonneg : 0 ≤ ∑ x ∈ Ω, (Γ.degree x : ℝ) :=
      Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _
    have hrpow_sum : (∑ x ∈ Ω, (Γ.degree x : ℝ)) ^ (1 - 1 / ν) ≤ 4 * ν ^ 2 :=
      (Real.rpow_le_rpow hsum_nonneg hsum_le hexp_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp_le_one).trans_eq (Real.rpow_one _))
    have hnum_le : (noncommutingMinDegree G) ^ (1 - 1 / ν) ≤ ν := by
      rw [hν_eq]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le_one).trans_eq (Real.rpow_one ν)
    have hexp_sq : ν ^ 2 ≤ Real.exp (2 * ν) := by
      calc ν ^ 2 ≤ (Real.exp ν) ^ 2 :=
            pow_le_pow_left₀ hν_pos.le (by linarith [Real.add_one_le_exp ν]) 2
        _ = Real.exp (2 * ν) := by rw [sq, ← Real.exp_add, two_mul]
    have hpow4 : (4 : ℝ) < (4 : ℝ) ^ (ν + 3) :=
      (by norm_num : (4 : ℝ) < (4 : ℝ) ^ (6 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hconst_lt_one :
        noncommutingIsoConst G * (∑ x ∈ Ω, (Γ.degree x : ℝ)) ^ (1 - 1 / ν) ≤ 1 := by
      rw [noncommutingIsoConst_def]
      change (noncommutingMinDegree G) ^ (1 - 1 / ν) / (4 ^ (ν + 3) * ν * Real.exp (2 * ν)) *
          (∑ x ∈ Ω, (Γ.degree x : ℝ)) ^ (1 - 1 / ν) ≤ 1
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      calc (noncommutingMinDegree G) ^ (1 - 1 / ν) * (∑ x ∈ Ω, (Γ.degree x : ℝ)) ^ (1 - 1 / ν)
          ≤ ν * (4 * ν ^ 2) :=
            mul_le_mul hnum_le hrpow_sum (Real.rpow_nonneg hsum_nonneg _) hν_pos.le
        _ ≤ ν * ((4 : ℝ) ^ (ν + 3) * Real.exp (2 * ν)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow4.le hexp_sq (by positivity) (by positivity)) hν_pos.le
        _ = (4 : ℝ) ^ (ν + 3) * ν * Real.exp (2 * ν) := by ring
    exact hconst_lt_one.trans hcard_ge_one

/-- **Theorem 2.6** (`main.tex:150–157`, label: `spec1`, measure form): for every finite
non-commutative group $G$ and every proper subset $\Omega \subsetneq G \setminus Z(G)$,
$c(G) \mu(\Omega)^{1 - 1 / \nu_2} \le \sigma(\partial \Omega)$. -/
theorem isoperimetric_noncommutingGraph {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G)) (hΩ : Ω ≠ Finset.univ) :
    noncommutingIsoConst G *
        (WeightedGraph.vertexMeasure (noncommutingWeight G) Ω) ^
          (1 - 1 / noncommutingRelIsoDimTwo G) ≤
      WeightedGraph.edgeBoundaryMeasure (noncommutingWeight G) Ω := by
  have hebm : WeightedGraph.edgeBoundaryMeasure (noncommutingWeight G) Ω =
      (((Group.noncommutingGraph G).edgeBoundaryFinset Ω).card : ℝ) := by
    rw [noncommutingWeight_def]; exact edgeBoundaryMeasure_noncommutingGraph Ω
  rw [vertexMeasure_noncommutingWeight, hebm]
  exact card_edgeBoundaryFinset_noncommutingGraph_ge hG Ω hΩ

/-- Small-volume formulation of `isoperimetric_noncommutingGraph`: the isoperimetric inequality
holds whenever $\mu(\Omega) \le \mu(V) - \omega$. -/
theorem isoperimetric_noncommutingGraph_of_vertexMeasure_le {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G))
    (hΩ : WeightedGraph.vertexMeasure (noncommutingWeight G) Ω ≤
      WeightedGraph.vertexMeasure (noncommutingWeight G) Finset.univ -
        noncommutingMinDegree G) :
    noncommutingIsoConst G *
        (WeightedGraph.vertexMeasure (noncommutingWeight G) Ω) ^
          (1 - 1 / noncommutingRelIsoDimTwo G) ≤
      WeightedGraph.edgeBoundaryMeasure (noncommutingWeight G) Ω :=
  isoperimetric_noncommutingGraph hG Ω
    ((ne_univ_iff_vertexMeasure_le_sub_minDegree hG Ω).mpr hΩ)

/-- **Failure at $\Omega = V$**: for every finite non-commutative group $G$, at
$\Omega = G \setminus Z(G)$ one has
$|\partial V| = 0 < c(G) (\sum_{x \in V} \deg(x))^{1 - 1/\nu_2}$. -/
theorem not_isoperimetric_noncommutingGraph_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) :
    (((Group.noncommutingGraph G).edgeBoundaryFinset Finset.univ).card : ℝ) <
      noncommutingIsoConst G *
        (∑ x ∈ (Finset.univ : Finset (Group.Noncentral G)),
          ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (1 - 1 / noncommutingRelIsoDimTwo G) := by
  rw [SimpleGraph.edgeBoundaryFinset_univ, Finset.card_empty, Nat.cast_zero]
  obtain ⟨x₀⟩ := Group.nonempty_noncentral_iff.mpr hG
  have hsum_pos : 0 < ∑ x ∈ (Finset.univ : Finset (Group.Noncentral G)),
      ((Group.noncommutingGraph G).degree x : ℝ) :=
    Finset.sum_pos (fun x _ ↦ Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide) (Group.three_le_degree_noncommutingGraph x)))
      ⟨x₀, Finset.mem_univ x₀⟩
  exact mul_pos (noncommutingIsoConst_pos hG) (Real.rpow_pos_of_pos hsum_pos _)

end NoncommutingIsoperimetry

/-! ### Section 2: Explicit Benchmarks on $Q_8$ (`QuaternionGroup 2`) and $S_3$ -/

section QuaternionAndPermBenchmarks

/-- The noncentral element $i = a_1 \in Q_8 \setminus Z(Q_8)$. -/
def q8I : Group.Noncentral (QuaternionGroup 2) :=
  Group.Noncentral.mk (QuaternionGroup.a 1) fun h ↦ by
    have hc := Subgroup.mem_center_iff.mp h (QuaternionGroup.xa 0); revert hc; decide

@[simp] lemma q8I_val : q8I.1 = QuaternionGroup.a 1 := by rfl

/-- The noncentral element $-i = a_3 \in Q_8 \setminus Z(Q_8)$. -/
def q8NegI : Group.Noncentral (QuaternionGroup 2) :=
  Group.Noncentral.mk (QuaternionGroup.a 3) fun h ↦ by
    have hc := Subgroup.mem_center_iff.mp h (QuaternionGroup.xa 0); revert hc; decide

@[simp] lemma q8NegI_val : q8NegI.1 = QuaternionGroup.a 3 := by rfl

/-- The noncentral element $j = x a_0 \in Q_8 \setminus Z(Q_8)$. -/
def q8J : Group.Noncentral (QuaternionGroup 2) :=
  Group.Noncentral.mk (QuaternionGroup.xa 0) fun h ↦ by
    have hc := Subgroup.mem_center_iff.mp h (QuaternionGroup.a 1); revert hc; decide

@[simp] lemma q8J_val : q8J.1 = QuaternionGroup.xa 0 := by rfl

private lemma not_isMulCommutative_quaternionGroup_two :
    ¬ IsMulCommutative (QuaternionGroup 2) :=
  Group.nonempty_noncentral_iff.mp ⟨q8I⟩

/-- **Example 2.7** (`main.tex:161–164`, planarity of $\Gamma_{Q_8}$): the $6$-vertex, $4$-regular
octahedral noncommuting graph of `QuaternionGroup 2` ($Q_8$) is Wagner planar (neither $K_5$ nor
$K_{3, 3}$ is a graph minor). -/
theorem isWagnerPlanar_noncommutingGraph_quaternionGroup_two :
    (Group.noncommutingGraph (QuaternionGroup 2)).IsWagnerPlanar := by
  classical
  let V := Group.Noncentral (QuaternionGroup 2)
  let Γ := Group.noncommutingGraph (QuaternionGroup 2)
  have hcardV : Fintype.card V = 6 := QuaternionGroup.fintypeCard_noncentral_two
  rw [SimpleGraph.isWagnerPlanar_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    let F : Fin 5 → Finset V := fun i ↦ (B i).toFinset
    have hdisj : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint F :=
      fun i _ j _ hij ↦ Set.disjoint_toFinset.mpr (hB.disjoint hij)
    have hsum_le : ∑ i : Fin 5, (F i).card ≤ 6 := by
      rw [← Finset.card_biUnion hdisj, ← hcardV]
      exact Finset.card_le_univ _
    have hpos : ∀ i : Fin 5, 1 ≤ (F i).card := fun i ↦
      Finset.one_le_card.mpr (Set.toFinset_nonempty.mpr (hB.nonempty i))
    let S₁ : Finset (Fin 5) := Finset.univ.filter fun i ↦ (F i).card = 1
    have hS₁_ge4 : 4 ≤ S₁.card := by
      have hsplit : ∑ i : Fin 5, (F i).card =
          ∑ i ∈ S₁, (F i).card + ∑ i ∈ S₁ᶜ, (F i).card := by
        rw [Finset.sum_add_sum_compl]
      have h1 : ∑ i ∈ S₁, (F i).card = S₁.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          smul_eq_mul, mul_one]
      have h2 : 2 * (S₁ᶜ).card ≤ ∑ i ∈ S₁ᶜ, (F i).card := by
        calc 2 * (S₁ᶜ).card = ∑ _i ∈ S₁ᶜ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ S₁ᶜ, (F i).card := Finset.sum_le_sum fun i hi ↦ by
              have hne1 : (F i).card ≠ 1 := fun h ↦
                (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              have hp := hpos i
              omega
      have hc : S₁.card + (S₁ᶜ).card = 5 := by simp
      omega
    have hsing : ∀ i ∈ S₁, ∃ v : V, B i = {v} := fun i hi ↦ by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2
      exact ⟨v, by simpa [F] using congrArg (↑· : Finset V → Set V) hv⟩
    let g : Fin 5 → V := fun i ↦ if hi : i ∈ S₁ then (hsing i hi).choose else q8I
    have hg_mem : ∀ i ∈ S₁, B i = {g i} := fun i hi ↦ by
      simp only [g, hi, ↓reduceDIte]; exact (hsing i hi).choose_spec
    have hg_inj : Set.InjOn g (S₁ : Set (Fin 5)) := fun i hi j hj hij ↦ by
      by_contra hne
      have hd := hB.disjoint hne
      rw [hg_mem i hi, hg_mem j hj, hij] at hd
      exact Set.disjoint_singleton.mp hd rfl
    let T : Finset V := S₁.image g
    have hT_card : 4 ≤ T.card := hS₁_ge4.trans_eq (Finset.card_image_of_injOn hg_inj).symm
    have hT_adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Γ.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h ↦ hxy (congrArg g h)
      obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj (G := Γ) hij
      rw [hg_mem i hi, Set.mem_singleton_iff] at hu
      rw [hg_mem j hj, Set.mem_singleton_iff] at hv
      rwa [← hu, ← hv]
    have hno4 : ¬ ∃ K : Finset V, 4 ≤ K.card ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Γ.Adj x y := by decide
    exact hno4 ⟨T, hT_card, hT_adj⟩
  · rintro ⟨B, hB⟩
    let F : Fin 3 ⊕ Fin 3 → Finset V := fun w ↦ (B w).toFinset
    have hdisj :
        ((Finset.univ : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)).PairwiseDisjoint F :=
      fun u _ v _ huv ↦ Set.disjoint_toFinset.mpr (hB.disjoint huv)
    have hsum_le : ∑ w : Fin 3 ⊕ Fin 3, (F w).card ≤ 6 := by
      rw [← Finset.card_biUnion hdisj, ← hcardV]
      exact Finset.card_le_univ _
    have hpos : ∀ w : Fin 3 ⊕ Fin 3, 1 ≤ (F w).card := fun w ↦
      Finset.one_le_card.mpr (Set.toFinset_nonempty.mpr (hB.nonempty w))
    have hcard1 : ∀ w : Fin 3 ⊕ Fin 3, (F w).card = 1 := fun w ↦ by
      by_contra hne
      have hgt : 2 ≤ (F w).card := by have := hpos w; omega
      have hsum_gt : 6 < ∑ u : Fin 3 ⊕ Fin 3, (F u).card := by
        calc 6 = ∑ _u ∈ (Finset.univ.erase w : Finset (Fin 3 ⊕ Fin 3)), 1 + 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
              simp
          _ < ∑ u ∈ Finset.univ.erase w, (F u).card + (F w).card :=
              Nat.add_lt_add_of_le_of_lt (Finset.sum_le_sum fun u _ ↦ hpos u) hgt
          _ = ∑ u : Fin 3 ⊕ Fin 3, (F u).card :=
              Finset.sum_erase_add Finset.univ (fun u ↦ (F u).card) (Finset.mem_univ w)
      omega
    have hsing : ∀ w : Fin 3 ⊕ Fin 3, ∃ v : V, B w = {v} := fun w ↦ by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hcard1 w)
      exact ⟨v, by simpa [F] using congrArg (↑· : Finset V → Set V) hv⟩
    let g : Fin 3 ⊕ Fin 3 → V := fun w ↦ (hsing w).choose
    have hg_eq : ∀ w, B w = {g w} := fun w ↦ (hsing w).choose_spec
    have hg_inj : Function.Injective g := fun u v huv ↦ by
      by_contra hne
      have hd := hB.disjoint hne
      rw [hg_eq u, hg_eq v, huv] at hd
      exact Set.disjoint_singleton.mp hd rfl
    let L : Finset V := Finset.univ.image (g ∘ Sum.inl)
    let R : Finset V := Finset.univ.image (g ∘ Sum.inr)
    have hL_card : L.card = 3 := by
      dsimp only [L]
      rw [Finset.card_image_of_injective _ (hg_inj.comp Sum.inl_injective), Finset.card_univ,
        Fintype.card_fin]
    have hR_card : R.card = 3 := by
      dsimp only [R]
      rw [Finset.card_image_of_injective _ (hg_inj.comp Sum.inr_injective), Finset.card_univ,
        Fintype.card_fin]
    have hLR_adj : ∀ x ∈ L, ∀ y ∈ R, Γ.Adj x y := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
      have hadj_bip : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) := by simp
      obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj hadj_bip
      rw [hg_eq (.inl i), Set.mem_singleton_iff] at hu
      rw [hg_eq (.inr j), Set.mem_singleton_iff] at hv
      dsimp only [Function.comp_apply]
      rwa [← hu, ← hv]
    have hR_eq : R = Lᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_compl]
        intro hyL
        rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
        rcases Finset.mem_image.mp hyL with ⟨i, -, hij⟩
        dsimp only [Function.comp_apply] at hij
        exact Sum.inl_ne_inr (hg_inj hij)
      · rw [Finset.card_compl, hcardV, hL_card, hR_card]
    have hno33 : ¬ ∃ A : Finset V, A.card = 3 ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, Γ.Adj x y := by decide
    exact hno33 ⟨L, hL_card, hR_eq ▸ hLR_adj⟩

/-- On the quaternion group $Q_8$, the minimum vertex degree of $\Gamma_{Q_8}$ is $\omega = 4$. -/
theorem noncommutingMinDegree_quaternionGroup_two :
    noncommutingMinDegree (QuaternionGroup 2) = 4 := by
  obtain ⟨x₀, hx₀⟩ :=
    exists_degree_eq_noncommutingMinDegree not_isMulCommutative_quaternionGroup_two
  rw [← hx₀, QuaternionGroup.isRegularOfDegree_noncommutingGraph_two x₀]; norm_num

/-- On the quaternion group $Q_8$, the scale-$2$ relative isoperimetric dimension is $\nu_2 = 4$. -/
theorem noncommutingRelIsoDimTwo_quaternionGroup_two :
    noncommutingRelIsoDimTwo (QuaternionGroup 2) = 4 := by
  rw [noncommutingRelIsoDimTwo_eq_minDegree not_isMulCommutative_quaternionGroup_two,
    noncommutingMinDegree_quaternionGroup_two]

/-- On the quaternion group $Q_8$, $c(Q_8) = \frac{4^{3 / 4}}{4^8 e^8}$. -/
theorem noncommutingIsoConst_quaternionGroup_two :
    noncommutingIsoConst (QuaternionGroup 2) =
      (4 : ℝ) ^ (3 / 4 : ℝ) / (4 ^ 8 * Real.exp 8) := by
  rw [noncommutingIsoConst_def, noncommutingMinDegree_quaternionGroup_two,
    noncommutingRelIsoDimTwo_quaternionGroup_two, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (4 : ℝ) ^ ((4 : ℝ) + 3) * 4 = 4 ^ 8 by norm_num, show (2 : ℝ) * 4 = 8 by norm_num]

/-- On $\Gamma_{Q_8}$, the adjacent noncentral elements $i = a_1$ and $j = x a_0$ lie at distance
$1$ and have inward weight $\mu^i_j = 1$. -/
theorem inwardWeight_q8I_q8J :
    (Group.noncommutingGraph (QuaternionGroup 2)).dist q8I q8J = 1 ∧
      WeightedGraph.inwardWeight (noncommutingWeight (QuaternionGroup 2))
        (isGraphWeight_noncommutingWeight (QuaternionGroup 2)) q8I q8J = 1 := by
  let Γ := Group.noncommutingGraph (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have hsupp : WeightedGraph.supportGraph (noncommutingWeight (QuaternionGroup 2)) hb = Γ :=
    supportGraph_noncommutingWeight (QuaternionGroup 2)
  have hadj : Γ.Adj q8I q8J := by
    rw [Group.noncommutingGraph_adj, q8I_val, q8J_val, commute_iff_eq]; decide
  have hd : Γ.dist q8I q8J = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hconn : (WeightedGraph.supportGraph (noncommutingWeight (QuaternionGroup 2)) hb).Connected :=
    hsupp.symm ▸ Group.connected_noncommutingGraph not_isMulCommutative_quaternionGroup_two
  exact ⟨hd, (WeightedGraph.inwardWeight_of_dist_eq_one hb hconn (by rwa [hsupp])).trans
    (noncommutingWeight_of_not_commute (Group.noncommutingGraph_adj.mp hadj.symm))⟩

/-- On $\Gamma_{Q_8}$, the antipodal commuting elements $i = a_1$ and $-i = a_3$ lie at distance
$2$ and have inward weight $\mu^i_{-i} = 4$. -/
theorem inwardWeight_q8I_q8NegI :
    (Group.noncommutingGraph (QuaternionGroup 2)).dist q8I q8NegI = 2 ∧
      WeightedGraph.inwardWeight (noncommutingWeight (QuaternionGroup 2))
        (isGraphWeight_noncommutingWeight (QuaternionGroup 2)) q8I q8NegI = 4 := by
  let Γ := Group.noncommutingGraph (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have hsupp : WeightedGraph.supportGraph (noncommutingWeight (QuaternionGroup 2)) hb = Γ :=
    supportGraph_noncommutingWeight (QuaternionGroup 2)
  have hne : q8I ≠ q8NegI := fun h ↦ by
    have hv := congrArg Subtype.val h; rw [q8I_val, q8NegI_val] at hv; revert hv; decide
  have hcomm : Commute q8I.1 q8NegI.1 := by
    rw [q8I_val, q8NegI_val, commute_iff_eq]; decide
  have hd : Γ.dist q8I q8NegI = 2 := Group.dist_noncommutingGraph_eq_two_of_commute hne hcomm
  refine ⟨hd, ?_⟩
  have hsame_adj : ∀ g : QuaternionGroup 2,
      ¬ Commute (QuaternionGroup.a 3) g → ¬ Commute (QuaternionGroup.a 1) g := by
    intro g; rw [commute_iff_eq, commute_iff_eq]; revert g; decide
  rw [WeightedGraph.inwardWeight_def, hsupp, hd, tsum_eq_sum (s := Γ.neighborFinset q8NegI)]
  · have hcongr :
        ∑ y ∈ Γ.neighborFinset q8NegI,
            (if Γ.dist q8I y < 2 then noncommutingWeight (QuaternionGroup 2) q8NegI y else 0) =
          ∑ _y ∈ Γ.neighborFinset q8NegI, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj_neg : Γ.Adj q8NegI y := (Γ.mem_neighborFinset q8NegI y).mp hy
      have hnc_neg : ¬ Commute (QuaternionGroup.a 3) y.1 := by
        have h := Group.noncommutingGraph_adj.mp hadj_neg
        rwa [q8NegI_val] at h
      have hadj_i : Γ.Adj q8I y := by
        rw [Group.noncommutingGraph_adj, q8I_val]
        exact hsame_adj y.1 hnc_neg
      simp only [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_i, Nat.one_lt_ofNat, ↓reduceIte]
      exact noncommutingWeight_of_not_commute (Group.noncommutingGraph_adj.mp hadj_neg)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree,
      QuaternionGroup.isRegularOfDegree_noncommutingGraph_two q8NegI]; norm_num
  · intro y hy
    have hnot : ¬ Γ.Adj q8NegI y := fun h ↦ hy ((Γ.mem_neighborFinset q8NegI y).mpr h)
    rw [noncommutingWeight_of_commute (Group.not_noncommutingGraph_adj.mp hnot), ite_self]

/-- On the quaternion group $Q_8$, the scale-$3$ relative isoperimetric dimension evaluates to
$\nu_3 = 1$, attained by $(i, -i)$ where $\deg(-i) / \mu^i_{-i} = 4 / 4 = 1$. -/
theorem relIsoDim_three_quaternionGroup_two :
    WeightedGraph.relIsoDim (noncommutingWeight (QuaternionGroup 2))
      (isGraphWeight_noncommutingWeight (QuaternionGroup 2)) 3 = 1 := by
  let b := noncommutingWeight (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have : Nontrivial (Group.Noncentral (QuaternionGroup 2)) :=
    Group.nontrivial_noncentral_of_not_isMulCommutative not_isMulCommutative_quaternionGroup_two
  have hsupp : WeightedGraph.supportGraph b hb = Group.noncommutingGraph (QuaternionGroup 2) :=
    supportGraph_noncommutingWeight (QuaternionGroup 2)
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    hsupp.symm ▸ Group.connected_noncommutingGraph not_isMulCommutative_quaternionGroup_two
  apply le_antisymm
  · rcases inwardWeight_q8I_q8NegI with ⟨hd2, hin4⟩
    have hx_ball : q8NegI ∈ WeightedGraph.strictBall (WeightedGraph.supportGraph b hb) q8I 3 := by
      rw [WeightedGraph.mem_strictBall_iff, hsupp, hd2]; norm_num
    have hne : q8NegI ≠ q8I := fun h ↦ by
      have hv := congrArg Subtype.val h; rw [q8I_val, q8NegI_val] at hv; revert hv; decide
    have hle := WeightedGraph.relIsoDim_le_div hb hx_ball hne
    rw [weightedDegree_noncommutingWeight,
      QuaternionGroup.isRegularOfDegree_noncommutingGraph_two q8NegI, hin4] at hle
    norm_num at hle; exact hle
  · exact WeightedGraph.one_le_relIsoDim hb hconn (by norm_num)

/-- Disproof of $\nu_3 = \nu_2$ for $\Gamma_G$: on $Q_8$, $\nu_3 = 1 \ne 4 = \nu_2$. -/
theorem relIsoDim_three_ne_two_quaternionGroup_two :
    WeightedGraph.relIsoDim (noncommutingWeight (QuaternionGroup 2))
      (isGraphWeight_noncommutingWeight (QuaternionGroup 2)) 3 ≠
      noncommutingRelIsoDimTwo (QuaternionGroup 2) := by
  rw [relIsoDim_three_quaternionGroup_two, noncommutingRelIsoDimTwo_quaternionGroup_two]; norm_num

/-- Numerical verification of $\frac{4^{3 / 4}}{4^8 e^8} \cdot 24^{3 / 4} \le 12$ on $Q_8$. -/
theorem q8_isoConst_mul_twentyFour_rpow_le_twelve :
    (4 : ℝ) ^ (3 / 4 : ℝ) / (4 ^ 8 * Real.exp 8) * (24 : ℝ) ^ (3 / 4 : ℝ) ≤ 12 := by
  have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 4)
  have h24 : (24 : ℝ) ^ (3 / 4 : ℝ) ≤ 24 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 24)
  have hden : (65536 : ℝ) ≤ 4 ^ 8 * Real.exp 8 := by
    linarith [Real.one_le_exp (by norm_num : 0 ≤ (8 : ℝ))]
  have hnum : (4 : ℝ) ^ (3 / 4 : ℝ) * (24 : ℝ) ^ (3 / 4 : ℝ) ≤ 96 :=
    (mul_le_mul h4 h24 (by positivity) (by norm_num)).trans_eq (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

/-- On $Q_8$ at $\Omega = V = Q_8 \setminus Z(Q_8)$, total degree sum is $24$ while
$|\partial V| = 0 < \frac{4^{3 / 4}}{4^8 e^8} \cdot 24^{3 / 4}$. -/
theorem not_isoperimetric_quaternionGroup_two_univ :
    ∑ x ∈ (Finset.univ : Finset (Group.Noncentral (QuaternionGroup 2))),
        ((Group.noncommutingGraph (QuaternionGroup 2)).degree x : ℝ) = 24 ∧
      (((Group.noncommutingGraph (QuaternionGroup 2)).edgeBoundaryFinset Finset.univ).card : ℝ) =
        0 ∧
      (((Group.noncommutingGraph (QuaternionGroup 2)).edgeBoundaryFinset Finset.univ).card : ℝ) <
        (4 : ℝ) ^ (3 / 4 : ℝ) / (4 ^ 8 * Real.exp 8) * (24 : ℝ) ^ (3 / 4 : ℝ) := by
  have hsum : ∑ x ∈ (Finset.univ : Finset (Group.Noncentral (QuaternionGroup 2))),
      ((Group.noncommutingGraph (QuaternionGroup 2)).degree x : ℝ) = 24 := by
    rw [Finset.sum_congr (g := fun _ ↦ (4 : ℝ)) rfl fun x _ ↦ by
      rw [QuaternionGroup.isRegularOfDegree_noncommutingGraph_two x]; norm_num,
      Finset.sum_const, Finset.card_univ, QuaternionGroup.fintypeCard_noncentral_two, nsmul_eq_mul]
    norm_num
  refine ⟨hsum, by simp [SimpleGraph.edgeBoundaryFinset_univ], ?_⟩
  rw [SimpleGraph.edgeBoundaryFinset_univ, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Example 2.7** (`main.tex:161–164`, explicit isoperimetric inequality on $Q_8$): every proper
subset $\Omega \subsetneq Q_8 \setminus Z(Q_8)$ satisfies
$\frac{4^{3 / 4}}{4^8 e^8} (\sum_{x \in \Omega} \deg(x))^{3 / 4} \le |\partial \Omega|$. -/
theorem isoperimetric_quaternionGroup_two (Ω : Finset (Group.Noncentral (QuaternionGroup 2)))
    (hΩ : Ω ≠ Finset.univ) :
    (4 : ℝ) ^ (3 / 4 : ℝ) / (4 ^ 8 * Real.exp 8) *
        (∑ x ∈ Ω, ((Group.noncommutingGraph (QuaternionGroup 2)).degree x : ℝ)) ^ (3 / 4 : ℝ) ≤
      (((Group.noncommutingGraph (QuaternionGroup 2)).edgeBoundaryFinset Ω).card : ℝ) := by
  have h :=
    card_edgeBoundaryFinset_noncommutingGraph_ge not_isMulCommutative_quaternionGroup_two Ω hΩ
  rwa [noncommutingIsoConst_quaternionGroup_two, noncommutingRelIsoDimTwo_quaternionGroup_two,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h

/-- On the symmetric group $S_3$ (`Equiv.Perm (Fin 3)`), the minimum vertex degree of
$\Gamma_{S_3}$ is $\omega = 3$ (showing sharpness of `three_le_noncommutingMinDegree`). -/
theorem noncommutingMinDegree_perm_fin3 :
    noncommutingMinDegree (Equiv.Perm (Fin 3)) = 3 := by
  refine le_antisymm ?_ (three_le_noncommutingMinDegree Group.not_isMulCommutative_perm_fin_three)
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_degree_noncommutingGraph_fin_three_eq_three
  have hle := noncommutingMinDegree_le_degree x
  rwa [hx, Nat.cast_ofNat] at hle

/-- On the symmetric group $S_3$ (`Equiv.Perm (Fin 3)`), $\nu_2 = 3$ (showing sharpness of
`three_le_noncommutingRelIsoDimTwo`). -/
theorem noncommutingRelIsoDimTwo_perm_fin3 :
    noncommutingRelIsoDimTwo (Equiv.Perm (Fin 3)) = 3 := by
  rw [noncommutingRelIsoDimTwo_eq_minDegree Group.not_isMulCommutative_perm_fin_three,
    noncommutingMinDegree_perm_fin3]

/-- Explicit isoperimetric inequality on $S_3$: every proper subset
$\Omega \subsetneq S_3 \setminus Z(S_3)$ satisfies
$c(S_3) (\sum_{x \in \Omega} \deg(x))^{2 / 3} \le |\partial \Omega|$. -/
theorem isoperimetric_perm_fin3 (Ω : Finset (Group.Noncentral (Equiv.Perm (Fin 3))))
    (hΩ : Ω ≠ Finset.univ) :
    noncommutingIsoConst (Equiv.Perm (Fin 3)) *
        (∑ x ∈ Ω, ((Group.noncommutingGraph (Equiv.Perm (Fin 3))).degree x : ℝ)) ^ (2 / 3 : ℝ) ≤
      (((Group.noncommutingGraph (Equiv.Perm (Fin 3))).edgeBoundaryFinset Ω).card : ℝ) := by
  have h :=
    card_edgeBoundaryFinset_noncommutingGraph_ge Group.not_isMulCommutative_perm_fin_three Ω hΩ
  rwa [noncommutingRelIsoDimTwo_perm_fin3, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h

end QuaternionAndPermBenchmarks

end Papers.arxiv_1502_01287
