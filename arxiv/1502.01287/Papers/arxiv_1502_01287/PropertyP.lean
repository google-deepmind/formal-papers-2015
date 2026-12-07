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

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.SubsetIsoperimetry
public import PaperLib.GroupTheory.Finite.CommutingGraph.NoncommutingBounds

import Mathlib.Tactic.FinCases

/-!
# Discrete Green Formulas and Property $P(1, 1, 1)$ on the Noncommuting Graph

This module formalizes the preliminary graph-calculus identities and curvature-dimension properties
from Section 1 and the first half of Section 2 of Stefano Nardulli and Francesco G. Russo, *"Two
bounds on the noncommuting graph"*, `arXiv:1502.01287v1` (*Central European Journal of Mathematics*
**13** (2015), 273–282), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hamiltonicity, unordered edge boundaries, and symmetric Green formulas** (Section 1): proves
   Hamiltonicity of $\Gamma_G$ for every finite non-commutative group $G$ via Dirac's degree
   criterion, proves cardinality agreement of `SimpleGraph.edgeBoundaryFinset` with
   `WeightedGraph.edgeBoundaryMeasure`, specializes $\mu(\Omega)$ and $\sigma(\partial\Omega)$ to
   `Group.noncommutingGraph G`, and establishes the locally finite divergence formula together with
   the symmetric integration-by-parts Green identity when either $f$ or $g$ has finite support.
2. **Property $P(1, 1, 1)$ and relative isoperimetric dimension of $\Gamma_G$** (Section 2):
   defines `noncommutingWeight`, `noncommutingRelIsoDimTwo`, and `noncommutingMinDegree`, proves
   $\nu_2 = \omega \ge 3$ on finite non-commutative groups, and proves Property $P(1, 1, 1)$ with
   $1 \le 1 \cdot \nu_2$.
3. **Small-volume weighted subset isoperimetry** (Section 2): proves
   `weighted_isoperimetric_of_hasPropertyP` for nonempty small-volume finite subsets in terms of
   $\omega = \inf_x \mu_x$ and $\omega' = \inf_{x \sim y} \sigma_{x y}$, paired with $K_3$
   counterexamples showing necessity of the small-volume hypothesis and of the scale-homogeneous
   exponent $\omega^{1 / n - 1}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_1502_01287`:

- **Section 1 — Hamiltonicity, edge boundaries, and Green's formulas**:
  `isHamiltonian_noncommutingGraph`, `card_edgeBoundaryFinset_eq_edgeBoundaryMeasure`,
  `vertexMeasure_noncommutingGraph`, `edgeBoundaryMeasure_noncommutingGraph`,
  `green_divergence_of_locallyFinite`, `summable_green_lhs`, `summable_green_rhs`,
  `green_integration_by_parts_of_finite_support`.
- **Section 2 — Property $P(1, 1, 1)$ and invariants of $\Gamma_G$**: `HasPropertyP`,
  `noncommutingWeight`, `isGraphWeight_noncommutingWeight`,
  `isLocallyFiniteWeight_noncommutingWeight`, `isGraphWeight_noncommutingWeight_of_finite`,
  `isLocallyFiniteWeight_noncommutingWeight_of_finite`, `noncommutingRelIsoDimTwo`,
  `noncommutingMinDegree`, `exists_degree_eq_noncommutingMinDegree`,
  `noncommutingRelIsoDimTwo_eq_minDegree`, `three_le_noncommutingMinDegree`,
  `three_le_noncommutingRelIsoDimTwo`, `hasPropertyP_noncommutingGraph`,
  `one_le_mul_noncommutingRelIsoDimTwo`, `exists_abs_dist_sub_dist_eq_two_noncommutingGraph`,
  `meanLaplacian_half_dist_sq_self_noncommutingGraph`.
- **Section 2 — Small-volume weighted subset isoperimetry**:
  `weighted_isoperimetric_of_hasPropertyP`, `not_unrestricted_iso1_completeGraph_fin3`,
  `not_printed_exponent_iso1_scaled_completeGraph_fin3`.

## Source correspondence

- `main.tex` (`arXiv:1502.01287v1`):
  - Section 1, lines 65–70 ($\partial\Omega$ via `SimpleGraph.edgeBoundaryFinset`, $\mu(\Omega)$,
    $\sigma(\partial\Omega)$, and Hamiltonicity of $\Gamma_G$): `isHamiltonian_noncommutingGraph`,
    `card_edgeBoundaryFinset_eq_edgeBoundaryMeasure`, `vertexMeasure_noncommutingGraph`,
    `edgeBoundaryMeasure_noncommutingGraph`.
  - Section 1, lines 79–82 (Green divergence and symmetric integration-by-parts identities):
    `green_divergence_of_locallyFinite`, `green_integration_by_parts_of_finite_support`.
  - Section 2, Definition 2.1 (`main.tex:96–107`): `HasPropertyP`.
  - Section 2, Theorem 2.2 (`main.tex:111–114`): `weighted_isoperimetric_of_hasPropertyP`.
  - Section 2, Lemma 2.4 (`main.tex:130–138`): `hasPropertyP_noncommutingGraph`.
  - Section 2, Corollary 2.5 (`main.tex:142–146`): `one_le_mul_noncommutingRelIsoDimTwo`,
    `noncommutingRelIsoDimTwo_eq_minDegree`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full discussion:

1. **Definition 2.1(i) (line 98) and Lemma 2.4 proof (lines 134–135)**: Definition 2.1(i) omits the
   adjacency restriction $x \sim y$ in $|\nabla_{x y} \rho_\xi| \le 1$, and Lemma 2.4's proof treats
   distinct non-basepoint vertices as lying at distance $1$. Every non-commutative group admits
   commuting noncentral pairs at distance $2$ (`exists_abs_dist_sub_dist_eq_two_noncommutingGraph`);
   restricting (i) and (ii.2) to adjacent pairs $x \sim y$ follows Chung–Grigor'yan–Yau.
2. **Lemma 2.4 proof (lines 135–138) and Corollary 2.5**: At $x = \xi$, the proposed function
   $q_\xi(x) = \frac{1}{2} \rho_\xi(x)^2$ has $(\Delta q_\xi)(\xi) = \frac{1}{2} < 1$
   (`meanLaplacian_half_dist_sq_self_noncommutingGraph`). Taking $R_0 = 1$ and
   $q_\xi(x) = \rho_\xi(x)$ yields Property $P(1, 1, 1)$ directly with $n = \nu_2$
   (`hasPropertyP_noncommutingGraph`).
3. **Theorem 2.2 (lines 111–114)**: In citing Chung–Grigor'yan–Yau (Theorem 6.3), the small-volume
   condition $\mu(\Omega) \le v_0$ is omitted and the numerator is printed as
   $\omega' \omega^{1 / (n - 1)}$ instead of $\omega' \omega^{1 / n - 1}$
   (`not_unrestricted_iso1_completeGraph_fin3`,
   `not_printed_exponent_iso1_scaled_completeGraph_fin3`).
-/

public section

namespace Papers.arxiv_1502_01287

open PaperLib

/-! ### Section 1: Hamiltonicity, Unordered Edge Boundary, and Symmetric Green's Formulas -/

section HamiltonicityAndEdgeBoundary

/-- **Hamiltonicity of the noncommuting graph**: for every finite non-commutative group $G$, the
noncommuting graph $\Gamma_G$ is Hamiltonian (since $|G \setminus Z(G)| \ge 5 \ge 3$ and every
noncentral vertex satisfies $|G \setminus Z(G)| < 2 \deg_{\Gamma_G}(x)$). -/
theorem isHamiltonian_noncommutingGraph {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) :
    (Group.noncommutingGraph G).IsHamiltonian := by
  have hcard5 : 5 ≤ Fintype.card (Group.Noncentral G) := by
    rw [← Nat.card_eq_fintype_card]
    exact Group.five_le_card_noncentral_of_not_isMulCommutative hG
  refine SimpleGraph.isHamiltonian_of_dirac (G := Group.noncommutingGraph G) (by omega) fun v ↦ ?_
  have hlt := Group.card_noncentral_lt_two_mul_degree_noncommutingGraph v
  rw [Nat.card_eq_fintype_card] at hlt
  exact hlt.le

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cardinality of `G.edgeBoundaryFinset Ω` coincides with `WeightedGraph.edgeBoundaryMeasure`
for the canonical $\{0, 1\}$-weight of $G$. -/
theorem card_edgeBoundaryFinset_eq_edgeBoundaryMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ω : Finset V) :
    ((G.edgeBoundaryFinset Ω).card : ℝ) =
      WeightedGraph.edgeBoundaryMeasure (WeightedGraph.simpleGraphWeight G) Ω := by
  have hmeas := WeightedGraph.edgeBoundaryMeasure_simpleGraphWeight_fintype G Ω
  rw [hmeas]
  refine congrArg Nat.cast (Eq.symm (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
      ⟨hadj, Or.inl ⟨hx, Finset.mem_compl.mp hy⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨hx₁, _⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨_, hy₂⟩
    exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
      fun ⟨h1, _⟩ ↦ ((Finset.mem_compl.mp hy₂) (h1 ▸ hx₁)).elim
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he with
        ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr hv⟩, hadj⟩,
          rfl⟩
      · exact ⟨(v, u),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_compl.mpr hu⟩, hadj.symm⟩,
          Sym2.eq_swap⟩

end HamiltonicityAndEdgeBoundary

section NoncommutingBoundaryMeasures

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- On $\Gamma_G$ for a finite group $G$, $\mu(\Omega) = \sum_{x \in \Omega} \deg(x)$. -/
theorem vertexMeasure_noncommutingGraph (Ω : Finset (Group.Noncentral G)) :
    WeightedGraph.vertexMeasure (WeightedGraph.simpleGraphWeight (Group.noncommutingGraph G)) Ω =
      ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ) :=
  WeightedGraph.vertexMeasure_simpleGraphWeight (Group.noncommutingGraph G) Ω

/-- On $\Gamma_G$ for a finite group $G$, $\sigma(\partial \Omega) = |\partial \Omega|$. -/
theorem edgeBoundaryMeasure_noncommutingGraph (Ω : Finset (Group.Noncentral G)) :
    WeightedGraph.edgeBoundaryMeasure
        (WeightedGraph.simpleGraphWeight (Group.noncommutingGraph G)) Ω =
      (((Group.noncommutingGraph G).edgeBoundaryFinset Ω).card : ℝ) :=
  (card_edgeBoundaryFinset_eq_edgeBoundaryMeasure (Group.noncommutingGraph G) Ω).symm

end NoncommutingBoundaryMeasures

section GreenFormulas

variable {X : Type*}

/-- **Discrete Green divergence formula on locally finite weighted graphs**: for any finite subset
$\Omega \subseteq X$ with nonvanishing `weightedDegree b`,
$\sum_{x \in \Omega} (\Delta f)(x) \mu_x =
\sum_{x \in \Omega} \sum_{y \in N_b(x) \setminus \Omega} (\nabla_{x y} f) b(x, y)$. -/
theorem green_divergence_of_locallyFinite [DecidableEq X] {b : X → X → ℝ}
    (hb : WeightedGraph.IsGraphWeight b) (hfin : WeightedGraph.IsLocallyFiniteWeight b)
    (f : X → ℝ) (Ω : Finset X) (hdeg : ∀ x ∈ Ω, WeightedGraph.weightedDegree b x ≠ 0) :
    ∑ x ∈ Ω, WeightedGraph.meanLaplacian b f x * WeightedGraph.weightedDegree b x =
      ∑ x ∈ Ω, ∑ y ∈ (hfin.finite x).toFinset.filter (· ∉ Ω),
        WeightedGraph.edgeGrad f x y * b x y := by
  rw [WeightedGraph.sum_meanLaplacian_mul_weightedDegree_of_locallyFinite hb hfin f Ω hdeg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_sum (s := (hfin.finite x).toFinset), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [WeightedGraph.edgeGrad_apply]; split_ifs <;> rfl
  · intro y hy
    have hb0 : b x y = 0 := by by_contra hne; exact hy ((hfin.finite x).mem_toFinset.mpr hne)
    simp [hb0]

private lemma meanLaplacian_eq_zero_outside_nbhd {b : X → X → ℝ} [DecidableEq X]
    (hb : WeightedGraph.IsGraphWeight b) (hfin : WeightedGraph.IsLocallyFiniteWeight b)
    {f : X → ℝ} (hf : {x : X | f x ≠ 0}.Finite) {x : X}
    (hx : x ∉ hf.toFinset ∪ hf.toFinset.biUnion fun u ↦ (hfin.finite u).toFinset) :
    WeightedGraph.meanLaplacian b f x = 0 := by
  have hfx : f x = 0 := by
    by_contra hne; exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hne))
  rw [WeightedGraph.meanLaplacian_eq_sum_of_locallyFinite hfin f x]
  have hsum0 : ∑ y ∈ (hfin.finite x).toFinset, (f y - f x) * b x y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hbyx : b y x ≠ 0 := by rw [hb.symm]; exact (hfin.finite x).mem_toFinset.mp hy
    have hfy : f y = 0 := by
      by_contra hne
      exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hf.mem_toFinset.mpr hne, (hfin.finite y).mem_toFinset.mpr hbyx⟩))
    rw [hfy, hfx, sub_self, zero_mul]
  rw [hsum0, mul_zero]

/-- On a locally finite weighted graph, $x \mapsto (\Delta f)(x) g(x) \mu_x$ is summable whenever
either $f$ or $g$ has finite support. -/
theorem summable_green_lhs {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    (hfin : WeightedGraph.IsLocallyFiniteWeight b) {f g : X → ℝ}
    (hsupp : {x : X | f x ≠ 0}.Finite ∨ {x : X | g x ≠ 0}.Finite) :
    Summable fun x : X ↦
      WeightedGraph.meanLaplacian b f x * g x * WeightedGraph.weightedDegree b x := by
  classical
  rcases hsupp with hf | hg
  · refine summable_of_ne_finset_zero
      (s := hf.toFinset ∪ hf.toFinset.biUnion fun u ↦ (hfin.finite u).toFinset) fun x hx ↦ ?_
    rw [meanLaplacian_eq_zero_outside_nbhd hb hfin hf hx, zero_mul, zero_mul]
  · refine summable_of_ne_finset_zero (s := hg.toFinset) fun x hx ↦ ?_
    have hgx : g x = 0 := by by_contra hne; exact hx (hg.mem_toFinset.mpr hne)
    rw [hgx, mul_zero, zero_mul]

private lemma summable_edgeGrad_prod_of_left_finite {b : X → X → ℝ}
    (hb : WeightedGraph.IsGraphWeight b) (hfin : WeightedGraph.IsLocallyFiniteWeight b)
    {f : X → ℝ} (hf : {x : X | f x ≠ 0}.Finite) (g : X → ℝ) :
    Summable fun p : X × X ↦
      WeightedGraph.edgeGrad f p.1 p.2 * WeightedGraph.edgeGrad g p.1 p.2 * b p.1 p.2 := by
  classical
  refine summable_of_ne_finset_zero
    (s := (hf.toFinset.biUnion fun u ↦ (hfin.finite u).toFinset.image (u, ·)) ∪
      (hf.toFinset.biUnion fun v ↦ (hfin.finite v).toFinset.image (·, v))) fun p hp ↦ ?_
  by_cases hbp : b p.1 p.2 = 0
  · rw [hbp, mul_zero]
  · have hf1 : f p.1 = 0 := by
      by_contra hne
      exact hp (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hf.mem_toFinset.mpr hne,
        Finset.mem_image.mpr ⟨p.2, (hfin.finite p.1).mem_toFinset.mpr hbp, rfl⟩⟩))
    have hf2 : f p.2 = 0 := by
      by_contra hne; have hbp' : b p.2 p.1 ≠ 0 := by rwa [hb.symm]
      exact hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hf.mem_toFinset.mpr hne,
        Finset.mem_image.mpr ⟨p.1, (hfin.finite p.2).mem_toFinset.mpr hbp', rfl⟩⟩))
    rw [WeightedGraph.edgeGrad_apply, hf2, hf1, sub_self, zero_mul, zero_mul]

/-- On a locally finite weighted graph, $(x, y) \mapsto (\nabla_{x y} f)(\nabla_{x y} g) b(x, y)$ is
summable over $X \times X$ whenever either $f$ or $g$ has finite support. -/
theorem summable_green_rhs {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    (hfin : WeightedGraph.IsLocallyFiniteWeight b) {f g : X → ℝ}
    (hsupp : {x : X | f x ≠ 0}.Finite ∨ {x : X | g x ≠ 0}.Finite) :
    Summable fun p : X × X ↦
      WeightedGraph.edgeGrad f p.1 p.2 * WeightedGraph.edgeGrad g p.1 p.2 * b p.1 p.2 :=
  hsupp.elim (fun hf ↦ summable_edgeGrad_prod_of_left_finite hb hfin hf g) fun hg ↦
    (summable_edgeGrad_prod_of_left_finite hb hfin hg f).congr fun _ ↦ by ring

/-- **Symmetric discrete Green integration-by-parts formula**: on a locally finite weighted graph
with everywhere nonvanishing vertex degree $\mu_x \ne 0$, if either $f$ or $g$ has finite support,
then $\sum_{x \in X} (\Delta f)(x) g(x) \mu_x =
-\frac{1}{2} \sum_{(x, y) \in X \times X} (\nabla_{x y} f)(\nabla_{x y} g) b(x, y)$. -/
theorem green_integration_by_parts_of_finite_support {b : X → X → ℝ}
    (hb : WeightedGraph.IsGraphWeight b) (hfin : WeightedGraph.IsLocallyFiniteWeight b)
    (hdeg : ∀ x : X, WeightedGraph.weightedDegree b x ≠ 0) {f g : X → ℝ}
    (hsupp : {x : X | f x ≠ 0}.Finite ∨ {x : X | g x ≠ 0}.Finite) :
    (∑' x : X, WeightedGraph.meanLaplacian b f x * g x * WeightedGraph.weightedDegree b x) =
      -(1 / 2) * ∑' p : X × X,
        WeightedGraph.edgeGrad f p.1 p.2 * WeightedGraph.edgeGrad g p.1 p.2 * b p.1 p.2 := by
  classical
  rcases hsupp with hf | hg
  · let S : Finset X := hf.toFinset
    let T : Finset X := S ∪ S.biUnion fun u ↦ (hfin.finite u).toFinset
    let gT : X →₀ ℝ := Finsupp.onFinset T (fun x ↦ if x ∈ T then g x else 0) fun x hx ↦ by
      by_cases h : x ∈ T
      · exact h
      · simp [h] at hx
    have hgT_mem : ∀ {x : X}, x ∈ T → gT x = g x := fun {x} hx ↦ by
      change (if x ∈ T then g x else 0) = g x; simp [hx]
    have hlhs :
        (∑' x : X, WeightedGraph.meanLaplacian b f x * g x * WeightedGraph.weightedDegree b x) =
          ∑ x ∈ gT.support,
            WeightedGraph.meanLaplacian b f x * gT x * WeightedGraph.weightedDegree b x := by
      have hfun : (fun x : X ↦
            WeightedGraph.meanLaplacian b f x * g x * WeightedGraph.weightedDegree b x) =
          fun x : X ↦
            WeightedGraph.meanLaplacian b f x * gT x * WeightedGraph.weightedDegree b x := by
        ext x
        by_cases hxT : x ∈ T
        · rw [hgT_mem hxT]
        · simp only [meanLaplacian_eq_zero_outside_nbhd hb hfin hf hxT, zero_mul]
      rw [hfun, tsum_eq_sum (s := gT.support)]
      intro x hx; rw [Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]
    have hrhs :
        (∑' p : X × X,
            WeightedGraph.edgeGrad f p.1 p.2 * WeightedGraph.edgeGrad g p.1 p.2 * b p.1 p.2) =
          ∑' p : X × X, (f p.2 - f p.1) * (gT p.2 - gT p.1) * b p.1 p.2 := by
      refine tsum_congr fun p ↦ ?_
      rw [WeightedGraph.edgeGrad_apply, WeightedGraph.edgeGrad_apply]
      by_cases hbp : b p.1 p.2 = 0
      · rw [hbp, mul_zero, mul_zero]
      · by_cases hf0 : f p.1 = 0 ∧ f p.2 = 0
        · simp only [hf0.1, hf0.2, sub_self, zero_mul]
        · have hpT : p.1 ∈ T ∧ p.2 ∈ T := by
            by_cases hf1 : f p.1 ≠ 0
            · have hp1S : p.1 ∈ S := hf.mem_toFinset.mpr hf1
              exact ⟨Finset.mem_union_left _ hp1S, Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p.1, hp1S, (hfin.finite p.1).mem_toFinset.mpr hbp⟩)⟩
            · push Not at hf1
              have hp2S : p.2 ∈ S := hf.mem_toFinset.mpr fun h2 ↦ hf0 ⟨hf1, h2⟩
              have hbp' : b p.2 p.1 ≠ 0 := by rwa [hb.symm]
              exact ⟨Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p.2, hp2S, (hfin.finite p.2).mem_toFinset.mpr hbp'⟩),
                Finset.mem_union_left _ hp2S⟩
          rw [hgT_mem hpT.1, hgT_mem hpT.2]
    rw [hlhs, hrhs]
    exact WeightedGraph.sum_meanLaplacian_mul_finsupp_eq_neg_half_of_locallyFinite hb hfin f gT
      fun x _ ↦ hdeg x
  · let g₀ : X →₀ ℝ := Finsupp.onFinset hg.toFinset g fun x hx ↦ hg.mem_toFinset.mpr hx
    have hg₀ : ∀ x : X, g₀ x = g x := fun _ ↦ rfl
    rw [tsum_eq_sum (s := g₀.support) fun x hx ↦ by
      rw [← hg₀ x, Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]]
    exact WeightedGraph.sum_meanLaplacian_mul_finsupp_eq_neg_half_of_locallyFinite hb hfin f g₀
      fun x _ ↦ hdeg x

end GreenFormulas

/-! ### Section 2: Property $P(1, 1, 1)$ and Invariants of $\Gamma_G$ -/

section NoncommutingWeightAndPropertyP

/-- **Definition 2.1** (`main.tex:96–107`, label: `p`): Chung–Grigor'yan–Yau curvature-dimension
Property $P(\delta, \iota, R_0)$ on a weighted graph $(X, b)$. -/
abbrev HasPropertyP {X : Type*} (b : X → X → ℝ) (hb : WeightedGraph.IsGraphWeight b)
    (δ ι R₀ : ℝ) : Prop :=
  WeightedGraph.HasPropertyP b hb δ ι R₀

/-- The canonical $\{0, 1\}$-valued edge weight on the noncommuting graph $\Gamma_G$ of a group $G$,
assigning weight $1$ to noncommuting pairs of noncentral elements and $0$ to commuting pairs. -/
noncomputable def noncommutingWeight (G : Type*) [Group G] :
    Group.Noncentral G → Group.Noncentral G → ℝ :=
  WeightedGraph.simpleGraphWeight (Group.noncommutingGraph G)

lemma noncommutingWeight_def (G : Type*) [Group G] :
    noncommutingWeight G = WeightedGraph.simpleGraphWeight (Group.noncommutingGraph G) := by
  rfl

lemma noncommutingWeight_apply (G : Type*) [Group G] (x y : Group.Noncentral G) :
    noncommutingWeight G x y = WeightedGraph.simpleGraphWeight (Group.noncommutingGraph G) x y := by
  rfl

@[simp, grind =] lemma noncommutingWeight_of_not_commute {G : Type*} [Group G]
    {x y : Group.Noncentral G} (h : ¬ Commute x.1 y.1) : noncommutingWeight G x y = 1 := by
  exact WeightedGraph.simpleGraphWeight_of_adj (Group.noncommutingGraph_adj.mpr h)

@[simp, grind =] lemma noncommutingWeight_of_commute {G : Type*} [Group G]
    {x y : Group.Noncentral G} (h : Commute x.1 y.1) : noncommutingWeight G x y = 0 := by
  exact WeightedGraph.simpleGraphWeight_of_not_adj (Group.not_noncommutingGraph_adj.mpr h)

lemma noncommutingWeight_self (G : Type*) [Group G] (x : Group.Noncentral G) :
    noncommutingWeight G x x = 0 := by
  exact noncommutingWeight_of_commute (Commute.refl x.1)

/-- When `Group.noncommutingGraph G` is locally finite, `noncommutingWeight G` is a locally summable
graph weight. -/
theorem isGraphWeight_noncommutingWeight (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    WeightedGraph.IsGraphWeight (noncommutingWeight G) := by
  exact WeightedGraph.isGraphWeight_simpleGraphWeight (Group.noncommutingGraph G)

/-- When `Group.noncommutingGraph G` is locally finite, `noncommutingWeight G` is locally finite. -/
theorem isLocallyFiniteWeight_noncommutingWeight (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    WeightedGraph.IsLocallyFiniteWeight (noncommutingWeight G) := by
  exact WeightedGraph.isLocallyFiniteWeight_simpleGraphWeight (Group.noncommutingGraph G)

/-- For any finite group $G$ (without assuming `LocallyFinite`), `noncommutingWeight G` is a locally
summable graph weight. -/
theorem isGraphWeight_noncommutingWeight_of_finite (G : Type*) [Group G] [Finite G] :
    WeightedGraph.IsGraphWeight (noncommutingWeight G) := by
  classical
  have : Fintype (Group.Noncentral G) := Fintype.ofFinite _
  rw [WeightedGraph.isGraphWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, noncommutingWeight_self G,
    fun _ ↦ (hasSum_fintype _).summable⟩
  · by_cases h : Commute x.1 y.1
    · rw [noncommutingWeight_of_commute h]
    · rw [noncommutingWeight_of_not_commute h]; exact zero_le_one
  · by_cases h : Commute x.1 y.1
    · rw [noncommutingWeight_of_commute h, noncommutingWeight_of_commute h.symm]
    · rw [noncommutingWeight_of_not_commute h,
        noncommutingWeight_of_not_commute fun hc ↦ h hc.symm]

/-- For any finite group $G$ (without assuming `LocallyFinite`), `noncommutingWeight G` is locally
finite. -/
theorem isLocallyFiniteWeight_noncommutingWeight_of_finite (G : Type*) [Group G] [Finite G] :
    WeightedGraph.IsLocallyFiniteWeight (noncommutingWeight G) := by
  rw [WeightedGraph.isLocallyFiniteWeight_iff]; exact fun _ ↦ Set.toFinite _

@[simp] lemma supportGraph_noncommutingWeight (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    WeightedGraph.supportGraph (noncommutingWeight G) (isGraphWeight_noncommutingWeight G) =
      Group.noncommutingGraph G := by
  exact WeightedGraph.supportGraph_simpleGraphWeight (Group.noncommutingGraph G)

@[simp] lemma weightedDegree_noncommutingWeight (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (x : Group.Noncentral G) :
    WeightedGraph.weightedDegree (noncommutingWeight G) x =
      ((Group.noncommutingGraph G).degree x : ℝ) := by
  exact WeightedGraph.weightedDegree_simpleGraphWeight (Group.noncommutingGraph G) x

@[simp] lemma vertexMeasure_noncommutingWeight (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (Ω : Finset (Group.Noncentral G)) :
    WeightedGraph.vertexMeasure (noncommutingWeight G) Ω =
      ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ) := by
  exact WeightedGraph.vertexMeasure_simpleGraphWeight (Group.noncommutingGraph G) Ω

/-- The scale-$2$ relative isoperimetric dimension $\nu_2$ of the noncommuting graph $\Gamma_G$. -/
noncomputable def noncommutingRelIsoDimTwo (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] : ℝ :=
  WeightedGraph.relIsoDim (noncommutingWeight G) (isGraphWeight_noncommutingWeight G) 2

lemma noncommutingRelIsoDimTwo_def (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    noncommutingRelIsoDimTwo G =
      WeightedGraph.relIsoDim (noncommutingWeight G) (isGraphWeight_noncommutingWeight G) 2 := by
  rfl

/-- The minimum combinatorial vertex degree $\omega = \inf \{\deg(x) \mid x \in G \setminus Z(G)\}$
of the noncommuting graph $\Gamma_G$. -/
noncomputable def noncommutingMinDegree (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] : ℝ :=
  sInf {q : ℝ | ∃ x : Group.Noncentral G, q = ((Group.noncommutingGraph G).degree x : ℝ)}

lemma noncommutingMinDegree_def (G : Type*) [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] :
    noncommutingMinDegree G =
      sInf {q : ℝ | ∃ x : Group.Noncentral G, q = ((Group.noncommutingGraph G).degree x : ℝ)} := by
  rfl

lemma noncommutingMinDegree_le_degree {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (x : Group.Noncentral G) :
    noncommutingMinDegree G ≤ ((Group.noncommutingGraph G).degree x : ℝ) := by
  rw [noncommutingMinDegree_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Nat.cast_nonneg _⟩ ⟨x, rfl⟩

/-- On any non-commutative group $G$ with locally finite noncommuting graph, `noncommutingMinDegree`
is attained at some noncentral vertex $x_0 \in G \setminus Z(G)$. -/
theorem exists_degree_eq_noncommutingMinDegree {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    ∃ x₀ : Group.Noncentral G,
      ((Group.noncommutingGraph G).degree x₀ : ℝ) = noncommutingMinDegree G := by
  obtain ⟨y₀⟩ := Group.nonempty_noncentral_iff.mpr hG
  let S : Set ℕ := Set.range fun x : Group.Noncentral G ↦ (Group.noncommutingGraph G).degree x
  obtain ⟨x₀, hx₀⟩ := Nat.sInf_mem (s := S) ⟨(Group.noncommutingGraph G).degree y₀, y₀, rfl⟩
  refine ⟨x₀, le_antisymm ?_ (noncommutingMinDegree_le_degree x₀)⟩
  rw [noncommutingMinDegree_def]
  refine le_csInf ⟨((Group.noncommutingGraph G).degree x₀ : ℝ), x₀, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  have hle : sInf S ≤ (Group.noncommutingGraph G).degree x := Nat.sInf_le ⟨x, rfl⟩
  have hx₀' : (Group.noncommutingGraph G).degree x₀ = sInf S := hx₀
  exact Nat.cast_le.mpr (hx₀' ▸ hle)

/-- **Corollary 2.5** (`main.tex:142–146`, label: `c:1`, dimension identification): for every
non-commutative group $G$ with locally finite noncommuting graph, $\nu_2 = \omega$. -/
theorem noncommutingRelIsoDimTwo_eq_minDegree {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    noncommutingRelIsoDimTwo G = noncommutingMinDegree G := by
  have : Nontrivial (Group.Noncentral G) := Group.nontrivial_noncentral_of_not_isMulCommutative hG
  exact WeightedGraph.relIsoDim_two_simpleGraphWeight (Group.noncommutingGraph G)
    (Group.connected_noncommutingGraph hG)

/-- Every finite non-commutative group $G$ with locally finite $\Gamma_G$ has $\omega \ge 3$. -/
theorem three_le_noncommutingMinDegree {G : Type*} [Group G] [Finite G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    3 ≤ noncommutingMinDegree G := by
  obtain ⟨x₀, hx₀⟩ := exists_degree_eq_noncommutingMinDegree hG
  rw [← hx₀]; exact_mod_cast Group.three_le_degree_noncommutingGraph x₀

/-- Every finite non-commutative group $G$ with locally finite $\Gamma_G$ has $\nu_2 \ge 3$. -/
theorem three_le_noncommutingRelIsoDimTwo {G : Type*} [Group G] [Finite G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    3 ≤ noncommutingRelIsoDimTwo G := by
  rw [noncommutingRelIsoDimTwo_eq_minDegree hG]; exact three_le_noncommutingMinDegree hG

/-- **Lemma 2.4** (`main.tex:130–138`, label: `l:1`, Property $P(1, 1, 1)$ for the noncommuting
graph): for every non-commutative group $G$ with locally finite noncommuting graph $\Gamma_G$,
`noncommutingWeight G` satisfies Property $P(1, 1, 1)$, witnessed by
$q_\xi(x) = d_{\Gamma_G}(\xi, x)$ on $B_1(\xi) = \{\xi\}$. -/
theorem hasPropertyP_noncommutingGraph {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    WeightedGraph.HasPropertyP (noncommutingWeight G) (isGraphWeight_noncommutingWeight G)
      1 1 1 := by
  let Γ := Group.noncommutingGraph G
  let hb := isGraphWeight_noncommutingWeight G
  have : Nontrivial (Group.Noncentral G) := Group.nontrivial_noncentral_of_not_isMulCommutative hG
  have hsupp : WeightedGraph.supportGraph (noncommutingWeight G) hb = Γ :=
    supportGraph_noncommutingWeight G
  have hconn_Γ : Γ.Connected := Group.connected_noncommutingGraph hG
  have hconn : (WeightedGraph.supportGraph (noncommutingWeight G) hb).Connected :=
    hsupp.symm ▸ hconn_Γ
  have hball : ∀ ξ, WeightedGraph.strictBall
      (WeightedGraph.supportGraph (noncommutingWeight G) hb) ξ 1 = {ξ} :=
    fun ξ ↦ WeightedGraph.strictBall_eq_singleton_of_le_one hconn ξ zero_lt_one le_rfl
  refine WeightedGraph.HasPropertyP.mk_of_connected hconn le_rfl zero_lt_one zero_lt_one ?_ ?_
  · refine ⟨fun ξ x ↦ (Γ.dist ξ x : ℝ), fun _ _ ↦ Nat.cast_nonneg _, ?_, ?_, ?_⟩
    · intro ξ x; rw [Nat.cast_eq_zero]
      refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ Γ.dist_self⟩
      by_contra hne; exact absurd h0 ((hconn_Γ ξ x).pos_dist_of_ne (Ne.symm hne)).ne'
    · intro ξ x y _ hadj; rw [hsupp] at hadj ⊢
      linarith [WeightedGraph.abs_dist_sub_dist_le_one_of_adj hconn_Γ ξ hadj,
        Nat.cast_nonneg (α := ℝ) (Γ.dist ξ x)]
    · intro ξ x hx
      obtain rfl : x = ξ := Set.mem_singleton_iff.mp (hball ξ ▸ hx)
      rw [noncommutingWeight_def, WeightedGraph.meanLaplacian_simpleGraphWeight]
      have hsum : ∑ y ∈ Γ.neighborFinset x, ((Γ.dist x y : ℝ) - (Γ.dist x x : ℝ)) =
          (Γ.degree x : ℝ) := by
        rw [Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun y hy ↦ by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((Γ.mem_neighborFinset x y).mp hy), Γ.dist_self]
          norm_num]
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨y₀, hy₀⟩ := Group.exists_adj_noncommutingGraph x
      have hdeg_pos : 0 < Γ.degree x :=
        Finset.card_pos.mpr ⟨y₀, (Γ.mem_neighborFinset x y₀).mpr hy₀⟩
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne')]
  · rw [one_mul]; exact WeightedGraph.one_le_relIsoDim hb hconn (by norm_num)

/-- Under `¬ IsMulCommutative G` and local finiteness of $\Gamma_G$, $1 \le 1 \cdot \nu_2$. -/
theorem one_le_mul_noncommutingRelIsoDimTwo {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (hG : ¬ IsMulCommutative G) :
    1 ≤ 1 * noncommutingRelIsoDimTwo G := by
  have hP := (WeightedGraph.hasPropertyP_iff (noncommutingWeight G)
    (isGraphWeight_noncommutingWeight G) 1 1 1).mp (hasPropertyP_noncommutingGraph hG)
  rw [noncommutingRelIsoDimTwo_def, show (2 : ℝ) = 1 + 1 by norm_num]; exact hP.2.2.2.2.2.2

/-- **Disproof of unrestricted distance Lipschitz condition**: in every non-commutative group $G$,
there exist $\xi, x, y \in G \setminus Z(G)$ with
$|d_{\Gamma_G}(\xi, y) - d_{\Gamma_G}(\xi, x)| = 2$. -/
theorem exists_abs_dist_sub_dist_eq_two_noncommutingGraph {G : Type*} [Group G]
    (hG : ¬ IsMulCommutative G) :
    ∃ ξ x y : Group.Noncentral G,
      |((Group.noncommutingGraph G).dist ξ y : ℝ) -
        ((Group.noncommutingGraph G).dist ξ x : ℝ)| = 2 := by
  obtain ⟨ξ, y, hne, hcomm⟩ := Group.exists_ne_and_commute_noncentral hG
  refine ⟨ξ, ξ, y, ?_⟩
  rw [Group.dist_noncommutingGraph_eq_two_of_commute hne hcomm, SimpleGraph.dist_self]; norm_num

/-- **Evaluation of $\Delta(\frac{1}{2} d_\xi^2)$ at the basepoint**: at every noncentral element
$\xi \in G \setminus Z(G)$, $q_\xi(x) = \frac{1}{2} d_{\Gamma_G}(\xi, x)^2$ satisfies
$(\Delta q_\xi)(\xi) = \frac{1}{2} < 1$. -/
theorem meanLaplacian_half_dist_sq_self_noncommutingGraph {G : Type*} [Group G]
    [(Group.noncommutingGraph G).LocallyFinite] (ξ : Group.Noncentral G) :
    WeightedGraph.meanLaplacian (noncommutingWeight G)
        (fun x ↦ (1 / 2 : ℝ) * ((Group.noncommutingGraph G).dist ξ x : ℝ) ^ 2) ξ = 1 / 2 := by
  rw [noncommutingWeight_def, WeightedGraph.meanLaplacian_simpleGraphWeight]
  have hsum :
      ∑ y ∈ (Group.noncommutingGraph G).neighborFinset ξ,
          ((1 / 2 : ℝ) * ((Group.noncommutingGraph G).dist ξ y : ℝ) ^ 2 -
            (1 / 2 : ℝ) * ((Group.noncommutingGraph G).dist ξ ξ : ℝ) ^ 2) =
        ((Group.noncommutingGraph G).degree ξ : ℝ) * (1 / 2) := by
    rw [Finset.sum_congr (g := fun _ ↦ (1 / 2 : ℝ)) rfl fun y hy ↦ by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr
        (((Group.noncommutingGraph G).mem_neighborFinset ξ y).mp hy), SimpleGraph.dist_self]
      norm_num]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨y₀, hy₀⟩ := Group.exists_adj_noncommutingGraph ξ
  have hdeg_pos : 0 < (Group.noncommutingGraph G).degree ξ :=
    Finset.card_pos.mpr ⟨y₀, ((Group.noncommutingGraph G).mem_neighborFinset ξ y₀).mpr hy₀⟩
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne'), one_mul]

end NoncommutingWeightAndPropertyP

/-! ### Section 2: Small-Volume Weighted Subset Isoperimetry and Sharpness Witnesses -/

section WeightedIsoperimetry

/-- **Theorem 2.2** (`main.tex:111–114`, label: `iso1`, small-volume weighted subset isoperimetric
inequality): on a locally finite weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$
(so $n := \delta \nu_{R_0 + 1} \ge 1$) with $\omega = \inf_{x \in X} \mu_x$ and
$\omega' = \inf_{x \sim y} b(x, y)$, every nonempty finite subset $\Omega \subseteq X$ below
`subsetIsoThreshold` satisfies
$\frac{\omega' \omega^{1 / n - 1}}{4^{n + 3} \nu_{R_0 + 1} \iota e^{2 n}} \mu(\Omega)^{1 - 1 / n}
\le \sigma(\partial \Omega)$. -/
theorem weighted_isoperimetric_of_hasPropertyP {X : Type*} {b : X → X → ℝ}
    (hb : WeightedGraph.IsGraphWeight b) (hfin : WeightedGraph.IsLocallyFiniteWeight b)
    {δ ι R₀ : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    {Ω : Finset X} (hΩ_ne : Ω.Nonempty)
    (hΩ : WeightedGraph.vertexMeasure b Ω ≤
      WeightedGraph.subsetIsoThreshold b hb δ ι R₀
        (sInf (Set.range (WeightedGraph.weightedDegree b)))) :
    let ω := sInf (Set.range (WeightedGraph.weightedDegree b))
    let ω' := sInf {q : ℝ | ∃ x y : X, (WeightedGraph.supportGraph b hb).Adj x y ∧ q = b x y}
    let n := δ * WeightedGraph.relIsoDim b hb (R₀ + 1)
    ω' * ω ^ (1 / n - 1) /
        (4 ^ (n + 3) * WeightedGraph.relIsoDim b hb (R₀ + 1) * ι * Real.exp (2 * n)) *
        (WeightedGraph.vertexMeasure b Ω) ^ (1 - 1 / n) ≤
      WeightedGraph.edgeBoundaryMeasure b Ω := by
  dsimp only
  let ω := sInf (Set.range (WeightedGraph.weightedDegree b))
  let E := {q : ℝ | ∃ x y : X, (WeightedGraph.supportGraph b hb).Adj x y ∧ q = b x y}
  let ω' := sInf E
  obtain ⟨u, v, huv⟩ := hP.nontrivial
  have hω_glb : IsGLB (Set.range (WeightedGraph.weightedDegree b)) ω :=
    isGLB_csInf ⟨WeightedGraph.weightedDegree b u, u, rfl⟩
      ⟨0, by rintro _ ⟨x, rfl⟩; exact WeightedGraph.weightedDegree_nonneg hb x⟩
  have hE_ne : E.Nonempty := by
    obtain ⟨p⟩ := hP.1 u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ => exact ⟨b u w, u, w, hadj, rfl⟩
  have hE_bdd : BddBelow E := ⟨0, by rintro _ ⟨x, y, -, rfl⟩; exact hb.nonneg x y⟩
  have hω'_nonneg : 0 ≤ ω' := le_csInf hE_ne fun _ ⟨x, y, _, hq⟩ ↦ hq ▸ hb.nonneg x y
  by_cases hω'0 : ω' = 0
  · change ω' * _ / _ * _ ≤ _; rw [hω'0, zero_mul, zero_div, zero_mul]
    exact WeightedGraph.edgeBoundaryMeasure_nonneg hb Ω
  · exact WeightedGraph.subset_isoperimetric_of_hasPropertyP_edge_lower hb hfin hP hω_glb
      (lt_of_le_of_ne hω'_nonneg (Ne.symm hω'0))
      (fun x y hadj ↦ csInf_le hE_bdd ⟨x, y, hadj, rfl⟩) hΩ_ne hΩ

private lemma degree_completeGraph_fin3 (x : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree x = 2 := by
  fin_cases x <;> decide

private lemma relIsoDim_two_completeGraph_fin3 :
    WeightedGraph.relIsoDim (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
      (WeightedGraph.isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) (1 + 1) = 2 := by
  have hrel := WeightedGraph.relIsoDim_two_simpleGraphWeight (⊤ : SimpleGraph (Fin 3))
    SimpleGraph.connected_top
  rw [show (1 : ℝ) + 1 = 2 by norm_num, hrel]
  have hset : {q : ℝ | ∃ x : Fin 3, q = ((⊤ : SimpleGraph (Fin 3)).degree x : ℝ)} = {2} := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by simp [hx, degree_completeGraph_fin3 x],
      fun hq ↦ ⟨0, by simp [hq, degree_completeGraph_fin3 0]⟩⟩
  rw [hset, csInf_singleton]

/-- **Counterexample for Theorem 2.2** (`main.tex:111–114`, necessity of the small-volume
restriction): on the unweighted complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`), Property
$P(1, 1, 1)$ holds with $\omega = 2$, $\omega' = 1$, and $n = \nu_2 = 2$, yet at
$\Omega = \mathrm{Fin}\,3$ one has
$\sigma(\partial \Omega) = 0 < c_{\mathrm{printed}} \mu(\Omega)^{1 - 1 / n}$. -/
theorem not_unrestricted_iso1_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := WeightedGraph.simpleGraphWeight G
    let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
    let ν₂ := WeightedGraph.relIsoDim b hb (1 + 1)
    let n := 1 * ν₂
    let ω := sInf (Set.range (WeightedGraph.weightedDegree b))
    let ω' := sInf {q : ℝ | ∃ x y : Fin 3, (WeightedGraph.supportGraph b hb).Adj x y ∧ q = b x y}
    let c := ω' * ω ^ (1 / (n - 1)) / (4 ^ (n + 3) * ν₂ * 1 * Real.exp (2 * n))
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧ ω = 2 ∧ ω' = 1 ∧ n = 2 ∧
      WeightedGraph.edgeBoundaryMeasure b (Finset.univ : Finset (Fin 3)) <
        c * (WeightedGraph.vertexMeasure b (Finset.univ : Finset (Fin 3))) ^ (1 - 1 / n) := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let b := WeightedGraph.simpleGraphWeight G
  let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
  have hdeg : ∀ x : Fin 3, WeightedGraph.weightedDegree b x = 2 := fun x ↦ by
    have hw := WeightedGraph.weightedDegree_simpleGraphWeight G x
    rw [hw, degree_completeGraph_fin3 x]; norm_num
  have hω : sInf (Set.range (WeightedGraph.weightedDegree b)) = 2 := by
    have hset : Set.range (WeightedGraph.weightedDegree b) = {2} := by
      ext q; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hdeg x, fun hq ↦ ⟨0, hq ▸ hdeg 0⟩⟩
    rw [hset, csInf_singleton]
  have hsupp : WeightedGraph.supportGraph b hb = G := WeightedGraph.supportGraph_simpleGraphWeight G
  have hω' : sInf {q : ℝ | ∃ x y : Fin 3, (WeightedGraph.supportGraph b hb).Adj x y ∧ q = b x y} =
      1 := by
    have hset :
        {q : ℝ | ∃ x y : Fin 3, (WeightedGraph.supportGraph b hb).Adj x y ∧ q = b x y} = {1} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hsupp]
      refine ⟨fun ⟨x, y, hadj, hq⟩ ↦ hq.trans (WeightedGraph.simpleGraphWeight_of_adj hadj),
        fun hq ↦ ?_⟩
      have hadj01 : G.Adj 0 1 := by decide
      exact ⟨0, 1, hadj01, hq.trans (WeightedGraph.simpleGraphWeight_of_adj hadj01).symm⟩
    rw [hset, csInf_singleton]
  have hν : WeightedGraph.relIsoDim b hb (1 + 1) = 2 := relIsoDim_two_completeGraph_fin3
  have hσ : WeightedGraph.edgeBoundaryMeasure b (Finset.univ : Finset (Fin 3)) = 0 :=
    WeightedGraph.edgeBoundaryMeasure_univ b
  have hμ : 0 < WeightedGraph.vertexMeasure b (Finset.univ : Finset (Fin 3)) :=
    WeightedGraph.vertexMeasure_pos_of_nonempty hb
      WeightedGraph.hasPropertyP_completeGraph_fin3.1 Finset.univ_nonempty
  refine ⟨WeightedGraph.hasPropertyP_completeGraph_fin3, hω, hω', by rw [hν, one_mul], ?_⟩
  rw [hσ, hω, hω', hν, one_mul]
  exact mul_pos (div_pos (by positivity) (by positivity)) (Real.rpow_pos_of_pos hμ _)

/-- **Counterexample for Theorem 2.2** (`main.tex:111–114`, necessity of the scale-homogeneous
exponent $\omega^{1 / n - 1}$): on $K_3$ with constant edge weight $\lambda = 10^6$, Property
$P(1, 1, 1)$ holds and $\Omega = \{0\}$ lies below `subsetIsoThreshold`, yet the inhomogeneous
numerator $\omega' \omega^{1 / (n - 1)}$ violates
$c_{\mathrm{printed}} \mu(\{0\})^{1 - 1 / n} \le \sigma(\partial \{0\})$. -/
theorem not_printed_exponent_iso1_scaled_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let lam : ℝ := (10 : ℝ) ^ 6
    let b₀ := WeightedGraph.simpleGraphWeight G
    let hb₀ := WeightedGraph.isGraphWeight_simpleGraphWeight G
    let b : Fin 3 → Fin 3 → ℝ := fun x y ↦ lam * b₀ x y
    let hb : WeightedGraph.IsGraphWeight b := hb₀.smul (by positivity)
    let ν₂ := WeightedGraph.relIsoDim b hb (1 + 1)
    let n := 1 * ν₂
    let ω := 2 * lam
    let ω' := lam
    let c_printed := ω' * ω ^ (1 / (n - 1)) / (4 ^ (n + 3) * ν₂ * 1 * Real.exp (2 * n))
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧
      IsGLB (Set.range (WeightedGraph.weightedDegree b)) ω ∧
      (∀ x y : Fin 3, (WeightedGraph.supportGraph b hb).Adj x y → ω' ≤ b x y) ∧
      WeightedGraph.vertexMeasure b ({0} : Finset (Fin 3)) ≤
        WeightedGraph.subsetIsoThreshold b hb 1 1 1 ω ∧
      WeightedGraph.edgeBoundaryMeasure b ({0} : Finset (Fin 3)) <
        c_printed * (WeightedGraph.vertexMeasure b ({0} : Finset (Fin 3))) ^ (1 - 1 / n) := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let lam : ℝ := (10 : ℝ) ^ 6
  have hlam_pos : 0 < lam := by positivity
  let b₀ := WeightedGraph.simpleGraphWeight G
  let hb₀ := WeightedGraph.isGraphWeight_simpleGraphWeight G
  let b : Fin 3 → Fin 3 → ℝ := fun x y ↦ lam * b₀ x y
  let hb : WeightedGraph.IsGraphWeight b := hb₀.smul hlam_pos.le
  have hdeg : ∀ x : Fin 3, WeightedGraph.weightedDegree b x = 2 * lam := fun x ↦ by
    have hsmul := WeightedGraph.weightedDegree_smul_weight lam b₀ x
    have hw := WeightedGraph.weightedDegree_simpleGraphWeight G x
    rw [hsmul, hw, degree_completeGraph_fin3 x]; ring
  have hω_glb : IsGLB (Set.range (WeightedGraph.weightedDegree b)) (2 * lam) := by
    have hset : Set.range (WeightedGraph.weightedDegree b) = {2 * lam} := by
      ext q; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hdeg x, fun hq ↦ ⟨0, hq ▸ hdeg 0⟩⟩
    rw [hset]; exact isGLB_singleton
  have hω'_lb : ∀ x y : Fin 3, (WeightedGraph.supportGraph b hb).Adj x y → lam ≤ b x y := by
    intro x y hadj
    have hsupp := WeightedGraph.supportGraph_smul_weight hb₀ hlam_pos
    have hsupp₀ := WeightedGraph.supportGraph_simpleGraphWeight G
    rw [hsupp, hsupp₀] at hadj
    have hbxy : b₀ x y = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj
    change lam ≤ lam * b₀ x y; rw [hbxy, mul_one]
  have hv0 : WeightedGraph.vertexMeasure b ({0} : Finset (Fin 3)) = 2 * lam := by
    rw [WeightedGraph.vertexMeasure_singleton, hdeg 0]
  have hthresh : WeightedGraph.vertexMeasure b ({0} : Finset (Fin 3)) ≤
      WeightedGraph.subsetIsoThreshold b hb 1 1 1 (2 * lam) := by
    rw [hv0, WeightedGraph.subsetIsoThreshold_def]
    exact (by linarith : 2 * lam ≤ 3 / 2 * (2 * lam)).trans (le_max_left _ _)
  have he0 : WeightedGraph.edgeBoundaryMeasure b ({0} : Finset (Fin 3)) = 2 * lam := by
    rw [WeightedGraph.edgeBoundaryMeasure_singleton hb 0, hdeg 0]
  have hν : WeightedGraph.relIsoDim b hb (1 + 1) = 2 := by
    rw [WeightedGraph.relIsoDim_smul_weight hb₀ hlam_pos, relIsoDim_two_completeGraph_fin3]
  refine ⟨WeightedGraph.HasPropertyP.smul_weight WeightedGraph.hasPropertyP_completeGraph_fin3
    hlam_pos, hω_glb, hω'_lb, hthresh, ?_⟩
  rw [hv0, he0, hν]
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [show -(1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.exp_neg] at h
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h
  have hexp4 : Real.exp (2 * (1 * 2)) ≤ 256 := by
    rw [show (2 : ℝ) * (1 * 2) = (8 : ℕ) * (1 / 2) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 8).trans_eq (by norm_num)
  have hden_lt : (4 : ℝ) ^ ((1 : ℝ) * 2 + 3) * 2 * 1 * Real.exp (2 * (1 * 2)) < lam := by
    rw [show (4 : ℝ) ^ ((1 : ℝ) * 2 + 3) = 1024 by norm_num]; dsimp only [lam]; linarith
  have hden_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) * 2 + 3) * 2 * 1 * Real.exp (2 * (1 * 2)) := by
    positivity
  have hrpow_ge_one : 1 ≤ (2 * lam) ^ (1 - 1 / ((1 : ℝ) * 2)) :=
    Real.one_le_rpow (by dsimp only [lam]; norm_num) (by norm_num)
  rw [show (1 : ℝ) / ((1 : ℝ) * 2 - 1) = 1 by norm_num, Real.rpow_one]
  have hgt_div : 2 * lam < lam * (2 * lam) /
      ((4 : ℝ) ^ ((1 : ℝ) * 2 + 3) * 2 * 1 * Real.exp (2 * (1 * 2))) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  exact hgt_div.trans_le ((mul_one _).symm.trans_le
    (mul_le_mul_of_nonneg_left hrpow_ge_one (by positivity)))

end WeightedIsoperimetry

end Papers.arxiv_1502_01287
