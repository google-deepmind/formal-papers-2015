module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiankun Ren, "Periodic measures are dense in
invariant measures for residually finite amenable group actions with specification",
arXiv:1509.09202 (v2), https://arxiv.org/abs/1509.09202. Original paper copyright (c) 2015
Xiankun Ren, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Topology.Algebra.PontryaginDual

import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Discrete

/-!
# Definitions and Carriers for Group Actions with the Specification Property

Foundational dynamical, group-theoretic, and algebraic carriers for Xiankun Ren, *"Periodic
measures are dense in invariant measures for residually finite amenable group actions with
specification"* (`arXiv:1509.09202v2`):

1. **Invariant, ergodic, and periodic probability measures**: $G$-invariant probability measures
   $\mathcal{M}(X, G)$ (`invariantProbMeasures`, `InvariantProbMeasure`), weak-$^*$ closedness,
   compactness, and Baire-space structure; ergodic invariant probability measures
   $\mathcal{M}_e(X, G)$ (`ergodicProbMeasures`, `ergodicInvariantProbMeasures`); periodic points
   (`IsGroupPeriodicPoint`) and uniform orbital probability measures $\mu_x \in \mathcal{M}_P(X)$
   (`periodicOrbitProbMeasure`, `periodicProbMeasures`, `periodicInvariantProbMeasures`), with
   invariance, ergodicity, and coset-transversal averaging.
2. **Følner sequences, Ornstein–Weiss quasi-tiling, and fundamental domains**: left Følner sequences
   (`IsLeftFolnerSeq`), $\varepsilon$-disjointness (`IsEpsDisjoint`), $\alpha$-covering
   (`AlphaCovers`), Ornstein–Weiss $\varepsilon$-quasi-tilings (`EpsQuasiTiles`), normal subgroup
   sequences converging to $\{1\}$ (`TendstoTrivialNormalSeq`), and right-coset fundamental domains
   (`IsRightCosetFundamentalDomain`).
3. **Specification and expansiveness**: group-action specification (`HasGroupSpecification`) and
   expansiveness (`IsExpansiveAction`), with equivariant-homeomorphism invariance.
4. **Algebraic group-action carriers**: $\mathbb{Z}\Gamma \to \ell^1(\Gamma, \mathbb{R})$
   (`intGroupRingToLpOne`), shifts and $\mathbb{Z}\Gamma$-convolutions on
   $(\mathbb{R}/\mathbb{Z})^\Gamma$ (`torusLeftShift`, `torusRightShift`,
   `torusRightGroupRingHom`, `AlgebraicSubshift`), and the Pontryagin dual carrier
   $X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$ (`DiscreteLeftQuotient`,
   `AlgebraicPontryaginDual`).

## Main declarations

- `Papers.arxiv_1509_09202.invariantProbMeasures`, `InvariantProbMeasure`,
  `isClosed_invariantProbMeasures`, `ergodicProbMeasures`, `ergodicInvariantProbMeasures`,
  `IsGroupPeriodicPoint`, `periodicOrbitProbMeasure`,
  `smulInvariantMeasure_periodicOrbitProbMeasure`,
  `ergodicSMul_periodicOrbitProbMeasure`, `isGroupPeriodicPoint_of_subgroup_fixed`,
  `integral_periodicOrbitProbMeasure_eq_transversal_avg`, `periodicProbMeasures`,
  `periodicInvariantProbMeasures`
- `Papers.arxiv_1509_09202.IsLeftFolnerSeq`, `isLeftFolnerSeq_iff_pointwise`,
  `IsEpsDisjoint`, `AlphaCovers`, `EpsQuasiTiles`, `TendstoTrivialNormalSeq`,
  `tendstoTrivialNormalSeq_iff_forall_ne_one`, `IsRightCosetFundamentalDomain`,
  `isRightCosetFundamentalDomain_iff_bijective_quotient_mk`
- `Papers.arxiv_1509_09202.HasGroupSpecification`,
  `hasGroupSpecification_equivariant_homeomorph_iff`, `IsExpansiveAction`, `intGroupRingToLpOne`,
  `torusLeftShift`, `torusRightShift`, `torusRightGroupRingHom`, `AlgebraicSubshift`,
  `DiscreteLeftQuotient`, `AlgebraicPontryaginDual`

## Source correspondence

Corresponds to `arXiv:1509.09202v2`: Section 1 (`invariantProbMeasures`, `InvariantProbMeasure`,
`ergodicProbMeasures`, `ergodicInvariantProbMeasures`, `IsGroupPeriodicPoint`,
`periodicOrbitProbMeasure`, `periodicProbMeasures`, `periodicInvariantProbMeasures`); Section 2.1
(`IsLeftFolnerSeq`, `IsEpsDisjoint`, `AlphaCovers`, `EpsQuasiTiles`); Section 2.2
(`TendstoTrivialNormalSeq`, `IsRightCosetFundamentalDomain`); Section 2.3, Eqs. (1)–(3)
(`HasGroupSpecification`); and Section 4, Lemma 4.2 (`IsExpansiveAction`, `intGroupRingToLpOne`,
`torusLeftShift`, `torusRightShift`, `torusRightGroupRingHom`, `AlgebraicSubshift`,
`DiscreteLeftQuotient`, `AlgebraicPontryaginDual`).

## Formalization notes

Minor typographical slips in `arXiv:1509.09202v2` Section 2.1 are normalized in the definitions:
$\alpha$-covering supplies cardinality bars in $|A \cap \bigcup_{i=1}^k A_i| / |A| \ge \alpha$
(`AlphaCovers`); condition (2) of $\varepsilon$-quasi-tiling uses pairwise disjointness
$A_i C_i \cap A_j C_j = \emptyset$ rather than $\neq \emptyset$ (`EpsQuasiTiles`); and pairwise
disjointness of $B_1, \dots, B_k$ is explicit in `IsEpsDisjoint` (see `README.md`,
`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1509_09202

open Filter Finset Function MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

/-! ### 1. Invariant, ergodic, and periodic probability measures -/

section InvariantAndErgodicMeasures

/-- The set $\mathcal{M}(X, G)$ of $G$-invariant probability measures on a measurable space $X$. -/
def invariantProbMeasures (G X : Type*) [SMul G X] [MeasurableSpace X] :
    Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)}

lemma invariantProbMeasures_def (G X : Type*) [SMul G X] [MeasurableSpace X] :
    invariantProbMeasures G X =
      {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} := rfl

@[simp, grind =] lemma mem_invariantProbMeasures_iff {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : ProbabilityMeasure X} :
    μ ∈ invariantProbMeasures G X ↔ SMulInvariantMeasure G X (μ : Measure X) := Iff.rfl

/-- Subtype of $G$-invariant probability measures on $X$ with the subspace weak-$^*$ topology. -/
abbrev InvariantProbMeasure (G X : Type*) [SMul G X] [MeasurableSpace X] : Type _ :=
  {μ : ProbabilityMeasure X // μ ∈ invariantProbMeasures G X}

/-- Every `μ : InvariantProbMeasure G X` has a $G$-invariant underlying measure. -/
instance instSMulInvariantMeasureInvariantProbMeasure {G X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : InvariantProbMeasure G X) : SMulInvariantMeasure G X (μ.1 : Measure X) := μ.2

/-- On a compact Borel metric space $X$ with a continuous $G$-action, `invariantProbMeasures G X`
is weakly closed. -/
theorem isClosed_invariantProbMeasures {G X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousConstSMul G X] :
    IsClosed (invariantProbMeasures G X) := by
  have heq : invariantProbMeasures G X = ⋂ (g : G) (f : C(X, ℝ)),
      {μ : ProbabilityMeasure X | ∫ x, f (g • x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X)} := by
    ext μ
    simp only [mem_invariantProbMeasures_iff, smulInvariantMeasure_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun h g f ↦ ?_, fun h g s hs ↦ ?_⟩
    · have hgm : Measurable (g • · : X → X) := (continuous_const_smul g).measurable
      have hmap : (μ : Measure X).map (g • ·) = (μ : Measure X) :=
        Measure.ext fun s hs ↦ by rw [Measure.map_apply hgm hs, h g hs]
      conv_rhs => rw [← hmap]
      exact (integral_map hgm.aemeasurable f.continuous.aestronglyMeasurable).symm
    · have hgm : Measurable (g • · : X → X) := (continuous_const_smul g).measurable
      have hp : IsProbabilityMeasure ((μ : Measure X).map (g • ·)) :=
        (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).mpr inferInstance
      have hmap : (μ : Measure X).map (g • ·) = (μ : Measure X) :=
        congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X))
          (ProbabilityMeasure.eq_of_forall_integral_eq
            (ν₁ := ⟨(μ : Measure X).map (g • ·), hp⟩) (ν₂ := μ) fun f ↦ by
              change ∫ x, f x ∂((μ : Measure X).map (g • ·)) = ∫ x, f x ∂(μ : Measure X)
              rw [integral_map hgm.aemeasurable f.continuous.aestronglyMeasurable]
              exact h g f.toContinuousMap)
      rw [← Measure.map_apply hgm hs, hmap]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun f ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap
      (f.comp ⟨(g • ·), continuous_const_smul g⟩))
    (ProbabilityMeasure.continuous_integral_continuousMap f)

/-- Compactness of `InvariantProbMeasure G X` on a compact Borel metric space $X$. -/
instance instCompactSpaceInvariantProbMeasure {G X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousConstSMul G X] :
    CompactSpace (InvariantProbMeasure G X) :=
  isCompact_iff_compactSpace.mp (isClosed_invariantProbMeasures (G := G) (X := X)).isCompact

/-- Baire-space structure on `InvariantProbMeasure G X` on a compact Borel metric space $X$. -/
instance instBaireSpaceInvariantProbMeasure {G X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousConstSMul G X] :
    BaireSpace (InvariantProbMeasure G X) :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-- The set $\mathcal{M}_e(X, G)$ of ergodic $G$-invariant probability measures on $X$. -/
def ergodicProbMeasures (G X : Type*) [SMul G X] [MeasurableSpace X] :
    Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X |
    SMulInvariantMeasure G X (μ : Measure X) ∧ ErgodicSMul G X (μ : Measure X)}

lemma ergodicProbMeasures_def (G X : Type*) [SMul G X] [MeasurableSpace X] :
    ergodicProbMeasures G X = {μ : ProbabilityMeasure X |
      SMulInvariantMeasure G X (μ : Measure X) ∧ ErgodicSMul G X (μ : Measure X)} := rfl

@[simp, grind =] lemma mem_ergodicProbMeasures_iff {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : ProbabilityMeasure X} :
    μ ∈ ergodicProbMeasures G X ↔
      SMulInvariantMeasure G X (μ : Measure X) ∧ ErgodicSMul G X (μ : Measure X) := Iff.rfl

lemma mem_ergodicProbMeasures_iff_ergodicSMul {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : ProbabilityMeasure X} :
    μ ∈ ergodicProbMeasures G X ↔ ErgodicSMul G X (μ : Measure X) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.toSMulInvariantMeasure, h⟩⟩

lemma ergodicProbMeasures_subset_invariantProbMeasures (G X : Type*) [SMul G X]
    [MeasurableSpace X] : ergodicProbMeasures G X ⊆ invariantProbMeasures G X := fun _ h ↦ h.1

/-- The set $\mathcal{M}_e(X, G)$ viewed inside `InvariantProbMeasure G X`. -/
def ergodicInvariantProbMeasures (G X : Type*) [SMul G X] [MeasurableSpace X] :
    Set (InvariantProbMeasure G X) :=
  {μ : InvariantProbMeasure G X | ErgodicSMul G X (μ.1 : Measure X)}

lemma ergodicInvariantProbMeasures_def (G X : Type*) [SMul G X] [MeasurableSpace X] :
    ergodicInvariantProbMeasures G X =
      {μ : InvariantProbMeasure G X | ErgodicSMul G X (μ.1 : Measure X)} := rfl

@[simp, grind =] lemma mem_ergodicInvariantProbMeasures_iff {G X : Type*} [SMul G X]
    [MeasurableSpace X] {μ : InvariantProbMeasure G X} :
    μ ∈ ergodicInvariantProbMeasures G X ↔ ErgodicSMul G X (μ.1 : Measure X) := Iff.rfl

end InvariantAndErgodicMeasures

section PeriodicPoint

/-- A point `x : X` is a periodic point for a `G`-action if `MulAction.orbit G x` is finite. -/
def IsGroupPeriodicPoint (G : Type*) {X : Type*} [Monoid G] [MulAction G X] (x : X) : Prop :=
  (MulAction.orbit G x).Finite

lemma isGroupPeriodicPoint_def (G : Type*) {X : Type*} [Monoid G] [MulAction G X] (x : X) :
    IsGroupPeriodicPoint G x = (MulAction.orbit G x).Finite := rfl

@[simp, grind =] lemma isGroupPeriodicPoint_iff {G X : Type*} [Monoid G] [MulAction G X] {x : X} :
    IsGroupPeriodicPoint G x ↔ (MulAction.orbit G x).Finite := Iff.rfl

lemma IsGroupPeriodicPoint.orbit_toFinset_nonempty {G X : Type*} [Monoid G] [MulAction G X]
    {x : X} (hx : IsGroupPeriodicPoint G x) : hx.toFinset.Nonempty :=
  (Set.Finite.toFinset_nonempty hx).mpr ⟨x, MulAction.mem_orbit_self x⟩

lemma IsGroupPeriodicPoint.card_toFinset_pos {G X : Type*} [Monoid G] [MulAction G X] {x : X}
    (hx : IsGroupPeriodicPoint G x) : 0 < #hx.toFinset :=
  Finset.card_pos.mpr hx.orbit_toFinset_nonempty

/-- Any point `x : X` fixed by every element of a finite-index subgroup `H : Subgroup G` has a
finite $G$-orbit and is therefore a periodic point. -/
theorem isGroupPeriodicPoint_of_subgroup_fixed {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) [H.FiniteIndex] {x : X} (hxH : ∀ h ∈ H, h • x = x) :
    IsGroupPeriodicPoint G x := by
  let π : G ⧸ H → X := Quotient.lift (fun g : G ↦ g • x) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    calc a • x = a • ((a⁻¹ * b) • x) := by rw [hxH (a⁻¹ * b) hmem]
      _ = b • x := by rw [← mul_smul, mul_inv_cancel_left]
  refine (Set.finite_range π).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨(g : G ⧸ H), rfl⟩

end PeriodicPoint

section PeriodicMeasures

lemma isProbabilityMeasure_periodicOrbit (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) :
    IsProbabilityMeasure ((#hx.toFinset : ℝ≥0∞)⁻¹ • ∑ z ∈ hx.toFinset, Measure.dirac z) := by
  refine ⟨?_⟩
  have hpos : (#hx.toFinset : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hx.card_toFinset_pos.ne'
  simp [ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)]

/-- Uniform periodic-orbit probability measure $\mu_x = |\mathrm{orb}(x)|^{-1}
\sum_{z \in \mathrm{orb}(x)} \delta_z$ on the finite orbit of `x`. -/
noncomputable def periodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) : ProbabilityMeasure X :=
  ⟨(#hx.toFinset : ℝ≥0∞)⁻¹ • ∑ z ∈ hx.toFinset, Measure.dirac z,
    isProbabilityMeasure_periodicOrbit G x hx⟩

lemma periodicOrbitProbMeasure_def (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) :
    periodicOrbitProbMeasure G x hx = ⟨(#hx.toFinset : ℝ≥0∞)⁻¹ • ∑ z ∈ hx.toFinset, Measure.dirac z,
      isProbabilityMeasure_periodicOrbit G x hx⟩ := rfl

@[simp, grind =] lemma coe_periodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) :
    (periodicOrbitProbMeasure G x hx : Measure X) =
      (#hx.toFinset : ℝ≥0∞)⁻¹ • ∑ z ∈ hx.toFinset, Measure.dirac z := rfl

lemma coe_periodicOrbitProbMeasure_apply (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) {s : Set X} (hs : MeasurableSet s) :
    (periodicOrbitProbMeasure G x hx : Measure X) s =
      (#hx.toFinset : ℝ≥0∞)⁻¹ * ∑ z ∈ hx.toFinset, s.indicator 1 z := by
  simp [Measure.dirac_apply' _ hs]

@[simp, grind =] lemma periodicOrbitProbMeasure_apply (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) {s : Set X}
    (hs : MeasurableSet s) :
    periodicOrbitProbMeasure G x hx s =
      (#hx.toFinset : ℝ≥0)⁻¹ * ∑ z ∈ hx.toFinset, s.indicator 1 z := by
  change ((periodicOrbitProbMeasure G x hx : Measure X) s).toNNReal = _
  rw [coe_periodicOrbitProbMeasure_apply G x hx hs, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_sum fun z _ ↦ by by_cases hz : z ∈ s <;> simp [hz]]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_; by_cases hz : z ∈ s <;> simp [hz]

private lemma integral_finset_sum_dirac' {X : Type*} [MeasurableSpace X] (S : Finset X)
    {f : X → ℝ} (hf : StronglyMeasurable f) :
    Integrable f (∑ z ∈ S, Measure.dirac z : Measure X) ∧
      ∫ y, f y ∂(∑ z ∈ S, Measure.dirac z : Measure X) = ∑ z ∈ S, f z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_int : Integrable f (Measure.dirac a) := integrable_dirac' hf (by simp)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_int.add_measure ih.1,
      by rw [integral_add_measure ha_int ih.1, integral_dirac' f a hf, ih.2]⟩

private lemma integral_finset_sum_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Finset X) (f : X → ℝ) :
    Integrable f (∑ z ∈ S, Measure.dirac z : Measure X) ∧
      ∫ y, f y ∂(∑ z ∈ S, Measure.dirac z : Measure X) = ∑ z ∈ S, f z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_int : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_int.add_measure ih.1,
      by rw [integral_add_measure ha_int ih.1, integral_dirac f a, ih.2]⟩

/-- Bochner integral of a strongly measurable `f : X → ℝ` against `periodicOrbitProbMeasure`. -/
theorem integral_periodicOrbitProbMeasure' (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x) {f : X → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(periodicOrbitProbMeasure G x hx : Measure X) =
      (#hx.toFinset : ℝ)⁻¹ * ∑ z ∈ hx.toFinset, f z := by
  rw [coe_periodicOrbitProbMeasure, integral_smul_measure, (integral_finset_sum_dirac' _ hf).2,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Bochner integral of any `f : X → ℝ` against `periodicOrbitProbMeasure` under
`[MeasurableSingletonClass X]`. -/
theorem integral_periodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MulAction G X] (x : X) (hx : IsGroupPeriodicPoint G x)
    (f : X → ℝ) :
    ∫ y, f y ∂(periodicOrbitProbMeasure G x hx : Measure X) =
      (#hx.toFinset : ℝ)⁻¹ * ∑ z ∈ hx.toFinset, f z := by
  rw [coe_periodicOrbitProbMeasure, integral_smul_measure, (integral_finset_sum_dirac _ f).2,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- The uniform probability measure `periodicOrbitProbMeasure G x hx` is $G$-invariant. -/
theorem smulInvariantMeasure_periodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    SMulInvariantMeasure G X (periodicOrbitProbMeasure G x hx : Measure X) := by
  refine ⟨fun g s hs ↦ ?_⟩
  rw [coe_periodicOrbitProbMeasure_apply G x hx (hs.preimage (measurable_const_smul g)),
    coe_periodicOrbitProbMeasure_apply G x hx hs]
  congr 1
  refine Finset.sum_bij (fun z _ ↦ g • z) (fun z hz ↦ ?_)
    (fun z₁ _ z₂ _ h ↦ by simpa using congrArg (g⁻¹ • ·) h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset hx).mp hz
    exact (Set.Finite.mem_toFinset hx).mpr ⟨g * k, mul_smul g k x⟩
  · obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset hx).mp hw
    exact ⟨g⁻¹ • (k • x), (Set.Finite.mem_toFinset hx).mpr ⟨g⁻¹ * k, mul_smul g⁻¹ k x⟩, by simp⟩

/-- Typeclass instance witnessing $G$-invariance of `periodicOrbitProbMeasure G x hx`. -/
instance instSMulInvariantMeasurePeriodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    SMulInvariantMeasure G X (periodicOrbitProbMeasure G x hx : Measure X) :=
  smulInvariantMeasure_periodicOrbitProbMeasure G x hx

/-- The uniform probability measure `periodicOrbitProbMeasure G x hx` is $G$-ergodic. -/
theorem ergodicSMul_periodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    ErgodicSMul G X (periodicOrbitProbMeasure G x hx : Measure X) := by
  refine { toSMulInvariantMeasure := smulInvariantMeasure_periodicOrbitProbMeasure G x hx
           aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv ↦ ?_ }
  have hinv_iff : ∀ (g : G), ∀ z ∈ hx.toFinset, g • z ∈ s ↔ z ∈ s := fun g z hz ↦ by
    have hdiff := ae_eq_set.mp (hinv g)
    have hm1 : MeasurableSet ((g • ·) ⁻¹' s \ s) := (hs.preimage (measurable_const_smul g)).diff hs
    have hm2 : MeasurableSet (s \ (g • ·) ⁻¹' s) := hs.diff (hs.preimage (measurable_const_smul g))
    have h1 := hdiff.1; have h2 := hdiff.2
    rw [coe_periodicOrbitProbMeasure_apply G x hx hm1, mul_eq_zero, ENNReal.inv_eq_zero,
      or_iff_right (ENNReal.natCast_ne_top _), Finset.sum_eq_zero_iff] at h1
    rw [coe_periodicOrbitProbMeasure_apply G x hx hm2, mul_eq_zero, ENNReal.inv_eq_zero,
      or_iff_right (ENNReal.natCast_ne_top _), Finset.sum_eq_zero_iff] at h2
    exact ⟨by simpa using h1 z hz, by simpa using h2 z hz⟩
  have hx_mem_fin : x ∈ hx.toFinset := (Set.Finite.mem_toFinset hx).mpr (MulAction.mem_orbit_self x)
  have horb_iff : ∀ z ∈ hx.toFinset, z ∈ s ↔ x ∈ s := fun z hz ↦ by
    obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset hx).mp hz; exact hinv_iff g x hx_mem_fin
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hxs : x ∈ s
  · right
    rw [Filter.eventuallyEqSet_univ, mem_ae_iff, coe_periodicOrbitProbMeasure_apply G x hx hs.compl,
      Finset.sum_eq_zero fun z hz ↦
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ((horb_iff z hz).mpr hxs)) _, mul_zero]
  · left
    rw [Filter.eventuallyEqSet_empty, ae_iff, show {a | ¬ a ∉ s} = s by ext; simp,
      coe_periodicOrbitProbMeasure_apply G x hx hs,
      Finset.sum_eq_zero fun z hz ↦ Set.indicator_of_notMem (mt (horb_iff z hz).mp hxs) _,
      mul_zero]

/-- Typeclass instance witnessing ergodicity of `periodicOrbitProbMeasure G x hx`. -/
instance instErgodicSMulPeriodicOrbitProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    ErgodicSMul G X (periodicOrbitProbMeasure G x hx : Measure X) :=
  ergodicSMul_periodicOrbitProbMeasure G x hx

private lemma periodicOrbit_sum_eq_transversal_avg {G X : Type*} [Group G] [MulAction G X]
    {H : Subgroup G} {x : X} (hx : IsGroupPeriodicPoint G x) (hxH : ∀ h ∈ H, h • x = x)
    {Q : Finset G} (hQ : Function.Bijective (fun q : Q ↦ ((q.1 : G) : G ⧸ H))) (f : X → ℝ) :
    (#hx.toFinset : ℝ)⁻¹ * ∑ z ∈ hx.toFinset, f z = (#Q : ℝ)⁻¹ * ∑ q ∈ Q, f (q • x) := by
  classical
  let horb : (MulAction.orbit G x).Finite := hx
  change (#horb.toFinset : ℝ)⁻¹ * ∑ z ∈ horb.toFinset, f z = (#Q : ℝ)⁻¹ * ∑ q ∈ Q, f (q • x)
  let eQ : Q ≃ G ⧸ H := Equiv.ofBijective (fun q : Q ↦ ((q.1 : G) : G ⧸ H)) hQ
  have hact_quot : ∀ {a b : G}, ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) → a • x = b • x :=
    fun {a b} hab ↦ by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
      calc a • x = a • ((a⁻¹ * b) • x) := by rw [hxH (a⁻¹ * b) hmem]
        _ = b • x := by rw [← mul_smul, mul_inv_cancel_left]
  let fiber (z : X) : Finset {q // q ∈ Q} := {q ∈ Q.attach | q.1 • x = z}
  have hcard_eq : ∀ z ∈ horb.toFinset, #(fiber z) = #(fiber x) := fun z hz ↦ by
    obtain ⟨g, rfl⟩ := horb.mem_toFinset.mp hz
    let σ : {q // q ∈ Q} ≃ {q // q ∈ Q} := eQ.trans ((MulAction.toPerm g).trans eQ.symm)
    refine Finset.card_bij (fun q _ ↦ σ.symm q) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h) (fun q hq ↦ ⟨σ q, ?_, σ.symm_apply_apply q⟩)
    · simp only [fiber, Finset.mem_filter, Finset.mem_attach, true_and] at hq ⊢
      have he : (((σ.symm q).1 : G) : G ⧸ H) = ((g⁻¹ * q.1 : G) : G ⧸ H) := by
        change eQ (σ.symm q) = _; simp [σ]; rfl
      rw [hact_quot he, mul_smul, hq, inv_smul_smul]
    · simp only [fiber, Finset.mem_filter, Finset.mem_attach, true_and] at hq ⊢
      have he : (((σ q).1 : G) : G ⧸ H) = ((g * q.1 : G) : G ⧸ H) := by
        change eQ (σ q) = _; simp [σ]; rfl
      rw [hact_quot he, mul_smul, hq]
  set d : ℕ := #(fiber x)
  have hd_pos : 0 < d := by
    obtain ⟨q₀, hq₀⟩ := hQ.2 ((1 : G) : G ⧸ H)
    exact Finset.card_pos.mpr ⟨q₀, by simp [fiber, (hact_quot hq₀).trans (one_smul G x)]⟩
  have hmaps : ∀ q ∈ Q.attach, q.1 • x ∈ horb.toFinset := fun q _ ↦ horb.mem_toFinset.mpr ⟨q.1, rfl⟩
  have hsumQ : ∑ q ∈ Q, f (q • x) = (d : ℝ) * ∑ z ∈ horb.toFinset, f z := by
    rw [← Finset.sum_attach Q (fun q ↦ f (q • x)),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun q ↦ f (q.1 • x)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.sum_congr rfl (fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]), Finset.sum_const,
      nsmul_eq_mul, hcard_eq z hz]
  have hcardQ : #Q = d * #horb.toFinset := by
    rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ z ∈ horb.toFinset, #(fiber z)
        = ∑ _z ∈ horb.toFinset, d := Finset.sum_congr rfl fun z hz ↦ hcard_eq z hz
      _ = d * #horb.toFinset := by simp [mul_comm]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [hsumQ, hcardQ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hd_ne]

/-- **Fundamental-domain averaging lemma** for strongly measurable integrands. -/
theorem integral_periodicOrbitProbMeasure_eq_transversal_avg' {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] {H : Subgroup G} {x : X} (hx : IsGroupPeriodicPoint G x)
    (hxH : ∀ h ∈ H, h • x = x) {Q : Finset G}
    (hQ : Function.Bijective (fun q : Q ↦ ((q.1 : G) : G ⧸ H))) {f : X → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(periodicOrbitProbMeasure G x hx : Measure X) =
      (#Q : ℝ)⁻¹ * ∑ q ∈ Q, f (q • x) :=
  (integral_periodicOrbitProbMeasure' G x hx hf).trans
    (periodicOrbit_sum_eq_transversal_avg hx hxH hQ f)

/-- **Fundamental-domain averaging lemma**: if `x` is fixed by `H : Subgroup G` and `Q : Finset G`
maps bijectively onto `G ⧸ H`, then `∫ y, f y ∂μ_x = (#Q)⁻¹ * ∑ q ∈ Q, f (q • x)`. -/
theorem integral_periodicOrbitProbMeasure_eq_transversal_avg {G X : Type*} [Group G]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X] {H : Subgroup G} {x : X}
    (hx : IsGroupPeriodicPoint G x) (hxH : ∀ h ∈ H, h • x = x) {Q : Finset G}
    (hQ : Function.Bijective (fun q : Q ↦ ((q.1 : G) : G ⧸ H))) (f : X → ℝ) :
    ∫ y, f y ∂(periodicOrbitProbMeasure G x hx : Measure X) =
      (#Q : ℝ)⁻¹ * ∑ q ∈ Q, f (q • x) :=
  (integral_periodicOrbitProbMeasure G x hx f).trans
    (periodicOrbit_sum_eq_transversal_avg hx hxH hQ f)

/-- The set $\mathcal{M}_P(X)$ of periodic-orbit probability measures on $X$. -/
def periodicProbMeasures (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X] :
    Set (ProbabilityMeasure X) :=
  {μ | ∃ (x : X) (hx : IsGroupPeriodicPoint G x), μ = periodicOrbitProbMeasure G x hx}

lemma periodicProbMeasures_def (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X] :
    periodicProbMeasures G X =
      {μ | ∃ (x : X) (hx : IsGroupPeriodicPoint G x), μ = periodicOrbitProbMeasure G x hx} := rfl

@[simp, grind =] lemma mem_periodicProbMeasures_iff {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {μ : ProbabilityMeasure X} :
    μ ∈ periodicProbMeasures G X ↔
      ∃ (x : X) (hx : IsGroupPeriodicPoint G x), μ = periodicOrbitProbMeasure G x hx := Iff.rfl

/-- Every periodic-orbit probability measure is ergodic (and $G$-invariant). -/
theorem periodicProbMeasures_subset_ergodicProbMeasures (G X : Type*) [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] :
    periodicProbMeasures G X ⊆ ergodicProbMeasures G X := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨smulInvariantMeasure_periodicOrbitProbMeasure G x hx,
    ergodicSMul_periodicOrbitProbMeasure G x hx⟩

/-- Every periodic-orbit probability measure is $G$-invariant. -/
theorem periodicProbMeasures_subset_invariantProbMeasures (G X : Type*) [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] :
    periodicProbMeasures G X ⊆ invariantProbMeasures G X :=
  (periodicProbMeasures_subset_ergodicProbMeasures G X).trans
    (ergodicProbMeasures_subset_invariantProbMeasures G X)

/-- Bundled element of `InvariantProbMeasure G X` associated to a periodic point `x`. -/
noncomputable def periodicOrbitInvariantProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) : InvariantProbMeasure G X :=
  ⟨periodicOrbitProbMeasure G x hx, smulInvariantMeasure_periodicOrbitProbMeasure G x hx⟩

lemma periodicOrbitInvariantProbMeasure_def (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    periodicOrbitInvariantProbMeasure G x hx =
      ⟨periodicOrbitProbMeasure G x hx, smulInvariantMeasure_periodicOrbitProbMeasure G x hx⟩ := rfl

@[simp, grind =] lemma coe_periodicOrbitInvariantProbMeasure (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (x : X)
    (hx : IsGroupPeriodicPoint G x) :
    (periodicOrbitInvariantProbMeasure G x hx).1 = periodicOrbitProbMeasure G x hx := rfl

/-- The set $\mathcal{M}_P(X, G)$ of periodic-orbit probability measures inside
`InvariantProbMeasure G X`. -/
def periodicInvariantProbMeasures (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] : Set (InvariantProbMeasure G X) :=
  {μ | ∃ (x : X) (hx : IsGroupPeriodicPoint G x), μ = periodicOrbitInvariantProbMeasure G x hx}

lemma periodicInvariantProbMeasures_def (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] :
    periodicInvariantProbMeasures G X = {μ | ∃ (x : X) (hx : IsGroupPeriodicPoint G x),
      μ = periodicOrbitInvariantProbMeasure G x hx} := rfl

@[simp, grind =] lemma mem_periodicInvariantProbMeasures_iff {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {μ : InvariantProbMeasure G X} :
    μ ∈ periodicInvariantProbMeasures G X ↔
      ∃ (x : X) (hx : IsGroupPeriodicPoint G x),
        μ = periodicOrbitInvariantProbMeasure G x hx := Iff.rfl

lemma mem_periodicInvariantProbMeasures_iff_coe {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : InvariantProbMeasure G X} :
    μ ∈ periodicInvariantProbMeasures G X ↔ μ.1 ∈ periodicProbMeasures G X :=
  ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, congrArg Subtype.val h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, Subtype.ext h⟩⟩

/-- Every periodic invariant probability measure is ergodic:
$\mathcal{M}_P(X, G) \subseteq \mathcal{M}_e(X, G)$. -/
theorem periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures (G X : Type*) [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] :
    periodicInvariantProbMeasures G X ⊆ ergodicInvariantProbMeasures G X := by
  rintro _ ⟨x, hx, rfl⟩; exact ergodicSMul_periodicOrbitProbMeasure G x hx

end PeriodicMeasures

/-! ### 2. Følner sequences, Ornstein–Weiss quasi-tiling, and fundamental domains -/

section FolnerAndQuasiTiling

/-- A sequence `F : ℕ → Finset G` is a **left Følner sequence** if every `F n` is nonempty and
$\lim_{n \to \infty} |F_n \triangle (K F_n)| / |F_n| = 0$ for every nonempty `K : Finset G`. -/
def IsLeftFolnerSeq {G : Type*} [Group G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ K : Finset G, K.Nonempty → Tendsto
    (fun n ↦ (Set.ncard (symmDiff (F n : Set G) ((K : Set G) * (F n : Set G))) : ℝ) / #(F n))
    atTop (𝓝 0)

lemma isLeftFolnerSeq_def {G : Type*} [Group G] (F : ℕ → Finset G) :
    IsLeftFolnerSeq F = ((∀ n, (F n).Nonempty) ∧ ∀ K : Finset G, K.Nonempty → Tendsto
      (fun n ↦ (Set.ncard (symmDiff (F n : Set G) ((K : Set G) * (F n : Set G))) : ℝ) / #(F n))
      atTop (𝓝 0)) := rfl

@[simp, grind =] lemma isLeftFolnerSeq_iff {G : Type*} [Group G] {F : ℕ → Finset G} :
    IsLeftFolnerSeq F ↔ (∀ n, (F n).Nonempty) ∧ ∀ K : Finset G, K.Nonempty → Tendsto
      (fun n ↦ (Set.ncard (symmDiff (F n : Set G) ((K : Set G) * (F n : Set G))) : ℝ) / #(F n))
      atTop (𝓝 0) := Iff.rfl

/-- Pointwise characterization of left Følner sequences: $\lim_n |(g F_n) \triangle F_n| / |F_n|
= 0$ for all `g : G`. -/
theorem isLeftFolnerSeq_iff_pointwise {G : Type*} [Group G] {F : ℕ → Finset G} :
    IsLeftFolnerSeq F ↔ (∀ n, (F n).Nonempty) ∧ ∀ g : G,
      Tendsto (fun n ↦ (Set.ncard (symmDiff (g • (F n : Set G)) (F n : Set G)) : ℝ) / #(F n))
        atTop (𝓝 0) := by
  refine ⟨fun ⟨hne, hF⟩ ↦ ⟨hne, fun g ↦ ?_⟩, fun ⟨hne, hpt⟩ ↦ ⟨hne, fun K hK ↦ ?_⟩⟩
  · refine (hF {g} (Finset.singleton_nonempty g)).congr fun n ↦ ?_
    rw [Finset.coe_singleton, Set.singleton_mul, symmDiff_comm]; rfl
  · obtain ⟨g₀, hg₀⟩ := hK
    have hsum : ∀ S : Finset G, Tendsto
        (fun n ↦ ∑ g ∈ S, (Set.ncard (symmDiff (g • (F n : Set G)) (F n : Set G)) : ℝ) / #(F n))
        atTop (𝓝 0) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert g S hg ih => simp_rw [Finset.sum_insert hg]; simpa using (hpt g).add ih
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) (hsum K)
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hle : Set.ncard (symmDiff (F n : Set G) ((K : Set G) * (F n : Set G))) ≤
        ∑ g ∈ K, Set.ncard (symmDiff (g • (F n : Set G)) (F n : Set G)) :=
      (Set.ncard_le_ncard
        (fun x hx ↦ by
          rcases Set.mem_symmDiff.mp hx with ⟨hxF, hxKF⟩ | ⟨hxKF, hxF⟩
          · refine Set.mem_iUnion₂.mpr ⟨g₀, hg₀, Set.mem_symmDiff.mpr (Or.inr ⟨hxF,
              fun ⟨y, hy, hxy⟩ ↦ hxKF (hxy ▸ Set.mul_mem_mul (Finset.mem_coe.mpr hg₀) hy)⟩)⟩
          · obtain ⟨g, hg, y, hy, rfl⟩ := Set.mem_mul.mp hxKF
            exact Set.mem_iUnion₂.mpr ⟨g, hg, Set.mem_symmDiff.mpr (Or.inl ⟨⟨y, hy, rfl⟩, hxF⟩)⟩)
        (K.finite_toSet.biUnion fun g _ ↦
          ((F n).finite_toSet.smul_set).symmDiff (F n).finite_toSet)).trans
        (K.set_ncard_biUnion_le fun g ↦ symmDiff (g • (F n : Set G)) (F n : Set G))
    exact_mod_cast hle

/-- An indexed family `A : ι → Finset G` is **$\varepsilon$-disjoint** if there exist pairwise
disjoint subsets `B i ⊆ A i` with `(1 - ε) * #(A i) < #(B i)` for all `i`. -/
def IsEpsDisjoint {G : Type*} (ε : ℝ) {ι : Type*} (A : ι → Finset G) : Prop :=
  ∃ B : ι → Finset G,
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ i, B i ⊆ A i) ∧ ∀ i, (1 - ε) * #(A i) < #(B i)

lemma isEpsDisjoint_def {G : Type*} (ε : ℝ) {ι : Type*} (A : ι → Finset G) :
    IsEpsDisjoint ε A = (∃ B : ι → Finset G, Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ A i) ∧ ∀ i, (1 - ε) * #(A i) < #(B i)) := rfl

@[simp, grind =] lemma isEpsDisjoint_iff {G : Type*} {ε : ℝ} {ι : Type*} {A : ι → Finset G} :
    IsEpsDisjoint ε A ↔ ∃ B : ι → Finset G, Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ A i) ∧ ∀ i, (1 - ε) * #(A i) < #(B i) := Iff.rfl

/-- An indexed family `A : ι → Finset G` **$\alpha$-covers** `S : Finset G` if
$\alpha \le |S \cap \bigcup_i A_i| / |S|$. -/
def AlphaCovers {G : Type*} (α : ℝ) {ι : Type*} (A : ι → Finset G) (S : Finset G) : Prop :=
  α ≤ (Set.ncard ((S : Set G) ∩ ⋃ i, (A i : Set G)) : ℝ) / #S

lemma alphaCovers_def {G : Type*} (α : ℝ) {ι : Type*} (A : ι → Finset G) (S : Finset G) :
    AlphaCovers α A S = (α ≤ (Set.ncard ((S : Set G) ∩ ⋃ i, (A i : Set G)) : ℝ) / #S) := rfl

@[simp, grind =] lemma alphaCovers_iff {G : Type*} {α : ℝ} {ι : Type*} {A : ι → Finset G}
    {S : Finset G} :
    AlphaCovers α A S ↔ α ≤ (Set.ncard ((S : Set G) ∩ ⋃ i, (A i : Set G)) : ℝ) / #S := Iff.rfl

/-- Finite shapes `shapes : Fin k → Finset G` **$\varepsilon$-quasi-tile** `A : Finset G` via finite
tiling centers `C : Fin k → Finset G`. -/
def EpsQuasiTiles {G : Type*} [Group G] (ε : ℝ) {k : ℕ} (shapes : Fin k → Finset G)
    (A : Finset G) : Prop :=
  ∃ C : Fin k → Finset G,
    (∀ i, ((shapes i : Set G) * (C i : Set G)) ⊆ (A : Set G)) ∧
      (∀ i, ∃ B : C i → Finset G, Pairwise (fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂)) ∧
        (∀ c : C i, (B c : Set G) ⊆ (shapes i : Set G) * {(c.1 : G)}) ∧
        ∀ c : C i, (1 - ε) * #(shapes i) < #(B c)) ∧
      Pairwise (fun i j ↦
        Disjoint ((shapes i : Set G) * (C i : Set G)) ((shapes j : Set G) * (C j : Set G))) ∧
      (1 - ε) ≤ (Set.ncard ((A : Set G) ∩ ⋃ i, ((shapes i : Set G) * (C i : Set G))) : ℝ) / #A

lemma epsQuasiTiles_def {G : Type*} [Group G] (ε : ℝ) {k : ℕ} (shapes : Fin k → Finset G)
    (A : Finset G) :
    EpsQuasiTiles ε shapes A = (∃ C : Fin k → Finset G,
      (∀ i, ((shapes i : Set G) * (C i : Set G)) ⊆ (A : Set G)) ∧
        (∀ i, ∃ B : C i → Finset G, Pairwise (fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂)) ∧
          (∀ c : C i, (B c : Set G) ⊆ (shapes i : Set G) * {(c.1 : G)}) ∧
          ∀ c : C i, (1 - ε) * #(shapes i) < #(B c)) ∧
        Pairwise (fun i j ↦
          Disjoint ((shapes i : Set G) * (C i : Set G)) ((shapes j : Set G) * (C j : Set G))) ∧
        (1 - ε) ≤
          (Set.ncard ((A : Set G) ∩ ⋃ i, ((shapes i : Set G) * (C i : Set G))) : ℝ) / #A) := rfl

@[simp, grind =] lemma epsQuasiTiles_iff {G : Type*} [Group G] {ε : ℝ} {k : ℕ}
    {shapes : Fin k → Finset G} {A : Finset G} :
    EpsQuasiTiles ε shapes A ↔ ∃ C : Fin k → Finset G,
      (∀ i, ((shapes i : Set G) * (C i : Set G)) ⊆ (A : Set G)) ∧
        (∀ i, ∃ B : C i → Finset G, Pairwise (fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂)) ∧
          (∀ c : C i, (B c : Set G) ⊆ (shapes i : Set G) * {(c.1 : G)}) ∧
          ∀ c : C i, (1 - ε) * #(shapes i) < #(B c)) ∧
        Pairwise (fun i j ↦
          Disjoint ((shapes i : Set G) * (C i : Set G)) ((shapes j : Set G) * (C j : Set G))) ∧
        (1 - ε) ≤
          (Set.ncard ((A : Set G) ∩ ⋃ i, ((shapes i : Set G) * (C i : Set G))) : ℝ) / #A := Iff.rfl

end FolnerAndQuasiTiling

section ResiduallyFiniteAndFundamentalDomain

variable {G : Type*} [Group G]

/-- A sequence `N : ℕ → Subgroup G` of finite-index normal subgroups satisfies
$\lim_{n \to \infty} N_n = \{1\}$ if eventually `N_n ∩ (K⁻¹ K) = {1}` for every nonempty finite `K`.
-/
def TendstoTrivialNormalSeq (N : ℕ → Subgroup G) : Prop :=
  (∀ n, (N n).Normal ∧ (N n).FiniteIndex) ∧ ∀ K : Finset G, K.Nonempty →
    ∃ M : ℕ, ∀ n ≥ M, (N n : Set G) ∩ (((K : Set G)⁻¹ * (K : Set G))) = {1}

lemma tendstoTrivialNormalSeq_def (N : ℕ → Subgroup G) :
    TendstoTrivialNormalSeq N = ((∀ n, (N n).Normal ∧ (N n).FiniteIndex) ∧
      ∀ K : Finset G, K.Nonempty →
        ∃ M : ℕ, ∀ n ≥ M, (N n : Set G) ∩ (((K : Set G)⁻¹ * (K : Set G))) = {1}) := rfl

@[simp, grind =] lemma tendstoTrivialNormalSeq_iff {N : ℕ → Subgroup G} :
    TendstoTrivialNormalSeq N ↔ (∀ n, (N n).Normal ∧ (N n).FiniteIndex) ∧
      ∀ K : Finset G, K.Nonempty →
        ∃ M : ℕ, ∀ n ≥ M, (N n : Set G) ∩ (((K : Set G)⁻¹ * (K : Set G))) = {1} := Iff.rfl

/-- Elementwise characterization of `TendstoTrivialNormalSeq`: each `N n` is normal of finite index
and every `g ≠ 1` eventually lies outside `N n`. -/
theorem tendstoTrivialNormalSeq_iff_forall_ne_one {N : ℕ → Subgroup G} :
    TendstoTrivialNormalSeq N ↔
      (∀ n, (N n).Normal ∧ (N n).FiniteIndex) ∧ ∀ g : G, g ≠ 1 → ∀ᶠ n in atTop, g ∉ N n := by
  classical
  refine ⟨fun ⟨hN, hK⟩ ↦ ⟨hN, fun g hg ↦ ?_⟩, fun ⟨hN, hpt⟩ ↦ ⟨hN, fun K hKne ↦ ?_⟩⟩
  · let K : Finset G := {1, g}
    obtain ⟨M, hM⟩ := hK K ⟨1, by simp [K]⟩
    refine eventually_atTop.mpr ⟨M, fun n hn hgn ↦ hg ?_⟩
    have hg_mem : g ∈ (N n : Set G) ∩ ((K : Set G)⁻¹ * (K : Set G)) :=
      ⟨hgn, ⟨1, by simp [K], g, by simp [K], by simp⟩⟩
    rwa [hM n hn, Set.mem_singleton_iff] at hg_mem
  · let S : Finset G := (K⁻¹ * K).erase 1
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((eventually_all_finset S).mpr fun g hg ↦ hpt g (Finset.ne_of_mem_erase hg))
    obtain ⟨k₀, hk₀⟩ := hKne
    refine ⟨M, fun n hn ↦ Set.Subset.antisymm (fun g ⟨hgn, hgK⟩ ↦ ?_) ?_⟩
    · rw [Set.mem_singleton_iff]; by_contra hg1
      have hg_fin : g ∈ K⁻¹ * K := by rwa [← Finset.mem_coe, Finset.coe_mul, Finset.coe_inv]
      exact hM n hn g (Finset.mem_erase.mpr ⟨hg1, hg_fin⟩) hgn
    · rw [Set.singleton_subset_iff]
      exact ⟨(N n).one_mem, ⟨k₀⁻¹, Set.inv_mem_inv.mpr hk₀, k₀, hk₀, inv_mul_cancel k₀⟩⟩

/-- A finite subset `Q : Finset G` is a **right-coset fundamental domain** for `H : Subgroup G` if
the left translates `s • Q` (`s ∈ H`) partition `G`. -/
def IsRightCosetFundamentalDomain (H : Subgroup G) (Q : Finset G) : Prop :=
  (⋃ s ∈ (H : Set G), s • (Q : Set G)) = Set.univ ∧
    (H : Set G).PairwiseDisjoint (fun s ↦ s • (Q : Set G))

lemma isRightCosetFundamentalDomain_def (H : Subgroup G) (Q : Finset G) :
    IsRightCosetFundamentalDomain H Q = ((⋃ s ∈ (H : Set G), s • (Q : Set G)) = Set.univ ∧
      (H : Set G).PairwiseDisjoint (fun s ↦ s • (Q : Set G))) := rfl

@[simp, grind =] lemma isRightCosetFundamentalDomain_iff {H : Subgroup G} {Q : Finset G} :
    IsRightCosetFundamentalDomain H Q ↔ (⋃ s ∈ (H : Set G), s • (Q : Set G)) = Set.univ ∧
      (H : Set G).PairwiseDisjoint (fun s ↦ s • (Q : Set G)) := Iff.rfl

/-- For a normal subgroup `H`, `IsRightCosetFundamentalDomain H Q` holds if and only if
`q ↦ (q : G ⧸ H)` restricts to a bijection `Q → G ⧸ H`. -/
theorem isRightCosetFundamentalDomain_iff_bijective_quotient_mk (H : Subgroup G) [H.Normal]
    (Q : Finset G) :
    IsRightCosetFundamentalDomain H Q ↔ Function.Bijective (fun q : Q ↦ ((q.1 : G) : G ⧸ H)) := by
  refine ⟨fun ⟨hcov, hdisj⟩ ↦ ⟨?_, ?_⟩, fun ⟨hinj, hsurj⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hq; apply Subtype.ext
    have hq' : ((q₁ : G) : G ⧸ H) = ((q₂ : G) : G ⧸ H) := hq
    have hs_mem : q₂ * q₁⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hq',
        mul_inv_cancel]
    have h1 : q₂ ∈ (1 : G) • (Q : Set G) := ⟨q₂, hq₂, one_smul G q₂⟩
    have hs : q₂ ∈ (q₂ * q₁⁻¹) • (Q : Set G) :=
      ⟨q₁, hq₁, by change (q₂ * q₁⁻¹) * q₁ = q₂; simp [mul_assoc]⟩
    have heq_s : (1 : G) = q₂ * q₁⁻¹ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj H.one_mem hs_mem hne) h1 hs
    exact (eq_of_mul_inv_eq_one heq_s.symm).symm
  · intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨s, hs, q, hq, rfl⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ g)
    refine ⟨⟨q, hq⟩, ?_⟩
    change ((q : G) : G ⧸ H) = ((s * q : G) : G ⧸ H)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).mpr hs, one_mul]
  · refine Set.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨⟨q, hq⟩, hqg⟩ := hsurj ((g : G) : G ⧸ H)
    have hqg' : ((q : G) : G ⧸ H) = ((g : G) : G ⧸ H) := hqg
    have hs_mem : g * q⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqg',
        mul_inv_cancel]
    exact Set.mem_iUnion₂.mpr ⟨g * q⁻¹, hs_mem, q, hq,
      by change (g * q⁻¹) * q = g; simp [mul_assoc]⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨q₁, hq₁, rfl⟩ := hx₁; obtain ⟨q₂, hq₂, heq⟩ := hx₂
    have heq' : s₁ * q₁ = s₂ * q₂ := heq.symm
    have hmk : ((q₁ : G) : G ⧸ H) = ((q₂ : G) : G ⧸ H) := by
      have h1 : ((s₁ * q₁ : G) : G ⧸ H) = ((q₁ : G) : G ⧸ H) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s₁).mpr hs₁, one_mul]
      have h2 : ((s₂ * q₂ : G) : G ⧸ H) = ((q₂ : G) : G ⧸ H) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s₂).mpr hs₂, one_mul]
      rw [← h1, heq', h2]
    have hq_eq : q₁ = q₂ := congrArg Subtype.val (hinj (a₁ := ⟨q₁, hq₁⟩) (a₂ := ⟨q₂, hq₂⟩) hmk)
    subst hq_eq; exact mul_right_cancel heq'

/-- For normal `H`, `IsRightCosetFundamentalDomain H Q` is equivalent to left-coset partitioning. -/
theorem isRightCosetFundamentalDomain_iff_leftCoset_partition (H : Subgroup G) [H.Normal]
    (Q : Finset G) :
    IsRightCosetFundamentalDomain H Q ↔
      (⋃ q ∈ (Q : Set G), q • (H : Set G)) = Set.univ ∧
        (Q : Set G).PairwiseDisjoint (fun q ↦ q • (H : Set G)) := by
  rw [isRightCosetFundamentalDomain_iff_bijective_quotient_mk]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨?_, ?_⟩, fun ⟨hcov, hdisj⟩ ↦ ⟨?_, ?_⟩⟩
  · refine Set.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨⟨q, hq⟩, hqg⟩ := hsurj ((g : G) : G ⧸ H)
    exact Set.mem_iUnion₂.mpr ⟨q, hq, q⁻¹ * g, QuotientGroup.eq.mp hqg, by simp⟩
  · intro q₁ hq₁ q₂ hq₂ hne
    refine Set.disjoint_left.mpr fun x ⟨h₁, hh₁, hx₁⟩ ⟨h₂, hh₂, hx₂⟩ ↦ hne ?_
    have hmk : ((q₁ : G) : G ⧸ H) = ((q₂ : G) : G ⧸ H) := by
      rw [QuotientGroup.eq]
      have hmul : q₁ * h₁ = q₂ * h₂ := hx₁.trans hx₂.symm
      have hprod : q₁⁻¹ * q₂ = h₁ * h₂⁻¹ := by
        calc q₁⁻¹ * q₂ = q₁⁻¹ * (q₂ * h₂) * h₂⁻¹ := by simp [mul_assoc]
          _ = q₁⁻¹ * (q₁ * h₁) * h₂⁻¹ := by rw [hmul]
          _ = h₁ * h₂⁻¹ := by simp
      rw [hprod]; exact H.mul_mem hh₁ (H.inv_mem hh₂)
    exact congrArg Subtype.val (hinj (a₁ := ⟨q₁, hq₁⟩) (a₂ := ⟨q₂, hq₂⟩) hmk)
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hmk; apply Subtype.ext; by_contra hne
    exact Set.disjoint_left.mp (hdisj hq₁ hq₂ hne)
      ⟨q₁⁻¹ * q₂, QuotientGroup.eq.mp hmk, by simp⟩ ⟨1, H.one_mem, mul_one q₂⟩
  · intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨q, hq, h, hh, rfl⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ g)
    exact ⟨⟨q, hq⟩, QuotientGroup.eq.mpr (by change q⁻¹ * (q * h) ∈ H; rwa [inv_mul_cancel_left])⟩

/-- Left-coset partition induced by a right-coset fundamental domain of a normal subgroup. -/
theorem IsRightCosetFundamentalDomain.leftCoset_partition {H : Subgroup G} [H.Normal]
    {Q : Finset G} (hQ : IsRightCosetFundamentalDomain H Q) :
    (⋃ q ∈ (Q : Set G), q • (H : Set G)) = Set.univ ∧
      (Q : Set G).PairwiseDisjoint (fun q ↦ q • (H : Set G)) :=
  (isRightCosetFundamentalDomain_iff_leftCoset_partition H Q).mp hQ

/-- If `Q` is a right-coset fundamental domain of a normal subgroup `H`, then `Q` is disjoint from
`Q * (H \ {1})`. -/
theorem disjoint_mul_sdiff_one_of_isRightCosetFundamentalDomain {H : Subgroup G} [H.Normal]
    {Q : Finset G} (hQ : IsRightCosetFundamentalDomain H Q) :
    Disjoint (Q : Set G) ((Q : Set G) * ((H : Set G) \ {1})) := by
  have hpart := hQ.leftCoset_partition.2
  refine Set.disjoint_left.mpr fun x hxQ hxmul ↦ ?_
  obtain ⟨q, hq, h, ⟨hhH, hh1⟩, rfl⟩ := Set.mem_mul.mp hxmul
  have heq : q * h = q := by
    by_contra hne
    exact Set.disjoint_left.mp (hpart hxQ hq hne) ⟨1, H.one_mem, mul_one (q * h)⟩ ⟨h, hhH, rfl⟩
  exact hh1 (Set.mem_singleton_iff.mpr (mul_left_cancel (heq.trans (mul_one q).symm)))

end ResiduallyFiniteAndFundamentalDomain

/-! ### 3. Specification property and expansiveness -/

section SpecificationAndExpansiveness

/-- Group-action **specification property** with subgroup periodicity (Chung–Li and Ren). -/
def HasGroupSpecification (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] : Prop :=
  ∀ ε > 0, ∃ F : Finset G, F.Nonempty ∧ ∀ (m : ℕ), 0 < m →
    ∀ (F_sub : Fin m → Finset G) (H : Subgroup G),
      Pairwise (fun i j ↦ Disjoint ((F : Set G) * (F_sub i : Set G)) (F_sub j : Set G)) →
      (∀ i j : Fin m, Disjoint ((F : Set G) * (F_sub i : Set G))
        ((F_sub j : Set G) * ((H : Set G) \ {1}))) →
      ∀ x : Fin m → X, ∃ y : X,
        (∀ i : Fin m, ∀ s ∈ F_sub i, dist (s • x i) (s • y) ≤ ε) ∧ ∀ s ∈ H, s • y = y

lemma hasGroupSpecification_def (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] :
    HasGroupSpecification G X = (∀ ε > 0, ∃ F : Finset G, F.Nonempty ∧ ∀ (m : ℕ), 0 < m →
      ∀ (F_sub : Fin m → Finset G) (H : Subgroup G),
        Pairwise (fun i j ↦ Disjoint ((F : Set G) * (F_sub i : Set G)) (F_sub j : Set G)) →
        (∀ i j : Fin m, Disjoint ((F : Set G) * (F_sub i : Set G))
          ((F_sub j : Set G) * ((H : Set G) \ {1}))) →
        ∀ x : Fin m → X, ∃ y : X,
          (∀ i : Fin m, ∀ s ∈ F_sub i, dist (s • x i) (s • y) ≤ ε) ∧ ∀ s ∈ H, s • y = y) := rfl

@[simp, grind =] lemma hasGroupSpecification_iff {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] :
    HasGroupSpecification G X ↔ ∀ ε > 0, ∃ F : Finset G, F.Nonempty ∧ ∀ (m : ℕ), 0 < m →
      ∀ (F_sub : Fin m → Finset G) (H : Subgroup G),
        Pairwise (fun i j ↦ Disjoint ((F : Set G) * (F_sub i : Set G)) (F_sub j : Set G)) →
        (∀ i j : Fin m, Disjoint ((F : Set G) * (F_sub i : Set G))
          ((F_sub j : Set G) * ((H : Set G) \ {1}))) →
        ∀ x : Fin m → X, ∃ y : X,
          (∀ i : Fin m, ∀ s ∈ F_sub i, dist (s • x i) (s • y) ≤ ε) ∧ ∀ s ∈ H, s • y = y := Iff.rfl

/-- Transfer of `HasGroupSpecification` along a $G$-equivariant homeomorphism from a compact
pseudometric space. -/
theorem HasGroupSpecification.of_equivariant_homeomorph {G X Y : Type*} [Group G]
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [MulAction G X] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hX : HasGroupSpecification G X) : HasGroupSpecification G Y := by
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ε hε
  obtain ⟨F, hFne, hF⟩ := hX (δ / 2) (half_pos hδ)
  refine ⟨F, hFne, fun m hm F_sub H hdisj1 hdisj2 y_pts ↦ ?_⟩
  obtain ⟨x₀, hshad, hfix⟩ := hF m hm F_sub H hdisj1 hdisj2 (fun i ↦ e.symm (y_pts i))
  refine ⟨e x₀, fun i s hs ↦ ?_, fun s hs ↦ by rw [← he s x₀, hfix s hs]⟩
  have hmap := (huc (lt_of_le_of_lt (hshad i s hs) (half_lt_self hδ))).le
  rwa [he s (e.symm (y_pts i)), e.apply_symm_apply, he s x₀] at hmap

/-- Invariance of `HasGroupSpecification` under $G$-equivariant homeomorphisms of compact
pseudometric spaces. -/
theorem hasGroupSpecification_equivariant_homeomorph_iff {G X Y : Type*} [Group G]
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    [MulAction G X] [MulAction G Y] (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    HasGroupSpecification G X ↔ HasGroupSpecification G Y :=
  ⟨HasGroupSpecification.of_equivariant_homeomorph e he,
    HasGroupSpecification.of_equivariant_homeomorph e.symm fun g y ↦
      e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩

/-- An action of `Γ` on a pseudometric space `X` is **expansive** if there exists `d > 0` such that
`∀ s : Γ, dist (s • x) (s • y) ≤ d` implies `x = y`. -/
def IsExpansiveAction (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] : Prop :=
  ∃ d > 0, ∀ x y : X, (∀ s : Γ, dist (s • x) (s • y) ≤ d) → x = y

lemma isExpansiveAction_def (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansiveAction Γ X = (∃ d > 0, ∀ x y : X, (∀ s : Γ, dist (s • x) (s • y) ≤ d) → x = y) := rfl

@[simp, grind =] lemma isExpansiveAction_iff {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X] :
    IsExpansiveAction Γ X ↔ ∃ d > 0, ∀ x y : X, (∀ s : Γ, dist (s • x) (s • y) ≤ d) → x = y :=
  Iff.rfl

/-- Transfer of `IsExpansiveAction` along a $\Gamma$-equivariant homeomorphism into a compact
pseudometric space. -/
theorem IsExpansiveAction.of_equivariant_homeomorph {Γ X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [SMul Γ X] [SMul Γ Y] (e : X ≃ₜ Y)
    (he : ∀ (s : Γ) (x : X), e (s • x) = s • e x) (hX : IsExpansiveAction Γ X) :
    IsExpansiveAction Γ Y := by
  obtain ⟨d, hd, hexp⟩ := hX
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) d hd
  refine ⟨δ / 2, half_pos hδ, fun y₁ y₂ hy ↦ e.symm.injective (hexp _ _ fun s ↦ ?_)⟩
  have hsymm : ∀ (s : Γ) (y : Y), e.symm (s • y) = s • e.symm y := fun s y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  rw [← hsymm, ← hsymm]; exact (huc (lt_of_le_of_lt (hy s) (half_lt_self hδ))).le

/-- Invariance of `IsExpansiveAction` under $\Gamma$-equivariant homeomorphisms of compact
pseudometric spaces. -/
theorem isExpansiveAction_equivariant_homeomorph_iff {Γ X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [SMul Γ X] [SMul Γ Y] (e : X ≃ₜ Y)
    (he : ∀ (s : Γ) (x : X), e (s • x) = s • e x) :
    IsExpansiveAction Γ X ↔ IsExpansiveAction Γ Y :=
  ⟨IsExpansiveAction.of_equivariant_homeomorph e he,
    IsExpansiveAction.of_equivariant_homeomorph e.symm fun s y ↦
      e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩

end SpecificationAndExpansiveness

/-! ### 4. Algebraic group-action carriers -/

noncomputable section AlgebraicCarriers

variable {Γ : Type*} [Group Γ]

/-- Canonical unital ring homomorphism $\mathbb{Z}\Gamma \to \ell^1(\Gamma, \mathbb{R})$. -/
def intGroupRingToLpOne : MonoidAlgebra ℤ Γ →+* DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ))
    { toFun := fun s ↦ DiscreteConvolution.MonoidLpOneAlgebra.single s 1
      map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
    fun _ _ ↦ Commute.intCast_left

lemma intGroupRingToLpOne_def :
    intGroupRingToLpOne (Γ := Γ) =
      MonoidAlgebra.liftNCRingHom (Int.castRingHom (DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ))
        { toFun := fun s ↦ DiscreteConvolution.MonoidLpOneAlgebra.single s 1
          map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
        fun _ _ ↦ Commute.intCast_left := rfl

@[simp, grind =] theorem intGroupRingToLpOne_single (s : Γ) (c : ℤ) :
    intGroupRingToLpOne (MonoidAlgebra.single s c) =
      DiscreteConvolution.MonoidLpOneAlgebra.single s (c : ℝ) := by
  rw [intGroupRingToLpOne, MonoidAlgebra.liftNCRingHom_single]
  have hcast : (Int.castRingHom (DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)) c =
      algebraMap ℝ (DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) (c : ℝ) := by simp
  rw [hcast, DiscreteConvolution.MonoidLpOneAlgebra.algebraMap_eq_single]
  change _ * DiscreteConvolution.MonoidLpOneAlgebra.single s 1 = _
  rw [DiscreteConvolution.MonoidLpOneAlgebra.single_mul_single, one_mul, mul_one]

@[simp, grind =] theorem ofConv_intGroupRingToLpOne (f : MonoidAlgebra ℤ Γ) (s : Γ) :
    (intGroupRingToLpOne f).ofConv s = (f.coeff s : ℝ) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ihf ihg => simp [ihf, ihg]
  | single t c =>
    rw [intGroupRingToLpOne_single]
    by_cases hst : s = t
    · subst hst; simp
    · rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_single_of_ne _ hst]
      classical simp [MonoidAlgebra.coeff_single, Ne.symm hst]

/-- The $\ell^1$ norm of `intGroupRingToLpOne f` is `∑ s ∈ f.coeff.support, |(f.coeff s : ℝ)|`. -/
theorem norm_intGroupRingToLpOne (f : MonoidAlgebra ℤ Γ) :
    ‖intGroupRingToLpOne f‖ = ∑ s ∈ f.coeff.support, |(f.coeff s : ℝ)| := by
  rw [← DiscreteConvolution.MonoidLpOneAlgebra.tsum_norm_ofConv]
  simp_rw [ofConv_intGroupRingToLpOne, Real.norm_eq_abs]
  exact tsum_eq_sum fun s hs ↦ by rw [Finsupp.notMem_support_iff.mp hs, Int.cast_zero, abs_zero]

/-- Left shift topological group automorphism $(l^s x)_t = x_{s^{-1} t}$ on
$(\mathbb{R}/\mathbb{Z})^\Gamma$. -/
def torusLeftShift (s : Γ) : (Γ → AddCircle (1 : ℝ)) ≃ₜ+ (Γ → AddCircle (1 : ℝ)) where
  toFun x t := x (s⁻¹ * t)
  invFun x t := x (s * t)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun t ↦ continuous_apply (s⁻¹ * t)
  continuous_invFun := continuous_pi fun t ↦ continuous_apply (s * t)

lemma torusLeftShift_def (s : Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusLeftShift s x = fun t ↦ x (s⁻¹ * t) := rfl

@[simp, grind =] lemma torusLeftShift_apply (s : Γ) (x : Γ → AddCircle (1 : ℝ)) (t : Γ) :
    torusLeftShift s x t = x (s⁻¹ * t) := rfl

@[simp, grind =] lemma torusLeftShift_symm_apply (s : Γ) (x : Γ → AddCircle (1 : ℝ)) (t : Γ) :
    (torusLeftShift s).symm x t = x (s * t) := rfl

@[simp, grind =] lemma torusLeftShift_one (x : Γ → AddCircle (1 : ℝ)) :
    torusLeftShift (1 : Γ) x = x := by ext t; simp

lemma torusLeftShift_mul (s₁ s₂ : Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusLeftShift (s₁ * s₂) x = torusLeftShift s₁ (torusLeftShift s₂ x) := by
  ext t; simp [mul_assoc]

/-- Right shift topological group automorphism $(r^s x)_t = x_{t s}$ on
$(\mathbb{R}/\mathbb{Z})^\Gamma$. -/
def torusRightShift (s : Γ) : (Γ → AddCircle (1 : ℝ)) ≃ₜ+ (Γ → AddCircle (1 : ℝ)) where
  toFun x t := x (t * s)
  invFun x t := x (t * s⁻¹)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun t ↦ continuous_apply (t * s)
  continuous_invFun := continuous_pi fun t ↦ continuous_apply (t * s⁻¹)

lemma torusRightShift_def (s : Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightShift s x = fun t ↦ x (t * s) := rfl

@[simp, grind =] lemma torusRightShift_apply (s : Γ) (x : Γ → AddCircle (1 : ℝ)) (t : Γ) :
    torusRightShift s x t = x (t * s) := rfl

@[simp, grind =] lemma torusRightShift_symm_apply (s : Γ) (x : Γ → AddCircle (1 : ℝ)) (t : Γ) :
    (torusRightShift s).symm x t = x (t * s⁻¹) := rfl

@[simp, grind =] lemma torusRightShift_one (x : Γ → AddCircle (1 : ℝ)) :
    torusRightShift (1 : Γ) x = x := by ext t; simp

lemma torusRightShift_mul (s₁ s₂ : Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightShift (s₁ * s₂) x = torusRightShift s₁ (torusRightShift s₂ x) := by
  ext t; simp [mul_assoc]

lemma torusRightShift_torusLeftShift (s₁ s₂ : Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightShift s₂ (torusLeftShift s₁ x) = torusLeftShift s₁ (torusRightShift s₂ x) := by
  ext t; simp [mul_assoc]

/-- Right $\mathbb{Z}\Gamma$-convolution endomorphism $(r_f x)_t = \sum_{s} f_s \cdot x_{t s}$ on
$(\mathbb{R}/\mathbb{Z})^\Gamma$. -/
def torusRightGroupRingHom (f : MonoidAlgebra ℤ Γ) :
    (Γ → AddCircle (1 : ℝ)) →+ (Γ → AddCircle (1 : ℝ)) where
  toFun x t := ∑ s ∈ f.coeff.support, f.coeff s • x (t * s)
  map_zero' := by ext t; simp
  map_add' _ _ := by ext t; simp [Finset.sum_add_distrib]

lemma torusRightGroupRingHom_def (f : MonoidAlgebra ℤ Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightGroupRingHom f x = fun t ↦ ∑ s ∈ f.coeff.support, f.coeff s • x (t * s) := rfl

@[simp, grind =] lemma torusRightGroupRingHom_apply (f : MonoidAlgebra ℤ Γ)
    (x : Γ → AddCircle (1 : ℝ)) (t : Γ) :
    torusRightGroupRingHom f x t = ∑ s ∈ f.coeff.support, f.coeff s • x (t * s) := rfl

@[grind =] lemma torusRightGroupRingHom_single (s : Γ) (c : ℤ) (x : Γ → AddCircle (1 : ℝ))
    (t : Γ) : torusRightGroupRingHom (MonoidAlgebra.single s c) x t = c • x (t * s) := by
  classical
  rw [torusRightGroupRingHom_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MonoidAlgebra.coeff_single, Finsupp.support_single s hc, Finset.sum_singleton,
      Finsupp.single_eq_same]

lemma torusRightGroupRingHom_add (f g : MonoidAlgebra ℤ Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightGroupRingHom (f + g) x =
      torusRightGroupRingHom f x + torusRightGroupRingHom g x := by
  classical
  ext t; simp only [torusRightGroupRingHom_apply, Pi.add_apply]
  change (f.coeff + g.coeff).sum (fun s c ↦ c • x (t * s)) =
    f.coeff.sum (fun s c ↦ c • x (t * s)) + g.coeff.sum (fun s c ↦ c • x (t * s))
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ ↦ add_zsmul _ _ _

lemma torusRightGroupRingHom_mul (f g : MonoidAlgebra ℤ Γ) (x : Γ → AddCircle (1 : ℝ)) :
    torusRightGroupRingHom (f * g) x =
      torusRightGroupRingHom f (torusRightGroupRingHom g x) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => ext t; simp
  | add _ _ ih₁ ih₂ =>
    rw [add_mul, torusRightGroupRingHom_add, torusRightGroupRingHom_add, ih₁, ih₂]
  | single s₁ c₁ =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => ext t; simp
    | add _ _ ih₁ ih₂ =>
      rw [mul_add, torusRightGroupRingHom_add, torusRightGroupRingHom_add, map_add, ih₁, ih₂]
    | single s₂ c₂ =>
      ext t; rw [MonoidAlgebra.single_mul_single, torusRightGroupRingHom_single,
        torusRightGroupRingHom_single, torusRightGroupRingHom_single, mul_assoc, mul_smul]

/-- Continuity of `torusRightGroupRingHom f` on `Γ → AddCircle (1 : ℝ)`. -/
theorem continuous_torusRightGroupRingHom (f : MonoidAlgebra ℤ Γ) :
    Continuous (torusRightGroupRingHom f) := by
  classical
  refine continuous_pi fun t ↦ ?_
  have hsum : ∀ S : Finset Γ,
      Continuous (fun x : Γ → AddCircle (1 : ℝ) ↦ ∑ s ∈ S, f.coeff s • x (t * s)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert s S hs ih =>
      simp_rw [Finset.sum_insert hs]
      exact ((continuous_zsmul (f.coeff s)).comp (continuous_apply (t * s))).add ih
  exact hsum f.coeff.support

/-- `torusRightGroupRingHom f` commutes with every left torus shift `torusLeftShift g`. -/
theorem torusRightGroupRingHom_torusLeftShift (f : MonoidAlgebra ℤ Γ) (g : Γ)
    (x : Γ → AddCircle (1 : ℝ)) :
    torusRightGroupRingHom f (torusLeftShift g x) =
      torusLeftShift g (torusRightGroupRingHom f x) := by ext t; simp [mul_assoc]

/-- The compact subgroup $X_f = \{x \in (\mathbb{R}/\mathbb{Z})^\Gamma \mid r_f x = 0\}$. -/
def AlgebraicSubshift (f : MonoidAlgebra ℤ Γ) : AddSubgroup (Γ → AddCircle (1 : ℝ)) :=
  (torusRightGroupRingHom f).ker

lemma algebraicSubshift_def (f : MonoidAlgebra ℤ Γ) :
    AlgebraicSubshift f = (torusRightGroupRingHom f).ker := rfl

@[simp, grind =] lemma mem_algebraicSubshift_iff {f : MonoidAlgebra ℤ Γ}
    {x : Γ → AddCircle (1 : ℝ)} :
    x ∈ AlgebraicSubshift f ↔ torusRightGroupRingHom f x = 0 := Iff.rfl

/-- `AlgebraicSubshift f` is closed in `Γ → AddCircle (1 : ℝ)`. -/
theorem isClosed_algebraicSubshift (f : MonoidAlgebra ℤ Γ) :
    IsClosed (AlgebraicSubshift f : Set (Γ → AddCircle (1 : ℝ))) :=
  isClosed_singleton.preimage (continuous_torusRightGroupRingHom f)

/-- Compactness of `AlgebraicSubshift f`. -/
instance instCompactSpaceAlgebraicSubshift (f : MonoidAlgebra ℤ Γ) :
    CompactSpace (AlgebraicSubshift f) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCompact_iff_compactSpace.mp (isClosed_algebraicSubshift f).isCompact

/-- Left scalar action of `Γ` on `AlgebraicSubshift f` via `torusLeftShift`. -/
instance instSMulAlgebraicSubshift (f : MonoidAlgebra ℤ Γ) : SMul Γ (AlgebraicSubshift f) where
  smul s x := ⟨torusLeftShift s x.1, by
    rw [mem_algebraicSubshift_iff, torusRightGroupRingHom_torusLeftShift,
      mem_algebraicSubshift_iff.mp x.2, map_zero]⟩

@[simp, grind =] lemma coe_smul_algebraicSubshift_apply {f : MonoidAlgebra ℤ Γ} (s : Γ)
    (x : AlgebraicSubshift f) (t : Γ) : (s • x).1 t = x.1 (s⁻¹ * t) := rfl

lemma coe_smul_algebraicSubshift {f : MonoidAlgebra ℤ Γ} (s : Γ) (x : AlgebraicSubshift f) :
    (s • x).1 = torusLeftShift s x.1 := rfl

/-- Left `DistribMulAction` of `Γ` by additive group automorphisms on `AlgebraicSubshift f`. -/
instance instDistribMulActionAlgebraicSubshift (f : MonoidAlgebra ℤ Γ) :
    DistribMulAction Γ (AlgebraicSubshift f) where
  one_smul x := Subtype.ext (torusLeftShift_one x.1)
  mul_smul s₁ s₂ x := Subtype.ext (torusLeftShift_mul s₁ s₂ x.1)
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)

/-- Continuity of the left `Γ`-action on `AlgebraicSubshift f`. -/
instance instContinuousConstSMulAlgebraicSubshift (f : MonoidAlgebra ℤ Γ) :
    ContinuousConstSMul Γ (AlgebraicSubshift f) :=
  ⟨fun s ↦ ((torusLeftShift s).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Discrete multiplicative group wrapper around $\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f$
(`MonoidAlgebra ℤ Γ ⧸ Ideal.span {f}`). -/
@[ext]
structure DiscreteLeftQuotient (f : MonoidAlgebra ℤ Γ) where
  /-- Wrap an element of `Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span {f})`. -/
  ofMulQuot ::
  /-- Unwrap to `Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span {f})`. -/
  toMulQuot : Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)))

namespace DiscreteLeftQuotient

/-- Canonical equivalence with `Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span {f})`. -/
def equiv (f : MonoidAlgebra ℤ Γ) :
    DiscreteLeftQuotient f ≃
      Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ))) :=
  ⟨toMulQuot, ofMulQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (f : MonoidAlgebra ℤ Γ) (q : DiscreteLeftQuotient f) :
    equiv f q = q.toMulQuot := rfl

@[simp, grind =] lemma equiv_symm_apply (f : MonoidAlgebra ℤ Γ)
    (q : Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)))) :
    (equiv f).symm q = ofMulQuot q := rfl

/-- Commutative group structure on `DiscreteLeftQuotient f`. -/
instance instCommGroup (f : MonoidAlgebra ℤ Γ) : CommGroup (DiscreteLeftQuotient f) :=
  (equiv f).commGroup

/-- Multiplicative isomorphism with `Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span {f})`. -/
def mulEquiv (f : MonoidAlgebra ℤ Γ) :
    DiscreteLeftQuotient f ≃*
      Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ))) :=
  { equiv f with map_mul' _ _ := rfl }

/-- Discrete topology `⊥` on `DiscreteLeftQuotient f`. -/
instance instTopologicalSpace (f : MonoidAlgebra ℤ Γ) :
    TopologicalSpace (DiscreteLeftQuotient f) := ⊥

/-- `DiscreteLeftQuotient f` carries the discrete topology. -/
instance instDiscreteTopology (f : MonoidAlgebra ℤ Γ) :
    DiscreteTopology (DiscreteLeftQuotient f) := ⟨rfl⟩

/-- `DiscreteLeftQuotient f` is a topological group in the discrete topology. -/
instance instIsTopologicalGroup (f : MonoidAlgebra ℤ Γ) :
    IsTopologicalGroup (DiscreteLeftQuotient f) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Countability of `DiscreteLeftQuotient f` when `Γ` is countable. -/
instance instCountable [Countable Γ] (f : MonoidAlgebra ℤ Γ) :
    Countable (DiscreteLeftQuotient f) := by
  have : Countable (MonoidAlgebra ℤ Γ) := MonoidAlgebra.coeffEquiv.countable_iff.mpr inferInstance
  have hq : Countable (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ))) :=
    (Submodule.Quotient.mk_surjective _).countable
  have : Countable
      (Multiplicative (MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)))) :=
    Multiplicative.toAdd.countable_iff.mpr hq
  exact (equiv f).countable_iff.mpr inferInstance

/-- Second-countability of `DiscreteLeftQuotient f` when `Γ` is countable. -/
instance instSecondCountableTopology [Countable Γ] (f : MonoidAlgebra ℤ Γ) :
    SecondCountableTopology (DiscreteLeftQuotient f) :=
  DiscreteTopology.secondCountableTopology_of_countable

/-- Canonical quotient map from `MonoidAlgebra ℤ Γ` to `DiscreteLeftQuotient f`. -/
def mk (f a : MonoidAlgebra ℤ Γ) : DiscreteLeftQuotient f :=
  ofMulQuot (Multiplicative.ofAdd (Submodule.Quotient.mk a))

lemma mk_def (f a : MonoidAlgebra ℤ Γ) :
    mk f a = ofMulQuot (Multiplicative.ofAdd (Submodule.Quotient.mk a)) := rfl

/-- `DiscreteLeftQuotient.mk f` is surjective. -/
theorem mk_surjective (f : MonoidAlgebra ℤ Γ) : Function.Surjective (mk f) := fun ⟨q⟩ ↦ by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ q.toAdd; exact ⟨a, by simp [mk, ha]⟩

@[simp, grind =] lemma mk_zero (f : MonoidAlgebra ℤ Γ) : mk f 0 = 1 := rfl

@[simp, grind =] lemma mk_add (f a b : MonoidAlgebra ℤ Γ) : mk f (a + b) = mk f a * mk f b := rfl

@[simp, grind =] lemma mk_neg (f a : MonoidAlgebra ℤ Γ) : mk f (-a) = (mk f a)⁻¹ := rfl

@[grind =] lemma mk_zsmul (f : MonoidAlgebra ℤ Γ) (c : ℤ) (a : MonoidAlgebra ℤ Γ) :
    mk f (c • a) = (mk f a) ^ c := by
  change ofMulQuot (Multiplicative.ofAdd (Submodule.Quotient.mk (c • a))) =
    (equiv f).symm ((equiv f (mk f a)) ^ c)
  rw [Submodule.Quotient.mk_smul, ofAdd_zsmul]; rfl

lemma mk_eq_mk_iff {f a b : MonoidAlgebra ℤ Γ} :
    mk f a = mk f b ↔ a - b ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    congrArg (fun q ↦ ofMulQuot (Multiplicative.ofAdd q)) ((Submodule.Quotient.eq _).mpr h)⟩
  have h' : (Submodule.Quotient.mk a :
      MonoidAlgebra ℤ Γ ⧸ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ))) = Submodule.Quotient.mk b :=
    Multiplicative.ofAdd.injective (congrArg toMulQuot h)
  rwa [Submodule.Quotient.eq] at h'

@[simp, grind =] lemma mk_eq_one_iff {f a : MonoidAlgebra ℤ Γ} :
    mk f a = 1 ↔ a ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)) := by
  rw [← mk_zero f, mk_eq_mk_iff, sub_zero]

@[simp, grind =] lemma mk_self (f : MonoidAlgebra ℤ Γ) : mk f f = 1 :=
  mk_eq_one_iff.mpr (Ideal.subset_span (Set.mem_singleton f))

/-- Continuous endomorphism of `DiscreteLeftQuotient f` given by left multiplication by `s : Γ`. -/
def leftMulHom (f : MonoidAlgebra ℤ Γ) (s : Γ) :
    DiscreteLeftQuotient f →ₜ* DiscreteLeftQuotient f where
  toFun q := ofMulQuot (Multiplicative.ofAdd (MonoidAlgebra.single s (1 : ℤ) • q.toMulQuot.toAdd))
  map_one' := by
    change ofMulQuot (Multiplicative.ofAdd (MonoidAlgebra.single s (1 : ℤ) • 0)) = 1
    rw [smul_zero]; rfl
  map_mul' q₁ q₂ := by
    change ofMulQuot (Multiplicative.ofAdd
      (MonoidAlgebra.single s (1 : ℤ) • (q₁.toMulQuot.toAdd + q₂.toMulQuot.toAdd))) = _
    rw [smul_add]; rfl
  continuous_toFun := continuous_of_discreteTopology

@[simp, grind =] lemma leftMulHom_mk (f : MonoidAlgebra ℤ Γ) (s : Γ) (a : MonoidAlgebra ℤ Γ) :
    leftMulHom f s (mk f a) = mk f (MonoidAlgebra.single s 1 * a) := rfl

@[simp, grind =] lemma leftMulHom_one (f : MonoidAlgebra ℤ Γ) :
    leftMulHom f (1 : Γ) = ContinuousMonoidHom.id (DiscreteLeftQuotient f) :=
  ContinuousMonoidHom.ext fun q ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective f q; simp [← MonoidAlgebra.one_def]

lemma leftMulHom_mul (f : MonoidAlgebra ℤ Γ) (s₁ s₂ : Γ) :
    leftMulHom f (s₁ * s₂) = (leftMulHom f s₁).comp (leftMulHom f s₂) :=
  ContinuousMonoidHom.ext fun q ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective f q; simp [← mul_assoc, MonoidAlgebra.single_mul_single]

end DiscreteLeftQuotient

/-- Compact abelian Pontryagin dual group $X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$.
-/
abbrev AlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ) : Type _ :=
  PontryaginDual (DiscreteLeftQuotient f)

/-- Compactness of `AlgebraicPontryaginDual f`. -/
instance instCompactSpaceAlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ) :
    CompactSpace (AlgebraicPontryaginDual f) :=
  inferInstanceAs (CompactSpace (PontryaginDual (DiscreteLeftQuotient f)))

/-- Left action of `Γ` on `AlgebraicPontryaginDual f` dual to left multiplication by `s⁻¹`. -/
instance instSMulAlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ) :
    SMul Γ (AlgebraicPontryaginDual f) where
  smul s χ := PontryaginDual.map (DiscreteLeftQuotient.leftMulHom f s⁻¹) χ

@[simp, grind =] lemma smul_algebraicPontryaginDual_apply {f : MonoidAlgebra ℤ Γ} (s : Γ)
    (χ : AlgebraicPontryaginDual f) (q : DiscreteLeftQuotient f) :
    (s • χ) q = χ (DiscreteLeftQuotient.leftMulHom f s⁻¹ q) := rfl

@[simp, grind =] lemma smul_algebraicPontryaginDual_mk {f : MonoidAlgebra ℤ Γ} (s : Γ)
    (χ : AlgebraicPontryaginDual f) (a : MonoidAlgebra ℤ Γ) :
    (s • χ) (DiscreteLeftQuotient.mk f a) =
      χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single s⁻¹ 1 * a)) := rfl

/-- Left `MulDistribMulAction` of `Γ` by continuous group automorphisms on
`AlgebraicPontryaginDual f`. -/
instance instMulDistribMulActionAlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ) :
    MulDistribMulAction Γ (AlgebraicPontryaginDual f) where
  one_smul _ := by ext q; simp
  mul_smul _ _ _ := by ext q; simp [mul_inv_rev, DiscreteLeftQuotient.leftMulHom_mul]
  smul_one _ := by ext q; rfl
  smul_mul _ _ _ := by ext q; rfl

/-- Continuity of the left `Γ`-action on `AlgebraicPontryaginDual f`. -/
instance instContinuousConstSMulAlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ) :
    ContinuousConstSMul Γ (AlgebraicPontryaginDual f) :=
  ⟨fun s ↦ (PontryaginDual.map (DiscreteLeftQuotient.leftMulHom f s⁻¹)).continuous⟩

/-- Descent of a group homomorphism `φ : Multiplicative (MonoidAlgebra ℤ Γ) →* Circle` vanishing on
`Ideal.span {f}` to `AlgebraicPontryaginDual f`. -/
def mkAlgebraicPontryaginDual (f : MonoidAlgebra ℤ Γ)
    (φ : Multiplicative (MonoidAlgebra ℤ Γ) →* Circle)
    (hφ : ∀ a ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)), φ (Multiplicative.ofAdd a) = 1) :
    AlgebraicPontryaginDual f :=
  (⟨{ toFun := fun q ↦ Quotient.liftOn' q.toMulQuot.toAdd
        (fun a ↦ φ (Multiplicative.ofAdd a)) fun a b hab ↦ by
          have hmem : a - b ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)) :=
            (Submodule.Quotient.eq _).mp (Quotient.sound hab)
          have hdiv : φ (Multiplicative.ofAdd a) * (φ (Multiplicative.ofAdd b))⁻¹ = 1 := by
            rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
            exact hφ (a - b) hmem
          exact mul_inv_eq_one.mp hdiv
      map_one' := φ.map_one
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨a₁, rfl⟩ := DiscreteLeftQuotient.mk_surjective f q₁
        obtain ⟨a₂, rfl⟩ := DiscreteLeftQuotient.mk_surjective f q₂
        exact φ.map_mul (Multiplicative.ofAdd a₁) (Multiplicative.ofAdd a₂) },
    continuous_of_discreteTopology⟩ : DiscreteLeftQuotient f →ₜ* Circle)

@[simp, grind =] lemma mkAlgebraicPontryaginDual_mk (f : MonoidAlgebra ℤ Γ)
    (φ : Multiplicative (MonoidAlgebra ℤ Γ) →* Circle)
    (hφ : ∀ a ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)), φ (Multiplicative.ofAdd a) = 1)
    (a : MonoidAlgebra ℤ Γ) :
    mkAlgebraicPontryaginDual f φ hφ (DiscreteLeftQuotient.mk f a) =
      φ (Multiplicative.ofAdd a) := rfl

/-- Two characters in `AlgebraicPontryaginDual f` are equal if they agree on all group basis
elements `MonoidAlgebra.single s 1`. -/
theorem algebraicPontryaginDual_ext_single {f : MonoidAlgebra ℤ Γ}
    {χ₁ χ₂ : AlgebraicPontryaginDual f}
    (h : ∀ s : Γ, χ₁ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single s 1)) =
      χ₂ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single s 1))) : χ₁ = χ₂ := by
  ext q
  obtain ⟨a, rfl⟩ := DiscreteLeftQuotient.mk_surjective f q
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ iha ihb => simp [iha, ihb]
  | single s c =>
    have hsmul : MonoidAlgebra.single s c = c • MonoidAlgebra.single s (1 : ℤ) := by
      ext t; simp [MonoidAlgebra.coeff_single]
    rw [hsmul, DiscreteLeftQuotient.mk_zsmul, map_zpow, map_zpow, h s]

end AlgebraicCarriers

end Papers.arxiv_1509_09202
