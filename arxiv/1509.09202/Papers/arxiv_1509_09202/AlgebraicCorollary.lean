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

public import Papers.arxiv_1509_09202.AlgebraicActions
public import Papers.arxiv_1509_09202.DensityTheorem

import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Topology.Baire.Lemmas
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Periodic-Measure Density for Expansive Algebraic Group Actions

Consequences of periodic-measure density and algebraic group-action specification for expansive
principal algebraic actions of countable infinite discrete residually finite amenable groups,
formalizing Corollary 4.3 of Xiankun Ren, *"Periodic measures are dense in invariant measures for
residually finite amenable group actions with specification"* (`arXiv:1509.09202v2`), together with
counterexamples to the literal $\ell^\infty(\Gamma, \mathbb{R})$ wording and a joint non-vacuity
witness on the $3$-adic solenoid:

1. **Density of periodic measures and residuality of ergodic measures for algebraic actions**:
   combining `dense_periodic_and_residual_ergodic` (Theorem 1.1) with
   `hasGroupSpecification_algebraicSubshift` and `hasGroupSpecification_algebraicPontryaginDual`
   (Theorem 1.2) yields weak-$^*$ density of periodic-orbit probability measures and Baire
   residuality of ergodic probability measures for $(X_f, \alpha_f)$ whenever
   $f \in \mathbb{Z}\Gamma$ is invertible in $\ell^1(\Gamma, \mathbb{R})$
   (`dense_periodicInvariantProbMeasures_algebraicSubshift`,
   `closure_periodicProbMeasures_algebraicSubshift`,
   `dense_periodic_and_residual_ergodic_algebraicSubshift`,
   `dense_periodicInvariantProbMeasures_algebraicPontryaginDual`,
   `dense_periodic_and_residual_ergodic_algebraicPontryaginDual`).
2. **Disproof of the literal $\ell^\infty(\Gamma, \mathbb{R})$ wording in Corollary 4.3**:
   - Under the pointwise Banach-algebra multiplication on `lp (fun _ : Γ ↦ ℝ) ∞`, no element
     `f : MonoidAlgebra ℤ Γ` embeds as a unit when `Γ` is infinite
     (`not_isUnit_intGroupRingToLpInfty`).
   - Under two-sided $\mathbb{Z}\Gamma$-convolution against $\ell^\infty(\Gamma, \mathbb{R})$ (as
     well as `rightConvLpInfty`), on the countable infinite discrete residually finite amenable
     group `Multiplicative ℤ`, the element $f = 1 - s$ admits bounded two-sided convolution
     inverses in $\ell^\infty(\mathbb{Z}, \mathbb{R})$, yet the shift action on
     `AlgebraicSubshift f` is trivial, periodic measures fail to be weak-$^*$ dense, ergodic
     measures fail to be residual, and the specification property fails
     (`not_dense_periodic_of_lpInfty_conv_inverse_int`).
3. **Joint non-vacuity on the hyperbolic $3$-adic solenoid**: for
   $\Gamma = \mathrm{Multiplicative}\ \mathbb{Z}$ and $f = 3 - s \in \mathbb{Z}[\mathbb{Z}]$, all
   standing and local hypotheses of Theorem 1.1, Theorem 1.2, and Corollary 4.3 hold simultaneously
   on an infinite compact connected solenoid (`solenoid_joint_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_algebraicSubshift_of_hasFoelnerSets`
- `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_algebraicSubshift`
- `Papers.arxiv_1509_09202.closure_periodicProbMeasures_algebraicSubshift`
- `Papers.arxiv_1509_09202.ergodicInvariantProbMeasures_algebraicSubshift_mem_residual`
- `Papers.arxiv_1509_09202.dense_periodic_and_residual_ergodic_algebraicSubshift`
- `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_algebraicPontryaginDual`
- `Papers.arxiv_1509_09202.closure_periodicProbMeasures_algebraicPontryaginDual`
- `Papers.arxiv_1509_09202.ergodicInvariantProbMeasures_algebraicPontryaginDual_mem_residual`
- `Papers.arxiv_1509_09202.dense_periodic_and_residual_ergodic_algebraicPontryaginDual`
- `Papers.arxiv_1509_09202.intGroupRingToLpInfty`,
  `Papers.arxiv_1509_09202.not_isUnit_intGroupRingToLpInfty`
- `Papers.arxiv_1509_09202.countable_multiplicative_int`,
  `Papers.arxiv_1509_09202.residuallyFinite_multiplicative_int`,
  `Papers.arxiv_1509_09202.amenable_multiplicative_int`
- `Papers.arxiv_1509_09202.not_dense_periodic_of_lpInfty_conv_inverse_int`
- `Papers.arxiv_1509_09202.solenoidPoly`,
  `Papers.arxiv_1509_09202.solenoidRealLift`,
  `Papers.arxiv_1509_09202.infinite_algebraicSubshift_solenoidPoly`,
  `Papers.arxiv_1509_09202.infinite_algebraicPontryaginDual_solenoidPoly`,
  `Papers.arxiv_1509_09202.solenoid_joint_nonvacuity_witness`

## Source correspondence

Corresponds to `arXiv:1509.09202v2`, Section 4, Corollary 4.3 (lines 634–640), derived by combining
Theorem 1.1 and Theorem 1.2.

## Formalization notes

In `arXiv:1509.09202v2` Corollary 4.3 (line 638), $l^{\infty}(\Gamma, \mathbb{R})$ is a
typographical slip for $l^{1}(\Gamma, \mathbb{R})$ (matching Theorem 1.2, line 99, cited in line
634). Both `not_isUnit_intGroupRingToLpInfty` and `not_dense_periodic_of_lpInfty_conv_inverse_int`
establish that the literal $l^{\infty}(\Gamma, \mathbb{R})$ hypothesis cannot replace
$l^{1}(\Gamma, \mathbb{R})$; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1509_09202

open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

/-! ### 1. Periodic-measure density for expansive algebraic group actions -/

section AlgebraicDensity

/-- **Periodic-measure density and ergodic-measure residuality for `AlgebraicSubshift f`
(`HasFoelnerSets` form)**: for any infinite countable residually finite group `Γ` with Følner sets
and `f : MonoidAlgebra ℤ Γ` invertible in $\ell^1(\Gamma, \mathbb{R})$, periodic invariant
probability measures are weak-$^*$ dense and ergodic invariant probability measures are residual in
`InvariantProbMeasure Γ (AlgebraicSubshift f)`. -/
theorem dense_periodicInvariantProbMeasures_algebraicSubshift_of_hasFoelnerSets
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    (hF : TauCeti.HasFoelnerSets Γ) (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicSubshift f) ∈
        residual (InvariantProbMeasure Γ (AlgebraicSubshift f)) := by
  let _ : MetricSpace (AlgebraicSubshift f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
  have hd : Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) :=
    dense_periodicInvariantProbMeasures_of_hasFoelnerSets hF
      (hasGroupSpecification_algebraicSubshift f hf)
  exact ⟨hd, residual_of_dense_Gδ isGδ_ergodicInvariantProbMeasures
    (hd.mono (periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures Γ _))⟩

/-- **Weak-$^*$ density of periodic measures on `AlgebraicSubshift f`**: for any countable infinite
discrete residually finite amenable group `Γ` and `f : MonoidAlgebra ℤ Γ` invertible in
$\ell^1(\Gamma, \mathbb{R})$, periodic-orbit probability measures are weak-$^*$ dense in
`InvariantProbMeasure Γ (AlgebraicSubshift f)`. -/
theorem dense_periodicInvariantProbMeasures_algebraicSubshift
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) :=
  (dense_periodicInvariantProbMeasures_algebraicSubshift_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf).1

/-- Every $\Gamma$-invariant Borel probability measure on `AlgebraicSubshift f` lies in the
weak-$^*$ closure of `periodicProbMeasures Γ (AlgebraicSubshift f)`. -/
theorem invariantProbMeasures_subset_closure_periodicProbMeasures_algebraicSubshift
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    invariantProbMeasures Γ (AlgebraicSubshift f) ⊆
      closure (periodicProbMeasures Γ (AlgebraicSubshift f)) := by
  let _ : MetricSpace (AlgebraicSubshift f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
  exact invariantProbMeasures_subset_closure_periodicProbMeasures
    (hasGroupSpecification_algebraicSubshift f hf)

/-- For any countable infinite discrete residually finite amenable group `Γ` and
`f : MonoidAlgebra ℤ Γ` invertible in $\ell^1(\Gamma, \mathbb{R})$, the weak-$^*$ closure of
`periodicProbMeasures Γ (AlgebraicSubshift f)` inside `ProbabilityMeasure (AlgebraicSubshift f)`
equals `invariantProbMeasures Γ (AlgebraicSubshift f)`. -/
theorem closure_periodicProbMeasures_algebraicSubshift
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    closure (periodicProbMeasures Γ (AlgebraicSubshift f)) =
      invariantProbMeasures Γ (AlgebraicSubshift f) := by
  let _ : MetricSpace (AlgebraicSubshift f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
  exact closure_periodicProbMeasures_eq_invariantProbMeasures
    (hasGroupSpecification_algebraicSubshift f hf)

/-- For any countable infinite discrete residually finite amenable group `Γ` and
`f : MonoidAlgebra ℤ Γ` invertible in $\ell^1(\Gamma, \mathbb{R})$,
`ergodicInvariantProbMeasures Γ (AlgebraicSubshift f)` is residual in
`InvariantProbMeasure Γ (AlgebraicSubshift f)`. -/
theorem ergodicInvariantProbMeasures_algebraicSubshift_mem_residual
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    ergodicInvariantProbMeasures Γ (AlgebraicSubshift f) ∈
      residual (InvariantProbMeasure Γ (AlgebraicSubshift f)) :=
  (dense_periodicInvariantProbMeasures_algebraicSubshift_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf).2

/-- Combined weak-$^*$ periodic-measure density and ergodic-measure residuality for
`AlgebraicSubshift f`. -/
theorem dense_periodic_and_residual_ergodic_algebraicSubshift
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicSubshift f) ∈
        residual (InvariantProbMeasure Γ (AlgebraicSubshift f)) :=
  dense_periodicInvariantProbMeasures_algebraicSubshift_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf

/-- **Periodic-measure density and ergodic-measure residuality for `AlgebraicPontryaginDual f`
(`HasFoelnerSets` form)**. -/
theorem dense_periodicInvariantProbMeasures_algebraicPontryaginDual_of_hasFoelnerSets
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    (hF : TauCeti.HasFoelnerSets Γ) (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f))
    [MeasurableSpace (AlgebraicPontryaginDual f)] [BorelSpace (AlgebraicPontryaginDual f)] :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f)) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f) ∈
        residual (InvariantProbMeasure Γ (AlgebraicPontryaginDual f)) := by
  let _ : MetricSpace (AlgebraicPontryaginDual f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicPontryaginDual f)
  have hd : Dense (periodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f)) :=
    dense_periodicInvariantProbMeasures_of_hasFoelnerSets hF
      (hasGroupSpecification_algebraicPontryaginDual f hf)
  exact ⟨hd, residual_of_dense_Gδ isGδ_ergodicInvariantProbMeasures
    (hd.mono (periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures Γ _))⟩

/-- **Weak-$^*$ density of periodic measures on `AlgebraicPontryaginDual f`**: for any countable
infinite discrete residually finite amenable group `Γ` and `f : MonoidAlgebra ℤ Γ` invertible in
$\ell^1(\Gamma, \mathbb{R})$, periodic-orbit probability measures are weak-$^*$ dense in
`InvariantProbMeasure Γ (AlgebraicPontryaginDual f)`. -/
theorem dense_periodicInvariantProbMeasures_algebraicPontryaginDual
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f))
    [MeasurableSpace (AlgebraicPontryaginDual f)] [BorelSpace (AlgebraicPontryaginDual f)] :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f)) :=
  (dense_periodicInvariantProbMeasures_algebraicPontryaginDual_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf).1

/-- Weak-$^*$ closure characterization of invariant Borel probability measures on
`AlgebraicPontryaginDual f`. -/
theorem closure_periodicProbMeasures_algebraicPontryaginDual
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f))
    [MeasurableSpace (AlgebraicPontryaginDual f)] [BorelSpace (AlgebraicPontryaginDual f)] :
    closure (periodicProbMeasures Γ (AlgebraicPontryaginDual f)) =
      invariantProbMeasures Γ (AlgebraicPontryaginDual f) := by
  let _ : MetricSpace (AlgebraicPontryaginDual f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicPontryaginDual f)
  exact closure_periodicProbMeasures_eq_invariantProbMeasures
    (hasGroupSpecification_algebraicPontryaginDual f hf)

/-- Residuality of ergodic invariant Borel probability measures on `AlgebraicPontryaginDual f`. -/
theorem ergodicInvariantProbMeasures_algebraicPontryaginDual_mem_residual
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f))
    [MeasurableSpace (AlgebraicPontryaginDual f)] [BorelSpace (AlgebraicPontryaginDual f)] :
    ergodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f) ∈
      residual (InvariantProbMeasure Γ (AlgebraicPontryaginDual f)) :=
  (dense_periodicInvariantProbMeasures_algebraicPontryaginDual_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf).2

/-- Combined weak-$^*$ periodic-measure density and ergodic-measure residuality for
`AlgebraicPontryaginDual f`. -/
theorem dense_periodic_and_residual_ergodic_algebraicPontryaginDual
    {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f))
    [MeasurableSpace (AlgebraicPontryaginDual f)] [BorelSpace (AlgebraicPontryaginDual f)] :
    Dense (periodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f)) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicPontryaginDual f) ∈
        residual (InvariantProbMeasure Γ (AlgebraicPontryaginDual f)) :=
  dense_periodicInvariantProbMeasures_algebraicPontryaginDual_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets f hf

end AlgebraicDensity

/-! ### 2. Group properties of `Multiplicative ℤ` -/

section MultiplicativeIntInstances

/-- `Multiplicative ℤ` is countable. -/
theorem countable_multiplicative_int : Countable (Multiplicative ℤ) :=
  Multiplicative.toAdd.countable_iff.mpr inferInstance

/-- `Multiplicative ℤ` is residually finite. -/
theorem residuallyFinite_multiplicative_int : Group.ResiduallyFinite (Multiplicative ℤ) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  have hg_ne : g.toAdd ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  let n : ℕ := g.toAdd.natAbs + 1
  have hn_pos : Fact (0 < n) := ⟨Nat.succ_pos _⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Int.castAddHom (ZMod n) x.toAdd)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (Int.castAddHom (ZMod n) (x.toAdd + y.toAdd)) =
          Multiplicative.ofAdd (Int.castAddHom (ZMod n) x.toAdd + Int.castAddHom (ZMod n) y.toAdd)
        rw [map_add] }
  refine ⟨φ.ker, Subgroup.finiteIndex_ker φ, fun hmem ↦ ?_⟩
  have hcast : ((g.toAdd : ℤ) : ZMod n) = 0 :=
    Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hmem)
  have hdvd : (n : ℤ) ∣ g.toAdd := (ZMod.intCast_zmod_eq_zero_iff_dvd g.toAdd n).mp hcast
  have hle : n ≤ g.toAdd.natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hg_ne
  omega

/-- `Multiplicative ℤ` with the discrete topology is amenable. -/
theorem amenable_multiplicative_int : TauCeti.Amenable (Multiplicative ℤ) :=
  inferInstance

/-- Scoped countability instance on `Multiplicative ℤ` for Borel-product synthesis on
`AlgebraicSubshift f`. -/
scoped instance instCountableMultiplicativeInt : Countable (Multiplicative ℤ) :=
  countable_multiplicative_int

end MultiplicativeIntInstances

/-! ### 3. Counterexamples to the literal $\ell^\infty(\Gamma, \mathbb{R})$ wording -/

section LpInftyCounterexamples

/-- Coefficientwise inclusion of `MonoidAlgebra ℤ Γ` into the bounded-function Banach space
`lp (fun _ : Γ ↦ ℝ) ∞`. -/
def intGroupRingToLpInfty {Γ : Type*} (f : MonoidAlgebra ℤ Γ) :
    lp (fun _ : Γ ↦ ℝ) ∞ :=
  ⟨fun s ↦ (f.coeff s : ℝ), memℓp_infty ⟨∑ t ∈ f.coeff.support, |(f.coeff t : ℝ)|, by
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    by_cases hs : s ∈ f.coeff.support
    · exact Finset.single_le_sum (f := fun t ↦ |(f.coeff t : ℝ)|) (fun _ _ ↦ abs_nonneg _) hs
    · rw [Finsupp.notMem_support_iff.mp hs, Int.cast_zero, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩⟩

lemma intGroupRingToLpInfty_def {Γ : Type*} (f : MonoidAlgebra ℤ Γ) (s : Γ) :
    (intGroupRingToLpInfty f : Γ → ℝ) s = (f.coeff s : ℝ) := rfl

@[simp, grind =] lemma intGroupRingToLpInfty_apply {Γ : Type*} (f : MonoidAlgebra ℤ Γ)
    (s : Γ) : (intGroupRingToLpInfty f : Γ → ℝ) s = (f.coeff s : ℝ) := rfl

/-- **Vacuity under pointwise Banach-algebra multiplication on $\ell^\infty(\Gamma, \mathbb{R})$**:
for every infinite type `Γ` and every `f : MonoidAlgebra ℤ Γ`, `intGroupRingToLpInfty f` is not a
unit in `lp (fun _ : Γ ↦ ℝ) ∞` because `f` is finitely supported whereas `Γ` is infinite. -/
theorem not_isUnit_intGroupRingToLpInfty {Γ : Type*} [Infinite Γ]
    (f : MonoidAlgebra ℤ Γ) : ¬ IsUnit (intGroupRingToLpInfty f) := by
  rintro ⟨u, hu⟩
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset f.coeff.support
  have hmul : ((u * u⁻¹ : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ) s₀ =
      ((1 : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ) s₀ := by
    rw [Units.mul_inv]
  change (u.1 : Γ → ℝ) s₀ * ((u⁻¹).1 : Γ → ℝ) s₀ = 1 at hmul
  rw [hu, intGroupRingToLpInfty_apply, Finsupp.notMem_support_iff.mp hs₀, Int.cast_zero,
    zero_mul] at hmul
  exact zero_ne_one hmul

private lemma eq_const_of_sub_succ_eq_zero {α : Type*} [AddGroup α] (x : Multiplicative ℤ → α)
    (hstep : ∀ t : Multiplicative ℤ, x t - x (t * Multiplicative.ofAdd 1) = 0) :
    ∀ t : Multiplicative ℤ, x t = x 1 := by
  have hsucc : ∀ n : ℤ, x (Multiplicative.ofAdd (n + 1)) = x (Multiplicative.ofAdd n) := fun n ↦ by
    have h := sub_eq_zero.mp (hstep (Multiplicative.ofAdd n))
    rw [← ofAdd_add] at h
    exact h.symm
  have hnat : ∀ k : ℕ, x (Multiplicative.ofAdd (k : ℤ)) = x 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, hsucc (k : ℤ), ih]
  intro t
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg t.toAdd
  · calc x t = x (Multiplicative.ofAdd t.toAdd) := rfl
      _ = x (Multiplicative.ofAdd (k : ℤ)) := by rw [hk]
      _ = x 1 := hnat k
  · have hneg : ∀ m : ℕ, x (Multiplicative.ofAdd (-(m : ℤ))) = x 1 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hstep_neg := hsucc (-((m : ℕ) : ℤ) - 1)
        have heq_idx : (-((m : ℕ) : ℤ) - 1) + 1 = -((m : ℕ) : ℤ) := by ring
        have heq_succ : -(((m + 1 : ℕ) : ℤ)) = -((m : ℕ) : ℤ) - 1 := by push_cast; ring
        rw [heq_succ, ← hstep_neg, heq_idx, ih]
    calc x t = x (Multiplicative.ofAdd t.toAdd) := rfl
      _ = x (Multiplicative.ofAdd (-(k : ℤ))) := by rw [hk]
      _ = x 1 := hneg k

/-- **Failure of periodic-measure density under bounded convolution invertibility in
$\ell^\infty(\Gamma, \mathbb{R})$**: on the infinite countable discrete residually finite amenable
group `Multiplicative ℤ`, the group-ring element
$f = 1 - s \in \mathbb{Z}[\mathrm{Multiplicative}\ \mathbb{Z}]$ admits bounded two-sided convolution
inverses $g, h \in \ell^\infty(\mathrm{Multiplicative}\ \mathbb{Z}, \mathbb{R})$ satisfying both
$f * g = \delta_1 = g * f$ and $r_f h = \delta_1$, yet:
- `intGroupRingToLpOne f` is not invertible in $\ell^1(\mathbb{Z}, \mathbb{R})$,
- `periodicInvariantProbMeasures (Multiplicative ℤ) (AlgebraicSubshift f)` is not weak-$^*$ dense,
- `ergodicInvariantProbMeasures (Multiplicative ℤ) (AlgebraicSubshift f)` is not residual, and
- `(Multiplicative ℤ)` fails to satisfy `HasGroupSpecification` on `AlgebraicSubshift f` for every
  compatible metric. -/
theorem not_dense_periodic_of_lpInfty_conv_inverse_int :
    let Γ := Multiplicative ℤ
    let f : MonoidAlgebra ℤ Γ :=
      MonoidAlgebra.single 1 1 - MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    Infinite Γ ∧ Countable Γ ∧ DiscreteTopology Γ ∧ Group.ResiduallyFinite Γ ∧
      TauCeti.Amenable Γ ∧
      (∃ g : lp (fun _ : Γ ↦ ℝ) ∞,
        (∀ s : Γ, ∑ t ∈ f.coeff.support, (f.coeff t : ℝ) * g (t⁻¹ * s) =
          if s = 1 then 1 else 0) ∧
        (∀ s : Γ, ∑ t ∈ f.coeff.support, g (s * t⁻¹) * (f.coeff t : ℝ) =
          if s = 1 then 1 else 0)) ∧
      (∃ h : lp (fun _ : Γ ↦ ℝ) ∞,
        ∀ t : Γ, rightConvLpInfty (intGroupRingToLpOne f) h t = if t = 1 then 1 else 0) ∧
      ¬ IsUnit (intGroupRingToLpOne f) ∧
      ¬ Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicSubshift f) ∉
        residual (InvariantProbMeasure Γ (AlgebraicSubshift f)) ∧
      (∀ {ms : MetricSpace (AlgebraicSubshift f)},
        ms.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (AlgebraicSubshift f)) →
        ¬ @HasGroupSpecification Γ (AlgebraicSubshift f) _ ms.toPseudoMetricSpace _) := by
  intro Γ f
  let _ : Group.ResiduallyFinite Γ := residuallyFinite_multiplicative_int
  have hs1_ne : (Multiplicative.ofAdd (1 : ℤ)) ≠ (1 : Γ) := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  have hf_coeff : ∀ t : Γ, f.coeff t =
      (if t = 1 then (1 : ℤ) else 0) - if t = Multiplicative.ofAdd 1 then 1 else 0 := fun t ↦ by
    classical
    dsimp only [f]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  have hf_supp : f.coeff.support = {1, Multiplicative.ofAdd 1} := by
    ext t
    rw [Finsupp.mem_support_iff, hf_coeff t, Finset.mem_insert, Finset.mem_singleton]
    by_cases ht1 : t = 1
    · subst ht1; simp [hs1_ne.symm]
    · by_cases hts : t = Multiplicative.ofAdd 1
      · subst hts; simp [hs1_ne]
      · simp [ht1, hts]
  have hf_c1 : f.coeff 1 = 1 := by simp [hf_coeff, hs1_ne.symm]
  have hf_cs : f.coeff (Multiplicative.ofAdd 1) = -1 := by simp [hf_coeff, hs1_ne]
  let g_fun : Γ → ℝ := fun s ↦ if 0 ≤ Multiplicative.toAdd s then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  have hg_mem : Memℓp g_fun ∞ := memℓp_infty ⟨1 / 2, by
    rintro _ ⟨s, rfl⟩; dsimp [g_fun]; split_ifs <;> norm_num⟩
  let g : lp (fun _ : Γ ↦ ℝ) ∞ := ⟨g_fun, hg_mem⟩
  have hg_conv_left : ∀ s : Γ, ∑ t ∈ f.coeff.support, (f.coeff t : ℝ) * g (t⁻¹ * s) =
      if s = 1 then 1 else 0 := fun s ↦ by
    rw [hf_supp, Finset.sum_pair hs1_ne.symm, hf_c1, hf_cs]
    have hshift : Multiplicative.toAdd ((Multiplicative.ofAdd 1)⁻¹ * s) =
        Multiplicative.toAdd s - 1 := by
      change -(1 : ℤ) + Multiplicative.toAdd s = Multiplicative.toAdd s - 1; ring
    have hs0 : s = 1 ↔ Multiplicative.toAdd s = 0 :=
      ⟨fun hs ↦ by rw [hs]; rfl, fun hs ↦ Multiplicative.toAdd.injective hs⟩
    simp only [inv_one, one_mul, Int.cast_one, Int.cast_neg, neg_one_mul, hs0]
    change g_fun s + -g_fun ((Multiplicative.ofAdd 1)⁻¹ * s) = _
    dsimp only [g_fun]
    rw [hshift]
    split_ifs <;> norm_num
    all_goals omega
  have hg_conv_right : ∀ s : Γ, ∑ t ∈ f.coeff.support, g (s * t⁻¹) * (f.coeff t : ℝ) =
      if s = 1 then 1 else 0 := fun s ↦ by
    rw [← hg_conv_left s]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm s t⁻¹, mul_comm]
  let h_fun : Γ → ℝ := fun s ↦ if Multiplicative.toAdd s ≤ 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  have hh_mem : Memℓp h_fun ∞ := memℓp_infty ⟨1 / 2, by
    rintro _ ⟨s, rfl⟩; dsimp [h_fun]; split_ifs <;> norm_num⟩
  let h : lp (fun _ : Γ ↦ ℝ) ∞ := ⟨h_fun, hh_mem⟩
  have hh_conv : ∀ t : Γ, rightConvLpInfty (intGroupRingToLpOne f) h t =
      if t = 1 then 1 else 0 := fun t ↦ by
    rw [rightConvLpInfty_intGroupRingToLpOne_apply, hf_supp, Finset.sum_pair hs1_ne.symm,
      hf_c1, hf_cs]
    have hshift : Multiplicative.toAdd (t * Multiplicative.ofAdd 1) =
        Multiplicative.toAdd t + 1 := rfl
    have ht0 : t = 1 ↔ Multiplicative.toAdd t = 0 :=
      ⟨fun ht ↦ by rw [ht]; rfl, fun ht ↦ Multiplicative.toAdd.injective ht⟩
    simp only [mul_one, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, ht0]
    change h_fun t + -h_fun (t * Multiplicative.ofAdd 1) = _
    dsimp only [h_fun]
    rw [hshift]
    split_ifs <;> norm_num
    all_goals omega
  have hconst : ∀ (x : AlgebraicSubshift f) (t : Γ), x.1 t = x.1 1 := fun x t ↦ by
    refine eq_const_of_sub_succ_eq_zero x.1 (fun q ↦ ?_) t
    have hx0 : torusRightGroupRingHom f x.1 q = 0 := by
      rw [mem_algebraicSubshift_iff.mp x.2]; rfl
    rw [torusRightGroupRingHom_apply, hf_supp, Finset.sum_pair hs1_ne.symm, hf_c1, hf_cs,
      mul_one, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at hx0
    exact hx0
  have hsmul_id : ∀ (s : Γ) (x : AlgebraicSubshift f), s • x = x := fun s x ↦ by
    ext t
    rw [coe_smul_algebraicSubshift_apply, hconst x (s⁻¹ * t), hconst x t]
  let c_half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hc_ne : c_half ≠ 0 := by
    intro hc0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc0
    rw [zsmul_one] at hn
    have hcast : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 2 * n = 1 := Int.cast_injective hcast
    omega
  have ha_pos : 0 < ‖c_half‖ := norm_pos_iff.mpr hc_ne
  let a : ℝ := ‖c_half‖
  let x_half : AlgebraicSubshift f := ⟨fun _ ↦ c_half, by
    rw [mem_algebraicSubshift_iff]
    ext t
    rw [torusRightGroupRingHom_apply, hf_supp, Finset.sum_pair hs1_ne.symm, hf_c1, hf_cs,
      one_zsmul, neg_one_zsmul, add_neg_cancel, Pi.zero_apply]⟩
  have hx_half_ne : (0 : AlgebraicSubshift f) ≠ x_half := fun heq ↦
    hc_ne (congrArg (fun x : AlgebraicSubshift f ↦ x.1 1) heq).symm
  let _ : MetricSpace (AlgebraicSubshift f) :=
    TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
  let normAt1 : C(AlgebraicSubshift f, ℝ) :=
    ⟨fun x ↦ ‖x.1 1‖, continuous_norm.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
  let ψ₀ : C(AlgebraicSubshift f, ℝ) :=
    ⟨fun x ↦ max 0 (a / 2 - normAt1 x),
      continuous_const.max (continuous_const.sub normAt1.continuous)⟩
  let ψ₁ : C(AlgebraicSubshift f, ℝ) :=
    ⟨fun x ↦ max 0 (normAt1 x - a / 2),
      continuous_const.max (normAt1.continuous.sub continuous_const)⟩
  let prodFn : InvariantProbMeasure Γ (AlgebraicSubshift f) → ℝ := fun μ ↦
    (∫ x, ψ₀ x ∂(μ.1 : Measure (AlgebraicSubshift f))) *
      (∫ x, ψ₁ x ∂(μ.1 : Measure (AlgebraicSubshift f)))
  have hprod_cont : Continuous prodFn :=
    ((ProbabilityMeasure.continuous_integral_continuousMap ψ₀).comp continuous_subtype_val).mul
      ((ProbabilityMeasure.continuous_integral_continuousMap ψ₁).comp continuous_subtype_val)
  let O_pos : Set (InvariantProbMeasure Γ (AlgebraicSubshift f)) := {μ | 0 < prodFn μ}
  have hO_open : IsOpen O_pos := isOpen_lt continuous_const hprod_cont
  let m_mix : Measure (AlgebraicSubshift f) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac x_half
  have hm_prob : IsProbabilityMeasure m_mix := by
    refine ⟨?_⟩
    simp only [m_mix, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ_mix : InvariantProbMeasure Γ (AlgebraicSubshift f) :=
    ⟨⟨m_mix, hm_prob⟩, mem_invariantProbMeasures_iff.mpr
      ⟨fun s U _ ↦ by
        have hpre : (s • · : AlgebraicSubshift f → AlgebraicSubshift f) ⁻¹' U = U := by
          ext x; simp [hsmul_id s x]
        rw [hpre]⟩⟩
  have hmix_int : ∀ ξ : C(AlgebraicSubshift f, ℝ),
      ∫ x, ξ x ∂(μ_mix.1 : Measure (AlgebraicSubshift f)) =
        (1 / 2 : ℝ) * ξ 0 + (1 / 2 : ℝ) * ξ x_half := fun ξ ↦ by
    have h1 : Integrable (fun x ↦ ξ x)
        (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : AlgebraicSubshift f)) :=
      (integrable_dirac' ξ.continuous.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x ↦ ξ x) (ENNReal.ofReal (1 / 2) • Measure.dirac x_half) :=
      (integrable_dirac' ξ.continuous.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top
    change ∫ x, ξ x ∂m_mix = _
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul,
      integral_dirac' _ _ ξ.continuous.stronglyMeasurable,
      integral_dirac' _ _ ξ.continuous.stronglyMeasurable]
  have hO_ne : O_pos.Nonempty := by
    refine ⟨μ_mix, ?_⟩
    change 0 < (∫ x, ψ₀ x ∂(μ_mix.1 : Measure _)) * (∫ x, ψ₁ x ∂(μ_mix.1 : Measure _))
    rw [hmix_int ψ₀, hmix_int ψ₁]
    have hψ₀_0 : ψ₀ 0 = a / 2 := by
      change max 0 (a / 2 - ‖(0 : AddCircle (1 : ℝ))‖) = a / 2
      rw [norm_zero, sub_zero, max_eq_right (by positivity)]
    have hψ₀_h : ψ₀ x_half = 0 := by
      change max 0 (a / 2 - a) = 0
      exact max_eq_left (by linarith)
    have hψ₁_0 : ψ₁ 0 = 0 := by
      change max 0 (‖(0 : AddCircle (1 : ℝ))‖ - a / 2) = 0
      rw [norm_zero]; exact max_eq_left (by linarith)
    have hψ₁_h : ψ₁ x_half = a / 2 := by
      change max 0 (a - a / 2) = a / 2
      rw [show a - a / 2 = a / 2 by ring, max_eq_right (by positivity)]
    rw [hψ₀_0, hψ₀_h, hψ₁_0, hψ₁_h]
    nlinarith
  have hprod_zero_erg : ∀ μ ∈ ergodicInvariantProbMeasures Γ (AlgebraicSubshift f),
      prodFn μ = 0 := fun μ hμ ↦ by
    have herg : ErgodicSMul Γ (AlgebraicSubshift f) (μ.1 : Measure _) :=
      mem_ergodicInvariantProbMeasures_iff.mp hμ
    let S : Set (AlgebraicSubshift f) := {x | normAt1 x ≤ a / 2}
    have hS_meas : MeasurableSet S :=
      (isClosed_le normAt1.continuous continuous_const).measurableSet
    have hS_inv : ∀ s : Γ, (s • ·) ⁻¹' S =ᵐ[(μ.1 : Measure _)] S := fun s ↦ by
      have heq : (s • ·) ⁻¹' S = S := by ext x; simp [hsmul_id s x]
      rw [heq]
    rcases eventuallyEmptyOrUniv_iff.mp
        (herg.aeconst_of_forall_preimage_smul_ae_eq hS_meas hS_inv) with h_in | h_out
    · have hψ₁_ae : (fun x ↦ ψ₁ x) =ᵐ[(μ.1 : Measure _)] 0 := by
        filter_upwards [h_in] with x hx
        exact max_eq_left (sub_nonpos.mpr hx)
      have hint₁ : ∫ x, ψ₁ x ∂(μ.1 : Measure _) = 0 := by
        rw [integral_congr_ae hψ₁_ae, Pi.zero_def, integral_zero]
      dsimp only [prodFn]; rw [hint₁, mul_zero]
    · have hψ₀_ae : (fun x ↦ ψ₀ x) =ᵐ[(μ.1 : Measure _)] 0 := by
        filter_upwards [h_out] with x hx
        exact max_eq_left (sub_nonpos.mpr (le_of_not_ge hx))
      have hint₀ : ∫ x, ψ₀ x ∂(μ.1 : Measure _) = 0 := by
        rw [integral_congr_ae hψ₀_ae, Pi.zero_def, integral_zero]
      dsimp only [prodFn]; rw [hint₀, zero_mul]
  have hnot_dense_erg : ¬ Dense (ergodicInvariantProbMeasures Γ (AlgebraicSubshift f)) :=
    fun hd ↦ by
      obtain ⟨μ, hμO, hμE⟩ := hd.inter_open_nonempty O_pos hO_open hO_ne
      have hlt : 0 < prodFn μ := hμO
      rw [hprod_zero_erg μ hμE] at hlt
      exact lt_irrefl 0 hlt
  have hnot_dense_per : ¬ Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift f)) :=
    fun hd ↦ hnot_dense_erg
      (hd.mono (periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures Γ _))
  have hnot_res : ergodicInvariantProbMeasures Γ (AlgebraicSubshift f) ∉
      residual (InvariantProbMeasure Γ (AlgebraicSubshift f)) :=
    fun hres ↦ hnot_dense_erg (dense_of_mem_residual hres)
  have hnot_unit : ¬ IsUnit (intGroupRingToLpOne f) :=
    fun hu ↦ hnot_dense_per (dense_periodicInvariantProbMeasures_algebraicSubshift f hu)
  have hnot_spec : ∀ {ms' : MetricSpace (AlgebraicSubshift f)},
      ms'.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (AlgebraicSubshift f)) →
      ¬ @HasGroupSpecification Γ (AlgebraicSubshift f) _ ms'.toPseudoMetricSpace _ := by
    intro ms' _ hspec
    classical
    let d₀ : ℝ := @dist _ ms'.toDist 0 x_half
    have hd₀_pos : 0 < d₀ := (@dist_pos _ ms' 0 x_half).mpr hx_half_ne
    obtain ⟨F, _, hF⟩ :=
      (@hasGroupSpecification_iff Γ (AlgebraicSubshift f) _ ms'.toPseudoMetricSpace _).mp
        hspec (d₀ / 3) (by positivity)
    obtain ⟨s₁, hs₁⟩ := Infinite.exists_notMem_finset (F ∪ F⁻¹)
    let F_sub : Fin 2 → Finset Γ := fun i ↦ if i = 0 then {1} else {s₁}
    let pts : Fin 2 → AlgebraicSubshift f := fun i ↦ if i = 0 then 0 else x_half
    have hdisj1 : Pairwise fun i j : Fin 2 ↦
        Disjoint ((F : Set Γ) * (F_sub i : Set Γ)) (F_sub j : Set Γ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine Set.disjoint_left.mpr fun z hz hz₁ ↦ hs₁ ?_
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        have hv1 : v = 1 := by simpa [F_sub] using hv
        have hz_eq : u * v = s₁ := by simpa [F_sub] using hz₁
        rw [hv1, mul_one] at hz_eq
        rw [← hz_eq]
        exact Finset.mem_union_left _ hu
      · refine Set.disjoint_left.mpr fun z hz hz₁ ↦ hs₁ ?_
        obtain ⟨u, hu, v, hv, hmul_eq⟩ := hz
        have hv_eq : v = s₁ := by simpa [F_sub] using hv
        have hz_eq : z = 1 := by simpa [F_sub] using hz₁
        rw [hv_eq, hz_eq] at hmul_eq
        rw [eq_inv_of_mul_eq_one_right hmul_eq]
        exact Finset.mem_union_right _ (Finset.inv_mem_inv hu)
      · exact absurd rfl hij
    have hdisj2 : ∀ i j : Fin 2,
        Disjoint ((F : Set Γ) * (F_sub i : Set Γ))
          ((F_sub j : Set Γ) * (((⊥ : Subgroup Γ) : Set Γ) \ {1})) := fun _ _ ↦ by simp
    obtain ⟨y, hy_shad, _⟩ := hF 2 (by omega) F_sub ⊥ hdisj1 hdisj2 pts
    have hy0 : @dist _ ms'.toDist 0 y ≤ d₀ / 3 := by
      have h0 := hy_shad 0 1 (by simp [F_sub])
      simpa only [pts, ↓reduceIte, one_smul] using h0
    have hy1 : @dist _ ms'.toDist x_half y ≤ d₀ / 3 := by
      have h1 := hy_shad 1 s₁ (by simp [F_sub])
      rw [hsmul_id s₁, hsmul_id s₁] at h1
      simpa only [pts, one_ne_zero, ↓reduceIte] using h1
    have htri : d₀ ≤ @dist _ ms'.toDist 0 y + @dist _ ms'.toDist y x_half :=
      @dist_triangle _ ms'.toPseudoMetricSpace 0 y x_half
    have hsymm : @dist _ ms'.toDist y x_half = @dist _ ms'.toDist x_half y :=
      @dist_comm _ ms'.toPseudoMetricSpace y x_half
    linarith
  exact ⟨inferInstance, countable_multiplicative_int, inferInstance,
    residuallyFinite_multiplicative_int, amenable_multiplicative_int,
    ⟨g, hg_conv_left, hg_conv_right⟩, ⟨h, hh_conv⟩, hnot_unit, hnot_dense_per, hnot_res, hnot_spec⟩

end LpInftyCounterexamples

/-! ### 4. Joint non-vacuity witness on the hyperbolic $3$-adic solenoid -/

section SolenoidJointNonVacuity

/-- The hyperbolic solenoid polynomial
$f = 3 - s \in \mathbb{Z}[\mathrm{Multiplicative}\ \mathbb{Z}]$. -/
noncomputable def solenoidPoly : MonoidAlgebra ℤ (Multiplicative ℤ) :=
  MonoidAlgebra.single 1 3 - MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

lemma solenoidPoly_def :
    solenoidPoly =
      MonoidAlgebra.single (1 : Multiplicative ℤ) (3 : ℤ) -
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) := rfl

/-- Continuous embedding of $\mathbb{R}$ into the $3$-adic solenoid `AlgebraicSubshift solenoidPoly`
via $r \mapsto (t \mapsto 3^{t} r \bmod 1)$. -/
noncomputable def solenoidRealLift (r : ℝ) : AlgebraicSubshift solenoidPoly :=
  ⟨fun t ↦ (((3 : ℝ) ^ t.toAdd * r) : AddCircle (1 : ℝ)), by
    rw [mem_algebraicSubshift_iff]
    ext t
    have hpoly : solenoidPoly =
        MonoidAlgebra.single 1 3 + MonoidAlgebra.single (Multiplicative.ofAdd 1) (-1) := by
      ext u; simp [solenoidPoly_def, sub_eq_add_neg, MonoidAlgebra.coeff_single]
    rw [hpoly, torusRightGroupRingHom_add, Pi.add_apply, torusRightGroupRingHom_single,
      torusRightGroupRingHom_single, mul_one, Pi.zero_apply]
    have hshift : (t * Multiplicative.ofAdd 1).toAdd = t.toAdd + 1 := rfl
    rw [hshift, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    let q : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    change (3 : ℤ) • q ((3 : ℝ) ^ t.toAdd * r) + (-1 : ℤ) • q ((3 : ℝ) ^ t.toAdd * 3 * r) = 0
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    have hzero :
        (3 : ℤ) • ((3 : ℝ) ^ t.toAdd * r) + (-1 : ℤ) • ((3 : ℝ) ^ t.toAdd * 3 * r) = 0 := by
      simp [zsmul_eq_mul]; ring
    rw [hzero, map_zero]⟩

@[simp, grind =] lemma coe_solenoidRealLift_one (r : ℝ) :
    (solenoidRealLift r).1 1 = (r : AddCircle (1 : ℝ)) := by
  change (((3 : ℝ) ^ (0 : ℤ) * r) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
  rw [zpow_zero, one_mul]

/-- The $3$-adic solenoid `AlgebraicSubshift solenoidPoly` is infinite. -/
theorem infinite_algebraicSubshift_solenoidPoly : Infinite (AlgebraicSubshift solenoidPoly) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine Infinite.of_injective (fun n : ℕ ↦ solenoidRealLift (1 / ((n : ℝ) + 2))) fun m n hmn ↦ ?_
  have h1 : (solenoidRealLift (1 / ((m : ℝ) + 2))).1 1 =
      (solenoidRealLift (1 / ((n : ℝ) + 2))).1 1 := congrArg (fun x ↦ x.1 1) hmn
  rw [coe_solenoidRealLift_one, coe_solenoidRealLift_one] at h1
  have hm_mem : (1 / ((m : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add]; exact div_lt_one (by positivity) |>.mpr (by linarith)⟩
  have hn_mem : (1 / ((n : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add]; exact div_lt_one (by positivity) |>.mpr (by linarith)⟩
  have hreal : (1 / ((m : ℝ) + 2)) = (1 / ((n : ℝ) + 2)) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hm_mem hn_mem).mp h1
  have hinv := congrArg Inv.inv hreal
  simp only [one_div, inv_inv] at hinv
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

/-- The Pontryagin dual carrier `AlgebraicPontryaginDual solenoidPoly` of the $3$-adic solenoid is
infinite. -/
theorem infinite_algebraicPontryaginDual_solenoidPoly :
    Infinite (AlgebraicPontryaginDual solenoidPoly) :=
  have := infinite_algebraicSubshift_solenoidPoly
  Infinite.of_injective (algebraicPontryaginDualHomeomorph solenoidPoly).symm
    (algebraicPontryaginDualHomeomorph solenoidPoly).symm.injective

/-- **Joint intended-domain non-vacuity witness**: on the countable infinite discrete residually
finite amenable group $\Gamma = \mathrm{Multiplicative}\ \mathbb{Z}$ and the hyperbolic solenoid
element $f = 3 - s \in \mathbb{Z}[\Gamma]$, $\ell^1$-invertibility, infiniteness of $X_f$,
expansiveness, specification, weak-$^*$ periodic-measure density, and ergodic-measure residuality
all hold simultaneously on $(X_f, \alpha_f)$. -/
theorem solenoid_joint_nonvacuity_witness :
    let Γ := Multiplicative ℤ
    Infinite Γ ∧ Countable Γ ∧ DiscreteTopology Γ ∧ Group.ResiduallyFinite Γ ∧
      TauCeti.Amenable Γ ∧
      IsUnit (intGroupRingToLpOne solenoidPoly) ∧
      Infinite (AlgebraicSubshift solenoidPoly) ∧
      Infinite (AlgebraicPontryaginDual solenoidPoly) ∧
      (∀ {ms : MetricSpace (AlgebraicSubshift solenoidPoly)},
        ms.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (AlgebraicSubshift solenoidPoly)) →
        @IsExpansiveAction Γ (AlgebraicSubshift solenoidPoly) ms.toPseudoMetricSpace _ ∧
          @HasGroupSpecification Γ (AlgebraicSubshift solenoidPoly) _ ms.toPseudoMetricSpace _) ∧
      Dense (periodicInvariantProbMeasures Γ (AlgebraicSubshift solenoidPoly)) ∧
      closure (periodicProbMeasures Γ (AlgebraicSubshift solenoidPoly)) =
        invariantProbMeasures Γ (AlgebraicSubshift solenoidPoly) ∧
      ergodicInvariantProbMeasures Γ (AlgebraicSubshift solenoidPoly) ∈
        residual (InvariantProbMeasure Γ (AlgebraicSubshift solenoidPoly)) := by
  intro Γ
  let _ : Group.ResiduallyFinite Γ := residuallyFinite_multiplicative_int
  have hf_unit : IsUnit (intGroupRingToLpOne solenoidPoly) := hasGroupSpecification_solenoid_int.1
  exact ⟨inferInstance, countable_multiplicative_int, inferInstance,
    residuallyFinite_multiplicative_int, amenable_multiplicative_int, hf_unit,
    infinite_algebraicSubshift_solenoidPoly, infinite_algebraicPontryaginDual_solenoidPoly,
    fun htop ↦ ⟨isExpansiveAction_algebraicSubshift_of_compatible_metric solenoidPoly hf_unit htop,
      hasGroupSpecification_algebraicSubshift_of_compatible_metric solenoidPoly hf_unit htop⟩,
    dense_periodicInvariantProbMeasures_algebraicSubshift solenoidPoly hf_unit,
    closure_periodicProbMeasures_algebraicSubshift solenoidPoly hf_unit,
    ergodicInvariantProbMeasures_algebraicSubshift_mem_residual solenoidPoly hf_unit⟩

end SolenoidJointNonVacuity

end Papers.arxiv_1509_09202
