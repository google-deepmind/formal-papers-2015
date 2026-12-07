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

public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_1509_09202.Defs
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import PaperLib.GroupTheory.Amenable.Monotileable
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Density of Periodic Measures and Residuality of Ergodic Measures

Weak-$^*$ density of periodic-orbit probability measures and Baire residuality of ergodic invariant
probability measures for actions of infinite countable residually finite amenable groups with the
specification property, formalizing Section 3 and the first main theorem of Xiankun Ren,
*"Periodic measures are dense in invariant measures for residually finite amenable group actions
with specification"* (`arXiv:1509.09202v2`):

1. **Specification separation on fundamental domains**: shrunk tiles inside a right-coset
   fundamental domain `Q` of a normal subgroup `H ◁ G` automatically satisfy the nontrivial-coset
   separation hypothesis `Disjoint (F * E i) (E j * (H \ {1}))`
   (`disjoint_specification_tiles_of_fundamentalDomain`).
2. **Choquet extreme-point $G_\delta$ property and $G_\delta$ ergodicity**: the extreme points of a
   metrizable compact convex subset of a real topological vector space form a $G_\delta$ subset
   (`isGδ_extremePoints_of_isCompact_convex`), implying via the weak-$^*$ embedding into
   `WeakDual ℝ C(X, ℝ)` and the Lévy–Prokhorov metrizability of `ProbabilityMeasure X` that
   `ergodicInvariantProbMeasures G X` is a $G_\delta$ subset of `InvariantProbMeasure G X`
   (`isGδ_ergodicInvariantProbMeasures`).
3. **Weak-$^*$ density of periodic measures and residuality of ergodic measures**: combining
   Krein–Milman ergodic decomposition, $L^2$ mean ergodic Følner averaging, Weiss's finite-quotient
   Følner transversal refinement for infinite residually finite groups, and the group-action
   specification property proves that `periodicInvariantProbMeasures G X` is dense in
   `InvariantProbMeasure G X` (`dense_periodicInvariantProbMeasures_of_hasFoelnerSets`,
   `dense_periodicInvariantProbMeasures`, `closure_periodicProbMeasures_eq_invariantProbMeasures`)
   and `ergodicInvariantProbMeasures G X` is residual in `InvariantProbMeasure G X`
   (`ergodicInvariantProbMeasures_mem_residual`, `dense_periodic_and_residual_ergodic`).
4. **Sharpness of the standing `[Infinite G]` assumption**: finite-group specification holds
   whenever `G` fixes a point (`hasGroupSpecification_iff_of_finite`,
   `hasGroupSpecification_of_finite`, `hasGroupSpecification_of_subsingleton`), whereas for the
   trivial group `PUnit` acting on `[0, 1]`, periodic measures fail to be dense and ergodic
   measures fail to be residual (`not_dense_periodic_and_not_residual_ergodic_punit_unitInterval`).

## Main declarations

- `Papers.arxiv_1509_09202.disjoint_specification_tiles_of_fundamentalDomain`
- `Papers.arxiv_1509_09202.isGδ_extremePoints_of_isCompact_convex`
- `Papers.arxiv_1509_09202.isGδ_ergodicInvariantProbMeasures`
- `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_of_hasFoelnerSets`
- `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures`
- `Papers.arxiv_1509_09202.invariantProbMeasures_subset_closure_periodicProbMeasures`
- `Papers.arxiv_1509_09202.closure_periodicProbMeasures_eq_invariantProbMeasures`
- `Papers.arxiv_1509_09202.ergodicInvariantProbMeasures_mem_residual`
- `Papers.arxiv_1509_09202.dense_periodic_and_residual_ergodic`
- `Papers.arxiv_1509_09202.hasGroupSpecification_iff_of_finite`
- `Papers.arxiv_1509_09202.hasGroupSpecification_of_finite`
- `Papers.arxiv_1509_09202.hasGroupSpecification_of_subsingleton`
- `Papers.arxiv_1509_09202.instContinuousConstSMulPUnit`,
  `Papers.arxiv_1509_09202.instMeasurableConstSMulPUnit`
- `Papers.arxiv_1509_09202.not_dense_periodic_and_not_residual_ergodic_punit_unitInterval`

## Source correspondence

Corresponds to `arXiv:1509.09202v2`:
- Section 1, Theorem 1.1: `dense_periodicInvariantProbMeasures_of_hasFoelnerSets`,
  `dense_periodicInvariantProbMeasures`,
  `invariantProbMeasures_subset_closure_periodicProbMeasures`,
  `closure_periodicProbMeasures_eq_invariantProbMeasures`,
  `ergodicInvariantProbMeasures_mem_residual`, `dense_periodic_and_residual_ergodic`, and the
  standing `[Infinite G]` sharpness witnesses `hasGroupSpecification_iff_of_finite`,
  `hasGroupSpecification_of_finite`, `hasGroupSpecification_of_subsingleton`,
  `not_dense_periodic_and_not_residual_ergodic_punit_unitInterval`.
- Section 3, Eqs. (4)–(5):
  `disjoint_specification_tiles_of_fundamentalDomain`.
- Section 3, Eqs. (6)–(8):
  `dense_periodicInvariantProbMeasures_of_hasFoelnerSets`.
- Section 3, Choquet extreme-point $G_\delta$ claim:
  `isGδ_extremePoints_of_isCompact_convex`, `isGδ_ergodicInvariantProbMeasures`.

## Formalization notes

The paper's standing assumption that $G$ is infinite (Section 1, line 84) is made explicit as
`[Infinite G]` in Theorem 1.1; see `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1509_09202

open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace symmDiff
  Topology

/-! ### 1. Specification separation on fundamental domains -/

section SpecificationSeparation

/-- If `Q` is a right-coset fundamental domain of a normal subgroup `H ◁ G` and a finite family of
subsets `E : Fin m → Finset G` satisfies `F * E i ⊆ Q` and `E i ⊆ Q` for all `i`, then every
thickened tile `F * E i` is disjoint from every nontrivial coset translate `E j * (H \ {1})`. -/
theorem disjoint_specification_tiles_of_fundamentalDomain {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {Q F : Finset G} (hQ : IsRightCosetFundamentalDomain H Q) {m : ℕ}
    {E : Fin m → Finset G} (hFE : ∀ i, ((F : Set G) * (E i : Set G)) ⊆ (Q : Set G))
    (hE : ∀ i, (E i : Set G) ⊆ (Q : Set G)) :
    ∀ i j : Fin m, Disjoint ((F : Set G) * (E i : Set G))
      ((E j : Set G) * ((H : Set G) \ {1})) := fun i j ↦
  (disjoint_mul_sdiff_one_of_isRightCosetFundamentalDomain hQ).mono (hFE i)
    (Set.mul_subset_mul_right (hE j))

end SpecificationSeparation

/-! ### 2. Choquet extreme-point $G_\delta$ property and $G_\delta$ ergodicity -/

section ExtremePointsGDelta

/-- **Choquet's extreme-point $G_\delta$ theorem**: for any compact, convex, metrizable subset `K`
of a real topological vector space `E`, the extreme points `{x : K | (x : E) ∈ K.extremePoints ℝ}`
form a $G_\delta$ subset of `K`. -/
theorem isGδ_extremePoints_of_isCompact_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E}
    [TopologicalSpace.MetrizableSpace K] (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    IsGδ {x : K | (x : E) ∈ K.extremePoints ℝ} := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let mid : K × K → K := fun p ↦
    ⟨(1 / 2 : ℝ) • (p.1 : E) + (1 / 2 : ℝ) • (p.2 : E),
      hK_conv p.1.2 p.2.2 (by norm_num) (by norm_num) (by norm_num)⟩
  have hmid_cont : Continuous mid :=
    ((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).add
      (continuous_const.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let D : ℕ → Set (K × K) := fun n ↦ {p : K × K | (1 / ((n : ℝ) + 1)) ≤ dist p.1 p.2}
  let K_mid : ℕ → Set K := fun n ↦ mid '' D n
  have hK_mid_closed : ∀ n : ℕ, IsClosed (K_mid n) := fun n ↦ by
    have hD_closed : IsClosed (D n) := isClosed_le continuous_const continuous_dist
    exact (hD_closed.isCompact.image hmid_cont).isClosed
  have heq : {x : K | (x : E) ∈ K.extremePoints ℝ} = ⋂ n : ℕ, (K_mid n)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro hx n ⟨p, hpD, rfl⟩
      have hpos : 0 < dist p.1 p.2 := lt_of_lt_of_le (by positivity) hpD
      have hp_ne : (p.1 : E) ≠ (p.2 : E) := fun h ↦ (dist_pos.mp hpos) (Subtype.ext h)
      have hseg : (mid p : E) ∈ openSegment ℝ (p.1 : E) (p.2 : E) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_extremePoints.mp hx).2 (p.1 : E) p.1.2 (p.2 : E) p.2.2 hseg
      exact hp_ne (h1.trans h2.symm)
    · intro hx
      rw [mem_extremePoints_iff_left]
      refine ⟨x.2, fun y₀ hy₀ z₀ hz₀ hseg ↦ ?_⟩
      by_contra hyx
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hyz_ne : y₀ ≠ z₀ := fun h ↦ hyx <| by
        subst h
        calc y₀ = (1 : ℝ) • y₀ := (one_smul ℝ y₀).symm
          _ = (a + b) • y₀ := by rw [hab]
          _ = a • y₀ + b • y₀ := add_smul a b y₀
          _ = (x : E) := hcomb
      let η : ℝ := min a b
      have hη : 0 < η := lt_min ha hb
      let y : E := (a + η) • y₀ + (b - η) • z₀
      let z : E := (a - η) • y₀ + (b + η) • z₀
      have hyK : y ∈ K :=
        hK_conv hy₀ hz₀ (by linarith) (by linarith [min_le_right a b]) (by linarith)
      have hzK : z ∈ K :=
        hK_conv hy₀ hz₀ (by linarith [min_le_left a b]) (by linarith) (by linarith)
      let py : K := ⟨y, hyK⟩
      let pz : K := ⟨z, hzK⟩
      have hpy_ne : py ≠ pz := fun h ↦ hyz_ne <| by
        have hval : y = z := congrArg Subtype.val h
        have hdiff : y - z = (2 * η) • (y₀ - z₀) := by
          dsimp [y, z]; module
        have hzero : (2 * η) • (y₀ - z₀) = 0 := by rw [← hdiff, hval, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by positivity))
      have hd_pos : 0 < dist py pz := dist_pos.mpr hpy_ne
      obtain ⟨n, hn⟩ := exists_nat_gt (dist py pz)⁻¹
      have hn_le : 1 / ((n : ℝ) + 1) ≤ dist py pz := by
        rw [one_div]
        exact (inv_le_comm₀ (by positivity) hd_pos).mpr (by linarith)
      have hmid_eq : mid (py, pz) = x := Subtype.ext <| by
        change (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = (x : E)
        calc (1 / 2 : ℝ) • ((a + η) • y₀ + (b - η) • z₀) +
              (1 / 2 : ℝ) • ((a - η) • y₀ + (b + η) • z₀)
            = a • y₀ + b • z₀ := by module
          _ = (x : E) := hcomb
      exact hx n ⟨(py, pz), hn_le, hmid_eq⟩
  rw [heq]
  exact .iInter fun n ↦ (hK_mid_closed n).isOpen_compl.isGδ

private noncomputable def toWeak {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : C(X, ℝ) ↦ ∫ x, f x ∂(ν : Measure X)
      map_add' := fun f g ↦ integral_add
        ((BoundedContinuousFunction.mkOfCompact f).integrable (ν : Measure X))
        ((BoundedContinuousFunction.mkOfCompact g).integrable (ν : Measure X))
      map_smul' := fun c f ↦ integral_const_mul c fun x ↦ f x } 1 fun f ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono ((BoundedContinuousFunction.mkOfCompact f).integrable _).norm
        (integrable_const _) (fun x ↦ ContinuousMap.norm_coe_le_norm f x)).trans (by simp)

private lemma toWeak_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    toWeak ν f = ∫ x, f x ∂(ν : Measure X) := by
  simp [toWeak, StrongDual.toWeakDual_apply]

private lemma toWeak_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : Continuous (toWeak (X := X)) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦
    (ProbabilityMeasure.continuous_integral_continuousMap (X := X) f).congr
      fun ν ↦ (toWeak_apply ν f).symm

private lemma toWeak_injective {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Function.Injective (toWeak (X := X)) := fun ν₁ ν₂ h ↦ by
  have h1 : Tendsto (fun _ : ℕ ↦ ν₁) (atTop : Filter ℕ) (𝓝 ν₁) := tendsto_const_nhds
  have h2 : Tendsto (fun _ : ℕ ↦ ν₁) (atTop : Filter ℕ) (𝓝 ν₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hf : ∫ ω, f ω ∂(ν₁ : Measure X) = ∫ ω, f ω ∂(ν₂ : Measure X) := by
      simpa only [toWeak_apply, BoundedContinuousFunction.coe_toContinuousMap] using
        congrArg (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f.toContinuousMap) h
    rw [hf]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma integral_convex_combination_prob {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν₁ ν₂ : ProbabilityMeasure X}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let m := ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X)
    IsProbabilityMeasure m ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂m =
      a * ∫ x, f x ∂(ν₁ : Measure X) + b * ∫ x, f x ∂(ν₂ : Measure X) := by
  intro m
  refine ⟨⟨by simp [m, ← ENNReal.ofReal_add ha hb, hab]⟩, fun f ↦ ?_⟩
  have h1 : Integrable (fun x ↦ f x) (ENNReal.ofReal a • (ν₁ : Measure X)) :=
    ((BoundedContinuousFunction.mkOfCompact f).integrable _).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x ↦ f x) (ENNReal.ofReal b • (ν₂ : Measure X)) :=
    ((BoundedContinuousFunction.mkOfCompact f).integrable _).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private lemma convex_toWeak_image_invariantProbMeasures {G X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SMul G X] :
    Convex ℝ (toWeak '' invariantProbMeasures G X) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  rw [mem_invariantProbMeasures_iff] at hν₁ hν₂
  obtain ⟨hmp, hmi⟩ := integral_convex_combination_prob (ν₁ := ν₁) (ν₂ := ν₂) ha hb hab
  let m := ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X)
  have hm_inv : SMulInvariantMeasure G X m := inferInstance
  refine ⟨⟨m, hmp⟩, mem_invariantProbMeasures_iff.mpr hm_inv, DFunLike.ext _ _ fun f ↦ ?_⟩
  change toWeak ⟨m, hmp⟩ f = a * toWeak ν₁ f + b * toWeak ν₂ f
  simp only [toWeak_apply]
  exact hmi f

private lemma toWeak_mem_extremePoints_iff_ergodic {G X : Type*} [Group G] [Countable G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (μ : InvariantProbMeasure G X) :
    toWeak μ.1 ∈ (toWeak '' invariantProbMeasures G X).extremePoints ℝ ↔
      μ ∈ ergodicInvariantProbMeasures G X := by
  rw [mem_ergodicInvariantProbMeasures_iff, ErgodicSMul.iff_mem_extremePoints]
  refine ⟨fun hw ↦ ?_, fun hex ↦ ?_⟩
  · rw [mem_extremePoints_iff_left]
    refine ⟨TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨μ.2, measure_univ⟩, fun m₁ hm₁ m₂ hm₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    obtain ⟨hm₁_inv, hm₁_univ⟩ :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hm₁
    obtain ⟨hm₂_inv, hm₂_univ⟩ :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hm₂
    have ha_lt : a ≠ ⊤ := fun htop ↦ absurd (by simpa [htop] using hab.symm) ENNReal.one_ne_top
    have hb_lt : b ≠ ⊤ := fun htop ↦ absurd (by simpa [htop] using hab.symm) ENNReal.one_ne_top
    have ha_r : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_lt
    have hb_r : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_lt
    have hab_r : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_lt hb_lt, hab, ENNReal.toReal_one]
    let ν₁ : ProbabilityMeasure X := ⟨m₁, ⟨hm₁_univ⟩⟩
    let ν₂ : ProbabilityMeasure X := ⟨m₂, ⟨hm₂_univ⟩⟩
    obtain ⟨_, hmi⟩ := integral_convex_combination_prob
      (ν₁ := ν₁) (ν₂ := ν₂) ha_r.le hb_r.le hab_r
    have hcomb_real : ENNReal.ofReal a.toReal • (ν₁ : Measure X) +
        ENNReal.ofReal b.toReal • (ν₂ : Measure X) = (μ.1 : Measure X) := by
      have hcomb' : a • (ν₁ : Measure X) + b • (ν₂ : Measure X) = (μ.1 : Measure X) := hcomb
      simpa only [ENNReal.ofReal_toReal ha_lt, ENNReal.ofReal_toReal hb_lt] using hcomb'
    have hseg : toWeak μ.1 ∈ openSegment ℝ (toWeak ν₁) (toWeak ν₂) := by
      refine ⟨a.toReal, b.toReal, ha_r, hb_r, hab_r, DFunLike.ext _ _ fun f ↦ ?_⟩
      change a.toReal * toWeak ν₁ f + b.toReal * toWeak ν₂ f = toWeak μ.1 f
      simp only [toWeak_apply]
      exact (hmi f).symm.trans (congrArg (∫ x, f x ∂·) hcomb_real)
    exact congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X))
      (toWeak_injective (hw.2 ⟨ν₁, mem_invariantProbMeasures_iff.mpr hm₁_inv, rfl⟩
        ⟨ν₂, mem_invariantProbMeasures_iff.mpr hm₂_inv, rfl⟩ hseg))
  · rw [mem_extremePoints_iff_left]
    refine ⟨⟨μ.1, μ.2, rfl⟩, ?_⟩
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    rw [mem_invariantProbMeasures_iff] at hν₁ hν₂
    obtain ⟨hmp, hmi⟩ := integral_convex_combination_prob (ν₁ := ν₁) (ν₂ := ν₂) ha.le hb.le hab
    let m : ProbabilityMeasure X :=
      ⟨ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X), hmp⟩
    have hm_eq : m = μ.1 := toWeak_injective <| DFunLike.ext _ _ fun f ↦ by
      have hf := congrArg (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f) hcomb
      change toWeak m f = toWeak μ.1 f
      rw [toWeak_apply]
      change ∫ x, f x ∂(ENNReal.ofReal a • (ν₁ : Measure X) +
        ENNReal.ofReal b • (ν₂ : Measure X)) = toWeak μ.1 f
      rw [hmi f, ← toWeak_apply, ← toWeak_apply]
      exact hf
    have hseg : (μ.1 : Measure X) ∈ openSegment ℝ≥0∞ (ν₁ : Measure X) (ν₂ : Measure X) := by
      refine ⟨ENNReal.ofReal a, ENNReal.ofReal b, ENNReal.ofReal_pos.mpr ha,
        ENNReal.ofReal_pos.mpr hb,
        by rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one],
        congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X)) hm_eq⟩
    have hν₁_eq : (ν₁ : Measure X) = (μ.1 : Measure X) :=
      hex.2 (TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr ⟨hν₁, measure_univ⟩)
        (TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr ⟨hν₂, measure_univ⟩)
        hseg
    exact congrArg toWeak (Subtype.ext hν₁_eq)

/-- For a continuous action of a countable group `G` on a compact Borel metric space `X`, the set
`ergodicInvariantProbMeasures G X` is a $G_\delta$ subset of `InvariantProbMeasure G X`. -/
theorem isGδ_ergodicInvariantProbMeasures {G X : Type*} [Group G] [Countable G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsGδ (ergodicInvariantProbMeasures G X) := by
  let S : Set (WeakDual ℝ C(X, ℝ)) := toWeak '' invariantProbMeasures G X
  have hS_comp : IsCompact S :=
    (isClosed_invariantProbMeasures (G := G) (X := X)).isCompact.image toWeak_continuous
  have hS_conv : Convex ℝ S := convex_toWeak_image_invariantProbMeasures
  let φ : InvariantProbMeasure G X → S := fun μ ↦ ⟨toWeak μ.1, μ.1, μ.2, rfl⟩
  have hφ_cont : Continuous φ := (toWeak_continuous.comp continuous_subtype_val).subtype_mk _
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun μ₁ μ₂ h ↦ Subtype.ext (toWeak_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ν, hν, rfl⟩
    exact ⟨⟨ν, hν⟩, rfl⟩
  let e : InvariantProbMeasure G X ≃ₜ S :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) hφ_cont
  have : TopologicalSpace.MetrizableSpace S := e.symm.isEmbedding.metrizableSpace
  have hGδ_S : IsGδ {w : S | (w : WeakDual ℝ C(X, ℝ)) ∈ S.extremePoints ℝ} :=
    isGδ_extremePoints_of_isCompact_convex hS_comp hS_conv
  have hpre : ergodicInvariantProbMeasures G X =
      φ ⁻¹' {w : S | (w : WeakDual ℝ C(X, ℝ)) ∈ S.extremePoints ℝ} := by
    ext μ
    exact (toWeak_mem_extremePoints_iff_ergodic μ).symm
  rw [hpre]
  exact hGδ_S.preimage hφ_cont

end ExtremePointsGDelta

/-! ### 3. Weak-$^*$ neighborhoods, Krein–Milman averages, and $L^2$ Følner thresholds -/

section DensityHelpers

private lemma exists_finset_nhds_of_mem_nhds_prob {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ProbabilityMeasure X}
    {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 μ) :
    ∃ (W : Finset C(X, ℝ)) (ε : ℝ), 0 < ε ∧ ∀ η : ProbabilityMeasure X,
      (∀ ξ ∈ W, |∫ x, ξ x ∂(η : Measure X) - ∫ x, ξ x ∂(μ : Measure X)| < ε) → η ∈ U := by
  have hemb : Topology.IsClosedEmbedding (toWeak (X := X)) :=
    toWeak_continuous.isClosedEmbedding toWeak_injective
  have hcomap : U ∈ Filter.comap (toWeak (X := X)) (𝓝 (toWeak μ)) := by
    rwa [← hemb.isEmbedding.nhds_eq_comap]
  obtain ⟨V₀, hV₀, hV₀U⟩ := Filter.mem_comap.mp hcomap
  change V₀ ∈ @nhds (WeakDual ℝ C(X, ℝ)) (TopologicalSpace.induced
    (fun (φ : WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) ↦ φ f) Pi.topologicalSpace) (toWeak μ) at hV₀
  rw [nhds_induced, Filter.mem_comap] at hV₀
  obtain ⟨V, hV, hVV₀⟩ := hV₀
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hIfin, t, ht, htV⟩ := hV
  choose r hr_pos hr_sub using fun f : C(X, ℝ) ↦ Metric.mem_nhds_iff.mp (ht f)
  let W : Finset C(X, ℝ) := hIfin.toFinset
  by_cases hW : W.Nonempty
  · refine ⟨W, W.inf' hW r, (Finset.lt_inf'_iff hW).mpr fun f _ ↦ hr_pos f,
      fun η hη ↦ hV₀U (hVV₀ (htV fun f hf ↦ hr_sub f ?_))⟩
    have hf' : f ∈ W := hIfin.mem_toFinset.mpr hf
    rw [Metric.mem_ball, Real.dist_eq]
    simpa only [toWeak_apply] using lt_of_lt_of_le (hη f hf') (Finset.inf'_le r hf')
  · exact ⟨∅, 1, zero_lt_one, fun η _ ↦ hV₀U (hVV₀ (htV fun f hf ↦
      False.elim (hW ⟨f, hIfin.mem_toFinset.mpr hf⟩)))⟩

private lemma exists_uniform_average_approx {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {ψ : E} (hψ : ψ ∈ convexHull ℝ P) (I : Finset (E →ₗ[ℝ] ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (v : Fin M → E), (∀ j : Fin M, v j ∈ P) ∧
      ∀ f ∈ I, |((M : ℝ)⁻¹ * ∑ j : Fin M, f (v j)) - f ψ| < ε := by
  rw [mem_convexHull_iff_exists_fintype] at hψ
  obtain ⟨ι, hι_fin, w, z, hw0, hw1, hz, hsum⟩ := hψ
  let _ : Fintype ι := hι_fin
  have hk_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero fun h0 ↦ by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [Finset.sum_eq_zero (fun i _ ↦ isEmptyElim i)] at hw1
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let w' : Fin k → ℝ := fun i ↦ w (e i)
  let z' : Fin k → E := fun i ↦ z (e i)
  have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ hw0 (e i)
  have hw'1 : ∑ i : Fin k, w' i = 1 := (Equiv.sum_comp e w).trans hw1
  have hz' : ∀ i, z' i ∈ P := fun i ↦ hz (e i)
  have hsum' : ∑ i : Fin k, w' i • z' i = ψ :=
    (Equiv.sum_comp e (fun i ↦ w i • z i)).trans hsum
  let rowSum : Fin k → ℝ := fun i ↦ ∑ f ∈ I, |f (z' i)|
  have hrow_nn : ∀ i : Fin k, 0 ≤ rowSum i := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let B : ℝ := 1 + ∑ i : Fin k, rowSum i
  have hB_pos : 0 < B := by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hrow_nn i]
  have hB_ge : ∀ i, ∀ f ∈ I, |f (z' i)| ≤ B := fun i f hf ↦ by
    have h1 := Finset.single_le_sum (fun g _ ↦ abs_nonneg (g (z' i))) hf
    have h2 := Finset.single_le_sum (fun j _ ↦ hrow_nn j) (Finset.mem_univ i)
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (k : ℝ) * B / ε)
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * (k : ℝ) * B / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let q : Fin k → ℕ := fun i ↦
    if i = i₀ then N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * w' j)
    else Nat.floor ((N : ℝ) * w' i)
  have hq_le : ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * w' j) ≤ N := by
    rw [← @Nat.cast_le ℝ, Nat.cast_sum]
    calc ∑ j ∈ Finset.univ.erase i₀, (Nat.floor ((N : ℝ) * w' j) : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase i₀, (N : ℝ) * w' j :=
          Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg hN_r.le (hw'0 j))
      _ ≤ ∑ j : Fin k, (N : ℝ) * w' j := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ ↦ mul_nonneg hN_r.le (hw'0 j)
      _ = (N : ℝ) := by rw [← Finset.mul_sum, hw'1, mul_one]
  have hq_sum : ∑ i : Fin k, q i = N := by
    rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)]
    dsimp only [q]
    rw [ite_eq_left rfl, Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj),
      Nat.sub_add_cancel hq_le]
  have hdne : ∀ i : Fin k, i ≠ i₀ → |((q i : ℝ) / N) - w' i| ≤ 1 / N := fun i hi ↦ by
    have hmul : |(q i : ℝ) - (N : ℝ) * w' i| ≤ 1 := by
      dsimp only [q]
      rw [ite_eq_right hi]
      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((N : ℝ) * w' i)],
        by linarith [Nat.floor_le (mul_nonneg hN_r.le (hw'0 i))]⟩
    rw [show ((q i : ℝ) / N) - w' i = ((q i : ℝ) - (N : ℝ) * w' i) / N by
      field_simp [hN_r.ne'], abs_div, abs_of_pos hN_r]
    exact div_le_div_of_nonneg_right hmul hN_r.le
  have hrest_le :
      ∑ i ∈ Finset.univ.erase i₀, |((q i : ℝ) / N) - w' i| ≤ ((k : ℝ) - 1) / N :=
    (Finset.sum_le_sum fun i hi ↦ hdne i (Finset.ne_of_mem_erase hi)).trans_eq
      (by simp [Finset.card_erase_of_mem, Nat.cast_sub hk_pos, k]; ring)
  have hdiff_zero : |((q i₀ : ℝ) / N) - w' i₀| ≤ ((k : ℝ) - 1) / N := by
    have hq_sum_real : ∑ i : Fin k, ((q i : ℝ) / N) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hq_sum, div_self hN_r.ne']
    have hsum_diff : ((q i₀ : ℝ) / N) - w' i₀ =
        ∑ i ∈ Finset.univ.erase i₀, (w' i - (q i : ℝ) / N) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (q i : ℝ) / N) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ w' (Finset.mem_univ i₀)
      rw [hq_sum_real] at h1; rw [hw'1] at h2; rw [Finset.sum_sub_distrib]; linarith
    rw [hsum_diff]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)).trans hrest_le
  have hdiff_total : ∑ i : Fin k, |((q i : ℝ) / N) - w' i| ≤ 2 * (k : ℝ) / N := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |((q i : ℝ) / N) - w' i|)
      (Finset.mem_univ i₀)]
    exact (add_le_add hdiff_zero hrest_le).trans
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_r.le)
  let eN : Fin N ≃ Σ i : Fin k, Fin (q i) := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hq_sum)).symm
  refine ⟨N, hN_pos, fun m ↦ z' (eN m).1, fun m ↦ hz' (eN m).1, fun f hf ↦ ?_⟩
  have hsum_v : ∑ m : Fin N, f (z' (eN m).1) = ∑ i : Fin k, (q i : ℝ) * f (z' i) :=
    (Equiv.sum_comp eN (fun p ↦ f (z' p.1))).trans <| (Fintype.sum_sigma _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  have hfψ : f ψ = ∑ i : Fin k, w' i * f (z' i) := by
    rw [← hsum', map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  calc |((N : ℝ)⁻¹ * ∑ m : Fin N, f (z' (eN m).1)) - f ψ|
      = |∑ i : Fin k, (((q i : ℝ) / N) - w' i) * f (z' i)| := by
          rw [hsum_v, hfψ, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin k, |((q i : ℝ) / N) - w' i| * B := ((Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB_ge i f hf) (abs_nonneg _))
    _ ≤ (2 * (k : ℝ) / N) * B := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hdiff_total hB_pos.le
    _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hN_r]; nlinarith [(div_lt_iff₀ hε).mp hN_gt]

private lemma exists_ergodic_average_approx {G X : Type*} [Group G] [Countable G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (μ₀ : InvariantProbMeasure G X)
    (W : Finset C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (η : Fin M → ProbabilityMeasure X),
      (∀ r : Fin M, ErgodicSMul G X (η r : Measure X)) ∧
      ∀ ξ ∈ W, |((M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X)) -
        ∫ z, ξ z ∂(μ₀.1 : Measure X)| < ε / 2 := by
  classical
  let S : Set (WeakDual ℝ C(X, ℝ)) := toWeak '' invariantProbMeasures G X
  have hkm : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
    closure_convexHull_extremePoints
      ((isClosed_invariantProbMeasures (G := G) (X := X)).isCompact.image toWeak_continuous)
      convex_toWeak_image_invariantProbMeasures
  have hμS : toWeak μ₀.1 ∈ S := ⟨μ₀.1, μ₀.2, rfl⟩
  rw [← hkm] at hμS
  let W₀ : Set (WeakDual ℝ C(X, ℝ)) :=
    ⋂ ξ ∈ W, {φ : WeakDual ℝ C(X, ℝ) | |φ ξ - toWeak μ₀.1 ξ| < ε / 4}
  have hW₀_open : IsOpen W₀ := isOpen_biInter_finset fun ξ _ ↦
    isOpen_lt ((WeakBilin.eval_continuous _ ξ).sub continuous_const).abs continuous_const
  have hW₀_mem : toWeak μ₀.1 ∈ W₀ := Set.mem_iInter₂.mpr fun _ _ ↦ by
    simp only [mem_ofPred_eq, sub_self, abs_zero]; positivity
  obtain ⟨ψ, hψ_W₀, hψ_conv⟩ := mem_closure_iff.mp hμS W₀ hW₀_open hW₀_mem
  have hψ_bound : ∀ ξ ∈ W, |ψ ξ - toWeak μ₀.1 ξ| < ε / 4 :=
    fun ξ hξ ↦ by simpa only [mem_ofPred_eq] using Set.mem_iInter₂.mp hψ_W₀ ξ hξ
  let evalLin : C(X, ℝ) → (WeakDual ℝ C(X, ℝ)) →ₗ[ℝ] ℝ := fun ξ ↦
    { toFun := fun φ ↦ φ ξ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨M, hM, w, hw_ext, hw_approx⟩ :=
    exists_uniform_average_approx hψ_conv (W.image evalLin) (by positivity : 0 < ε / 4)
  have hex_η : ∀ r : Fin M, ∃ ν : ProbabilityMeasure X,
      ErgodicSMul G X (ν : Measure X) ∧ toWeak ν = w r := fun r ↦ by
    obtain ⟨ν, hν, hνw⟩ := extremePoints_subset (hw_ext r)
    refine ⟨ν, mem_ergodicInvariantProbMeasures_iff.mp
      ((toWeak_mem_extremePoints_iff_ergodic ⟨ν, hν⟩).mp ?_), hνw⟩
    change toWeak ν ∈ S.extremePoints ℝ
    rw [hνw]
    exact hw_ext r
  choose η hη_erg hη_eq using hex_η
  refine ⟨M, hM, η, hη_erg, fun ξ hξ ↦ ?_⟩
  have h1 := hw_approx (evalLin ξ) (Finset.mem_image_of_mem evalLin hξ)
  rw [show ((M : ℝ)⁻¹ * ∑ r : Fin M, evalLin ξ (w r)) =
      (M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X) from
    congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ by
      change w r ξ = _; rw [← hη_eq r, toWeak_apply])] at h1
  have h2 := hψ_bound ξ hξ
  rw [toWeak_apply] at h2
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (by ring))

private lemma exists_uniform_delta_finset {X : Type*} [MetricSpace X] [CompactSpace X]
    (W : Finset C(X, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ξ ∈ W, ∀ ⦃u v : X⦄, dist u v ≤ δ → |ξ u - ξ v| ≤ η := by
  classical
  have huc : ∀ ξ : C(X, ℝ), ∃ r > 0, ∀ ⦃u v : X⦄, dist u v < r → |ξ u - ξ v| < η := fun ξ ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous ξ.continuous) η hη
    exact ⟨r, hr, fun _ _ h ↦ by simpa only [Real.dist_eq] using hsub h⟩
  choose r hr_pos hr_bound using huc
  by_cases hW : W.Nonempty
  · have hpos : 0 < W.inf' hW r := (Finset.lt_inf'_iff hW).mpr fun ξ _ ↦ hr_pos ξ
    exact ⟨(W.inf' hW r) / 2, half_pos hpos, fun ξ hξ _ _ huv ↦ (hr_bound ξ (lt_of_le_of_lt huv
      (lt_of_lt_of_le (half_lt_self hpos) (Finset.inf'_le r hξ)))).le⟩
  · exact ⟨1, zero_lt_one, fun ξ hξ ↦ False.elim (hW ⟨ξ, hξ⟩)⟩

private lemma koopman_comp_apply {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (η : Measure X) [SMulInvariantMeasure G X η]
    (q g : G) (u : Lp ℝ 2 η) :
    Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η)
      (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g η) u) =
      Lp.compMeasurePreservingₗᵢ ℝ ((g * q) • ·) (measurePreserving_smul (g * q) η) u := by
  rw [Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g η) u)
    (measurePreserving_smul q η)
  have h2 := (measurePreserving_smul q η).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g η))
  have h3 := Lp.coeFn_compMeasurePreserving u (measurePreserving_smul (g * q) η)
  refine (h1.trans h2).trans ( Filter.EventuallyEq.trans ?_ h3.symm )
  exact .of_forall fun x ↦ by simp [Function.comp_apply, mul_smul]

private lemma norm_finset_avg_koopman_le {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (η : Measure X) [SMulInvariantMeasure G X η]
    (Q : Finset G) (v : Lp ℝ 2 η) :
    ‖(#Q : ℝ)⁻¹ • ∑ q ∈ Q,
      Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η) v‖ ≤ ‖v‖ := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  · have hpos : (0 : ℝ) < #Q := Nat.cast_pos.mpr hQ.card_pos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (#Q : ℝ)⁻¹ * ‖∑ q ∈ Q,
            Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η) v‖
        ≤ (#Q : ℝ)⁻¹ * ∑ q ∈ Q,
            ‖Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η) v‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ = (#Q : ℝ)⁻¹ * (#Q * ‖v‖) := by simp [nsmul_eq_mul]
      _ = ‖v‖ := inv_mul_cancel_left₀ hpos.ne' ‖v‖

private lemma norm_finset_avg_coboundary_le {G X : Type*} [Group G] [DecidableEq G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (η : Measure X)
    [SMulInvariantMeasure G X η] (Q : Finset G) (g : G) (u : Lp ℝ 2 η) :
    ‖(#Q : ℝ)⁻¹ • ∑ q ∈ Q,
      Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η)
        (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g η) u - u)‖ ≤
      ((#((g • Q) ∆ Q) : ℝ) / #Q) * ‖u‖ := by
  let U : G → Lp ℝ 2 η →ₗᵢ[ℝ] Lp ℝ 2 η :=
    fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (s • ·) (measurePreserving_smul s η)
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  have hpos : (0 : ℝ) < #Q := Nat.cast_pos.mpr hQ.card_pos
  have hsum_smul : ∑ q ∈ Q, U q (U g u) = ∑ s ∈ g • Q, U s u := by
    have hcomp : ∀ q : G, U q (U g u) = U (g * q) u := fun q ↦ koopman_comp_apply η q g u
    simp_rw [hcomp]
    refine Finset.sum_bij (fun q _ ↦ g * q) (fun q hq ↦ mem_smul_finset.mpr ⟨q, hq, rfl⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨q, hq, rfl⟩ := mem_smul_finset.mp hs
    exact ⟨q, hq, rfl⟩
  have hdiff_eq : ∑ q ∈ Q, U q (U g u - u) =
      (∑ s ∈ (g • Q) \ Q, U s u) - (∑ s ∈ Q \ (g • Q), U s u) := by
    simp_rw [map_sub]
    rw [Finset.sum_sub_distrib, hsum_smul, ← Finset.sum_sdiff_sub_sum_sdiff]
  rw [show (∑ q ∈ Q, Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η)
      (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g η) u - u)) =
      ∑ q ∈ Q, U q (U g u - u) from rfl, hdiff_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hb1 : ‖∑ s ∈ (g • Q) \ Q, U s u‖ ≤ #((g • Q) \ Q) * ‖u‖ :=
    (norm_sum_le _ _).trans_eq (by simp [U, nsmul_eq_mul])
  have hb2 : ‖∑ s ∈ Q \ (g • Q), U s u‖ ≤ #(Q \ (g • Q)) * ‖u‖ :=
    (norm_sum_le _ _).trans_eq (by simp [U, nsmul_eq_mul])
  have hcard : (#((g • Q) \ Q) : ℝ) + #(Q \ (g • Q)) = #((g • Q) ∆ Q) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]
  calc (#Q : ℝ)⁻¹ * ‖(∑ s ∈ (g • Q) \ Q, U s u) - (∑ s ∈ Q \ (g • Q), U s u)‖
      ≤ (#Q : ℝ)⁻¹ * (‖∑ s ∈ (g • Q) \ Q, U s u‖ + ‖∑ s ∈ Q \ (g • Q), U s u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (#Q : ℝ)⁻¹ * (#((g • Q) \ Q) * ‖u‖ + #(Q \ (g • Q)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (inv_nonneg.mpr hpos.le)
    _ = ((#((g • Q) ∆ Q) : ℝ) / #Q) * ‖u‖ := by rw [← add_mul, hcard]; ring

private lemma centered_mem_closure_coboundary {G X : Type*} [Group G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (η : Measure X) [IsProbabilityMeasure η] [ErgodicSMul G X η]
    (ξ : C(X, ℝ)) (hmem : MemLp (fun x ↦ ξ x - ∫ z, ξ z ∂η) 2 η) :
    let U : G → Lp ℝ 2 η →ₗᵢ[ℝ] Lp ℝ 2 η :=
      fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (s • ·) (measurePreserving_smul s η)
    let C_sub : Submodule ℝ (Lp ℝ 2 η) :=
      ⨆ g : G, LinearMap.range ((U g).toLinearMap - LinearMap.id)
    hmem.toLp (fun x ↦ ξ x - ∫ z, ξ z ∂η) ∈ closure (C_sub : Set (Lp ℝ 2 η)) := by
  intro U C_sub
  rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine SetLike.mem_coe.mpr ((C_subᗮ.mem_orthogonal _).mpr fun ψ hψ ↦ ?_)
  have hfixed : ∀ g : G, U g ψ = ψ := fun g ↦ by
    refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (by simp [U]) ?_
    have horth : ∀ y : Lp ℝ 2 η, ⟪U g y - y, ψ⟫ = 0 := fun y ↦
      (C_sub.mem_orthogonal ψ).mp hψ (U g y - y) (Submodule.mem_iSup_of_mem g ⟨y, rfl⟩)
    have hψ_orth := horth ψ
    rw [inner_sub_left, sub_eq_zero] at hψ_orth
    simpa [real_inner_self_eq_norm_sq] using hψ_orth
  have hae_inv : ∀ g : G, (ψ : X → ℝ) ∘ (g • ·) =ᵐ[η] (ψ : X → ℝ) := fun g ↦ by
    have hcoe := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_smul g η)
    have heq : (Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g η) ψ : X → ℝ) =
        (ψ : X → ℝ) := congrArg (fun v : Lp ℝ 2 η ↦ (v : X → ℝ)) (hfixed g)
    exact hcoe.symm.trans (Filter.EventuallyEq.of_eq heq)
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ G
    (Lp.aestronglyMeasurable ψ).aemeasurable.nullMeasurable hae_inv
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪ψ x, (hmem.toLp (fun y ↦ ξ y - ∫ z, ξ z ∂η)) x⟫) =ᵐ[η]
      fun x ↦ c * (ξ x - ∫ z, ξ z ∂η) := by
    filter_upwards [hc, hmem.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, Function.const_apply, hx₂]
    simp [RCLike.inner_apply, mul_comm]
  have hξ_int : Integrable (fun x ↦ ξ x) η :=
    (BoundedContinuousFunction.mkOfCompact ξ).integrable η
  rw [integral_congr_ae hcongr, integral_const_mul, integral_sub hξ_int (integrable_const _)]
  simp

private lemma exists_single_foelner_threshold_of_ergodic {G X : Type*} [Group G] [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (η : Measure X) [IsProbabilityMeasure η]
    [ErgodicSMul G X η] (ξ : C(X, ℝ)) (hmem : MemLp (fun x ↦ ξ x - ∫ z, ξ z ∂η) 2 η)
    {δ_erg : ℝ} (hδ_erg : 0 < δ_erg) :
    ∃ (K : Finset G) (γ : ℝ), 0 < γ ∧ ∀ Q : Finset G, Q.Nonempty →
      (∀ g ∈ K, (#((g • Q) ∆ Q) : ℝ) < γ * #Q) →
      ‖(#Q : ℝ)⁻¹ • ∑ q ∈ Q,
        Lp.compMeasurePreservingₗᵢ ℝ (q • ·) (measurePreserving_smul q η)
          (hmem.toLp (fun x ↦ ξ x - ∫ z, ξ z ∂η))‖ ≤ δ_erg := by
  let U : G → Lp ℝ 2 η →ₗᵢ[ℝ] Lp ℝ 2 η :=
    fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (s • ·) (measurePreserving_smul s η)
  let C_sub : Submodule ℝ (Lp ℝ 2 η) :=
    ⨆ g : G, LinearMap.range ((U g).toLinearMap - LinearMap.id)
  let A_op : Finset G → Lp ℝ 2 η →ₗ[ℝ] Lp ℝ 2 η := fun Q ↦
    { toFun := fun v ↦ (#Q : ℝ)⁻¹ • ∑ q ∈ Q, U q v
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]; rw [smul_comm] }
  have hcob_bound : ∀ w ∈ C_sub, ∃ (K : Finset G) (C_b : ℝ), 0 ≤ C_b ∧
      ∀ Q : Finset G, ‖A_op Q w‖ ≤ C_b * ∑ g ∈ K, ((#((g • Q) ∆ Q) : ℝ) / #Q) := fun w hw ↦
    Submodule.iSup_induction (fun g : G ↦ LinearMap.range ((U g).toLinearMap - LinearMap.id))
      (motive := fun w ↦ ∃ (K : Finset G) (C_b : ℝ), 0 ≤ C_b ∧
        ∀ Q : Finset G, ‖A_op Q w‖ ≤ C_b * ∑ g ∈ K, ((#((g • Q) ∆ Q) : ℝ) / #Q))
      hw (fun g w hw ↦ by
        obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hw
        refine ⟨{g}, ‖u‖, norm_nonneg u, fun Q ↦ ?_⟩
        have h := norm_finset_avg_coboundary_le η Q g u
        rw [Finset.sum_singleton, mul_comm]
        have hu' : U g u - u = w := hu
        simpa [A_op, U, hu'] using h)
      ⟨∅, 0, le_rfl, fun Q ↦ by simp [A_op]⟩
      (fun w₁ w₂ ⟨K₁, C₁, hC₁, hb₁⟩ ⟨K₂, C₂, hC₂, hb₂⟩ ↦ ⟨K₁ ∪ K₂, C₁ + C₂, add_nonneg hC₁ hC₂,
        fun Q ↦ by
          have hs₁ := Finset.sum_le_sum_of_subset_of_nonneg (s := K₁) (t := K₁ ∪ K₂)
            subset_union_left fun g _ _ ↦ (by positivity : 0 ≤ (#((g • Q) ∆ Q) : ℝ) / #Q)
          have hs₂ := Finset.sum_le_sum_of_subset_of_nonneg (s := K₂) (t := K₁ ∪ K₂)
            subset_union_right fun g _ _ ↦ (by positivity : 0 ≤ (#((g • Q) ∆ Q) : ℝ) / #Q)
          calc ‖A_op Q (w₁ + w₂)‖ ≤ ‖A_op Q w₁‖ + ‖A_op Q w₂‖ := by
                rw [map_add]; exact norm_add_le _ _
            _ ≤ C₁ * ∑ g ∈ K₁, _ + C₂ * ∑ g ∈ K₂, _ := add_le_add (hb₁ Q) (hb₂ Q)
            _ ≤ (C₁ + C₂) * ∑ g ∈ K₁ ∪ K₂, _ := by
                rw [add_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hs₁ hC₁)
                  (mul_le_mul_of_nonneg_left hs₂ hC₂)⟩)
  let φ₀ : Lp ℝ 2 η := hmem.toLp (fun x ↦ ξ x - ∫ z, ξ z ∂η)
  obtain ⟨w, hwC, hw_dist⟩ := Metric.mem_closure_iff.mp
    (centered_mem_closure_coboundary (G := G) η ξ hmem) (δ_erg / 2) (half_pos hδ_erg)
  rw [dist_eq_norm] at hw_dist
  obtain ⟨K_w, C_b, hC_b, hK_w⟩ := hcob_bound w hwC
  let γ_w : ℝ := δ_erg / (2 * (C_b + 1) * (#K_w + 1))
  refine ⟨K_w, γ_w, div_pos hδ_erg (by positivity), fun Q hQ hQ_foel ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < #Q := Nat.cast_pos.mpr hQ.card_pos
  have hsum_lt : ∑ g ∈ K_w, ((#((g • Q) ∆ Q) : ℝ) / #Q) ≤ #K_w * γ_w :=
    (Finset.sum_le_sum fun g hg ↦ ((div_lt_iff₀ hQ_pos).mpr (hQ_foel g hg)).le).trans_eq
      (by simp [nsmul_eq_mul])
  have hAw_le : ‖A_op Q w‖ ≤ δ_erg / 2 := by
    calc ‖A_op Q w‖ ≤ C_b * (#K_w * γ_w) :=
          (hK_w Q).trans (mul_le_mul_of_nonneg_left hsum_lt hC_b)
      _ = (δ_erg / 2) * ((C_b / (C_b + 1)) * ((#K_w : ℝ) / (#K_w + 1))) := by
          dsimp [γ_w]; field_simp
      _ ≤ (δ_erg / 2) * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul ((div_le_one (by positivity)).mpr (by linarith))
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity) zero_le_one)
          (by positivity)
      _ = δ_erg / 2 := by ring
  have hdiff_le : ‖A_op Q (φ₀ - w)‖ ≤ δ_erg / 2 :=
    (norm_finset_avg_koopman_le η Q (φ₀ - w)).trans hw_dist.le
  change ‖A_op Q φ₀‖ ≤ δ_erg
  calc ‖A_op Q φ₀‖ = ‖A_op Q (φ₀ - w) + A_op Q w‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖A_op Q (φ₀ - w)‖ + ‖A_op Q w‖ := norm_add_le _ _
    _ ≤ δ_erg / 2 + δ_erg / 2 := add_le_add hdiff_le hAw_le
    _ = δ_erg := add_halves δ_erg

private lemma exists_foelner_threshold_of_ergodic {G X : Type*} [Group G] [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (η : Measure X) [IsProbabilityMeasure η]
    [ErgodicSMul G X η] (W : Finset C(X, ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (K : Finset G) (γ : ℝ), 0 < γ ∧ ∀ Q : Finset G, Q.Nonempty →
      (∀ g ∈ K, (#((g • Q) ∆ Q) : ℝ) < γ * #Q) →
      ∃ x : X, ∀ ξ ∈ W, |((#Q : ℝ)⁻¹ * ∑ q ∈ Q, ξ (q • x)) - ∫ z, ξ z ∂η| < τ := by
  let U : G → Lp ℝ 2 η →ₗᵢ[ℝ] Lp ℝ 2 η :=
    fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (s • ·) (measurePreserving_smul s η)
  let A_op : Finset G → Lp ℝ 2 η → Lp ℝ 2 η := fun Q v ↦ (#Q : ℝ)⁻¹ • ∑ q ∈ Q, U q v
  let δ_erg : ℝ := τ / (#W + 1)
  have hδ_erg : 0 < δ_erg := div_pos hτ (by positivity)
  have hmem_ξ : ∀ ξ : C(X, ℝ), MemLp (fun x ↦ ξ x - ∫ z, ξ z ∂η) 2 η := fun ξ ↦
    MemLp.of_bound (ξ.continuous.sub continuous_const).aestronglyMeasurable
      (‖ξ‖ + |∫ z, ξ z ∂η|) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm ξ x) le_rfl))
  let φ₀ : C(X, ℝ) → Lp ℝ 2 η := fun ξ ↦ (hmem_ξ ξ).toLp (fun x ↦ ξ x - ∫ z, ξ z ∂η)
  choose K_fn γ_fn hγ_pos hK_bound using fun ξ : C(X, ℝ) ↦
    exists_single_foelner_threshold_of_ergodic (G := G) η ξ (hmem_ξ ξ) hδ_erg
  let K : Finset G := W.biUnion K_fn
  let γ : ℝ := if hW : W.Nonempty then W.inf' hW γ_fn else 1
  have hγ : 0 < γ := by
    by_cases hW : W.Nonempty
    · simp only [γ, dite_eq_left hW, Finset.lt_inf'_iff hW]; exact fun ξ _ ↦ hγ_pos ξ
    · simp [γ, hW]
  refine ⟨K, γ, hγ, fun Q hQ hQ_foel ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < #Q := Nat.cast_pos.mpr hQ.card_pos
  let g_Q : C(X, ℝ) → X → ℝ := fun ξ x ↦ ((#Q : ℝ)⁻¹ * ∑ q ∈ Q, ξ (q • x)) - ∫ z, ξ z ∂η
  have hg_Q_cont : ∀ ξ : C(X, ℝ), Continuous (g_Q ξ) := fun ξ ↦ by
    have hsum_cont : ∀ S : Finset G, Continuous (fun x : X ↦ ∑ q ∈ S, ξ (q • x)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert q S hq ih =>
        simp_rw [Finset.sum_insert hq]
        exact (ξ.continuous.comp (continuous_const_smul q)).add ih
    exact (continuous_const.mul (hsum_cont Q)).sub continuous_const
  have hae_A : ∀ ξ : C(X, ℝ), (A_op Q (φ₀ ξ) : X → ℝ) =ᵐ[η] g_Q ξ := fun ξ ↦ by
    have hsum_ae : ∀ S : Finset G, (∑ q ∈ S, U q (φ₀ ξ) : Lp ℝ 2 η) =ᵐ[η]
        fun x ↦ ∑ q ∈ S, (ξ (q • x) - ∫ z, ξ z ∂η) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => exact Lp.coeFn_zero ℝ 2 η
      | insert q S hq ih =>
        rw [Finset.sum_insert hq]
        have hq_ae : (U q (φ₀ ξ) : X → ℝ) =ᵐ[η] fun x ↦ ξ (q • x) - ∫ z, ξ z ∂η :=
          (Lp.coeFn_compMeasurePreserving (φ₀ ξ) (measurePreserving_smul q η)).trans
            ((measurePreserving_smul q η).quasiMeasurePreserving.ae_eq_comp (hmem_ξ ξ).coeFn_toLp)
        filter_upwards [Lp.coeFn_add (U q (φ₀ ξ)) (∑ s ∈ S, U s (φ₀ ξ)), hq_ae, ih]
          with x hx hqx hsx
        rw [hx, Pi.add_apply, hqx, hsx, Finset.sum_insert hq]
    filter_upwards [Lp.coeFn_smul (#Q : ℝ)⁻¹ (∑ q ∈ Q, U q (φ₀ ξ)), hsum_ae Q] with x hx₁ hx₂
    change ((#Q : ℝ)⁻¹ • ∑ q ∈ Q, U q (φ₀ ξ) : Lp ℝ 2 η) x = g_Q ξ x
    rw [hx₁, Pi.smul_apply, hx₂, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hQ_pos.ne']
  have hint_sq : ∀ ξ ∈ W, ∫ x, (g_Q ξ x) ^ 2 ∂η ≤ δ_erg ^ 2 := fun ξ hξ ↦ by
    have hW_ne : W.Nonempty := ⟨ξ, hξ⟩
    have hγ_le : γ ≤ γ_fn ξ := by simp [γ, hW_ne, Finset.inf'_le γ_fn hξ]
    have hnorm_le : ‖A_op Q (φ₀ ξ)‖ ≤ δ_erg := hK_bound ξ Q hQ fun g hg ↦
      (hQ_foel g (Finset.mem_biUnion.mpr ⟨ξ, hξ, hg⟩)).trans_le
        (mul_le_mul_of_nonneg_right hγ_le hQ_pos.le)
    have hsq_eq : ∫ x, (g_Q ξ x) ^ 2 ∂η = ‖A_op Q (φ₀ ξ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_A ξ] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hsq_eq]
    exact sq_le_sq' (by linarith [norm_nonneg (A_op Q (φ₀ ξ))]) hnorm_le
  let F_tot : X → ℝ := fun x ↦ ∑ ξ ∈ W, (g_Q ξ x) ^ 2
  have hsum_int : ∀ S : Finset C(X, ℝ),
      Integrable (fun x ↦ ∑ ξ ∈ S, (g_Q ξ x) ^ 2) η ∧
        ∫ x, (∑ ξ ∈ S, (g_Q ξ x) ^ 2) ∂η = ∑ ξ ∈ S, ∫ x, (g_Q ξ x) ^ 2 ∂η := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert ξ S hξ ih =>
      have hξ_int : Integrable (fun x ↦ (g_Q ξ x) ^ 2) η :=
        ((BoundedContinuousFunction.mkOfCompact
          ⟨fun x ↦ (g_Q ξ x) ^ 2, (hg_Q_cont ξ).pow 2⟩).integrable η).congr
            (.of_forall fun x ↦ BoundedContinuousFunction.mkOfCompact_apply _ x)
      simp_rw [Finset.sum_insert hξ]
      exact ⟨hξ_int.add ih.1, by rw [integral_add hξ_int ih.1, ih.2]⟩
  have hF_int : Integrable F_tot η := (hsum_int W).1
  have hint_F_lt : ∫ x, F_tot x ∂η < ∫ _ : X, τ ^ 2 ∂η := by
    have h1 : ∫ x, F_tot x ∂η = ∑ ξ ∈ W, ∫ x, (g_Q ξ x) ^ 2 ∂η := (hsum_int W).2
    have h2 : ∑ ξ ∈ W, ∫ x, (g_Q ξ x) ^ 2 ∂η ≤ #W * δ_erg ^ 2 :=
      (Finset.sum_le_sum hint_sq).trans_eq (by simp [nsmul_eq_mul])
    have h3 : (#W : ℝ) * δ_erg ^ 2 < τ ^ 2 := by
      have hW_nn : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
      have hlt : (#W : ℝ) < (#W + 1) ^ 2 := by nlinarith
      calc (#W : ℝ) * (τ / (#W + 1)) ^ 2 = τ ^ 2 * ((#W : ℝ) / (#W + 1) ^ 2) := by
            rw [div_pow]; ring
        _ < τ ^ 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt)
            (pow_pos hτ 2)
        _ = τ ^ 2 := mul_one _
    rw [h1, integral_const, probReal_univ, one_smul]
    exact h2.trans_lt h3
  have hex_x : ∃ x : X, F_tot x < τ ^ 2 := by
    by_contra! hall
    exact not_le_of_gt hint_F_lt (integral_mono (integrable_const (τ ^ 2)) hF_int hall)
  obtain ⟨x, hx⟩ := hex_x
  refine ⟨x, fun ξ hξ ↦ ?_⟩
  have hsingle_le : (g_Q ξ x) ^ 2 ≤ F_tot x :=
    Finset.single_le_sum (fun ξ' _ ↦ sq_nonneg (g_Q ξ' x)) hξ
  have hsq_lt : (g_Q ξ x) ^ 2 < τ ^ 2 := hsingle_le.trans_lt hx
  nlinarith [sq_abs (g_Q ξ x), abs_nonneg (g_Q ξ x)]

private lemma exists_refined_transversal_tiles {G : Type*} [Group G] [Infinite G]
    [Group.ResiduallyFinite G] [DecidableEq G] (hF : TauCeti.HasFoelnerSets G)
    (N₁ : Subgroup G) [N₁.Normal] [N₁.FiniteIndex] {Q₁ F S₁ : Finset G}
    (hQ₁_bij : Function.Bijective (fun q : Q₁ ↦ ((q.1 : G) : G ⧸ N₁)))
    (hS₁_sub : S₁ ⊆ Q₁) (hFS₁ : ((F : Set G) * (S₁ : Set G)) ⊆ (Q₁ : Set G))
    {L_min : ℕ} (hL_min : 0 < L_min) :
    ∃ (N₂ : Subgroup G) (L : ℕ) (c : Fin L → G) (Q₂ : Finset G),
      N₂.Normal ∧ N₂.FiniteIndex ∧ L_min ≤ L ∧
      Function.Bijective (fun g : Q₂ ↦ ((g.1 : G) : G ⧸ N₂)) ∧
      #Q₂ = #Q₁ * L ∧
      (∀ φ : G → ℝ, ∑ g ∈ Q₂, φ g = ∑ i : Fin L, ∑ q ∈ Q₁, φ (q * c i)) ∧
      Pairwise (fun i j : Fin L ↦
        Disjoint ((F : Set G) * ((S₁ * {c i} : Finset G) : Set G))
          ((S₁ * {c j} : Finset G) : Set G)) ∧
      (∀ i j : Fin L,
        Disjoint ((F : Set G) * ((S₁ * {c i} : Finset G) : Set G))
          (((S₁ * {c j} : Finset G) : Set G) * ((N₂ : Set G) \ {1}))) := by
  obtain ⟨N₂, -, hN₂_norm, hN₂_fi, hN₂_le, hN₂_idx, -, -, -⟩ :=
    Group.exists_normal_finiteIndex_index_ge_transversal_foelner_of_infinite
      hF ∅ zero_lt_one N₁ (L_min * N₁.index)
  have : N₂.Normal := hN₂_norm
  have : N₂.FiniteIndex := hN₂_fi
  have hrel_mul : N₂.relIndex N₁ * N₁.index = N₂.index := Subgroup.relIndex_mul_index hN₂_le
  have hN₁_pos : 0 < N₁.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hL_ge_rel : L_min ≤ N₂.relIndex N₁ :=
    Nat.le_of_mul_le_mul_right (hN₂_idx.trans_eq hrel_mul.symm) hN₁_pos
  have : (N₂.subgroupOf N₁).FiniteIndex := ⟨by
    change (N₂.relIndex N₁) ≠ 0
    exact (lt_of_lt_of_le hL_min hL_ge_rel).ne'⟩
  have : Finite (N₁ ⧸ N₂.subgroupOf N₁) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (N₁ ⧸ N₂.subgroupOf N₁) := Fintype.ofFinite (N₁ ⧸ N₂.subgroupOf N₁)
  let L : ℕ := Fintype.card (N₁ ⧸ N₂.subgroupOf N₁)
  have hL_eq : L = N₂.relIndex N₁ := by
    change Fintype.card (N₁ ⧸ N₂.subgroupOf N₁) = (N₂.subgroupOf N₁).index
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hL_ge : L_min ≤ L := hL_eq ▸ hL_ge_rel
  let e_quot : Fin L ≃ (N₁ ⧸ N₂.subgroupOf N₁) := (Fintype.equivFin _).symm
  choose rep hrep using fun u : N₁ ⧸ N₂.subgroupOf N₁ ↦ QuotientGroup.mk_surjective u
  let c : Fin L → G := fun i ↦ (rep (e_quot i) : G)
  have hc_mem : ∀ i : Fin L, c i ∈ N₁ := fun i ↦ (rep (e_quot i)).2
  have hc_sep : ∀ ⦃i j : Fin L⦄, (c i)⁻¹ * c j ∈ N₂ → i = j := fun i j hmem ↦ by
    have hsub : (rep (e_quot i))⁻¹ * rep (e_quot j) ∈ N₂.subgroupOf N₁ := hmem
    have hmk : QuotientGroup.mk (rep (e_quot i)) = QuotientGroup.mk (rep (e_quot j)) :=
      Quotient.sound (QuotientGroup.leftRel_apply.mpr hsub)
    rw [hrep, hrep] at hmk
    exact e_quot.injective hmk
  have hc_cov : ∀ n ∈ N₁, ∃ i : Fin L, (c i)⁻¹ * n ∈ N₂ := fun n hn ↦ by
    let u : N₁ ⧸ N₂.subgroupOf N₁ := QuotientGroup.mk (s := N₂.subgroupOf N₁) ⟨n, hn⟩
    let i : Fin L := e_quot.symm u
    refine ⟨i, ?_⟩
    have hmk : (QuotientGroup.mk (s := N₂.subgroupOf N₁) (rep (e_quot i)) :
        N₁ ⧸ N₂.subgroupOf N₁) = QuotientGroup.mk (s := N₂.subgroupOf N₁) ⟨n, hn⟩ := by
      simp [i, u, hrep]
    have hsub : (rep (e_quot i))⁻¹ * ⟨n, hn⟩ ∈ N₂.subgroupOf N₁ :=
      (QuotientGroup.eq (s := N₂.subgroupOf N₁)).mp hmk
    exact hsub
  have hprod_inj : ∀ ⦃q₁ q₂ : G⦄, q₁ ∈ Q₁ → q₂ ∈ Q₁ → ∀ ⦃i j : Fin L⦄,
      ((q₁ * c i : G) : G ⧸ N₂) = ((q₂ * c j : G) : G ⧸ N₂) → q₁ = q₂ ∧ i = j := by
    intro q₁ q₂ hq₁ hq₂ i j hmk₂
    have hmem₂ : (q₁ * c i)⁻¹ * (q₂ * c j) ∈ N₂ := QuotientGroup.eq.mp hmk₂
    have hmem₁ : (q₁ * c i)⁻¹ * (q₂ * c j) ∈ N₁ := hN₂_le hmem₂
    have hmk₁ : ((q₁ : G) : G ⧸ N₁) = ((q₂ : G) : G ⧸ N₁) := by
      have h1 : ((q₁ * c i : G) : G ⧸ N₁) = ((q₁ : G) : G ⧸ N₁) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (c i)).mpr (hc_mem i), mul_one]
      have h2 : ((q₂ * c j : G) : G ⧸ N₁) = ((q₂ : G) : G ⧸ N₁) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (c j)).mpr (hc_mem j), mul_one]
      rw [← h1, ← h2]
      exact QuotientGroup.eq.mpr hmem₁
    have hq_eq : q₁ = q₂ :=
      congrArg Subtype.val (hQ₁_bij.1 (a₁ := ⟨q₁, hq₁⟩) (a₂ := ⟨q₂, hq₂⟩) hmk₁)
    subst hq_eq
    have hc_in : (c i)⁻¹ * c j ∈ N₂ := by
      simpa [mul_inv_rev, mul_assoc] using hmem₂
    exact ⟨rfl, hc_sep hc_in⟩
  let Q₂ : Finset G := (Q₁ ×ˢ (Finset.univ : Finset (Fin L))).image (fun p ↦ p.1 * c p.2)
  have hinj_prod : Set.InjOn (fun p : G × Fin L ↦ p.1 * c p.2)
      ((Q₁ ×ˢ (Finset.univ : Finset (Fin L)) : Finset (G × Fin L)) : Set (G × Fin L)) := by
    rintro ⟨q₁, i⟩ hp₁ ⟨q₂, j⟩ hp₂ heq
    have hq₁ : q₁ ∈ Q₁ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have hq₂ : q₂ ∈ Q₁ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    obtain ⟨rfl, rfl⟩ := hprod_inj hq₁ hq₂ (congrArg (fun g : G ↦ (g : G ⧸ N₂)) heq)
    rfl
  have hQ₂_card : #Q₂ = #Q₁ * L := by
    rw [Finset.card_image_of_injOn hinj_prod, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  have hQ₂_sum : ∀ φ : G → ℝ, ∑ g ∈ Q₂, φ g = ∑ i : Fin L, ∑ q ∈ Q₁, φ (q * c i) := fun φ ↦ by
    rw [Finset.sum_image hinj_prod, Finset.sum_product_right]
  have hQ₂_bij : Function.Bijective (fun g : Q₂ ↦ ((g.1 : G) : G ⧸ N₂)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hmk
      apply Subtype.ext
      obtain ⟨⟨q₁, i⟩, hp₁, rfl⟩ := Finset.mem_image.mp hg₁
      obtain ⟨⟨q₂, j⟩, hp₂, rfl⟩ := Finset.mem_image.mp hg₂
      obtain ⟨rfl, rfl⟩ := hprod_inj (Finset.mem_product.mp hp₁).1
        (Finset.mem_product.mp hp₂).1 hmk
      rfl
    · intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨⟨q, hq⟩, hqg⟩ := hQ₁_bij.2 ((g : G) : G ⧸ N₁)
      have hqm : q⁻¹ * g ∈ N₁ := QuotientGroup.eq.mp hqg
      obtain ⟨i, hi⟩ := hc_cov (q⁻¹ * g) hqm
      have hqc_mem : q * c i ∈ Q₂ :=
        Finset.mem_image.mpr ⟨(q, i), Finset.mem_product.mpr ⟨hq, Finset.mem_univ i⟩, rfl⟩
      refine ⟨⟨q * c i, hqc_mem⟩, QuotientGroup.eq.mpr ?_⟩
      change (q * c i)⁻¹ * g ∈ N₂
      simpa [mul_inv_rev, mul_assoc] using hi
  let E : Fin L → Finset G := fun i ↦ S₁ * {c i}
  have hE_sub_block : ∀ i : Fin L, (E i : Set G) ⊆ (Q₁ : Set G) * {c i} := fun i ↦ by
    rw [Finset.coe_mul, Finset.coe_singleton]
    exact Set.mul_subset_mul_right (Finset.coe_subset.mpr hS₁_sub)
  have hFE_sub_block : ∀ i : Fin L, ((F : Set G) * (E i : Set G)) ⊆ (Q₁ : Set G) * {c i} :=
    fun i ↦ by
      rw [Finset.coe_mul, Finset.coe_singleton, ← mul_assoc]
      exact Set.mul_subset_mul_right hFS₁
  have hblock_sub_Q₂ : ∀ i : Fin L, (Q₁ : Set G) * {c i} ⊆ (Q₂ : Set G) := fun i g hg ↦ by
    obtain ⟨q, hq, _, rfl, rfl⟩ := Set.mem_mul.mp hg
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(q, i), Finset.mem_product.mpr ⟨hq, Finset.mem_univ i⟩, rfl⟩)
  have hpair_disj :
      Pairwise (fun i j : Fin L ↦ Disjoint ((F : Set G) * (E i : Set G)) (E j : Set G)) :=
    fun i j hij ↦ by
      refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ hij ?_
      obtain ⟨q₁, hq₁, _, rfl, heq₁⟩ := Set.mem_mul.mp (hFE_sub_block i hg₁)
      obtain ⟨q₂, hq₂, _, rfl, heq₂⟩ := Set.mem_mul.mp (hE_sub_block j hg₂)
      have heq : q₁ * c i = q₂ * c j := heq₁.trans heq₂.symm
      exact (hprod_inj hq₁ hq₂ (congrArg (fun x : G ↦ (x : G ⧸ N₂)) heq)).2
  have hfund_Q₂ : IsRightCosetFundamentalDomain N₂ Q₂ :=
    (isRightCosetFundamentalDomain_iff_bijective_quotient_mk N₂ Q₂).mpr hQ₂_bij
  have hcoset_disj := disjoint_specification_tiles_of_fundamentalDomain hfund_Q₂
    (fun i ↦ (hFE_sub_block i).trans (hblock_sub_Q₂ i))
    (fun i ↦ (hE_sub_block i).trans (hblock_sub_Q₂ i))
  exact ⟨N₂, L, c, Q₂, hN₂_norm, hN₂_fi, hL_ge, hQ₂_bij, hQ₂_card, hQ₂_sum, hpair_disj,
    hcoset_disj⟩

private lemma avg_mod_sub_avg_bound {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (a : Fin M → ℝ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ r : Fin M, |a r| ≤ B) :
    |((L : ℝ)⁻¹ * ∑ i : Fin L, a ⟨i.1 % M, Nat.mod_lt i.1 hM⟩) -
      (M : ℝ)⁻¹ * ∑ r : Fin M, a r| ≤ 2 * (M : ℝ) * B / L := by
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let q : ℕ := L / M
  have hqM_le : q * M ≤ L := Nat.div_mul_le_self L M
  have hrem_le : L - q * M ≤ M := by
    have hdiv : q * M + L % M = L := Nat.div_add_mod' L M
    have hlt : L % M < M := Nat.mod_lt L hM
    omega
  have hsum_blocks : ∀ t : ℕ, ∑ j ∈ Finset.range (t * M), a ⟨j % M, Nat.mod_lt j hM⟩ =
      (t : ℝ) * ∑ r : Fin M, a r := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ a ⟨(t * M + r) % M, Nat.mod_lt _ hM⟩)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ext; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  have hsplit : ∑ i : Fin L, a ⟨i.1 % M, Nat.mod_lt i.1 hM⟩ =
      (q : ℝ) * (∑ r : Fin M, a r) +
        ∑ j ∈ Finset.Ico (q * M) L, a ⟨j % M, Nat.mod_lt j hM⟩ := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ a ⟨j % M, Nat.mod_lt j hM⟩),
      ← Finset.sum_range_add_sum_Ico _ hqM_le, hsum_blocks q]
  let S_M : ℝ := ∑ r : Fin M, a r
  let R_rem : ℝ := ∑ j ∈ Finset.Ico (q * M) L, a ⟨j % M, Nat.mod_lt j hM⟩
  have hSM_le : |S_M| ≤ (M : ℝ) * B :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hB r)).trans_eq
      (by simp [nsmul_eq_mul])
  have hR_le : |R_rem| ≤ (M : ℝ) * B := by
    have h1 : |R_rem| ≤ #(Finset.Ico (q * M) L) * B :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hB _)).trans_eq
        (by simp [nsmul_eq_mul])
    have h2 : (#(Finset.Ico (q * M) L) : ℝ) ≤ M := by
      rw [Nat.card_Ico]; exact_mod_cast hrem_le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hB₀)
  have h1 : |((L : ℝ)⁻¹ * ((q : ℝ) * S_M)) - (M : ℝ)⁻¹ * S_M| ≤ (M : ℝ) * B / L := by
    have hcoeff : |(L : ℝ)⁻¹ * (q : ℝ) - (M : ℝ)⁻¹| ≤ (L : ℝ)⁻¹ := by
      have hsub_le : (L : ℝ) - (q : ℝ) * M ≤ M := by
        have hcast : ((L - q * M : ℕ) : ℝ) ≤ M := by exact_mod_cast hrem_le
        rwa [Nat.cast_sub hqM_le, Nat.cast_mul] at hcast
      have hsub_nn : 0 ≤ (L : ℝ) - (q : ℝ) * M := by
        have hcast : ((q * M : ℕ) : ℝ) ≤ L := by exact_mod_cast hqM_le
        rw [Nat.cast_mul] at hcast; linarith
      have heq : (L : ℝ)⁻¹ * (q : ℝ) - (M : ℝ)⁻¹ = -(((L : ℝ) - (q : ℝ) * M) / (L * M)) := by
        field_simp [hL_r.ne', hM_r.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg hsub_nn (by positivity))]
      calc ((L : ℝ) - (q : ℝ) * M) / (L * M)
          ≤ (M : ℝ) / (L * M) := div_le_div_of_nonneg_right hsub_le (by positivity)
        _ = (L : ℝ)⁻¹ := by field_simp [hL_r.ne', hM_r.ne']
    calc |((L : ℝ)⁻¹ * ((q : ℝ) * S_M)) - (M : ℝ)⁻¹ * S_M|
        = |((L : ℝ)⁻¹ * (q : ℝ) - (M : ℝ)⁻¹) * S_M| := by ring_nf
      _ = |(L : ℝ)⁻¹ * (q : ℝ) - (M : ℝ)⁻¹| * |S_M| := abs_mul _ _
      _ ≤ (L : ℝ)⁻¹ * ((M : ℝ) * B) := mul_le_mul hcoeff hSM_le (abs_nonneg _) (by positivity)
      _ = (M : ℝ) * B / L := by ring
  have h2 : |(L : ℝ)⁻¹ * R_rem| ≤ (M : ℝ) * B / L := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_r.le)]
    calc (L : ℝ)⁻¹ * |R_rem| ≤ (L : ℝ)⁻¹ * ((M : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hR_le (inv_nonneg.mpr hL_r.le)
      _ = (M : ℝ) * B / L := by ring
  rw [hsplit, show (L : ℝ)⁻¹ * ((q : ℝ) * S_M + R_rem) - (M : ℝ)⁻¹ * S_M =
    ((L : ℝ)⁻¹ * ((q : ℝ) * S_M) - (M : ℝ)⁻¹ * S_M) + (L : ℝ)⁻¹ * R_rem by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma shadowed_transversal_avg_lt {G X : Type*} [Group G] [DecidableEq G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    {Q₁ S₁ Q₂ : Finset G} (hQ₁_pos : (0 : ℝ) < #Q₁) (hS₁_sub : S₁ ⊆ Q₁)
    {B ε δ : ℝ} (hB_pos : 0 < B)
    (hQ₁_sdiff_lt : (#(Q₁ \ S₁) : ℝ) < min (1 / 2) (ε / (32 * B)) * #Q₁)
    {M L : ℕ} (hM : 0 < M) (hL_pos : 0 < L) (hL_gt : 32 * (M : ℝ) * B / ε < L)
    {c : Fin L → G} (hQ₂_card : #Q₂ = #Q₁ * L)
    (hQ₂_sum : ∀ φ : G → ℝ, ∑ g ∈ Q₂, φ g = ∑ i : Fin L, ∑ q ∈ Q₁, φ (q * c i))
    {η : Fin M → ProbabilityMeasure X} {x_pt : Fin M → X} {y : X} {ξ : C(X, ℝ)} {μ_int : ℝ}
    (hB : ∀ z : X, |ξ z| ≤ B) (huc : ∀ ⦃u v : X⦄, dist u v ≤ δ → |ξ u - ξ v| ≤ ε / 8)
    (hx_pt : ∀ r : Fin M,
      |((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ (q • x_pt r)) - ∫ z, ξ z ∂(η r : Measure X)| < ε / 8)
    (hy_shad : ∀ i : Fin L, ∀ s ∈ S₁ * {c i},
      dist (s • ((c i)⁻¹ • x_pt ⟨i.1 % M, Nat.mod_lt i.1 hM⟩)) (s • y) ≤ δ)
    (hη_avg : |((M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X)) - μ_int| < ε / 2) :
    |((#Q₂ : ℝ)⁻¹ * ∑ g ∈ Q₂, ξ (g • y)) - μ_int| < ε := by
  have hε : 0 < ε := by
    by_contra hle
    have hlt := hx_pt ⟨0, hM⟩
    linarith [abs_nonneg (((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ (q • x_pt ⟨0, hM⟩)) -
      ∫ z, ξ z ∂(η ⟨0, hM⟩ : Measure X))]
  have hL_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  let idx : Fin L → Fin M := fun i ↦ ⟨i.1 % M, Nat.mod_lt i.1 hM⟩
  have htile_err : ∀ i : Fin L,
      |((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ ((q * c i) • y)) -
        ∫ z, ξ z ∂(η (idx i) : Measure X)| < 5 * ε / 16 := fun i ↦ by
    have hsplit_diff : ∑ q ∈ Q₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i))) =
        (∑ q ∈ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))) +
          ∑ q ∈ Q₁ \ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i))) :=
      (add_comm _ _).trans (Finset.sum_sdiff hS₁_sub) |> Eq.symm
    have hS₁_err : |∑ q ∈ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))| ≤ #Q₁ * (ε / 8) := by
      have h1 : |∑ q ∈ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))| ≤ #S₁ * (ε / 8) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        have hd := hy_shad i (q * c i) (Finset.mul_mem_mul hq (Finset.mem_singleton_self (c i)))
        rw [mul_smul, smul_inv_smul, dist_comm] at hd
        exact huc hd
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hS₁_sub) (by positivity))
    have hrem_err : |∑ q ∈ Q₁ \ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))| ≤
        #(Q₁ \ S₁) * (2 * B) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      linarith [abs_sub (ξ ((q * c i) • y)) (ξ (q • x_pt (idx i))), hB ((q * c i) • y),
        hB (q • x_pt (idx i))]
    have hshad_part : |((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ ((q * c i) • y)) -
        ((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ (q • x_pt (idx i)))| < 3 * ε / 16 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, hsplit_diff, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hQ₁_pos.le)]
      have hbdy_lt : (#Q₁ : ℝ)⁻¹ * (#(Q₁ \ S₁) * (2 * B)) < ε / 16 := by
        have h1 := mul_lt_mul_of_pos_right hQ₁_sdiff_lt (by positivity : 0 < 2 * B)
        have h2 : min (1 / 2) (ε / (32 * B)) * (2 * B) ≤ ε / 16 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
            (by field_simp [hB_pos.ne']; ring)
        calc (#Q₁ : ℝ)⁻¹ * (#(Q₁ \ S₁) * (2 * B))
            < (#Q₁ : ℝ)⁻¹ * ((min (1 / 2) (ε / (32 * B)) * #Q₁) * (2 * B)) :=
              mul_lt_mul_of_pos_left h1 (inv_pos.mpr hQ₁_pos)
          _ = min (1 / 2) (ε / (32 * B)) * (2 * B) := by field_simp [hQ₁_pos.ne']
          _ ≤ ε / 16 := h2
      calc (#Q₁ : ℝ)⁻¹ * |(∑ q ∈ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))) +
              ∑ q ∈ Q₁ \ S₁, (ξ ((q * c i) • y) - ξ (q • x_pt (idx i)))|
          ≤ (#Q₁ : ℝ)⁻¹ * (#Q₁ * (ε / 8) + #(Q₁ \ S₁) * (2 * B)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hS₁_err hrem_err))
              (inv_nonneg.mpr hQ₁_pos.le)
        _ = ε / 8 + (#Q₁ : ℝ)⁻¹ * (#(Q₁ \ S₁) * (2 * B)) := by
            rw [mul_add, inv_mul_cancel_left₀ hQ₁_pos.ne']
        _ < 3 * ε / 16 := by linarith
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hshad_part (hx_pt (idx i))).trans_eq (by ring))
  have hQ₂_avg : (#Q₂ : ℝ)⁻¹ * ∑ g ∈ Q₂, ξ (g • y) =
      (L : ℝ)⁻¹ * ∑ i : Fin L, ((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ ((q * c i) • y)) := by
    rw [hQ₂_card, hQ₂_sum (fun g ↦ ξ (g • y)), Nat.cast_mul, mul_inv, mul_comm (#Q₁ : ℝ)⁻¹,
      mul_assoc, Finset.mul_sum]
  have hstep1 : |((#Q₂ : ℝ)⁻¹ * ∑ g ∈ Q₂, ξ (g • y)) -
      ((L : ℝ)⁻¹ * ∑ i : Fin L, ∫ z, ξ z ∂(η (idx i) : Measure X))| < 5 * ε / 16 := by
    rw [hQ₂_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hL_r.le)]
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL_pos
    have hsum_lt : ∑ i : Fin L, |((#Q₁ : ℝ)⁻¹ * ∑ q ∈ Q₁, ξ ((q * c i) • y)) -
        ∫ z, ξ z ∂(η (idx i) : Measure X)| < (L : ℝ) * (5 * ε / 16) := by
      simpa [nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin L))
        fun i _ ↦ htile_err i
    calc (L : ℝ)⁻¹ * |∑ i : Fin L, _| ≤ (L : ℝ)⁻¹ * ∑ i : Fin L, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL_r.le)
      _ < (L : ℝ)⁻¹ * ((L : ℝ) * (5 * ε / 16)) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hL_r)
      _ = 5 * ε / 16 := inv_mul_cancel_left₀ hL_r.ne' _
  have hstep2 : |((L : ℝ)⁻¹ * ∑ i : Fin L, ∫ z, ξ z ∂(η (idx i) : Measure X)) -
      ((M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X))| < ε / 16 := by
    have hbound_int : ∀ r : Fin M, |∫ z, ξ z ∂(η r : Measure X)| ≤ B := fun r ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono ((BoundedContinuousFunction.mkOfCompact ξ).integrable _).norm
          (integrable_const B) fun z ↦ by rw [Real.norm_eq_abs]; exact hB z).trans (by simp))
    have hmod := avg_mod_sub_avg_bound hM hL_pos
      (fun r ↦ ∫ z, ξ z ∂(η r : Measure X)) hB_pos.le hbound_int
    have hlt : 2 * (M : ℝ) * B / L < ε / 16 := by
      rw [div_lt_div_iff₀ hL_r (by norm_num : (0 : ℝ) < 16)]
      nlinarith [(div_lt_iff₀ hε).mp hL_gt]
    exact hmod.trans_lt hlt
  have htri12 := (abs_sub_le ((#Q₂ : ℝ)⁻¹ * ∑ g ∈ Q₂, ξ (g • y))
    ((L : ℝ)⁻¹ * ∑ i : Fin L, ∫ z, ξ z ∂(η (idx i) : Measure X))
    ((M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X))).trans_lt (add_lt_add hstep1 hstep2)
  have htri := (abs_sub_le ((#Q₂ : ℝ)⁻¹ * ∑ g ∈ Q₂, ξ (g • y))
    ((M : ℝ)⁻¹ * ∑ r : Fin M, ∫ z, ξ z ∂(η r : Measure X)) μ_int).trans_lt
      (add_lt_add htri12 hη_avg)
  linarith

end DensityHelpers

/-! ### 4. Weak-$^*$ density of periodic measures and residuality of ergodic measures -/

section MainDensityTheorem

/-- **Weak-$^*$ density of periodic measures (`HasFoelnerSets` version)**: for any continuous
action of an infinite countable residually finite group `G` admitting counting-measure Følner sets
on a compact Borel metric space `X` with the specification property, the periodic-orbit invariant
probability measures `periodicInvariantProbMeasures G X` are dense in `InvariantProbMeasure G X`. -/
theorem dense_periodicInvariantProbMeasures_of_hasFoelnerSets {G X : Type*} [Group G]
    [Countable G] [Infinite G] [Group.ResiduallyFinite G] (hF : TauCeti.HasFoelnerSets G)
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hspec : HasGroupSpecification G X) :
    Dense (periodicInvariantProbMeasures G X) := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · intro μ₀
    have huniv : (μ₀.1 : Measure X) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hEmpty, measure_empty] at huniv
    exact False.elim (zero_ne_one huniv)
  · classical
    intro μ₀
    rw [mem_closure_iff_nhds]
    intro U_sub hU_sub
    rw [nhds_subtype_eq_comap] at hU_sub
    obtain ⟨U, hU, hU_pre⟩ := Filter.mem_comap.mp hU_sub
    obtain ⟨W, ε, hε, hW_nhds⟩ := exists_finset_nhds_of_mem_nhds_prob hU
    obtain ⟨M, hM, η, hη_erg, hη_avg⟩ := exists_ergodic_average_approx μ₀ W hε
    let B : ℝ := 1 + ∑ ξ ∈ W, ‖ξ‖
    have hB_pos : 0 < B := by linarith [Finset.sum_nonneg (s := W) fun ξ _ ↦ norm_nonneg ξ]
    have hB : ∀ ξ ∈ W, ∀ z : X, |ξ z| ≤ B := fun ξ hξ z ↦ by
      have h1 : |ξ z| ≤ ‖ξ‖ := ContinuousMap.norm_coe_le_norm ξ z
      linarith [Finset.single_le_sum (fun f _ ↦ norm_nonneg f) hξ]
    obtain ⟨δ, hδ, huc⟩ := exists_uniform_delta_finset W (by positivity : 0 < ε / 8)
    obtain ⟨F, -, hF_spec⟩ := (hasGroupSpecification_iff.mp hspec) δ hδ
    have hex_erg : ∀ r : Fin M, ∃ (K : Finset G) (γ : ℝ), 0 < γ ∧
        ∀ Q : Finset G, Q.Nonempty → (∀ g ∈ K, (#((g • Q) ∆ Q) : ℝ) < γ * #Q) →
          ∃ x : X, ∀ ξ ∈ W,
            |((#Q : ℝ)⁻¹ * ∑ q ∈ Q, ξ (q • x)) - ∫ z, ξ z ∂(η r : Measure X)| < ε / 8 :=
      fun r ↦ @exists_foelner_threshold_of_ergodic G X _ _ _ _ _ _ _ _
        (η r : Measure X) inferInstance (hη_erg r) W (ε / 8) (by positivity)
    choose K_r γ_r hγ_r hK_r using hex_erg
    let K_erg : Finset G := Finset.univ.biUnion K_r
    have hM_univ : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let γ_erg : ℝ := Finset.univ.inf' hM_univ γ_r
    have hγ_erg : 0 < γ_erg := (Finset.lt_inf'_iff hM_univ).mpr fun r _ ↦ hγ_r r
    let γ_core : ℝ := min (1 / 2) (ε / (32 * B))
    have hγ_core : 0 < γ_core := lt_min (by norm_num) (div_pos hε (by positivity))
    let ε_foel : ℝ := min γ_erg (γ_core / (#F + 1))
    have hε_foel : 0 < ε_foel := lt_min hγ_erg (div_pos hγ_core (by positivity))
    obtain ⟨N₁, Q₁, hN₁_norm, hN₁_fi, -, hQ₁_bij, -, hQ₁_foel⟩ :=
      Group.exists_normal_finiteIndex_transversal_foelner hF (K_erg ∪ F⁻¹) hε_foel (⊤ : Subgroup G)
    have : N₁.Normal := hN₁_norm
    have : N₁.FiniteIndex := hN₁_fi
    obtain ⟨q₀, -⟩ := hQ₁_bij.2 (1 : G ⧸ N₁)
    have hQ₁_ne : Q₁.Nonempty := ⟨q₀.1, q₀.2⟩
    have hQ₁_pos : (0 : ℝ) < #Q₁ := Nat.cast_pos.mpr hQ₁_ne.card_pos
    choose x_pt hx_pt using fun r : Fin M ↦ hK_r r Q₁ hQ₁_ne fun g hg ↦
      (hQ₁_foel g (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hg⟩))).trans_le
        (mul_le_mul_of_nonneg_right
          ((min_le_left _ _).trans (Finset.inf'_le γ_r (Finset.mem_univ r))) hQ₁_pos.le)
    let S₁ : Finset G := Q₁.filter fun q ↦ ∀ f ∈ F, f * q ∈ Q₁
    have hS₁_sub : S₁ ⊆ Q₁ := Finset.filter_subset _ _
    have hFS₁ : ((F : Set G) * (S₁ : Set G)) ⊆ (Q₁ : Set G) := by
      rintro _ ⟨f, hf, q, hq, rfl⟩
      exact Finset.mem_coe.mpr ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2 f
        (Finset.mem_coe.mp hf))
    have hQ₁_sdiff_lt : (#(Q₁ \ S₁) : ℝ) < γ_core * #Q₁ := by
      have hcov : Q₁ \ S₁ ⊆ F.biUnion fun f ↦ (f⁻¹ • Q₁) ∆ Q₁ := fun q hq ↦ by
        have hqQ : q ∈ Q₁ := (Finset.mem_sdiff.mp hq).1
        have hnot : ¬ ∀ f ∈ F, f * q ∈ Q₁ := fun hall ↦
          (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqQ, hall⟩)
        push Not at hnot
        obtain ⟨f, hf, hfq⟩ := hnot
        refine Finset.mem_biUnion.mpr ⟨f, hf, mem_symmDiff.mpr (Or.inr ⟨hqQ, fun hsmul ↦ ?_⟩)⟩
        obtain ⟨q', hq', heq⟩ := mem_smul_finset.mp hsmul
        have hfq_eq : f * q = q' := by rw [← heq, smul_eq_mul, mul_inv_cancel_left]
        exact hfq (hfq_eq ▸ hq')
      calc (#(Q₁ \ S₁) : ℝ)
          ≤ #(F.biUnion fun f ↦ (f⁻¹ • Q₁) ∆ Q₁) := by exact_mod_cast Finset.card_le_card hcov
        _ ≤ ∑ f ∈ F, (#((f⁻¹ • Q₁) ∆ Q₁) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ F, ε_foel * #Q₁ := Finset.sum_le_sum fun f hf ↦
            (hQ₁_foel f⁻¹ (Finset.mem_union_right _ (Finset.inv_mem_inv hf))).le
        _ = (#F : ℝ) * (ε_foel * #Q₁) := by simp [nsmul_eq_mul]
        _ ≤ (#F : ℝ) * ((γ_core / (#F + 1)) * #Q₁) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ₁_pos.le) (Nat.cast_nonneg _)
        _ < γ_core * #Q₁ := by
            have hlt : (#F : ℝ) / (#F + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            calc (#F : ℝ) * ((γ_core / (#F + 1)) * #Q₁)
                = ((#F : ℝ) / (#F + 1)) * (γ_core * #Q₁) := by ring
              _ < 1 * (γ_core * #Q₁) := mul_lt_mul_of_pos_right hlt (mul_pos hγ_core hQ₁_pos)
              _ = γ_core * #Q₁ := one_mul _
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (32 * (M : ℝ) * B / ε)
    have hL_min_pos : 0 < max L₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
    obtain ⟨N₂, L, c, Q₂, _, hN₂_fi, hL_ge, hQ₂_bij, hQ₂_card, hQ₂_sum, hpair_disj, hcoset_disj⟩ :=
      exists_refined_transversal_tiles hF N₁ hQ₁_bij hS₁_sub hFS₁ hL_min_pos
    have : N₂.FiniteIndex := hN₂_fi
    have hL_pos : 0 < L := lt_of_lt_of_le hL_min_pos hL_ge
    have hL_gt : 32 * (M : ℝ) * B / ε < L :=
      lt_of_lt_of_le hL₀ (Nat.cast_le.mpr ((le_max_left L₀ 1).trans hL_ge))
    obtain ⟨y, hy_shad, hy_fix⟩ := hF_spec L hL_pos (fun i ↦ S₁ * {c i}) N₂ hpair_disj hcoset_disj
      (fun i ↦ (c i)⁻¹ • x_pt ⟨i.1 % M, Nat.mod_lt i.1 hM⟩)
    have hy_per : IsGroupPeriodicPoint G y := isGroupPeriodicPoint_of_subgroup_fixed N₂ hy_fix
    refine ⟨periodicOrbitInvariantProbMeasure G y hy_per,
      hU_pre (hW_nhds _ fun ξ hξ ↦ ?_), mem_periodicInvariantProbMeasures_iff.mpr ⟨y, hy_per, rfl⟩⟩
    rw [coe_periodicOrbitInvariantProbMeasure,
      integral_periodicOrbitProbMeasure_eq_transversal_avg' hy_per hy_fix hQ₂_bij
        ξ.continuous.stronglyMeasurable]
    exact shadowed_transversal_avg_lt hQ₁_pos hS₁_sub hB_pos hQ₁_sdiff_lt hM hL_pos hL_gt hQ₂_card
      hQ₂_sum (hB ξ hξ) (huc ξ hξ) (fun r ↦ hx_pt r ξ hξ) hy_shad (hη_avg ξ hξ)

section DiscreteAmenable

variable {G X : Type*} [Group G] [Countable G] [Infinite G] [Group.ResiduallyFinite G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [TauCeti.Amenable G]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **Weak-$^*$ density of periodic measures**: for any continuous action of an infinite countable
discrete residually finite amenable group `G` on a compact Borel metric space `X` with the
specification property, `periodicInvariantProbMeasures G X` is dense in `InvariantProbMeasure G X`.
-/
theorem dense_periodicInvariantProbMeasures (hspec : HasGroupSpecification G X) :
    Dense (periodicInvariantProbMeasures G X) :=
  dense_periodicInvariantProbMeasures_of_hasFoelnerSets TauCeti.Amenable.hasFoelnerSets hspec

/-- Every $G$-invariant Borel probability measure lies in the weak-$^*$ closure of
`periodicProbMeasures G X` inside `ProbabilityMeasure X`. -/
theorem invariantProbMeasures_subset_closure_periodicProbMeasures
    (hspec : HasGroupSpecification G X) :
    invariantProbMeasures G X ⊆ closure (periodicProbMeasures G X) := by
  intro μ hμ
  have hmem : (⟨μ, hμ⟩ : InvariantProbMeasure G X) ∈ closure (periodicInvariantProbMeasures G X) :=
    (dense_periodicInvariantProbMeasures hspec) ⟨μ, hμ⟩
  have himg : Subtype.val '' periodicInvariantProbMeasures G X ⊆ periodicProbMeasures G X := by
    rintro _ ⟨ν, hν, rfl⟩; exact mem_periodicInvariantProbMeasures_iff_coe.mp hν
  exact closure_mono himg
    (image_closure_subset_closure_image continuous_subtype_val ⟨⟨μ, hμ⟩, hmem, rfl⟩)

/-- Under the hypotheses of periodic-measure density, the weak-$^*$ closure of
`periodicProbMeasures G X` in `ProbabilityMeasure X` equals `invariantProbMeasures G X`. -/
theorem closure_periodicProbMeasures_eq_invariantProbMeasures
    (hspec : HasGroupSpecification G X) :
    closure (periodicProbMeasures G X) = invariantProbMeasures G X :=
  Subset.antisymm
    (closure_minimal (periodicProbMeasures_subset_invariantProbMeasures G X)
      isClosed_invariantProbMeasures)
    (invariantProbMeasures_subset_closure_periodicProbMeasures hspec)

/-- **Residuality of ergodic measures**: for any continuous action of an infinite countable
discrete residually finite amenable group `G` on a compact Borel metric space `X` with the
specification property, `ergodicInvariantProbMeasures G X` is residual in
`InvariantProbMeasure G X`. -/
theorem ergodicInvariantProbMeasures_mem_residual (hspec : HasGroupSpecification G X) :
    ergodicInvariantProbMeasures G X ∈ residual (InvariantProbMeasure G X) :=
  residual_of_dense_Gδ isGδ_ergodicInvariantProbMeasures
    ((dense_periodicInvariantProbMeasures hspec).mono
      (periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures G X))

/-- **Density of periodic measures and residuality of ergodic measures**: for any continuous action
of an infinite countable discrete residually finite amenable group `G` on a compact Borel metric
space `X` with the specification property, `periodicInvariantProbMeasures G X` is weak-$^*$ dense
in `InvariantProbMeasure G X` and `ergodicInvariantProbMeasures G X` is residual in
`InvariantProbMeasure G X`. -/
theorem dense_periodic_and_residual_ergodic (hspec : HasGroupSpecification G X) :
    Dense (periodicInvariantProbMeasures G X) ∧
      ergodicInvariantProbMeasures G X ∈ residual (InvariantProbMeasure G X) :=
  ⟨dense_periodicInvariantProbMeasures hspec, ergodicInvariantProbMeasures_mem_residual hspec⟩

end DiscreteAmenable

end MainDensityTheorem

/-! ### 5. Finite-group specification and sharpness of `[Infinite G]` -/

section FiniteGroupSharpness

/-- For any finite group `G` acting on a pseudometric space `X`, `HasGroupSpecification G X` holds
if and only if `X` is empty or `G` has a global fixed point in `X`. -/
theorem hasGroupSpecification_iff_of_finite {G X : Type*} [Group G] [Finite G]
    [PseudoMetricSpace X] [MulAction G X] :
    HasGroupSpecification G X ↔ IsEmpty X ∨ ∃ y₀ : X, ∀ g : G, g • y₀ = y₀ := by
  have := Fintype.ofFinite G
  rw [hasGroupSpecification_iff]
  constructor
  · intro hspec
    rcases isEmpty_or_nonempty X with hEmpty | hne
    · exact Or.inl hEmpty
    · obtain ⟨x₀⟩ := hne
      obtain ⟨F, -, hF⟩ := hspec 1 zero_lt_one
      obtain ⟨y₀, -, hfix⟩ := hF 1 zero_lt_one (fun _ ↦ ∅) ⊤
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
        (fun _ _ ↦ by simp) (fun _ ↦ x₀)
      exact Or.inr ⟨y₀, fun g ↦ hfix g (Subgroup.mem_top g)⟩
  · intro hcase ε hε
    refine ⟨Finset.univ, Finset.univ_nonempty, fun m hm F_sub H hdisj1 hdisj2 x ↦ ?_⟩
    rcases hcase with hEmpty | ⟨y₀, hy₀⟩
    · exact (IsEmpty.false (x ⟨0, hm⟩)).elim
    · by_cases hex : ∃ i₀ : Fin m, (F_sub i₀).Nonempty
      · obtain ⟨i₀, s₀, hs₀⟩ := hex
        have huniv : ((Finset.univ : Finset G) : Set G) * (F_sub i₀ : Set G) = Set.univ := by
          refine Set.eq_univ_of_forall fun g ↦ ?_
          exact ⟨g * s₀⁻¹, Finset.mem_coe.mpr (Finset.mem_univ _), s₀, hs₀,
            inv_mul_cancel_right g s₀⟩
        have hempty_other : ∀ j : Fin m, j ≠ i₀ → F_sub j = ∅ := fun j hj ↦ by
          rw [← Finset.coe_eq_empty]
          have hd : Disjoint (((Finset.univ : Finset G) : Set G) * (F_sub i₀ : Set G))
              (F_sub j : Set G) := hdisj1 hj.symm
          rwa [huniv, Set.univ_disjoint] at hd
        have hH_triv : ∀ s ∈ H, s = 1 := fun s hs ↦ by
          by_contra hs1
          have hd := hdisj2 i₀ i₀
          rw [huniv, Set.univ_disjoint] at hd
          have hmem : s₀ * s ∈ (F_sub i₀ : Set G) * ((H : Set G) \ {1}) :=
            ⟨s₀, hs₀, s, ⟨hs, hs1⟩, rfl⟩
          exact Set.eq_empty_iff_forall_notMem.mp hd (s₀ * s) hmem
        refine ⟨x i₀, fun j s hs ↦ ?_, fun s hs ↦ by rw [hH_triv s hs, one_smul]⟩
        by_cases hji : j = i₀
        · subst hji; simp [hε.le]
        · rw [hempty_other j hji] at hs; exact False.elim (Finset.notMem_empty s hs)
      · push Not at hex
        refine ⟨y₀, fun i s hs ↦ ?_, fun s _ ↦ hy₀ s⟩
        rw [hex i] at hs
        exact False.elim (Finset.notMem_empty s hs)

/-- Any action of a finite group `G` on a pseudometric space `X` possessing a global fixed point
satisfies `HasGroupSpecification G X` (witnessed by `F = Finset.univ`). -/
theorem hasGroupSpecification_of_finite {G X : Type*} [Group G] [Finite G]
    [PseudoMetricSpace X] [MulAction G X] (hfix : ∃ y₀ : X, ∀ g : G, g • y₀ = y₀) :
    HasGroupSpecification G X :=
  hasGroupSpecification_iff_of_finite.mpr (Or.inr hfix)

/-- Any action of a subsingleton group `G` (such as `PUnit`) on a pseudometric space `X` satisfies
`HasGroupSpecification G X` unconditionally. -/
theorem hasGroupSpecification_of_subsingleton {G X : Type*} [Group G] [Subsingleton G]
    [PseudoMetricSpace X] [MulAction G X] :
    HasGroupSpecification G X := by
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · exact hasGroupSpecification_iff_of_finite.mpr (Or.inl hEmpty)
  · obtain ⟨y₀⟩ := hne
    exact hasGroupSpecification_of_finite
      ⟨y₀, fun g ↦ by rw [Subsingleton.elim g 1, one_smul]⟩

/-- Continuity of the trivial `PUnit`-action on any topological space. -/
scoped instance instContinuousConstSMulPUnit.{u, v} {α : Type v} [TopologicalSpace α] :
    ContinuousConstSMul PUnit.{u + 1} α :=
  ⟨fun _ ↦ continuous_id⟩

/-- Measurability of the trivial `PUnit`-action on any measurable space. -/
scoped instance instMeasurableConstSMulPUnit.{u, v} {α : Type v} [MeasurableSpace α] :
    MeasurableConstSMul PUnit.{u + 1} α :=
  ⟨fun _ ↦ measurable_id⟩

/-- **Sharpness of the `[Infinite G]` assumption**: for the trivial finite amenable residually
finite group `PUnit` acting on `[0, 1]`, `HasGroupSpecification PUnit (Set.Icc (0 : ℝ) 1)` holds,
yet `periodicInvariantProbMeasures PUnit (Set.Icc (0 : ℝ) 1)` is not weak-$^*$ dense and
`ergodicInvariantProbMeasures PUnit (Set.Icc (0 : ℝ) 1)` is not residual in
`InvariantProbMeasure PUnit (Set.Icc (0 : ℝ) 1)`. -/
theorem not_dense_periodic_and_not_residual_ergodic_punit_unitInterval :
    HasGroupSpecification PUnit.{1} (Set.Icc (0 : ℝ) 1) ∧
      ¬ Dense (periodicInvariantProbMeasures PUnit.{1} (Set.Icc (0 : ℝ) 1)) ∧
      ergodicInvariantProbMeasures PUnit.{1} (Set.Icc (0 : ℝ) 1) ∉
        residual (InvariantProbMeasure PUnit.{1} (Set.Icc (0 : ℝ) 1)) := by
  let I := Set.Icc (0 : ℝ) 1
  refine ⟨hasGroupSpecification_of_subsingleton, ?_⟩
  let f_id : C(I, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
  let f_sq : C(I, ℝ) := ⟨fun x ↦ (x : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
  let varFn : InvariantProbMeasure PUnit.{1} I → ℝ := fun μ ↦
    (∫ x, f_sq x ∂(μ.1 : Measure I)) - (∫ x, f_id x ∂(μ.1 : Measure I)) ^ 2
  have hvar_cont : Continuous varFn :=
    ((ProbabilityMeasure.continuous_integral_continuousMap f_sq).comp continuous_subtype_val).sub
      (((ProbabilityMeasure.continuous_integral_continuousMap f_id).comp
        continuous_subtype_val).pow 2)
  let U_pos : Set (InvariantProbMeasure PUnit.{1} I) := {μ | 0 < varFn μ}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const hvar_cont
  let p0 : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p1 : I := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let ν₀ : ProbabilityMeasure I := ⟨Measure.dirac p0, Measure.dirac.isProbabilityMeasure⟩
  let ν₁ : ProbabilityMeasure I := ⟨Measure.dirac p1, Measure.dirac.isProbabilityMeasure⟩
  obtain ⟨hmp, hmi⟩ := integral_convex_combination_prob (ν₁ := ν₀) (ν₂ := ν₁)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let μ_mix : InvariantProbMeasure PUnit.{1} I :=
    ⟨⟨ENNReal.ofReal (1 / 2) • (ν₀ : Measure I) + ENNReal.ofReal (1 / 2) • (ν₁ : Measure I), hmp⟩,
      mem_invariantProbMeasures_iff.mpr ⟨fun _ _ _ ↦ rfl⟩⟩
  have hU_ne : U_pos.Nonempty := by
    have hmix_eval : ∀ f : C(I, ℝ),
        ∫ x, f x ∂(μ_mix.1 : Measure I) = (1 / 2 : ℝ) * f p0 + (1 / 2 : ℝ) * f p1 := fun f ↦ by
      change ∫ x, f x ∂(ENNReal.ofReal (1 / 2) • (ν₀ : Measure I) +
        ENNReal.ofReal (1 / 2) • (ν₁ : Measure I)) = _
      rw [hmi f]
      change (1 / 2 : ℝ) * ∫ x, f x ∂Measure.dirac p0 +
        (1 / 2 : ℝ) * ∫ x, f x ∂Measure.dirac p1 = _
      rw [integral_dirac, integral_dirac]
    refine ⟨μ_mix, ?_⟩
    change 0 < (∫ x, f_sq x ∂(μ_mix.1 : Measure I)) - (∫ x, f_id x ∂(μ_mix.1 : Measure I)) ^ 2
    rw [hmix_eval f_sq, hmix_eval f_id]
    simp [f_sq, f_id, p0, p1]; norm_num
  have hvar_zero_erg : ∀ μ ∈ ergodicInvariantProbMeasures PUnit.{1} I, varFn μ = 0 :=
    fun μ hμ ↦ by
      have herg : ErgodicSMul PUnit.{1} I (μ.1 : Measure I) :=
        mem_ergodicInvariantProbMeasures_iff.mp hμ
      obtain ⟨c, hc⟩ := @ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ I _ (μ.1 : Measure I)
        PUnit.{1} _ ℝ _ _ _ herg f_id f_id.continuous.measurable.nullMeasurable fun _ ↦ .rfl
      have hid_eq : ∫ x, f_id x ∂(μ.1 : Measure I) = c := by
        rw [integral_congr_ae hc]; simp [Function.const_apply]
      have hsq_ae : (fun x ↦ f_sq x) =ᵐ[(μ.1 : Measure I)] Function.const I (c ^ 2) := by
        filter_upwards [hc] with x hx
        change (f_id x) ^ 2 = c ^ 2; rw [hx, Function.const_apply]
      have hsq_eq : ∫ x, f_sq x ∂(μ.1 : Measure I) = c ^ 2 := by
        rw [integral_congr_ae hsq_ae]; simp [Function.const_apply]
      dsimp [varFn]; rw [hsq_eq, hid_eq, sub_self]
  have hnot_dense_erg : ¬ Dense (ergodicInvariantProbMeasures PUnit.{1} I) := fun hd ↦ by
    obtain ⟨μ, hμU, hμE⟩ := hd.inter_open_nonempty U_pos hU_open hU_ne
    have hpos : 0 < varFn μ := hμU
    rw [hvar_zero_erg μ hμE] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨fun hd_per ↦ hnot_dense_erg
    (hd_per.mono (periodicInvariantProbMeasures_subset_ergodicInvariantProbMeasures PUnit.{1} I)),
    fun hres ↦ hnot_dense_erg (dense_of_mem_residual hres)⟩

end FiniteGroupSharpness

end Papers.arxiv_1509_09202
