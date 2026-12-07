module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Nguyen Anh Tuan,
   Cao Tran Tu Hai, Nguyen Thi Mong Tuyen, "Classification of Real Solvable Lie Algebras Whose
   Simply Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits",
   arXiv:1504.04431 (v2), https://arxiv.org/abs/1504.04431. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Invariance
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Symplectic.Coadjoint
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Coadjoint Orbit Dimensions and Basic Structure of $\mathrm{MD}$-Algebras

Foundational definitions and structural theorems for real solvable Lie groups and Lie algebras
whose coadjoint orbits ($K$-orbits) have dimension zero or maximal dimension, formalized under
standard Lean axioms on top of the Kirillov--Kostant--Souriau and coadjoint-stabilizer theory of
`TauCeti` and the Frobenius/index theory of `PaperLib.Algebra.Lie.Frobenius.Basic`.

## Main declarations

* **Coadjoint orbit dimension and Kirillov bridge**: `coadjointOrbitDim`, `coadjointOrbitDim_def`,
  `maxCoadjointOrbitDim`, `maxCoadjointOrbitDim_def`, `coadjointOrbit`, `mem_coadjointOrbit_iff`,
  `ker_kirillovForm_eq_lieAnnihilator`, `coadjointOrbitDim_zero`, `coadjointOrbitDim_smul`,
  `coadjointOrbitDim_eq_finrank_sub`, `coadjointOrbitDim_eq_finrank_sub_functionalIndex`,
  `coadjointOrbitDim_eq_finrank_range_kirillovForm`, `even_coadjointOrbitDim`,
  `even_maxCoadjointOrbitDim`, `maxCoadjointOrbitDim_le_finrank`,
  `coadjointOrbitDim_le_maxCoadjointOrbitDim`, `exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim`,
  `coadjointOrbitDim_eq_maxCoadjointOrbitDim_iff_isIndexFunctional`,
  `coadjointOrbitDim_comp_lieEquiv`, `maxCoadjointOrbitDim_congr`, `coadjointOrbitDim_coprod`,
  `coadjointOrbitDim_prod_apply`, `maxCoadjointOrbitDim_prod`,
  `coadjointOrbitDim_eq_zero_of_isLieAbelian`, `coadjointOrbitDim_coprod_of_isLieAbelian`,
  `coadjointOrbitDim_prod_of_isLieAbelian`, `maxCoadjointOrbitDim_prod_of_isLieAbelian`,
  `coadjointOrbitDim_eq_zero_iff`, `maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian`,
  `lieSubalgebraOfSubgroup_stabilizer_coadjoint`,
  `map_lieSubalgebraOfSubgroup_stabilizer_eq_ker_kirillovForm`,
  `finrank_lieSubalgebraOfSubgroup_stabilizer`,
  `coadjointOrbitDim_groupLieAlgebra_eq_finrank_sub_stabilizer`,
  `coadjointOrbitDim_coadjointRepresentation_apply`, `coadjointOrbitDim_eq_of_mem_coadjointOrbit`.
* **$\mathrm{MD}$-groups, $\mathrm{MD}$-algebras, subclasses, and decomposability**:
  `IsMDAlgebra`, `isMDAlgebra_def`, `IsMDGroup`, `isMDGroup_def`, `isMDGroup_iff_isMDAlgebra`,
  `IsMDnAlgebra`, `isMDnAlgebra_def`, `IsMDnGroup`, `isMDnGroup_def`,
  `isMDnGroup_iff_isMDnAlgebra`, `IsMDnmAlgebra`, `isMDnmAlgebra_def`, `IsMDStarOne`,
  `isMDStarOne_def`, `isMDStarOne_iff_exists_isMDnmAlgebra`, `IsMDStarCodimOne`,
  `isMDStarCodimOne_def`, `isMDStarCodimOne_iff_exists_isMDnmAlgebra`, `IsMD2knAlgebra`,
  `isMD2knAlgebra_def`, `IsMD2kAlgebra`, `isMD2kAlgebra_def`, `isMD2kAlgebra_iff`,
  `IsMD2knGroup`, `isMD2knGroup_def`, `isMD2knGroup_iff_isMD2knAlgebra`, `IsMD2kGroup`,
  `isMD2kGroup_def`, `isMD2kGroup_iff_isMD2kAlgebra`, `derivedSeriesEquiv`,
  `finrank_derivedSeries_congr`, `IsMDAlgebra.of_lieEquiv`, `isMDAlgebra_iff_of_lieEquiv`,
  `isMDnAlgebra_iff_of_lieEquiv`, `isMDnmAlgebra_iff_of_lieEquiv`,
  `isMDStarOne_iff_of_lieEquiv`, `isMDStarCodimOne_iff_of_lieEquiv`,
  `isMD2knAlgebra_iff_of_lieEquiv`, `isMD2kAlgebra_iff_of_lieEquiv`,
  `isMDAlgebra_of_isLieAbelian`, `isMDAlgebra_prod_iff_of_isLieAbelian`,
  `IsDecomposable`, `isDecomposable_def`, `IsIndecomposable`, `isIndecomposable_def`,
  `isIndecomposable_iff_not_isDecomposable`, `isDecomposable_iff_exists_subalgebra_comm`,
  `lieEquivProdOfIsCompl`, `isDecomposable_prod`, `IsDecomposable.of_lieEquiv`,
  `isDecomposable_iff_of_lieEquiv`, `isIndecomposable_iff_of_lieEquiv`,
  `isDecomposable_iff_exists_prod_lieEquiv`.
* **Duflo--Vergne theorem and properties of $\mathrm{MD}$-algebras**:
  `isLieAbelian_lieAnnihilator_of_isIndexFunctional`,
  `isLieAbelian_lieAnnihilator_of_coadjointOrbitDim_eq_max`,
  `isLieAbelian_of_finrank_le_one`, `isSolvable_of_finrank_le_two`,
  `isMDAlgebra_of_finrank_le_three`, `isMDAlgebra_of_finrank_le_two`,
  `coadjointOrbitDim_eq_max_of_apply_ne_zero`, `isLieAbelian_derivedSeries_two_of_isMDAlgebra`,
  `derivedSeries_one_eq_bot_of_isNilpotent_of_codim_le_one`,
  `derivedSeries_two_eq_bot_of_codim_le_one`,
  `not_isMDAlgebra_of_finrank_derivedSeries_two_add_one_eq`,
  `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_sub_one`.

## Source correspondence

* `main.tex` §2.1 (Defs 2.1--2.3, Prop 2.4): Part 1.
* `main.tex` §2.2 (Defs 2.5--2.6, Rem 2.7, Props 2.8--2.10), §4.2 (decomposability), §5.1
  (Defs 5.1--5.2): Parts 2--3.

## Formalization notes

* Remarks 2.7, 2.11, and 4.4 of `arXiv:1504.04431v2` state that every real Lie algebra of
  dimension $n \le 3$ is an $\mathrm{MD}$-algebra without reiterating solvability. Because
  Definition 2.5 requires solvability, `isMDAlgebra_of_finrank_le_three` explicitly carries
  `[LieAlgebra.IsSolvable L]` (excluding non-solvable 3-dimensional simple Lie algebras), while
  `isMDAlgebra_of_finrank_le_two` proves the unconditional statement for $n \le 2$ via
  `isSolvable_of_finrank_le_two`.
-/

public section

open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_1504_04431

/-! ### Part 1: Coadjoint Orbit Dimension and Kirillov Form Bridge -/

/-- Algebraic dimension $\dim(\mathfrak{g} / \mathfrak{g}_F)$ of the coadjoint orbit through `F`. -/
noncomputable def coadjointOrbitDim (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    (F : Module.Dual ℝ L) : ℕ :=
  Module.finrank ℝ (L ⧸ (TauCeti.lieAnnihilator ℝ L F).toSubmodule)

/-- Maximal dimension $\dim \mathfrak{g} - \mathrm{ind}\,\mathfrak{g}$ of coadjoint orbits. -/
noncomputable def maxCoadjointOrbitDim (L : Type*) [LieRing L] [LieAlgebra ℝ L] : ℕ :=
  Module.finrank ℝ L - LieAlgebra.index ℝ L

section OrbitDimAlgebraic
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']

/-- Definitional unfolding of `coadjointOrbitDim`. -/
theorem coadjointOrbitDim_def (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F =
      Module.finrank ℝ (L ⧸ (TauCeti.lieAnnihilator ℝ L F).toSubmodule) := by rfl

/-- Definitional unfolding of `maxCoadjointOrbitDim`. -/
theorem maxCoadjointOrbitDim_def :
    maxCoadjointOrbitDim L = Module.finrank ℝ L - LieAlgebra.index ℝ L := by rfl

/-- The kernel of the Kirillov bilinear form $B_F(X, Y) = F([X, Y])$ equals $\mathfrak{g}_F$. -/
theorem ker_kirillovForm_eq_lieAnnihilator (F : Module.Dual ℝ L) :
    LinearMap.ker F.kirillovForm = (TauCeti.lieAnnihilator ℝ L F).toSubmodule := F.ker_kirillovForm

/-- The zero functional has coadjoint orbit dimension `0`. -/
@[simp, grind =]
theorem coadjointOrbitDim_zero : coadjointOrbitDim L (0 : Module.Dual ℝ L) = 0 := by
  have htop : (TauCeti.lieAnnihilator ℝ L (0 : Module.Dual ℝ L)).toSubmodule = ⊤ := by
    rw [← Module.Dual.ker_kirillovForm, Module.Dual.kirillovForm_zero, LinearMap.ker_zero]
  rw [coadjointOrbitDim_def, htop]
  have : Subsingleton (L ⧸ (⊤ : Submodule ℝ L)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- Scaling a functional by a nonzero real number preserves its coadjoint orbit dimension. -/
theorem coadjointOrbitDim_smul {c : ℝ} (hc : c ≠ 0) (F : Module.Dual ℝ L) :
    coadjointOrbitDim L (c • F) = coadjointOrbitDim L F := by
  have hker : (TauCeti.lieAnnihilator ℝ L (c • F)).toSubmodule =
      (TauCeti.lieAnnihilator ℝ L F).toSubmodule := by
    rw [← Module.Dual.ker_kirillovForm, ← Module.Dual.ker_kirillovForm,
      Module.Dual.ker_kirillovForm_smul (isUnit_iff_ne_zero.mpr hc)]
  rw [coadjointOrbitDim_def, coadjointOrbitDim_def, hker]

/-- Pulling back a functional along a Lie algebra isomorphism preserves orbit dimension. -/
theorem coadjointOrbitDim_comp_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') (F : Module.Dual ℝ L') :
    coadjointOrbitDim L (F.comp (e : L →ₗ[ℝ] L')) = coadjointOrbitDim L' F := by
  rw [coadjointOrbitDim_def, coadjointOrbitDim_def]
  exact (Module.Dual.quotientLieAnnihilatorEquiv F e.surjective rfl).finrank_eq

/-- The maximal coadjoint orbit dimension is invariant under Lie algebra isomorphism. -/
theorem maxCoadjointOrbitDim_congr (e : L ≃ₗ⁅ℝ⁆ L') :
    maxCoadjointOrbitDim L = maxCoadjointOrbitDim L' := by
  rw [maxCoadjointOrbitDim_def, maxCoadjointOrbitDim_def, e.toLinearEquiv.finrank_eq,
    LieAlgebra.index_congr e]

/-- Every functional on an abelian Lie algebra has coadjoint orbit dimension `0`. -/
@[simp, grind =]
theorem coadjointOrbitDim_eq_zero_of_isLieAbelian [IsLieAbelian L] (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F = 0 := by
  rw [coadjointOrbitDim_def, TauCeti.lieAnnihilator_eq_top ℝ L F, LieSubalgebra.top_toSubmodule]
  have : Subsingleton (L ⧸ (⊤ : Submodule ℝ L)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- The maximal coadjoint orbit dimension is bounded above by `finrank ℝ L`. -/
theorem maxCoadjointOrbitDim_le_finrank : maxCoadjointOrbitDim L ≤ Module.finrank ℝ L := by
  rw [maxCoadjointOrbitDim_def]; exact Nat.sub_le _ _

section FiniteDimensional
variable [FiniteDimensional ℝ L]

/-- On a finite-dimensional real Lie algebra,
$\dim \Omega_F = \dim \mathfrak{g} - \dim \mathfrak{g}_F$. -/
theorem coadjointOrbitDim_eq_finrank_sub (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F =
      Module.finrank ℝ L - Module.finrank ℝ (TauCeti.lieAnnihilator ℝ L F) := by
  have hq := Submodule.finrank_quotient_add_finrank (TauCeti.lieAnnihilator ℝ L F).toSubmodule
  have hsub : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ L F).toSubmodule =
      Module.finrank ℝ (TauCeti.lieAnnihilator ℝ L F) := rfl
  rw [coadjointOrbitDim_def]; omega

/-- `coadjointOrbitDim L F` equals `finrank ℝ L - LieAlgebra.functionalIndex F`. -/
theorem coadjointOrbitDim_eq_finrank_sub_functionalIndex (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F = Module.finrank ℝ L - LieAlgebra.functionalIndex F := by
  rw [coadjointOrbitDim_eq_finrank_sub, LieAlgebra.functionalIndex_eq_finrank_lieAnnihilator]

/-- On a finite-dimensional real Lie algebra, $\dim \Omega_F = \mathrm{rank}\,B_F$. -/
theorem coadjointOrbitDim_eq_finrank_range_kirillovForm (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F = Module.finrank ℝ (LinearMap.range F.kirillovForm) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker F.kirillovForm
  rw [F.ker_kirillovForm] at hrk
  have hq := Submodule.finrank_quotient_add_finrank (TauCeti.lieAnnihilator ℝ L F).toSubmodule
  rw [coadjointOrbitDim_def]; omega

/-- Every coadjoint orbit of a finite-dimensional real Lie algebra has even dimension. -/
theorem even_coadjointOrbitDim (F : Module.Dual ℝ L) : Even (coadjointOrbitDim L F) := by
  rw [coadjointOrbitDim_def]; exact F.even_finrank_quotient_lieAnnihilator

/-- The maximal coadjoint orbit dimension of a finite-dimensional real Lie algebra is even. -/
theorem even_maxCoadjointOrbitDim : Even (maxCoadjointOrbitDim L) := by
  rw [maxCoadjointOrbitDim_def]; exact LieAlgebra.even_finrank_sub_index

/-- Every coadjoint orbit has dimension at most `maxCoadjointOrbitDim L`. -/
theorem coadjointOrbitDim_le_maxCoadjointOrbitDim (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F ≤ maxCoadjointOrbitDim L := by
  rw [coadjointOrbitDim_eq_finrank_sub_functionalIndex, maxCoadjointOrbitDim_def]
  exact Nat.sub_le_sub_left (LieAlgebra.index_le_functionalIndex F) _

/-- There exists a linear functional attaining `maxCoadjointOrbitDim L`. -/
theorem exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim :
    ∃ F : Module.Dual ℝ L, coadjointOrbitDim L F = maxCoadjointOrbitDim L := by
  obtain ⟨F, hF⟩ := LieAlgebra.exists_functionalIndex_eq_index (K := ℝ) (L := L)
  exact ⟨F, by rw [coadjointOrbitDim_eq_finrank_sub_functionalIndex, maxCoadjointOrbitDim_def, hF]⟩

/-- `F` attains `maxCoadjointOrbitDim L` if and only if `F` is an index functional. -/
theorem coadjointOrbitDim_eq_maxCoadjointOrbitDim_iff_isIndexFunctional (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F = maxCoadjointOrbitDim L ↔ LieAlgebra.IsIndexFunctional F := by
  have hleF := LieAlgebra.functionalIndex_le_finrank F
  have hleI := LieAlgebra.index_le_finrank (K := ℝ) (L := L)
  rw [coadjointOrbitDim_eq_finrank_sub_functionalIndex, maxCoadjointOrbitDim_def,
    LieAlgebra.isIndexFunctional_def]; omega

/-- `coadjointOrbitDim L F = 0` iff `F` vanishes on the first derived ideal $\mathfrak{g}^1$. -/
theorem coadjointOrbitDim_eq_zero_iff (F : Module.Dual ℝ L) :
    coadjointOrbitDim L F = 0 ↔ ∀ u ∈ LieAlgebra.derivedSeries ℝ L 1, F u = 0 := by
  rw [coadjointOrbitDim_def, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff,
    ← Module.Dual.ker_kirillovForm, eq_top_iff]
  refine ⟨fun h u hu ↦ ?_, fun h x _ ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_)⟩
  · have hu' : u ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := hu
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hu'
    refine Submodule.span_induction (fun _ hz ↦ ?_) (map_zero F)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hu'
    rcases hz with ⟨x, y, rfl⟩
    simpa only [Module.Dual.kirillovForm_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp (h Submodule.mem_top)) y
  · rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply]
    exact h ⁅x, y⁆ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))

/-- A finite-dimensional real Lie algebra has `maxCoadjointOrbitDim L = 0` iff it is abelian. -/
theorem maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian :
    maxCoadjointOrbitDim L = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ?_⟩
  · let b := Module.Basis.ofVectorSpace ℝ L
    apply b.ext_elem; intro i; rw [map_zero, Finsupp.zero_apply]
    have hFi : coadjointOrbitDim L (b.coord i) = 0 :=
      Nat.eq_zero_of_le_zero ((coadjointOrbitDim_le_maxCoadjointOrbitDim (b.coord i)).trans_eq h0)
    exact (coadjointOrbitDim_eq_zero_iff (b.coord i)).mp hFi ⁅x, y⁆
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  · rw [maxCoadjointOrbitDim_def, LieAlgebra.index_of_isLieAbelian, Nat.sub_self]

end FiniteDimensional
end OrbitDimAlgebraic

section OrbitDimProducts
variable {L₁ L₂ A : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
  [LieRing A] [LieAlgebra ℝ A]

private theorem dual_eq_coprod (F : Module.Dual ℝ (L₁ × L₂)) :
    (F.comp (LinearMap.inl ℝ L₁ L₂)).coprod (F.comp (LinearMap.inr ℝ L₁ L₂)) = F := by
  ext x <;> simp

/-- Coadjoint orbit dimensions add across direct products for `F₁.coprod F₂`. -/
theorem coadjointOrbitDim_coprod [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
    (F₁ : Module.Dual ℝ L₁) (F₂ : Module.Dual ℝ L₂) :
    coadjointOrbitDim (L₁ × L₂) (F₁.coprod F₂) =
      coadjointOrbitDim L₁ F₁ + coadjointOrbitDim L₂ F₂ := by
  rw [coadjointOrbitDim_def, coadjointOrbitDim_def, coadjointOrbitDim_def]
  exact Module.Dual.finrank_quotient_lieAnnihilator_coprod F₁ F₂

/-- Coadjoint orbit dimension of an arbitrary functional on `L₁ × L₂` sums its components. -/
theorem coadjointOrbitDim_prod_apply [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
    (F : Module.Dual ℝ (L₁ × L₂)) :
    coadjointOrbitDim (L₁ × L₂) F =
      coadjointOrbitDim L₁ (F.comp (LinearMap.inl ℝ L₁ L₂)) +
        coadjointOrbitDim L₂ (F.comp (LinearMap.inr ℝ L₁ L₂)) := by
  conv_lhs => rw [← dual_eq_coprod F]; exact coadjointOrbitDim_coprod _ _

/-- Maximal coadjoint orbit dimension is additive over products of finite-dimensional algebras. -/
theorem maxCoadjointOrbitDim_prod [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂] :
    maxCoadjointOrbitDim (L₁ × L₂) = maxCoadjointOrbitDim L₁ + maxCoadjointOrbitDim L₂ := by
  apply le_antisymm
  · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L₁ × L₂)
    rw [← hF, coadjointOrbitDim_prod_apply]
    exact add_le_add (coadjointOrbitDim_le_maxCoadjointOrbitDim _)
      (coadjointOrbitDim_le_maxCoadjointOrbitDim _)
  · obtain ⟨F₁, hF₁⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L₁)
    obtain ⟨F₂, hF₂⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L₂)
    rw [← hF₁, ← hF₂, ← coadjointOrbitDim_coprod]; exact coadjointOrbitDim_le_maxCoadjointOrbitDim _

/-- On `L₁ × A` with abelian `A`, `coadjointOrbitDim` of `F.coprod G` depends only on `F`. -/
@[simp, grind =]
theorem coadjointOrbitDim_coprod_of_isLieAbelian [IsLieAbelian A]
    (F : Module.Dual ℝ L₁) (G : Module.Dual ℝ A) :
    coadjointOrbitDim (L₁ × A) (F.coprod G) = coadjointOrbitDim L₁ F := by
  rw [coadjointOrbitDim_def, coadjointOrbitDim_def]
  have htop : (TauCeti.lieAnnihilator ℝ A G).toSubmodule = ⊤ := by
    rw [TauCeti.lieAnnihilator_eq_top ℝ A G, LieSubalgebra.top_toSubmodule]
  have : Subsingleton (A ⧸ (TauCeti.lieAnnihilator ℝ A G).toSubmodule) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  let e₂ : ((L₁ ⧸ (TauCeti.lieAnnihilator ℝ L₁ F).toSubmodule) ×
      (A ⧸ (TauCeti.lieAnnihilator ℝ A G).toSubmodule)) ≃ₗ[ℝ]
      (L₁ ⧸ (TauCeti.lieAnnihilator ℝ L₁ F).toSubmodule) :=
    { toLinearMap := LinearMap.fst ℝ _ _, invFun := fun x ↦ (x, 0)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y), right_inv := fun _ ↦ rfl }
  exact ((F.quotientLieAnnihilatorProdEquiv G).trans e₂).finrank_eq

/-- On `L₁ × A` with abelian `A`, `coadjointOrbitDim` equals the orbit dimension on `L₁`. -/
theorem coadjointOrbitDim_prod_of_isLieAbelian [IsLieAbelian A] (F : Module.Dual ℝ (L₁ × A)) :
    coadjointOrbitDim (L₁ × A) F = coadjointOrbitDim L₁ (F.comp (LinearMap.inl ℝ L₁ A)) := by
  conv_lhs => rw [← dual_eq_coprod F]; exact coadjointOrbitDim_coprod_of_isLieAbelian _ _

/-- Adding a finite-dimensional abelian direct factor leaves `maxCoadjointOrbitDim` unchanged. -/
@[simp, grind =]
theorem maxCoadjointOrbitDim_prod_of_isLieAbelian [FiniteDimensional ℝ L₁]
    [FiniteDimensional ℝ A] [IsLieAbelian A] :
    maxCoadjointOrbitDim (L₁ × A) = maxCoadjointOrbitDim L₁ := by
  rw [maxCoadjointOrbitDim_prod, (maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian (L := A)).mpr
    inferInstance, add_zero]

end OrbitDimProducts

section LieGroupBridge
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The coadjoint orbit ($K$-orbit) $\Omega_F = \{K(g) F \mid g \in G\}$ of `F`. -/
noncomputable def coadjointOrbit (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) : Set (Module.Dual ℝ (GroupLieAlgebra I G)) :=
  Set.range fun g : G ↦ TauCeti.Lie.coadjointRepresentation ℝ I G g F

/-- Membership in `coadjointOrbit I G F`. -/
@[simp, grind =]
theorem mem_coadjointOrbit_iff {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {F F' : Module.Dual ℝ (GroupLieAlgebra I G)} :
    F' ∈ coadjointOrbit I G F ↔ ∃ g : G, TauCeti.Lie.coadjointRepresentation ℝ I G g F = F' := by
  rfl

section FiniteDimLieGroup
variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- `coadjointOrbitDim` is invariant under the coadjoint action of `G`. -/
@[simp, grind =]
theorem coadjointOrbitDim_coadjointRepresentation_apply (g : G)
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim (GroupLieAlgebra I G) (TauCeti.Lie.coadjointRepresentation ℝ I G g F) =
      coadjointOrbitDim (GroupLieAlgebra I G) F := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcomp : (TauCeti.Lie.coadjointRepresentation ℝ I G g F).comp
      (TauCeti.Lie.tangentAd (I := I) g : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G) = F :=
    TauCeti.Lie.coadjointRepresentation_apply_comp_tangentAd g F
  rw [← coadjointOrbitDim_comp_lieEquiv (TauCeti.Lie.tangentAd (I := I) g), hcomp]

/-- Every point `F'` on `coadjointOrbit I G F` has the same `coadjointOrbitDim` as `F`. -/
theorem coadjointOrbitDim_eq_of_mem_coadjointOrbit
    {F F' : Module.Dual ℝ (GroupLieAlgebra I G)} (hF' : F' ∈ coadjointOrbit I G F) :
    coadjointOrbitDim (GroupLieAlgebra I G) F' = coadjointOrbitDim (GroupLieAlgebra I G) F := by
  rw [mem_coadjointOrbit_iff] at hF'; rcases hF' with ⟨g, rfl⟩
  exact coadjointOrbitDim_coadjointRepresentation_apply g F

section T2Stabilizer
variable [T2Space G]

/-- The Lie algebra of the coadjoint stabilizer subgroup $G_F$ equals the pullback of
$\mathfrak{g}_F$. -/
theorem lieSubalgebraOfSubgroup_stabilizer_coadjoint (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
        ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F) =
      (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom :=
  TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
    BoundarylessManifold.isInteriorPoint

/-- Under evaluation at `1`, $\mathrm{Lie}(G_F)$ maps onto $\ker B_F$. -/
theorem map_lieSubalgebraOfSubgroup_stabilizer_eq_ker_kirillovForm
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
        ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F)).map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule =
      LinearMap.ker F.kirillovForm := by
  rw [lieSubalgebraOfSubgroup_stabilizer_coadjoint, F.ker_kirillovForm]
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  ext ξ; refine ⟨fun h ↦ ?_, fun hξ ↦ ?_⟩
  · rcases Submodule.mem_map.mp h with ⟨X, hX, hXe⟩
    have hX' : e X ∈ TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F := hX; exact hXe ▸ hX'
  · refine Submodule.mem_map.mpr ⟨e.symm ξ, ?_, e.apply_symm_apply ξ⟩
    change e (e.symm ξ) ∈ TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F
    rwa [e.apply_symm_apply]

/-- Dimension equality $\dim \mathrm{Lie}(G_F) = \dim \mathfrak{g}_F$ on `G`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
        ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F)) =
      Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hsub := map_lieSubalgebraOfSubgroup_stabilizer_eq_ker_kirillovForm (I := I) (G := G) F
  rw [F.ker_kirillovForm] at hsub
  have hmap : ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
      ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F)).toSubmodule).map
        e.toLinearEquiv.toLinearMap =
      (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F).toSubmodule := by rw [← hsub]; rfl
  change Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
      ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F)).toSubmodule =
    Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F).toSubmodule
  rw [← hmap]; exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

/-- Geometric orbit-stabilizer dimension formula
$\dim \Omega_F = \dim \mathfrak{g} - \dim \mathrm{Lie}(G_F)$. -/
theorem coadjointOrbitDim_groupLieAlgebra_eq_finrank_sub_stabilizer
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim (GroupLieAlgebra I G) F =
      Module.finrank ℝ (GroupLieAlgebra I G) -
        Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)
          ((TauCeti.Lie.coadjointRepresentation ℝ I G).stabilizer F)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [coadjointOrbitDim_eq_finrank_sub, finrank_lieSubalgebraOfSubgroup_stabilizer]

end T2Stabilizer
end FiniteDimLieGroup
end LieGroupBridge

/-! ### Part 2: $\mathrm{MD}$-Groups, $\mathrm{MD}$-Algebras, Subclasses, and Decomposability -/

/-- A real Lie algebra `L` is an **$\mathrm{MD}$-algebra** if it is finite-dimensional, solvable,
and every coadjoint orbit has dimension `0` or `maxCoadjointOrbitDim L`. -/
def IsMDAlgebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
    ∀ F : Module.Dual ℝ L,
      coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = maxCoadjointOrbitDim L
/-- Definitional unfolding of `IsMDAlgebra`. -/
theorem isMDAlgebra_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDAlgebra L ↔ FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
      ∀ F : Module.Dual ℝ L,
        coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = maxCoadjointOrbitDim L := by rfl

/-- An `n`-dimensional $\mathrm{MD}$-algebra ($\mathrm{MD}n$-algebra). -/
def IsMDnAlgebra (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsMDAlgebra L ∧ Module.finrank ℝ L = n
/-- Definitional unfolding of `IsMDnAlgebra`. -/
theorem isMDnAlgebra_def (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDnAlgebra n L ↔ IsMDAlgebra L ∧ Module.finrank ℝ L = n := by rfl

/-- An $\mathrm{MD}(n, m)$-algebra: an `n`-dimensional $\mathrm{MD}$-algebra whose first derived
ideal $\mathfrak{g}^1 = [\mathfrak{g}, \mathfrak{g}]$ has dimension `m` with `0 < m < n`. -/
def IsMDnmAlgebra (n m : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsMDnAlgebra n L ∧ 0 < m ∧ m < n ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = m
/-- Definitional unfolding of `IsMDnmAlgebra`. -/
theorem isMDnmAlgebra_def (n m : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDnmAlgebra n m L ↔
      IsMDnAlgebra n L ∧ 0 < m ∧ m < n ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = m := by
  rfl

/-- An $\mathrm{MD}(*, 1)$-algebra: an $\mathrm{MD}$-algebra with `1`-dimensional derived ideal. -/
def IsMDStarOne (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsMDAlgebra L ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1
/-- Definitional unfolding of `IsMDStarOne`. -/
theorem isMDStarOne_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDStarOne L ↔ IsMDAlgebra L ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1 := by rfl

/-- An $\mathrm{MD}(*, * - 1)$-algebra: an $\mathrm{MD}$-algebra with nontrivial codimension-`1`
derived ideal. -/
def IsMDStarCodimOne (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsMDAlgebra L ∧ 0 < Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ∧
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L
/-- Definitional unfolding of `IsMDStarCodimOne`. -/
theorem isMDStarCodimOne_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDStarCodimOne L ↔
      IsMDAlgebra L ∧ 0 < Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ∧
        Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L := by rfl

/-- An $\mathrm{MD}^{2k}n$-algebra: an `n`-dimensional $\mathrm{MD}$-algebra with
`maxCoadjointOrbitDim L = 2 * k` and `0 < 2 * k < n`. -/
def IsMD2knAlgebra (k n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsMDnAlgebra n L ∧ 0 < 2 * k ∧ 2 * k < n ∧ maxCoadjointOrbitDim L = 2 * k
/-- Definitional unfolding of `IsMD2knAlgebra`. -/
theorem isMD2knAlgebra_def (k n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMD2knAlgebra k n L ↔
      IsMDnAlgebra n L ∧ 0 < 2 * k ∧ 2 * k < n ∧ maxCoadjointOrbitDim L = 2 * k := by rfl

/-- An $\mathrm{MD}^{2k}$-algebra: an $\mathrm{MD}^{2k}n$-algebra of some finite dimension `n`. -/
def IsMD2kAlgebra (k : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  ∃ n : ℕ, IsMD2knAlgebra k n L
/-- Definitional unfolding of `IsMD2kAlgebra`. -/
theorem isMD2kAlgebra_def (k : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMD2kAlgebra k L ↔ ∃ n : ℕ, IsMD2knAlgebra k n L := by rfl

/-- Direct characterization of `IsMD2kAlgebra k L` without the existential dimension witness. -/
theorem isMD2kAlgebra_iff (k : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMD2kAlgebra k L ↔
      IsMDAlgebra L ∧ 0 < 2 * k ∧ 2 * k < Module.finrank ℝ L ∧ maxCoadjointOrbitDim L = 2 * k := by
  rw [isMD2kAlgebra_def]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [isMD2knAlgebra_def, isMDnAlgebra_def] at h; exact
      ⟨h.1.1, h.2.1, h.1.2 ▸ h.2.2.1, h.2.2.2⟩,
    fun ⟨hMD, hk0, hkn, hmax⟩ ↦ ⟨Module.finrank ℝ L, by
      rw [isMD2knAlgebra_def, isMDnAlgebra_def]; exact ⟨⟨hMD, rfl⟩, hk0, hkn, hmax⟩⟩⟩

section MDGroups
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A finite-dimensional smooth real Lie group `G` is an **$\mathrm{MD}$-group** if its Lie algebra
is solvable and every $K$-orbit has dimension `0` or maximal dimension. -/
def IsMDGroup (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
    ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
      coadjointOrbitDim (GroupLieAlgebra I G) F = 0 ∨
        coadjointOrbitDim (GroupLieAlgebra I G) F = maxCoadjointOrbitDim (GroupLieAlgebra I G)
/-- Definitional unfolding of `IsMDGroup`. -/
theorem isMDGroup_def (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMDGroup I G ↔ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
      ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
        coadjointOrbitDim (GroupLieAlgebra I G) F = 0 ∨
          coadjointOrbitDim (GroupLieAlgebra I G) F =
            maxCoadjointOrbitDim (GroupLieAlgebra I G) := by rfl

/-- An `n`-dimensional smooth real $\mathrm{MD}$-group ($\mathrm{MD}n$-group). -/
def IsMDnGroup (n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  IsMDGroup I G ∧ Module.finrank ℝ (GroupLieAlgebra I G) = n
/-- Definitional unfolding of `IsMDnGroup`. -/
theorem isMDnGroup_def (n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMDnGroup n I G ↔ IsMDGroup I G ∧ Module.finrank ℝ (GroupLieAlgebra I G) = n := by rfl

/-- An $\mathrm{MD}^{2k}n$-group: an `n`-dimensional $\mathrm{MD}$-group with maximal $K$-orbit
dimension `2 * k` (`0 < 2 * k < n`). -/
def IsMD2knGroup (k n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  IsMDnGroup n I G ∧ 0 < 2 * k ∧ 2 * k < n ∧ maxCoadjointOrbitDim (GroupLieAlgebra I G) = 2 * k
/-- Definitional unfolding of `IsMD2knGroup`. -/
theorem isMD2knGroup_def (k n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMD2knGroup k n I G ↔ IsMDnGroup n I G ∧ 0 < 2 * k ∧ 2 * k < n ∧
      maxCoadjointOrbitDim (GroupLieAlgebra I G) = 2 * k := by rfl

/-- An $\mathrm{MD}^{2k}$-group: an $\mathrm{MD}^{2k}n$-group of some finite dimension `n`. -/
def IsMD2kGroup (k : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  ∃ n : ℕ, IsMD2knGroup k n I G
/-- Definitional unfolding of `IsMD2kGroup`. -/
theorem isMD2kGroup_def (k : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMD2kGroup k I G ↔ ∃ n : ℕ, IsMD2knGroup k n I G := by rfl

/-- `IsMDGroup I G` is equivalent to `IsMDAlgebra (GroupLieAlgebra I G)`. -/
theorem isMDGroup_iff_isMDAlgebra (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMDGroup I G ↔ IsMDAlgebra (GroupLieAlgebra I G) := by
  rw [isMDGroup_def, isMDAlgebra_def]
  have hfd : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact ⟨fun ⟨hs, ho⟩ ↦ ⟨hfd, hs, ho⟩, fun ⟨_, hs, ho⟩ ↦ ⟨hs, ho⟩⟩

/-- Equivalence between `IsMDnGroup n I G` and `IsMDnAlgebra n (GroupLieAlgebra I G)`. -/
theorem isMDnGroup_iff_isMDnAlgebra (n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMDnGroup n I G ↔ IsMDnAlgebra n (GroupLieAlgebra I G) := by
  rw [isMDnGroup_def, isMDnAlgebra_def, isMDGroup_iff_isMDAlgebra]

/-- Equivalence between `IsMD2knGroup k n I G` and `IsMD2knAlgebra k n (GroupLieAlgebra I G)`. -/
theorem isMD2knGroup_iff_isMD2knAlgebra (k n : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMD2knGroup k n I G ↔ IsMD2knAlgebra k n (GroupLieAlgebra I G) := by
  rw [isMD2knGroup_def, isMD2knAlgebra_def, isMDnGroup_iff_isMDnAlgebra]

/-- Equivalence between `IsMD2kGroup k I G` and `IsMD2kAlgebra k (GroupLieAlgebra I G)`. -/
theorem isMD2kGroup_iff_isMD2kAlgebra (k : ℕ) (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsMD2kGroup k I G ↔ IsMD2kAlgebra k (GroupLieAlgebra I G) := by
  rw [isMD2kGroup_def, isMD2kAlgebra_def]
  exact exists_congr fun n ↦ isMD2knGroup_iff_isMD2knAlgebra k n I G

end MDGroups

section SubclassEquivalencesAndTransport
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']

/-- Every real Lie algebra of dimension at most `1` is abelian. -/
theorem isLieAbelian_of_finrank_le_one [FiniteDimensional ℝ L] (h : Module.finrank ℝ L ≤ 1) :
    IsLieAbelian L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have : Subsingleton L := Module.finrank_zero_iff.mp h0; exact ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp h1; refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hv x; obtain ⟨b, rfl⟩ := hv y
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private theorem derivedSeries_one_eq_bot_of_isLieAbelian [IsLieAbelian L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊥ := by
  rw [eq_bot_iff]; intro w hw
  have hw' : w ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := hw
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
  refine Submodule.span_induction (fun _ hz ↦ ?_) (zero_mem _)
    (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hw'
  rcases hz with ⟨x, y, rfl⟩; rw [trivial_lie_zero]; exact zero_mem _

/-- `L` is an $\mathrm{MD}(*, 1)$-algebra iff it is an $\mathrm{MD}(n, 1)$-algebra for some `n`. -/
theorem isMDStarOne_iff_exists_isMDnmAlgebra :
    IsMDStarOne L ↔ ∃ n : ℕ, IsMDnmAlgebra n 1 L := by
  rw [isMDStarOne_def]; refine ⟨fun ⟨hMD, h1⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
  · rw [isMDAlgebra_def] at hMD; have hfd : FiniteDimensional ℝ L := hMD.1
    have hgt : 1 < Module.finrank ℝ L := by
      by_contra! hle; have hab : IsLieAbelian L := isLieAbelian_of_finrank_le_one hle
      rw [derivedSeries_one_eq_bot_of_isLieAbelian] at h1
      have h0 : Module.finrank ℝ (⊥ : LieIdeal ℝ L) = 0 := Module.finrank_zero_of_subsingleton
      omega
    exact ⟨Module.finrank ℝ L, by
      rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
      exact ⟨⟨hMD, rfl⟩, Nat.zero_lt_one, hgt, h1⟩⟩
  · rw [isMDnmAlgebra_def, isMDnAlgebra_def] at h; exact ⟨h.1.1, h.2.2.2⟩

/-- `L` is an $\mathrm{MD}(*, * - 1)$-algebra iff it is an $\mathrm{MD}(n, n - 1)$-algebra for
some `n`. -/
theorem isMDStarCodimOne_iff_exists_isMDnmAlgebra :
    IsMDStarCodimOne L ↔ ∃ n : ℕ, IsMDnmAlgebra n (n - 1) L := by
  rw [isMDStarCodimOne_def]
  refine ⟨fun ⟨hMD, hpos, hcod⟩ ↦ ⟨Module.finrank ℝ L, ?_⟩, fun ⟨n, h⟩ ↦ ?_⟩
  · rw [isMDnmAlgebra_def, isMDnAlgebra_def]; exact ⟨⟨hMD, rfl⟩, by omega, by omega, by omega⟩
  · rw [isMDnmAlgebra_def, isMDnAlgebra_def] at h
    exact ⟨h.1.1, h.2.2.2 ▸ h.2.1, by have := h.1.2; have := h.2.1; have := h.2.2.2; omega⟩

/-- A Lie algebra isomorphism induces an isomorphism between the `k`-th derived ideals. -/
noncomputable def derivedSeriesEquiv (e : L ≃ₗ⁅ℝ⁆ L') (k : ℕ) :
    LieAlgebra.derivedSeries ℝ L k ≃ₗ⁅ℝ⁆ LieAlgebra.derivedSeries ℝ L' k :=
  have hmap : (LieAlgebra.derivedSeries ℝ L k).map e.toLieHom = LieAlgebra.derivedSeries ℝ L' k :=
    LieIdeal.derivedSeries_map_eq k e.surjective
  { toFun := fun x ↦ ⟨e x.1, hmap ▸ LieIdeal.mem_map x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, by
      have hm := LieIdeal.mem_map (f := e.symm.toLieHom) y.2
      rwa [LieIdeal.derivedSeries_map_eq k e.symm.surjective] at hm⟩
    map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
    map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1)
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- A Lie algebra isomorphism preserves the dimensions of all derived ideals. -/
theorem finrank_derivedSeries_congr (e : L ≃ₗ⁅ℝ⁆ L') (k : ℕ) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L k) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L' k) :=
  (derivedSeriesEquiv e k).toLinearEquiv.finrank_eq

/-- Transport of `IsMDAlgebra` along a Lie algebra isomorphism. -/
theorem IsMDAlgebra.of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') (h : IsMDAlgebra L) : IsMDAlgebra L' := by
  rw [isMDAlgebra_def] at h ⊢; rcases h with ⟨hfd, hsolv, horb⟩; let _ := hfd
  refine ⟨Module.Finite.equiv e.toLinearEquiv,
    (LieAlgebra.solvable_iff_equiv_solvable e).mp hsolv, fun F ↦ ?_⟩
  rw [← coadjointOrbitDim_comp_lieEquiv e F, ← maxCoadjointOrbitDim_congr e]
  exact horb (F.comp (e : L →ₗ[ℝ] L'))

/-- Being an $\mathrm{MD}$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDAlgebra_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') : IsMDAlgebra L ↔ IsMDAlgebra L' :=
  ⟨IsMDAlgebra.of_lieEquiv e, IsMDAlgebra.of_lieEquiv e.symm⟩
/-- Being an $\mathrm{MD}n$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDnAlgebra_iff_of_lieEquiv (n : ℕ) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMDnAlgebra n L ↔ IsMDnAlgebra n L' := by
  rw [isMDnAlgebra_def, isMDnAlgebra_def, isMDAlgebra_iff_of_lieEquiv e,
    e.toLinearEquiv.finrank_eq]
/-- Being an $\mathrm{MD}(n, m)$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDnmAlgebra_iff_of_lieEquiv (n m : ℕ) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMDnmAlgebra n m L ↔ IsMDnmAlgebra n m L' := by
  rw [isMDnmAlgebra_def, isMDnmAlgebra_def, isMDnAlgebra_iff_of_lieEquiv n e,
    finrank_derivedSeries_congr e 1]
/-- Being an $\mathrm{MD}(*, 1)$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDStarOne_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') : IsMDStarOne L ↔ IsMDStarOne L' := by
  rw [isMDStarOne_def, isMDStarOne_def, isMDAlgebra_iff_of_lieEquiv e,
    finrank_derivedSeries_congr e 1]
/-- Being an $\mathrm{MD}(*, * - 1)$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDStarCodimOne_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMDStarCodimOne L ↔ IsMDStarCodimOne L' := by
  rw [isMDStarCodimOne_def, isMDStarCodimOne_def, isMDAlgebra_iff_of_lieEquiv e,
    finrank_derivedSeries_congr e 1, e.toLinearEquiv.finrank_eq]
/-- Being an $\mathrm{MD}^{2k}n$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMD2knAlgebra_iff_of_lieEquiv (k n : ℕ) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMD2knAlgebra k n L ↔ IsMD2knAlgebra k n L' := by
  rw [isMD2knAlgebra_def, isMD2knAlgebra_def, isMDnAlgebra_iff_of_lieEquiv n e,
    maxCoadjointOrbitDim_congr e]
/-- Being an $\mathrm{MD}^{2k}$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMD2kAlgebra_iff_of_lieEquiv (k : ℕ) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMD2kAlgebra k L ↔ IsMD2kAlgebra k L' := by
  rw [isMD2kAlgebra_def, isMD2kAlgebra_def]
  exact exists_congr fun n ↦ isMD2knAlgebra_iff_of_lieEquiv k n e

/-- Every finite-dimensional abelian real Lie algebra is an $\mathrm{MD}$-algebra. -/
theorem isMDAlgebra_of_isLieAbelian [FiniteDimensional ℝ L] [IsLieAbelian L] : IsMDAlgebra L := by
  rw [isMDAlgebra_def]
  exact ⟨inferInstance, inferInstance, fun F ↦ Or.inl (coadjointOrbitDim_eq_zero_of_isLieAbelian F)⟩

/-- Direct product with a finite-dimensional abelian Lie algebra preserves `IsMDAlgebra`. -/
theorem isMDAlgebra_prod_iff_of_isLieAbelian {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [FiniteDimensional ℝ A] [IsLieAbelian A] :
    IsMDAlgebra (L × A) ↔ IsMDAlgebra L := by
  rw [isMDAlgebra_def, isMDAlgebra_def]
  refine ⟨fun ⟨hfdP, hsolvP, horbP⟩ ↦ ?_, fun ⟨hfdL, hsolvL, horbL⟩ ↦ ?_⟩
  · let _ := hfdP
    have hfdL : FiniteDimensional ℝ L :=
      Module.Finite.of_surjective (LinearMap.fst ℝ L A) LinearMap.fst_surjective
    refine ⟨hfdL,
      Function.Surjective.lieAlgebra_isSolvable (f := LieHom.fst ℝ L A) LieHom.fst_surjective,
      fun F ↦ ?_⟩
    have h := horbP (F.coprod 0)
    rwa [coadjointOrbitDim_coprod_of_isLieAbelian, maxCoadjointOrbitDim_prod_of_isLieAbelian] at h
  · let _ := hfdL
    have habKer : IsLieAbelian ↥(LieHom.fst ℝ L A).ker :=
      ⟨fun ⟨x, hx⟩ ⟨y, _⟩ ↦ Subtype.ext <| Prod.ext
        (by have hx1 : x.1 = 0 := by simpa using hx
            simp [hx1])
        (trivial_lie_zero A A x.2 y.2)⟩
    have hsolvP : LieAlgebra.IsSolvable (L × A) :=
      LieAlgebra.isSolvable_of_isSolvable_ker (f := LieHom.fst ℝ L A) inferInstance hsolvL
    refine ⟨inferInstance, hsolvP, fun F ↦ ?_⟩
    rw [coadjointOrbitDim_prod_of_isLieAbelian, maxCoadjointOrbitDim_prod_of_isLieAbelian]
    exact horbL (F.comp (LinearMap.inl ℝ L A))

end SubclassEquivalencesAndTransport

/-! #### Decomposability and Indecomposability -/

/-- A real Lie algebra `L` is **decomposable** if it splits into two nonzero Lie ideals. -/
def IsDecomposable (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  ∃ A B : LieIdeal ℝ L, A ≠ ⊥ ∧ B ≠ ⊥ ∧ IsCompl A.toSubmodule B.toSubmodule
/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsDecomposable L ↔
      ∃ A B : LieIdeal ℝ L, A ≠ ⊥ ∧ B ≠ ⊥ ∧ IsCompl A.toSubmodule B.toSubmodule := by rfl

/-- A real Lie algebra `L` is **indecomposable** if it is nontrivial and not decomposable. -/
def IsIndecomposable (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  Nontrivial L ∧ ¬ IsDecomposable L
/-- Definitional unfolding of `IsIndecomposable`. -/
theorem isIndecomposable_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsIndecomposable L ↔ Nontrivial L ∧ ¬ IsDecomposable L := by rfl

/-- On a nontrivial real Lie algebra, `IsIndecomposable L` is equivalent to `¬ IsDecomposable L`. -/
theorem isIndecomposable_iff_not_isDecomposable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Nontrivial L] : IsIndecomposable L ↔ ¬ IsDecomposable L := by
  rw [isIndecomposable_def]; exact and_iff_right inferInstance

section DecomposabilityEquivalences
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']

/-- Decomposability is equivalent to splitting into two nontrivial proper mutually commuting
Lie subalgebras `A, B` with `IsCompl A.toSubmodule B.toSubmodule`. -/
theorem isDecomposable_iff_exists_subalgebra_comm :
    IsDecomposable L ↔ ∃ A B : LieSubalgebra ℝ L, A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ = 0) ∧ IsCompl A.toSubmodule B.toSubmodule := by
  rw [isDecomposable_def]; refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hA, hB, hcompl⟩
    refine ⟨A.toLieSubalgebra, B.toLieSubalgebra, ?_, ?_, ?_, ?_, ?_, hcompl⟩
    · intro hbot; apply hA; rw [← LieSubmodule.toSubmodule_eq_bot]
      simpa using congrArg LieSubalgebra.toSubmodule hbot
    · intro hbot; apply hB; rw [← LieSubmodule.toSubmodule_eq_bot]
      simpa using congrArg LieSubalgebra.toSubmodule hbot
    · intro htop; apply hB
      have hAtop : A.toSubmodule = ⊤ := by simpa using congrArg LieSubalgebra.toSubmodule htop
      rw [← LieSubmodule.toSubmodule_eq_bot]
      exact eq_bot_iff.mpr fun x hx ↦ hcompl.disjoint.le_bot ⟨hAtop ▸ Submodule.mem_top, hx⟩
    · intro htop; apply hA
      have hBtop : B.toSubmodule = ⊤ := by simpa using congrArg LieSubalgebra.toSubmodule htop
      rw [← LieSubmodule.toSubmodule_eq_bot]
      exact eq_bot_iff.mpr fun x hx ↦ hcompl.disjoint.le_bot ⟨hx, hBtop ▸ Submodule.mem_top⟩
    · intro a ha b hb
      have hmemA : ⁅a, b⁆ ∈ A.toSubmodule := by
        rw [← lie_skew a b]; exact A.toSubmodule.neg_mem (A.lie_mem ha)
      exact hcompl.disjoint.le_bot ⟨hmemA, B.lie_mem hb⟩
  · rintro ⟨A, B, hA, hB, _, _, hcomm, hcompl⟩
    let IA : LieIdeal ℝ L :=
      { A.toSubmodule with
        lie_mem := fun {x a} ha ↦ by
          rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
            ⟨xa, hxa, xb, hxb, rfl⟩
          rw [add_lie, ← lie_skew xb a, hcomm a ha xb hxb, neg_zero, add_zero]
          exact A.lie_mem hxa ha }
    let IB : LieIdeal ℝ L :=
      { B.toSubmodule with
        lie_mem := fun {x b} hb ↦ by
          rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
            ⟨xa, hxa, xb, hxb, rfl⟩
          rw [add_lie, hcomm xa hxa b hb, zero_add]; exact B.lie_mem hxb hb }
    refine ⟨IA, IB, ?_, ?_, hcompl⟩
    · intro hbot; apply hA; ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (LieSubalgebra.mem_bot _).mp hx ▸ A.zero_mem⟩
      have hx' : x ∈ IA := hx; rw [hbot, LieSubmodule.mem_bot] at hx'
      exact (LieSubalgebra.mem_bot _).mpr hx'
    · intro hbot; apply hB; ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (LieSubalgebra.mem_bot _).mp hx ▸ B.zero_mem⟩
      have hx' : x ∈ IB := hx; rw [hbot, LieSubmodule.mem_bot] at hx'
      exact (LieSubalgebra.mem_bot _).mpr hx'

/-- Complementary Lie ideals `A, B` of `L` exhibit `A × B ≃ₗ⁅ℝ⁆ L` via `(a, b) ↦ a + b`. -/
noncomputable def lieEquivProdOfIsCompl {A B : LieIdeal ℝ L}
    (hcompl : IsCompl A.toSubmodule B.toSubmodule) : (A × B) ≃ₗ⁅ℝ⁆ L :=
  { Submodule.prodEquivOfIsCompl A.toSubmodule B.toSubmodule hcompl with
    map_lie' := fun {x y} ↦ by
      change ⁅(x.1 : L), (y.1 : L)⁆ + ⁅(x.2 : L), (y.2 : L)⁆ =
        ⁅(x.1 : L) + (x.2 : L), (y.1 : L) + (y.2 : L)⁆
      have h12 : ⁅(x.1 : L), (y.2 : L)⁆ = 0 := hcompl.disjoint.le_bot
        ⟨by rw [← lie_skew]; exact A.toSubmodule.neg_mem (A.lie_mem x.1.2), B.lie_mem y.2.2⟩
      have h21 : ⁅(x.2 : L), (y.1 : L)⁆ = 0 := hcompl.disjoint.le_bot
        ⟨A.lie_mem y.1.2, by rw [← lie_skew]; exact B.toSubmodule.neg_mem (B.lie_mem x.2.2)⟩
      rw [add_lie, lie_add, lie_add, h12, h21, add_zero, zero_add] }

/-- Any direct product of two nontrivial real Lie algebras is decomposable. -/
theorem isDecomposable_prod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [Nontrivial L₁] [Nontrivial L₂] :
    IsDecomposable (L₁ × L₂) := by
  rw [isDecomposable_def]; refine ⟨(LieHom.snd ℝ L₁ L₂).ker, (LieHom.fst ℝ L₁ L₂).ker, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : L₁); intro hbot
    have hm : (x, (0 : L₂)) ∈ (LieHom.snd ℝ L₁ L₂).ker := by simp
    rw [hbot, LieSubmodule.mem_bot] at hm; exact hx (congrArg Prod.fst hm)
  · obtain ⟨y, hy⟩ := exists_ne (0 : L₂); intro hbot
    have hm : ((0 : L₁), y) ∈ (LieHom.fst ℝ L₁ L₂).ker := by simp
    rw [hbot, LieSubmodule.mem_bot] at hm; exact hy (congrArg Prod.snd hm)
  · change IsCompl (LinearMap.ker (LinearMap.snd ℝ L₁ L₂)) (LinearMap.ker (LinearMap.fst ℝ L₁ L₂))
    rw [← LinearMap.range_inl, ← LinearMap.range_inr]; exact LinearMap.isCompl_range_inl_inr

/-- Transport of `IsDecomposable` along a Lie algebra isomorphism. -/
theorem IsDecomposable.of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') (h : IsDecomposable L) : IsDecomposable L' := by
  rw [isDecomposable_def] at h ⊢; rcases h with ⟨A, B, hA, hB, hcompl⟩
  refine ⟨A.comap e.symm.toLieHom, B.comap e.symm.toLieHom, ?_, ?_, ?_⟩
  · intro hbot; apply hA; ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (LieSubmodule.mem_bot _).mp hx ▸ A.zero_mem⟩
    have hm : e x ∈ A.comap e.symm.toLieHom := by simp [e.symm_apply_apply, hx]
    rw [hbot, LieSubmodule.mem_bot] at hm
    exact (LieSubmodule.mem_bot _).mpr (e.injective (hm.trans (map_zero e).symm))
  · intro hbot; apply hB; ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (LieSubmodule.mem_bot _).mp hx ▸ B.zero_mem⟩
    have hm : e x ∈ B.comap e.symm.toLieHom := by simp [e.symm_apply_apply, hx]
    rw [hbot, LieSubmodule.mem_bot] at hm
    exact (LieSubmodule.mem_bot _).mpr (e.injective (hm.trans (map_zero e).symm))
  · change IsCompl (A.toSubmodule.comap (e.symm : L' →ₗ[ℝ] L))
      (B.toSubmodule.comap (e.symm : L' →ₗ[ℝ] L))
    refine ⟨Submodule.disjoint_def.mpr fun y hyA hyB ↦
        e.symm.injective ((hcompl.disjoint.le_bot ⟨hyA, hyB⟩).trans (map_zero e.symm).symm),
      codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : e.symm y ∈ _) with
      ⟨a, ha, b, hb, hab⟩
    have hy_eq : y = e a + e b := by
      simpa only [map_add, e.apply_symm_apply] using congrArg e hab.symm
    rw [hy_eq]
    exact Submodule.add_mem_sup (by simpa [e.symm_apply_apply] using ha)
      (by simpa [e.symm_apply_apply] using hb)

/-- Decomposability is invariant under Lie algebra isomorphism. -/
theorem isDecomposable_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') : IsDecomposable L ↔ IsDecomposable L' :=
  ⟨IsDecomposable.of_lieEquiv e, IsDecomposable.of_lieEquiv e.symm⟩
/-- Indecomposability is invariant under Lie algebra isomorphism. -/
theorem isIndecomposable_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') :
    IsIndecomposable L ↔ IsIndecomposable L' := by
  rw [isIndecomposable_def, isIndecomposable_def, isDecomposable_iff_of_lieEquiv e,
    e.toLinearEquiv.toEquiv.nontrivial_congr]

private theorem exists_small_lieEquiv (M : Type*) [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ M] :
    ∃ (N : Type) (_ : LieRing N) (_ : LieAlgebra ℝ N), Nonempty (M ≃ₗ⁅ℝ⁆ N) := by
  let elin : M ≃ₗ[ℝ] (Fin (Module.finrank ℝ M) → ℝ) := (Module.finBasis ℝ M).equivFun
  let instLR : LieRing (Fin (Module.finrank ℝ M) → ℝ) :=
    { Pi.addCommGroup with
      bracket := fun u v ↦ elin ⁅elin.symm u, elin.symm v⁆
      add_lie := fun _ _ _ ↦ by simp only [map_add, add_lie]
      lie_add := fun _ _ _ ↦ by simp only [map_add, lie_add]
      lie_self := fun _ ↦ by simp only [lie_self, map_zero]
      leibniz_lie := fun u v w ↦ by
        change elin ⁅elin.symm u, elin.symm (elin ⁅elin.symm v, elin.symm w⁆)⁆ =
          elin ⁅elin.symm (elin ⁅elin.symm u, elin.symm v⁆), elin.symm w⁆ +
            elin ⁅elin.symm v, elin.symm (elin ⁅elin.symm u, elin.symm w⁆)⁆
        rw [elin.symm_apply_apply, elin.symm_apply_apply, elin.symm_apply_apply,
          leibniz_lie, map_add] }
  let instLA : LieAlgebra ℝ (Fin (Module.finrank ℝ M) → ℝ) :=
    { Pi.module _ _ _ with
      lie_smul := fun c u v ↦ by
        change elin ⁅elin.symm u, elin.symm (c • v)⁆ = c • elin ⁅elin.symm u, elin.symm v⁆
        rw [map_smul, lie_smul, map_smul] }
  exact ⟨Fin (Module.finrank ℝ M) → ℝ, instLR, instLA, ⟨{
    elin with
    map_lie' := fun {x y} ↦ by
      change elin ⁅x, y⁆ = elin ⁅elin.symm (elin x), elin.symm (elin y)⁆
      rw [elin.symm_apply_apply, elin.symm_apply_apply] }⟩⟩

/-- On a finite-dimensional real Lie algebra `L`, decomposability is equivalent to being
Lie-isomorphic to a direct product `L₁ × L₂` of two nontrivial real Lie algebras in `Type`. -/
theorem isDecomposable_iff_exists_prod_lieEquiv [FiniteDimensional ℝ L] :
    IsDecomposable L ↔ ∃ (L₁ L₂ : Type) (_ : LieRing L₁) (_ : LieAlgebra ℝ L₁)
      (_ : LieRing L₂) (_ : LieAlgebra ℝ L₂),
      Nontrivial L₁ ∧ Nontrivial L₂ ∧ Nonempty (L ≃ₗ⁅ℝ⁆ L₁ × L₂) := by
  refine ⟨?_, ?_⟩
  · rw [isDecomposable_def]; rintro ⟨A, B, hA, hB, hcompl⟩
    have hntA :=
      Submodule.nontrivial_iff_ne_bot.mpr ((LieSubmodule.toSubmodule_eq_bot A).not.mpr hA)
    have hntB :=
      Submodule.nontrivial_iff_ne_bot.mpr ((LieSubmodule.toSubmodule_eq_bot B).not.mpr hB)
    obtain ⟨L₁, iLR₁, iLA₁, ⟨e₁⟩⟩ := exists_small_lieEquiv A
    obtain ⟨L₂, iLR₂, iLA₂, ⟨e₂⟩⟩ := exists_small_lieEquiv B
    let _ := iLR₁; let _ := iLA₁; let _ := iLR₂; let _ := iLA₂
    let eProd : (A × B) ≃ₗ⁅ℝ⁆ L₁ × L₂ :=
      { LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv with
        map_lie' := fun {x y} ↦ Prod.ext (e₁.map_lie x.1 y.1) (e₂.map_lie x.2 y.2) }
    exact ⟨L₁, L₂, iLR₁, iLA₁, iLR₂, iLA₂, e₁.toLinearEquiv.toEquiv.nontrivial_congr.mp hntA,
      e₂.toLinearEquiv.toEquiv.nontrivial_congr.mp hntB,
      ⟨(lieEquivProdOfIsCompl hcompl).symm.trans eProd⟩⟩
  · rintro ⟨L₁, L₂, iLR₁, iLA₁, iLR₂, iLA₂, _, _, ⟨e⟩⟩
    let _ := iLR₁; let _ := iLA₁; let _ := iLR₂; let _ := iLA₂
    exact (isDecomposable_iff_of_lieEquiv e).mpr isDecomposable_prod

end DecomposabilityEquivalences

/-! ### Part 3: Duflo--Vergne Theorem and Structural Properties of $\mathrm{MD}$-Algebras -/

section DufloVergneAndMDProperties
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem continuous_finset_prod_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t ↦ ∏ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Duflo--Vergne theorem**: on any finite-dimensional real Lie algebra `L`, the coadjoint
stabilizer $\mathfrak{g}_F$ of every index (regular) functional `F` is abelian. -/
theorem isLieAbelian_lieAnnihilator_of_isIndexFunctional [FiniteDimensional ℝ L]
    {F : Module.Dual ℝ L} (hF : LieAlgebra.IsIndexFunctional F) :
    IsLieAbelian (TauCeti.lieAnnihilator ℝ L F) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  change ⁅x, y⁆ = 0; by_contra hxy_ne
  let bL := Module.Basis.ofVectorSpace ℝ L
  have hrepr_ne : bL.repr ⁅x, y⁆ ≠ 0 := fun h0 ↦ hxy_ne (bL.repr.injective (by simp [h0]))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrepr_ne
  let G : Module.Dual ℝ L := (bL.repr ⁅x, y⁆ i₀)⁻¹ • bL.coord i₀
  have hGxy : G ⁅x, y⁆ = 1 := inv_mul_cancel₀ hi₀
  have hx_ker (z : L) : F ⁅x, z⁆ = 0 := by
    have hx' : x ∈ LinearMap.ker F.kirillovForm := by rw [F.ker_kirillovForm]; exact hx
    simpa only [Module.Dual.kirillovForm_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx') z
  have hy_ker (z : L) : F ⁅y, z⁆ = 0 := by
    have hy' : y ∈ LinearMap.ker F.kirillovForm := by rw [F.ker_kirillovForm]; exact hy
    simpa only [Module.Dual.kirillovForm_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hy') z
  have hxyF (j : Fin 2) (z : L) : F ⁅![x, y] j, z⁆ = 0 := by
    fin_cases j <;> [exact hx_ker z; exact hy_ker z]
  have hzxyF (z : L) (j : Fin 2) : F ⁅z, ![x, y] j⁆ = 0 := by
    rw [← lie_skew, map_neg, hxyF j z, neg_zero]
  obtain ⟨m, _, p, q, -, -, -, hdim, hpq, hpp, hqq⟩ := LieAlgebra.exists_darboux_decomposition F
  let u₁ : Fin m ⊕ Fin m → L := Sum.elim q p
  let u : (Fin m ⊕ Fin m) ⊕ Fin 2 → L := Sum.elim u₁ ![x, y]
  have hu₁F : (Matrix.of fun a b ↦ F ⁅u₁ a, u₁ b⁆) = Matrix.J (Fin m) ℝ := by
    ext (i | i) (j | j)
    · simp [u₁, Matrix.J, Matrix.fromBlocks, hqq]
    · simp only [u₁, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.J,
        Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply]
      rw [← lie_skew (q i) (p j), map_neg, hpq j i]; by_cases hij : i = j <;> simp [hij, eq_comm]
    · simp only [u₁, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.J,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply, hpq]
    · simp [u₁, Matrix.J, Matrix.fromBlocks, hpp]
  let N : ℝ → Matrix ((Fin m ⊕ Fin m) ⊕ Fin 2) ((Fin m ⊕ Fin m) ⊕ Fin 2) ℝ := fun s ↦
    Matrix.fromBlocks (Matrix.of fun a b ↦ F ⁅u₁ a, u₁ b⁆ + s ^ 2 * G ⁅u₁ a, u₁ b⁆)
      (Matrix.of fun a j ↦ s * G ⁅u₁ a, ![x, y] j⁆) (Matrix.of fun i b ↦ s * G ⁅![x, y] i, u₁ b⁆)
      (Matrix.of fun i j ↦ G ⁅![x, y] i, ![x, y] j⁆)
  have hB₂_det : (Matrix.of fun i j : Fin 2 ↦ G ⁅![x, y] i, ![x, y] j⁆).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      lie_self, map_zero, mul_zero, zero_sub]
    rw [← lie_skew y x, map_neg, hGxy]; ring
  have hN0 : N 0 = Matrix.fromBlocks (Matrix.J (Fin m) ℝ) 0 0
      (Matrix.of fun i j : Fin 2 ↦ G ⁅![x, y] i, ![x, y] j⁆) := by
    have htl : (Matrix.of fun a b ↦ F ⁅u₁ a, u₁ b⁆ + (0 : ℝ) ^ 2 * G ⁅u₁ a, u₁ b⁆) =
        Matrix.J (Fin m) ℝ := by rw [← hu₁F]; ext a b; simp
    have htr : (Matrix.of fun a (j : Fin 2) ↦ (0 : ℝ) * G ⁅u₁ a, ![x, y] j⁆) = 0 := by
      ext a j; simp
    have hbl : (Matrix.of fun (i : Fin 2) b ↦ (0 : ℝ) * G ⁅![x, y] i, u₁ b⁆) = 0 := by
      ext i b; simp
    simp only [N, htl, htr, hbl]
  have hdet0 : (N 0).det ≠ 0 := by
    rw [hN0, Matrix.det_fromBlocks_zero₁₂, hB₂_det, mul_one]
    exact (Matrix.isUnit_det_J (Fin m) ℝ).ne_zero
  have hcont_entry (a b : (Fin m ⊕ Fin m) ⊕ Fin 2) : Continuous fun s : ℝ ↦ N s a b := by
    rcases a with a | i <;> rcases b with b | j
    · exact continuous_const.add ((continuous_pow 2).mul continuous_const)
    · exact continuous_id.mul continuous_const
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  have hcont_det : Continuous fun s : ℝ ↦ (N s).det := by
    have hdet_eq : (fun s : ℝ ↦ (N s).det) =
        fun s ↦ ∑ σ : Equiv.Perm ((Fin m ⊕ Fin m) ⊕ Fin 2),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, N s (σ a) a := by
      funext s; rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul _ _
    rw [hdet_eq]
    refine continuous_finset_sum_real Finset.univ fun σ _ ↦ continuous_const.mul ?_
    exact continuous_finset_prod_real Finset.univ fun a _ ↦ hcont_entry (σ a) a
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont_det.continuousAt (|(N 0).det|) (abs_pos.mpr hdet0)
  let s : ℝ := δ / 2
  have hs_ne : s ≠ 0 := by positivity
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith
  have hNs_ne : (N s).det ≠ 0 := fun hzero ↦ by
    have hlt := hδ hs_dist; rw [Real.dist_eq, hzero, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  let Fs : Module.Dual ℝ L := F + (s ^ 2) • G
  let dVec : (Fin m ⊕ Fin m) ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ s)
  let D : Matrix ((Fin m ⊕ Fin m) ⊕ Fin 2) ((Fin m ⊕ Fin m) ⊕ Fin 2) ℝ := Matrix.diagonal dVec
  have hGram : (Matrix.of fun a b ↦ Fs ⁅u a, u b⁆) = D * N s * D := by
    ext a b; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases a with a | i <;> rcases b with b | j
    · simp [Fs, u, N, dVec]
    · simp only [Fs, u, N, dVec, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, LinearMap.add_apply, LinearMap.smul_apply, hzxyF (u₁ a) j,
        zero_add, smul_eq_mul, one_mul]; ring
    · simp only [Fs, u, N, dVec, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
        Matrix.fromBlocks_apply₂₁, LinearMap.add_apply, LinearMap.smul_apply, hxyF i (u₁ b),
        zero_add, smul_eq_mul, mul_one]; ring
    · simp only [Fs, u, N, dVec, Matrix.of_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, LinearMap.add_apply, LinearMap.smul_apply, hxyF i (![x, y] j),
        zero_add, smul_eq_mul]; ring
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]; simp [dVec, hs_ne]
  have hGram_det : IsUnit (Matrix.of fun a b ↦ Fs ⁅u a, u b⁆).det := by
    rw [hGram, Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero hD_det hNs_ne) hD_det
  have hbound := LieAlgebra.card_add_functionalIndex_le_of_isUnit_gram_det Fs u hGram_det
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hidx_le := LieAlgebra.index_le_functionalIndex Fs
  rw [(LieAlgebra.isIndexFunctional_def F).mp hF] at hdim; omega

/-- Any functional `F` with maximal coadjoint orbit dimension has abelian $\mathfrak{g}_F$. -/
theorem isLieAbelian_lieAnnihilator_of_coadjointOrbitDim_eq_max [FiniteDimensional ℝ L]
    {F : Module.Dual ℝ L} (hF : coadjointOrbitDim L F = maxCoadjointOrbitDim L) :
    IsLieAbelian (TauCeti.lieAnnihilator ℝ L F) :=
  isLieAbelian_lieAnnihilator_of_isIndexFunctional
    ((coadjointOrbitDim_eq_maxCoadjointOrbitDim_iff_isIndexFunctional F).mp hF)

/-- Every real Lie algebra of dimension at most `2` is solvable. -/
theorem isSolvable_of_finrank_le_two [FiniteDimensional ℝ L] (h : Module.finrank ℝ L ≤ 2) :
    LieAlgebra.IsSolvable L := by
  have hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1 := by
    rcases le_or_gt (Module.finrank ℝ L) 1 with h1 | h2
    · exact (Submodule.finrank_le (LieAlgebra.derivedSeries ℝ L 1).toSubmodule).trans h1
    · have heq2 : Module.finrank ℝ L = 2 := by omega
      let b : Module.Basis (Fin 2) ℝ L := Module.finBasisOfFinrankEq ℝ L heq2
      have hle : (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤
          Submodule.span ℝ {⁅b 0, b 1⁆} := by
        rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
        have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
          have hs := (b.sum_repr x).symm; rwa [Fin.sum_univ_two] at hs
        have hy : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 := by
          have hs := (b.sum_repr y).symm; rwa [Fin.sum_univ_two] at hs
        rw [hx, hy, add_lie, lie_add, lie_add]
        simp only [smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
        refine add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span rfl))) ?_
        rw [← lie_skew (b 1) (b 0), smul_neg, smul_neg]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span rfl)))
      have hspan_le : Module.finrank ℝ (Submodule.span ℝ {⁅b 0, b 1⁆}) ≤ 1 := by
        by_cases hb01 : ⁅b 0, b 1⁆ = 0
        · rw [hb01, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton hb01]
      exact (Submodule.finrank_mono hle).trans hspan_le
  have hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) := isLieAbelian_of_finrank_le_one hd1
  exact LieAlgebra.IsSolvable.mk ((LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mp hab)

/-- Every real solvable Lie algebra of dimension at most `3` is an $\mathrm{MD}$-algebra. -/
theorem isMDAlgebra_of_finrank_le_three [FiniteDimensional ℝ L] [LieAlgebra.IsSolvable L]
    (h : Module.finrank ℝ L ≤ 3) : IsMDAlgebra L := by
  rw [isMDAlgebra_def]; refine ⟨inferInstance, inferInstance, fun F ↦ ?_⟩
  obtain ⟨a, ha⟩ := even_coadjointOrbitDim F; obtain ⟨b, hb⟩ := even_maxCoadjointOrbitDim (L := L)
  have hle1 := coadjointOrbitDim_le_maxCoadjointOrbitDim F
  have hle2 := maxCoadjointOrbitDim_le_finrank (L := L) |>.trans h; omega

/-- Every real Lie algebra of dimension at most `2` is an $\mathrm{MD}$-algebra. -/
theorem isMDAlgebra_of_finrank_le_two [FiniteDimensional ℝ L] (h : Module.finrank ℝ L ≤ 2) :
    IsMDAlgebra L := by
  have : LieAlgebra.IsSolvable L := isSolvable_of_finrank_le_two h
  exact isMDAlgebra_of_finrank_le_three (by omega)

/-- For an $\mathrm{MD}$-algebra `L`, any `F` not vanishing identically on
$\mathfrak{g}^1 = [\mathfrak{g}, \mathfrak{g}]$ has maximal coadjoint orbit dimension. -/
theorem coadjointOrbitDim_eq_max_of_apply_ne_zero (hMD : IsMDAlgebra L) {F : Module.Dual ℝ L}
    {u : L} (hu : u ∈ LieAlgebra.derivedSeries ℝ L 1) (hFu : F u ≠ 0) :
    coadjointOrbitDim L F = maxCoadjointOrbitDim L := by
  rw [isMDAlgebra_def] at hMD; let _ : FiniteDimensional ℝ L := hMD.1
  exact (hMD.2.2 F).resolve_left fun h0 ↦ hFu ((coadjointOrbitDim_eq_zero_iff F).mp h0 u hu)

/-- The second derived ideal $\mathfrak{g}^2 = [\mathfrak{g}^1, \mathfrak{g}^1]$ of every
$\mathrm{MD}$-algebra is commutative. -/
theorem isLieAbelian_derivedSeries_two_of_isMDAlgebra (hMD : IsMDAlgebra L) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2) := by
  have hMD' := (isMDAlgebra_def L).mp hMD
  let _ : FiniteDimensional ℝ L := hMD'.1; let _ : LieAlgebra.IsSolvable L := hMD'.2.1
  set D₁ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set D₂ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  by_cases hD₁ : D₁ = ⊥
  · have hD₂ : D₂ = ⊥ := eq_bot_iff.mpr ((LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1).trans hD₁.le)
    refine ⟨fun ⟨x, hx⟩ ⟨y, _⟩ ↦ Subtype.ext ?_⟩
    have hx0 : x = 0 := (LieSubmodule.mem_bot _).mp (hD₂ ▸ hx)
    change ⁅x, y⁆ = 0; rw [hx0, zero_lie]
  · have hlt : D₂ < D₁ := by
      refine lt_of_le_of_ne (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1) fun heq ↦ hD₁ ?_
      have hall (k : ℕ) : LieAlgebra.derivedSeries ℝ L (k + 1) = D₁ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def, ih]; exact heq
      obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L)
      have hk1 : LieAlgebra.derivedSeries ℝ L (k + 1) = ⊥ :=
        eq_bot_iff.mpr ((LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_succ k)).trans hk.le)
      exact (hall k).symm.trans hk1
    obtain ⟨u, hu₁, hu₂⟩ := IsConcreteLE.exists_of_lt hlt
    let q := D₂.toSubmodule.mkQ u
    have hq_ne : q ≠ 0 := fun h0 ↦ hu₂ ((Submodule.Quotient.mk_eq_zero D₂.toSubmodule).mp h0)
    let bQ := Module.Basis.ofVectorSpace ℝ (L ⧸ D₂.toSubmodule)
    have hq_repr : bQ.repr q ≠ 0 := fun h0 ↦ hq_ne (bQ.repr.injective (by simp [h0]))
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hq_repr
    let F : Module.Dual ℝ L := (bQ.coord i₀).comp D₂.toSubmodule.mkQ
    have hFD₂ (z : L) (hz : z ∈ D₂) : F z = 0 := by
      change bQ.coord i₀ (Submodule.Quotient.mk z) = 0
      rw [(Submodule.Quotient.mk_eq_zero D₂.toSubmodule).mpr hz, map_zero]
    have hmax := coadjointOrbitDim_eq_max_of_apply_ne_zero hMD hu₁ (F := F) hi₀
    have habF := isLieAbelian_lieAnnihilator_of_coadjointOrbitDim_eq_max hmax
    have hle_ann : D₂.toLieSubalgebra ≤ TauCeti.lieAnnihilator ℝ L F := by
      intro x hx; rw [← LieSubalgebra.mem_toSubmodule, ← F.ker_kirillovForm, LinearMap.mem_ker]
      ext y; rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, ← lie_skew]
      exact hFD₂ _ (D₂.neg_mem (D₂.lie_mem hx))
    exact ⟨fun a b ↦ Subtype.ext <|
      LieSubalgebra.lie_eq_zero_of_mem (H := TauCeti.lieAnnihilator ℝ L F)
        (hle_ann a.2) (hle_ann b.2)⟩

/-- If a finite-dimensional nilpotent real Lie algebra `N` has derived ideal of codimension at
most `1`, then `derivedSeries ℝ N 1 = ⊥`. -/
theorem derivedSeries_one_eq_bot_of_isNilpotent_of_codim_le_one {N : Type*} [LieRing N]
    [LieAlgebra ℝ N] [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    (hcodim : Module.finrank ℝ N ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1) + 1) :
    LieAlgebra.derivedSeries ℝ N 1 = ⊥ := by
  set C : ℕ → LieIdeal ℝ N := fun k ↦ LieModule.lowerCentralSeries ℝ N N k
  have hC1 : C 1 = LieAlgebra.derivedSeries ℝ N 1 := by
    simp [C, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  have hq_le : Module.finrank ℝ (N ⧸ (C 1).toSubmodule) ≤ 1 := by
    have hq := Submodule.finrank_quotient_add_finrank (C 1).toSubmodule
    have hsub : Module.finrank ℝ (C 1).toSubmodule =
        Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1) := by rw [hC1]; rfl
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : N, (⊤ : Submodule ℝ N) ≤ Submodule.span ℝ {x₀} ⊔ (C 1).toSubmodule := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with h0 | h1
    · refine ⟨0, ?_⟩
      have htop : (C 1).toSubmodule = ⊤ :=
        Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp h0)
      rw [htop]; exact le_sup_right
    · obtain ⟨q₀, _, hq₀⟩ := finrank_eq_one_iff'.mp h1
      obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective (C 1).toSubmodule q₀
      refine ⟨x₀, fun y _ ↦ ?_⟩; obtain ⟨c, hc⟩ := hq₀ (Submodule.Quotient.mk y)
      have hmem : y - c • x₀ ∈ (C 1).toSubmodule := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_smul, hc, sub_self]
      rw [← add_sub_cancel (c • x₀) y]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hmem
  have hle_all (k : ℕ) : C 1 ≤ C (k + 1) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hsub_ih : (C 1).toSubmodule ≤ (C (k + 1)).toSubmodule := fun x hx ↦ ih hx
      have htop_k : (⊤ : Submodule ℝ N) ≤ Submodule.span ℝ {x₀} ⊔ (C (k + 1)).toSubmodule :=
        hx₀.trans (sup_le_sup_left hsub_ih _)
      have hC1_eq : C 1 = ⁅(⊤ : LieIdeal ℝ N), ⊤⁆ := by
        simp [C, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      have hCsucc : C (k + 2) = ⁅(⊤ : LieIdeal ℝ N), C (k + 1)⁆ :=
        LieModule.lowerCentralSeries_succ ℝ N N (k + 1)
      rw [hC1_eq, hCsucc, LieSubmodule.lie_le_iff]; intro a _ b _
      rcases Submodule.mem_sup.mp (htop_k Submodule.mem_top : a ∈ _) with ⟨a₁, ha₁, u, hu, rfl⟩
      rcases Submodule.mem_sup.mp (htop_k Submodule.mem_top : b ∈ _) with ⟨b₁, hb₁, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp ha₁ with ⟨r, rfl⟩
      rcases Submodule.mem_span_singleton.mp hb₁ with ⟨s, rfl⟩
      rw [add_lie, lie_add, lie_add]; refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _
      · rw [smul_lie]
        exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) hv)
      · rw [lie_smul, ← lie_skew u x₀, smul_neg]
        exact neg_mem (Submodule.smul_mem _ _
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) hu))
      · rw [← lie_skew u v]; exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hu)
  obtain ⟨m, hm⟩ := LieModule.IsNilpotent.nilpotent ℝ N N
  have hm1 : C (m + 1) = ⊥ :=
    eq_bot_iff.mpr ((LieModule.antitone_lowerCentralSeries ℝ N N (Nat.le_succ m)).trans hm.le)
  exact eq_bot_iff.mpr (hC1 ▸ (hle_all m).trans hm1.le)

/-- In any finite-dimensional solvable real Lie algebra `L`, if
$\dim \mathfrak{g}^1 \le \dim \mathfrak{g}^2 + 1$, then $\mathfrak{g}^2 = 0$. -/
theorem derivedSeries_two_eq_bot_of_codim_le_one [FiniteDimensional ℝ L] [LieAlgebra.IsSolvable L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1) :
    LieAlgebra.derivedSeries ℝ L 2 = ⊥ := by
  set D₁ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set D₂ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hnil : LieRing.IsNilpotent D₁ :=
    (LieIdeal.isNilpotent_iff_le_nilradical ℝ L D₁).mpr
      TauCeti.derivedSeries_le_nilradical_of_isSolvable
  let _ := hnil
  have hle : D₂ ≤ D₁ := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  have hcomap : LieAlgebra.derivedSeries ℝ D₁ 1 = D₂.comap D₁.incl := by
    rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]; rfl
  let eD : LieAlgebra.derivedSeries ℝ D₁ 1 ≃ₗ[ℝ] D₂ :=
    { toFun := fun u ↦ ⟨(u.1 : L), by have hm : u.1 ∈ D₂.comap D₁.incl := hcomap ▸ u.2; exact hm⟩
      invFun := fun v ↦ ⟨⟨(v : L), hle v.2⟩, by rw [hcomap]; exact v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbot : LieAlgebra.derivedSeries ℝ D₁ 1 = ⊥ :=
    derivedSeries_one_eq_bot_of_isNilpotent_of_codim_le_one (eD.finrank_eq.symm ▸ hcodim)
  exact (LieIdeal.derivedSeries_eq_bot_iff D₁ 1).mp hbot

/-- **Non-existence criterion (subtraction-free form)**: if $\dim \mathfrak{g}^2 > 0$ and
$\dim \mathfrak{g}^2 + 1 = \dim \mathfrak{g}^1$, then `L` is not an $\mathrm{MD}$-algebra. -/
theorem not_isMDAlgebra_of_finrank_derivedSeries_two_add_one_eq
    (hpos : 0 < Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2))
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1)) :
    ¬ IsMDAlgebra L := by
  rw [isMDAlgebra_def]; intro ⟨hfd, hsolv, _⟩; let _ := hfd; let _ := hsolv
  have hbot := derivedSeries_two_eq_bot_of_codim_le_one (L := L) (by omega)
  rw [hbot] at hpos
  have h0 : Module.finrank ℝ (⊥ : LieIdeal ℝ L) = 0 := Module.finrank_zero_of_subsingleton; omega

/-- **Non-existence criterion**: there is no $\mathrm{MD}$-algebra `L` with
$0 < \dim \mathfrak{g}^2 = \dim \mathfrak{g}^1 - 1$. -/
theorem not_isMDAlgebra_of_finrank_derivedSeries_two_eq_sub_one
    (hpos : 0 < Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2))
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) - 1) :
    ¬ IsMDAlgebra L :=
  not_isMDAlgebra_of_finrank_derivedSeries_two_add_one_eq hpos (by omega)

end DufloVergneAndMDProperties

/-! ### Compile-Time Non-Vacuity Checks -/

section SanityChecks
open TauCeti.LieAlgebra (AffineLine)

private theorem isMDnmAlgebra_affineLine_sanity : IsMDnmAlgebra 2 1 (AffineLine ℝ) := by
  have hfin : Module.finrank ℝ (AffineLine ℝ) = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2; simp
  have hMD : IsMDAlgebra (AffineLine ℝ) := isMDAlgebra_of_finrank_le_two hfin.le
  have hd1 : LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1 = AffineLine.translationIdeal ℝ := by
    apply le_antisymm
    · intro w hw
      have hw' : w ∈ (LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1 : Submodule ℝ (AffineLine ℝ)) :=
        hw
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
      refine Submodule.span_induction (fun _ hz ↦ ?_) (zero_mem _)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hw'
      rcases hz with ⟨u, v, rfl⟩; exact AffineLine.mem_translationIdeal.mpr (AffineLine.fst_lie u v)
    · intro u hu
      have hu_eq : u = u.2 • AffineLine.translation ℝ := by
        ext <;> [simpa using AffineLine.mem_translationIdeal.mp hu; simp]
      rw [hu_eq, ← AffineLine.lie_dilation_translation]
      exact Submodule.smul_mem _ _
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  have hfin1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1) = 1 := by
    rw [hd1]; change Module.finrank ℝ (AffineLine.translationIdeal ℝ).toSubmodule = 1
    rw [AffineLine.translationIdeal_toSubmodule]
    exact finrank_span_singleton (AffineLine.translation_ne_zero ℝ)
  rw [isMDnmAlgebra_def, isMDnAlgebra_def]; exact ⟨⟨hMD, hfin⟩, Nat.zero_lt_one, by omega, hfin1⟩

private theorem isMD2knAlgebra_prod_sanity :
    IsMD2knAlgebra 1 3 (AffineLine ℝ × AffineLine.translationIdeal ℝ) := by
  have habT : IsLieAbelian (AffineLine.translationIdeal ℝ) :=
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext <| by
      ext <;> simp [AffineLine.mem_translationIdeal.mp hu, AffineLine.mem_translationIdeal.mp hv]⟩
  have hfinT : Module.finrank ℝ (AffineLine.translationIdeal ℝ) = 1 := by
    change Module.finrank ℝ (AffineLine.translationIdeal ℝ).toSubmodule = 1
    rw [AffineLine.translationIdeal_toSubmodule]
    exact finrank_span_singleton (AffineLine.translation_ne_zero ℝ)
  have hAff := ((isMDnmAlgebra_def 2 1 _).mp isMDnmAlgebra_affineLine_sanity).1
  have hMD : IsMDAlgebra (AffineLine ℝ × AffineLine.translationIdeal ℝ) :=
    (isMDAlgebra_prod_iff_of_isLieAbelian (L := AffineLine ℝ)
      (A := AffineLine.translationIdeal ℝ)).mpr ((isMDnAlgebra_def 2 _).mp hAff).1
  have hfin : Module.finrank ℝ (AffineLine ℝ × AffineLine.translationIdeal ℝ) = 3 := by
    rw [Module.finrank_prod, hfinT]; change Module.finrank ℝ (ℝ × ℝ) + 1 = 3; simp
  have hmax : maxCoadjointOrbitDim (AffineLine ℝ × AffineLine.translationIdeal ℝ) = 2 := by
    rw [maxCoadjointOrbitDim_prod_of_isLieAbelian, maxCoadjointOrbitDim_def,
      LieAlgebra.index_affineLine]
    change Module.finrank ℝ (ℝ × ℝ) - 0 = 2; simp
  rw [isMD2knAlgebra_def, isMDnAlgebra_def]; exact ⟨⟨hMD, hfin⟩, by omega, by omega, hmax⟩

end SanityChecks

end Papers.arxiv_1504_04431
