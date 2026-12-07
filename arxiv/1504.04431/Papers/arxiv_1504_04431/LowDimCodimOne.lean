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

public import Papers.arxiv_1504_04431.Basic
public import Papers.arxiv_1504_04431.CanonicalAlgebras
public import Papers.arxiv_1504_04431.DerivedCodimOne
public import Papers.arxiv_1504_04431.GL4Classification
public import Papers.arxiv_1504_04431.ProportionalSimilarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1504_04431.GL4Exhaustive
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Classification of $\mathrm{MD}(4, 3)$- and $\mathrm{MD}(5, 4)$-Algebras

This module formalizes under standard Lean axioms the classification of real solvable
$\mathrm{MD}(4, 3)$- and $\mathrm{MD}(5, 4)$-Lie algebras:

1. **Classification of $\mathrm{MD}(4, 3)$-algebras** (`InMD43AbelianList`,
   `isMDnmAlgebra_four_three_classification`, `isMDnmAlgebra_four_three_iff`, and converse
   soundness theorems): every $\mathrm{MD}(4, 3)$-algebra is indecomposable and is isomorphic
   either to one of the four commutative-derived canonical families `CodimOneAbelianMD (mat43_1 …)`
   through `CodimOneAbelianMD (mat43_4 …)`, or (when $\mathfrak{g}^1 \simeq \mathfrak{h}_3$ is
   non-abelian) to `DiamondRot4Algebra` ($\mathcal{G}_{4,4,1}$) or `DiamondAlgebra 1`
   ($\mathcal{G}_{4,4,2}$).
2. **Classification of $\mathrm{MD}(5, 4)$-algebras and omitted-family counterexamples**
   (`InPaperMD54Algebra`, `InOmittedMD54Algebra`, `omitted_md54_counterexample_1`–`5`,
   `exists_md54_not_inPaperMD54Algebra`, `isMDnmAlgebra_five_four_classification`,
   `isMDnmAlgebra_five_four_iff`): proves converse soundness for all nineteen canonical families,
   lifts the five omitted $\mathrm{GL}_4(\mathbb{R})$ Jordan families from
   `Papers.arxiv_1504_04431.GL4Classification` to $\mathrm{MD}(5, 4)$-algebras not isomorphic
   to any algebra in the fourteen-family list, and establishes the sharp nineteen-family
   classification of all $\mathrm{MD}(5, 4)$-algebras.

## Main declarations

* `Papers.arxiv_1504_04431.InMD43AbelianList`, `Papers.arxiv_1504_04431.inMD43AbelianList_def`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_four_three_of_inMD43AbelianList`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_four_three_diamondRot4Algebra`,
  `Papers.arxiv_1504_04431.isIndecomposable_diamondRot4Algebra`,
  `Papers.arxiv_1504_04431.isIndecomposable_diamondAlgebra_one`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_four_three_classification`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_four_three_iff`.
* `Papers.arxiv_1504_04431.InPaperMD54Algebra`,
  `Papers.arxiv_1504_04431.inPaperMD54Algebra_def`,
  `Papers.arxiv_1504_04431.InOmittedMD54Algebra`,
  `Papers.arxiv_1504_04431.inOmittedMD54Algebra_def`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_five_four_of_inPaperMD54Algebra`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_five_four_of_inOmittedMD54Algebra`,
  `Papers.arxiv_1504_04431.omitted_md54_counterexample_1` ..
  `Papers.arxiv_1504_04431.omitted_md54_counterexample_5`,
  `Papers.arxiv_1504_04431.exists_md54_not_inPaperMD54Algebra`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_five_four_classification`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_five_four_iff`.

## Source correspondence

* `main.tex` §3.1 Proposition 3.2 (`prop3.2`): Part 1 (`InMD43AbelianList`, converse soundness,
  `isMDnmAlgebra_four_three_classification`, `isMDnmAlgebra_four_three_iff`).
* `main.tex` §3.2 Proposition 3.4 (`prop3.4`): Part 2 (`InPaperMD54Algebra`, `InOmittedMD54Algebra`,
  `omitted_md54_counterexample_1`–`5`, `exists_md54_not_inPaperMD54Algebra`,
  `isMDnmAlgebra_five_four_classification`, `isMDnmAlgebra_five_four_iff`).

## Formalization notes

In `arXiv:1504.04431v2`, §3.2 Proposition 3.4(4.1–4.14) omits five $\mathrm{MD}(5, 4)$ families
corresponding to five invertible real Jordan canonical types in $\mathrm{GL}_4(\mathbb{R})$
(`mat54_omitted_1` through `mat54_omitted_5`): each `CodimOneAbelianMD (mat54_omitted_i …)` is
verified in `omitted_md54_counterexample_1`–`5` to be an indecomposable $\mathrm{MD}(5, 4)$-algebra
with commutative derived ideal not isomorphic to any algebra in `InPaperMD54Algebra`, while
`isMDnmAlgebra_five_four_classification` establishes the sharp nineteen-family classification
`InPaperMD54Algebra L ∨ InOmittedMD54Algebra L`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1504_04431

/-! ### Part 1: Classification of $\mathrm{MD}(4, 3)$-Algebras -/

/-- Membership in the four commutative-derived canonical families of real `4`-dimensional
$\mathrm{MD}$-algebras with `3`-dimensional derived ideal. -/
def InMD43AbelianList (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧
    Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_1 lam₁ lam₂))) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_2 lam))) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD mat43_3) ∨
  (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧
    Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_4 lam φ)))

/-- Definitional unfolding of `InMD43AbelianList`. -/
theorem inMD43AbelianList_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    InMD43AbelianList L ↔
      (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧
        Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_1 lam₁ lam₂))) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_2 lam))) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD mat43_3) ∨
      (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧
        Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (mat43_4 lam φ))) := Iff.rfl

private theorem isMDnmAlgebra_four_three_of_codimOne {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B)
    (hL : Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B)) :
    IsMDnmAlgebra 4 3 L ∧ IsIndecomposable L := by
  obtain ⟨e⟩ := hL
  obtain ⟨hMD, hInd⟩ := isMDnmAlgebra_codimOneAbelianMD (d := 3) (by decide) hB
  exact ⟨(isMDnmAlgebra_iff_of_lieEquiv 4 3 e).mpr hMD,
    (isIndecomposable_iff_of_lieEquiv e).mpr hInd⟩

/-- Every Lie algebra in `InMD43AbelianList` is an indecomposable $\mathrm{MD}(4, 3)$-algebra. -/
theorem isMDnmAlgebra_four_three_of_inMD43AbelianList {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : InMD43AbelianList L) : IsMDnmAlgebra 4 3 L ∧ IsIndecomposable L := by
  rcases h with ⟨l₁, l₂, h₁, h₂, hL⟩ | ⟨l, hl, hL⟩ | hL | ⟨l, φ, hl, -, hL⟩
  · exact isMDnmAlgebra_four_three_of_codimOne (isUnit_mat43_1 h₁ h₂) hL
  · exact isMDnmAlgebra_four_three_of_codimOne (isUnit_mat43_2 hl) hL
  · exact isMDnmAlgebra_four_three_of_codimOne isUnit_mat43_3 hL
  · exact isMDnmAlgebra_four_three_of_codimOne (isUnit_mat43_4 hl) hL

/-- `DiamondRot4Algebra` is an $\mathrm{MD}(4, 3)$-algebra. -/
theorem isMDnmAlgebra_four_three_diamondRot4Algebra : IsMDnmAlgebra 4 3 DiamondRot4Algebra := by
  have horb_pair (F : Module.Dual ℝ DiamondRot4Algebra) :
      coadjointOrbitDim DiamondRot4Algebra F = 0 ∨
        coadjointOrbitDim DiamondRot4Algebra F = 2 := by
    rw [coadjointOrbitDim_def]
    exact mem_pair_and_attains_two_diamondRot4Algebra.1 F
  have hmax : maxCoadjointOrbitDim DiamondRot4Algebra = 2 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := DiamondRot4Algebra)
      rcases horb_pair F with h0 | h2 <;> omega
    · obtain ⟨F₀, hF₀⟩ := mem_pair_and_attains_two_diamondRot4Algebra.2
      have hle := coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
      rw [coadjointOrbitDim_def, hF₀] at hle; exact hle
  have hMD : IsMDAlgebra DiamondRot4Algebra :=
    (isMDAlgebra_def _).mpr ⟨inferInstance, inferInstance, fun F ↦ hmax.symm ▸ horb_pair F⟩
  have hfr₁ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 1) = 3 := by
    rw [diamondRot4DerivedEquiv.toLinearEquiv.finrank_eq, finrank_heisenbergOdd]
  rw [isMDnmAlgebra_def, isMDnAlgebra_def]
  exact ⟨⟨hMD, finrank_diamondRot4Algebra⟩, by omega, by omega, hfr₁⟩

/-- `DiamondRot4Algebra` is indecomposable. -/
theorem isIndecomposable_diamondRot4Algebra : IsIndecomposable DiamondRot4Algebra :=
  isMDnmAlgebra_four_three_diamondRot4Algebra.isIndecomposable_of_codim_one

/-- `DiamondAlgebra 1` is indecomposable. -/
theorem isIndecomposable_diamondAlgebra_one : IsIndecomposable (DiamondAlgebra 1) :=
  isMDnmAlgebra_diamondAlgebra_one_codim.isIndecomposable_of_codim_one

private theorem finrank_derivedSeries_two_eq_one_of_nonabelian {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (h : IsMDnmAlgebra 4 3 L)
    (hnotab : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = 1 := by
  rcases (isMDnmAlgebra_def 4 3 L).mp h with ⟨hMDn, _, _, hfr₁⟩
  rcases (isMDnAlgebra_def 4 L).mp hMDn with ⟨hMD, _⟩
  have hMD' := (isMDAlgebra_def L).mp hMD
  let _ := hMD'.1; let _ := hMD'.2.1
  set D₁ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set D₂ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hpos : 0 < Module.finrank ℝ D₂ := by
    by_contra h0
    have hz : Module.finrank ℝ D₂ = 0 := by omega
    have hsub : Subsingleton D₂ := Module.finrank_zero_iff.mp hz
    have hbot : D₂ = ⊥ := eq_bot_iff.mpr fun u hu ↦
      congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : D₂) 0)
    exact hnotab ((LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mpr hbot)
  have hle : D₂.toSubmodule ≤ D₁.toSubmodule := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  have hle_fr : Module.finrank ℝ D₂ ≤ 3 := hfr₁ ▸ Submodule.finrank_mono hle
  have hne_three : Module.finrank ℝ D₂ ≠ 3 := by
    intro heq
    have htop' : D₂.toSubmodule.comap D₁.toSubmodule.subtype = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      let e : (D₂.toSubmodule.comap D₁.toSubmodule.subtype) ≃ₗ[ℝ] D₂.toSubmodule :=
        { toFun := fun u ↦ ⟨u.1.1, u.2⟩
          invFun := fun v ↦ ⟨⟨v.1, hle v.2⟩, v.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [e.finrank_eq]; change Module.finrank ℝ D₂ = Module.finrank ℝ D₁; omega
    have hD₂_eq : D₂ = D₁ := le_antisymm hle fun u hu ↦ by
      have hm : (⟨u, hu⟩ : D₁.toSubmodule) ∈ D₂.toSubmodule.comap D₁.toSubmodule.subtype := by
        rw [htop']; trivial
      exact hm
    have hall (k : ℕ) : LieAlgebra.derivedSeries ℝ L (k + 1) = D₁ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ih]; exact hD₂_eq
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L)
    have hk1 : LieAlgebra.derivedSeries ℝ L (k + 1) = ⊥ :=
      eq_bot_iff.mpr ((LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_succ k)).trans hk.le)
    have hD₁_bot : D₁ = ⊥ := (hall k).symm.trans hk1
    have h0 : Module.finrank ℝ (⊥ : LieIdeal ℝ L) = 0 := Module.finrank_zero_of_subsingleton
    rw [hD₁_bot] at hfr₁; omega
  have hne_two : Module.finrank ℝ D₂ ≠ 2 := fun h2 ↦
    not_isMDAlgebra_of_finrank_derivedSeries_two_add_one_eq hpos
      (by change Module.finrank ℝ D₂ + 1 = Module.finrank ℝ D₁; rw [h2, hfr₁]) hMD
  omega

private theorem lie_derivedOne_derivedTwo_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSolvable L]
    (hfr₂ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = 1)
    {u z : L} (hu : u ∈ LieAlgebra.derivedSeries ℝ L 1)
    (hz : z ∈ LieAlgebra.derivedSeries ℝ L 2) : ⁅u, z⁆ = 0 := by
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
    { toFun := fun w ↦ ⟨(w.1 : L), by have hm : w.1 ∈ D₂.comap D₁.incl := hcomap ▸ w.2; exact hm⟩
      invFun := fun v ↦ ⟨⟨(v : L), hle v.2⟩, by rw [hcomap]; exact v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  set C : ℕ → LieIdeal ℝ D₁ := fun k ↦ LieModule.lowerCentralSeries ℝ D₁ D₁ k
  have hC1 : C 1 = LieAlgebra.derivedSeries ℝ D₁ 1 := by
    simp [C, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  have hC1_fr : Module.finrank ℝ (C 1) = 1 := by rw [hC1, eD.finrank_eq, hfr₂]
  have hC1_ne_bot : C 1 ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank ℝ (⊥ : LieIdeal ℝ D₁) = 0 := Module.finrank_zero_of_subsingleton
    rw [hbot] at hC1_fr; omega
  have hC2_le : C 2 ≤ C 1 := LieModule.antitone_lowerCentralSeries ℝ D₁ D₁ (by decide)
  have hC2_lt : C 2 < C 1 := by
    refine lt_of_le_of_ne hC2_le fun heq ↦ hC1_ne_bot ?_
    have hall (k : ℕ) : C (k + 1) = C 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [C]; rw [LieModule.lowerCentralSeries_succ]
        change ⁅(⊤ : LieIdeal ℝ D₁), C (k + 1)⁆ = C 1
        rw [ih]; exact heq
    obtain ⟨m, hm⟩ := LieModule.IsNilpotent.nilpotent ℝ D₁ D₁
    exact eq_bot_iff.mpr ((hall m).symm.le.trans
      ((LieModule.antitone_lowerCentralSeries ℝ D₁ D₁ (Nat.le_succ m)).trans hm.le))
  have hC2_fr_lt : Module.finrank ℝ (C 2) < Module.finrank ℝ (C 1) :=
    Submodule.finrank_lt_finrank_of_lt hC2_lt
  have hC2_fr0 : Module.finrank ℝ (C 2) = 0 := by omega
  have hC2_bot : C 2 = ⊥ := by
    have : Subsingleton (C 2) := Module.finrank_zero_iff.mp hC2_fr0
    exact eq_bot_iff.mpr fun w hw ↦ congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : C 2) 0)
  have hz' : (⟨z, hle hz⟩ : D₁) ∈ C 1 := by rw [hC1, hcomap]; exact hz
  have hmem2 : ⁅(⟨u, hu⟩ : D₁), ⟨z, hle hz⟩⁆ ∈ C 2 := by
    change ⁅(⟨u, hu⟩ : D₁), ⟨z, hle hz⟩⁆ ∈ ⁅(⊤ : LieIdeal ℝ D₁), C 1⁆
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hz'
  rw [hC2_bot, LieSubmodule.mem_bot] at hmem2
  exact congrArg Subtype.val hmem2

private noncomputable def heisenbergOneEquivOfGenerators {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    [FiniteDimensional ℝ D] (hdim : Module.finrank ℝ D = 3) (x y z : D)
    (hli : LinearIndependent ℝ ![x, y, z]) (hxy : ⁅x, y⁆ = z) (hxz : ⁅x, z⁆ = 0)
    (hyz : ⁅y, z⁆ = 0) : D ≃ₗ⁅ℝ⁆ HeisenbergOdd 1 := by
  let φ : HeisenbergOdd 1 →ₗ[ℝ] D :=
    { toFun := fun u ↦ u.x 0 • x + u.y 0 • y + u.z • z
      map_add' := fun _ _ ↦ by
        simp only [HeisenbergOdd.add_x, HeisenbergOdd.add_y, HeisenbergOdd.add_z, Pi.add_apply,
          add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [HeisenbergOdd.smul_x, HeisenbergOdd.smul_y, HeisenbergOdd.smul_z, Pi.smul_apply,
          RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hsum : ∑ i : Fin 3, ![u.x 0, u.y 0, u.z] i • ![x, y, z] i = 0 := by
      simpa [φ, Fin.sum_univ_three, add_assoc] using hu
    have hc := Fintype.linearIndependent_iff.mp hli _ hsum
    ext k
    · rw [Fin.eq_zero k]; exact hc 0
    · rw [Fin.eq_zero k]; exact hc 1
    · exact hc 2
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_heisenbergOdd, hdim])).mp hinj
  have hyx : ⁅y, x⁆ = -z := by rw [← lie_skew y x, hxy]
  have hzx : ⁅z, x⁆ = 0 := by rw [← lie_skew z x, hxz, neg_zero]
  have hzy : ⁅z, y⁆ = 0 := by rw [← lie_skew z y, hyz, neg_zero]
  let e : HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ D :=
    { LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
      map_lie' := fun {u v} ↦ by
        change φ ⁅u, v⁆ = ⁅φ u, φ v⁆
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, HeisenbergOdd.lie_x, HeisenbergOdd.lie_y,
          HeisenbergOdd.lie_z, Pi.zero_apply, zero_smul, zero_add, Fin.sum_univ_one]
        rw [add_lie, add_lie, lie_add, lie_add, lie_add, lie_add, lie_add, lie_add]
        simp only [smul_lie, lie_smul, lie_self, hxy, hyx, hxz, hzx, hyz, hzy, smul_zero]
        module }
  exact e.symm

private noncomputable def diamondOneEquivOfGenerators {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = 4) (X Y Z T : L)
    (hli : LinearIndependent ℝ ![X, Y, Z, T]) (hXY : ⁅X, Y⁆ = Z) (hTX : ⁅T, X⁆ = -X)
    (hTY : ⁅T, Y⁆ = Y) (hTZ : ⁅T, Z⁆ = 0) (hXZ : ⁅X, Z⁆ = 0) (hYZ : ⁅Y, Z⁆ = 0) :
    L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1 := by
  let φ : DiamondAlgebra 1 →ₗ[ℝ] L :=
    { toFun := fun u ↦ u.x 0 • X + u.y 0 • Y + u.z • Z + u.t • T
      map_add' := fun _ _ ↦ by
        simp only [DiamondAlgebra.add_x, DiamondAlgebra.add_y, DiamondAlgebra.add_z,
          DiamondAlgebra.add_t, Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [DiamondAlgebra.smul_x, DiamondAlgebra.smul_y, DiamondAlgebra.smul_z,
          DiamondAlgebra.smul_t, Pi.smul_apply, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hsum : ∑ i : Fin 4, ![u.x 0, u.y 0, u.z, u.t] i • ![X, Y, Z, T] i = 0 := by
      simpa [φ, Fin.sum_univ_four, add_assoc] using hu
    have hc := Fintype.linearIndependent_iff.mp hli _ hsum
    ext k
    · rw [Fin.eq_zero k]; exact hc 0
    · rw [Fin.eq_zero k]; exact hc 1
    · exact hc 2
    · exact hc 3
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_diamondAlgebra, hdim])).mp hinj
  have hYX : ⁅Y, X⁆ = -Z := by rw [← lie_skew Y X, hXY]
  have hXT : ⁅X, T⁆ = X := by rw [← lie_skew X T, hTX, neg_neg]
  have hYT : ⁅Y, T⁆ = -Y := by rw [← lie_skew Y T, hTY]
  have hZX : ⁅Z, X⁆ = 0 := by rw [← lie_skew Z X, hXZ, neg_zero]
  have hZY : ⁅Z, Y⁆ = 0 := by rw [← lie_skew Z Y, hYZ, neg_zero]
  have hZT : ⁅Z, T⁆ = 0 := by rw [← lie_skew Z T, hTZ, neg_zero]
  let e : DiamondAlgebra 1 ≃ₗ⁅ℝ⁆ L :=
    { LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
      map_lie' := fun {u v} ↦ by
        change φ ⁅u, v⁆ = ⁅φ u, φ v⁆
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, DiamondAlgebra.lie_x, DiamondAlgebra.lie_y,
          DiamondAlgebra.lie_z, DiamondAlgebra.lie_t, Fin.sum_univ_one, zero_smul, add_zero]
        rw [add_lie, add_lie, add_lie, lie_add, lie_add, lie_add, lie_add, lie_add, lie_add,
          lie_add, lie_add, lie_add, lie_add, lie_add, lie_add]
        simp only [smul_lie, lie_smul, lie_self, hXY, hYX, hTX, hXT, hTY, hYT, hTZ, hZT, hXZ, hZX,
          hYZ, hZY, smul_zero]
        module }
  exact e.symm

private noncomputable def diamondRot4EquivOfGenerators {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = 4) (X Y Z T : L)
    (hli : LinearIndependent ℝ ![X, Y, Z, T]) (hXY : ⁅X, Y⁆ = Z) (hTX : ⁅T, X⁆ = -Y)
    (hTY : ⁅T, Y⁆ = X) (hTZ : ⁅T, Z⁆ = 0) (hXZ : ⁅X, Z⁆ = 0) (hYZ : ⁅Y, Z⁆ = 0) :
    L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra := by
  let φ : DiamondRot4Algebra →ₗ[ℝ] L :=
    { toFun := fun u ↦ u.x • X + u.y • Y + u.z • Z + u.t • T
      map_add' := fun _ _ ↦ by
        simp only [DiamondRot4Algebra.add_x, DiamondRot4Algebra.add_y, DiamondRot4Algebra.add_z,
          DiamondRot4Algebra.add_t, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [DiamondRot4Algebra.smul_x, DiamondRot4Algebra.smul_y, DiamondRot4Algebra.smul_z,
          DiamondRot4Algebra.smul_t, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hsum : ∑ i : Fin 4, ![u.x, u.y, u.z, u.t] i • ![X, Y, Z, T] i = 0 := by
      simpa [φ, Fin.sum_univ_four, add_assoc] using hu
    have hc := Fintype.linearIndependent_iff.mp hli _ hsum
    ext
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_diamondRot4Algebra, hdim])).mp hinj
  have hYX : ⁅Y, X⁆ = -Z := by rw [← lie_skew Y X, hXY]
  have hXT : ⁅X, T⁆ = Y := by rw [← lie_skew X T, hTX, neg_neg]
  have hYT : ⁅Y, T⁆ = -X := by rw [← lie_skew Y T, hTY]
  have hZX : ⁅Z, X⁆ = 0 := by rw [← lie_skew Z X, hXZ, neg_zero]
  have hZY : ⁅Z, Y⁆ = 0 := by rw [← lie_skew Z Y, hYZ, neg_zero]
  have hZT : ⁅Z, T⁆ = 0 := by rw [← lie_skew Z T, hTZ, neg_zero]
  let e : DiamondRot4Algebra ≃ₗ⁅ℝ⁆ L :=
    { LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
      map_lie' := fun {u v} ↦ by
        change φ ⁅u, v⁆ = ⁅φ u, φ v⁆
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, DiamondRot4Algebra.lie_x,
          DiamondRot4Algebra.lie_y, DiamondRot4Algebra.lie_z, DiamondRot4Algebra.lie_t,
          zero_smul, add_zero]
        rw [add_lie, add_lie, add_lie, lie_add, lie_add, lie_add, lie_add, lie_add, lie_add,
          lie_add, lie_add, lie_add, lie_add, lie_add, lie_add]
        simp only [smul_lie, lie_smul, lie_self, hXY, hYX, hTX, hXT, hTY, hYT, hTZ, hZT, hXZ, hZX,
          hYZ, hZY, smul_zero]
        module }
  exact e.symm

private theorem exists_diamondEquiv_of_md43_nonabelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 4 3 L) (hnotab : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    Nonempty (LieAlgebra.derivedSeries ℝ L 1 ≃ₗ⁅ℝ⁆ HeisenbergOdd 1) ∧
      (Nonempty (L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1)) := by
  rcases (isMDnmAlgebra_def 4 3 L).mp h with ⟨hMDn, _, _, hfr₁⟩
  rcases (isMDnAlgebra_def 4 L).mp hMDn with ⟨hMD, hdim⟩
  have hMD' := (isMDAlgebra_def L).mp hMD
  let _ := hMD'.1; let _ := hMD'.2.1
  set D₁ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set D₂ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hfr₂ : Module.finrank ℝ D₂ = 1 :=
    finrank_derivedSeries_two_eq_one_of_nonabelian h hnotab
  have hcomm : ∀ u ∈ D₁, ∀ z ∈ D₂, ⁅u, z⁆ = 0 := fun u hu z hz ↦
    lie_derivedOne_derivedTwo_eq_zero hfr₂ hu hz
  have hle₂₁ : D₂.toSubmodule ≤ D₁.toSubmodule := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  let D₂' : Submodule ℝ D₁ := D₂.toSubmodule.comap D₁.toSubmodule.subtype
  have hfr_D₂' : Module.finrank ℝ D₂' = 1 := by
    let e : D₂' ≃ₗ[ℝ] D₂.toSubmodule :=
      { toFun := fun w ↦ ⟨w.1.1, w.2⟩, invFun := fun v ↦ ⟨⟨v.1, hle₂₁ v.2⟩, v.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq]; exact hfr₂
  have hfr_Q : Module.finrank ℝ (D₁ ⧸ D₂') = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank D₂'
    rw [hfr_D₂'] at hq; change Module.finrank ℝ (D₁ ⧸ D₂') + 1 = Module.finrank ℝ D₁ at hq
    omega
  let bQ : Module.Basis (Fin 2) ℝ (D₁ ⧸ D₂') := Module.finBasisOfFinrankEq ℝ (D₁ ⧸ D₂') hfr_Q
  obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective D₂' (bQ 0)
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective D₂' (bQ 1)
  let X₀ : L := x₀.1; let Y₀ : L := y₀.1; let Z₀ : L := ⁅X₀, Y₀⁆
  have hZ₀_mem₂ : Z₀ ∈ D₂ := by
    change ⁅X₀, Y₀⁆ ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]; exact LieSubmodule.lie_mem_lie x₀.2 y₀.2
  let z₀ : D₁ := ⟨Z₀, hle₂₁ hZ₀_mem₂⟩
  have hz₀_mk : D₂'.mkQ z₀ = 0 := (Submodule.Quotient.mk_eq_zero D₂').mpr hZ₀_mem₂
  have hZ₀_ne : Z₀ ≠ 0 := by
    intro h0; apply hnotab; refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    change ⁅u, v⁆ = 0
    have split_mem (w : L) (hw : w ∈ D₁) :
        ∃ a b : ℝ, ∃ r ∈ D₂, w = a • X₀ + b • Y₀ + r := by
      let q := D₂'.mkQ ⟨w, hw⟩
      let a := bQ.repr q 0; let b := bQ.repr q 1
      have hq_eq : D₂'.mkQ (⟨w, hw⟩ - a • x₀ - b • y₀) = 0 := by
        rw [map_sub, map_sub, map_smul, map_smul, show D₂'.mkQ x₀ = bQ 0 from hx₀,
          show D₂'.mkQ y₀ = bQ 1 from hy₀]
        have hs := (bQ.sum_repr q).symm; rw [Fin.sum_univ_two] at hs
        change q - a • bQ 0 - b • bQ 1 = 0; dsimp only [a, b]
        rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]; exact hs
      have hr : w - a • X₀ - b • Y₀ ∈ D₂ := (Submodule.Quotient.mk_eq_zero D₂').mp hq_eq
      exact ⟨a, b, _, hr, by abel⟩
    obtain ⟨a₀, a₁, r₁, hr₁, rfl⟩ := split_mem u hu
    obtain ⟨b₀, b₁, r₂, hr₂, rfl⟩ := split_mem v hv
    have hX₀r : ⁅X₀, r₂⁆ = 0 := hcomm X₀ x₀.2 r₂ hr₂
    have hY₀r : ⁅Y₀, r₂⁆ = 0 := hcomm Y₀ y₀.2 r₂ hr₂
    have hrX₀ : ⁅r₁, X₀⁆ = 0 := by rw [← lie_skew, hcomm X₀ x₀.2 r₁ hr₁, neg_zero]
    have hrY₀ : ⁅r₁, Y₀⁆ = 0 := by rw [← lie_skew, hcomm Y₀ y₀.2 r₁ hr₁, neg_zero]
    have hrr : ⁅r₁, r₂⁆ = 0 := hcomm r₁ (hle₂₁ hr₁) r₂ hr₂
    have hY₀X₀ : ⁅Y₀, X₀⁆ = 0 := by rw [← lie_skew, show ⁅X₀, Y₀⁆ = Z₀ from rfl, h0, neg_zero]
    rw [add_lie, add_lie, lie_add, lie_add, lie_add, lie_add, lie_add, lie_add]
    simp only [smul_lie, lie_smul, lie_self, hX₀r, hY₀r, hrX₀, hrY₀, hrr, hY₀X₀,
      show ⁅X₀, Y₀⁆ = Z₀ from rfl, h0, smul_zero, add_zero]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hZ₀_ne (congrArg Subtype.val h0)
  have hli_D₁ : LinearIndependent ℝ ![x₀, y₀, z₀] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    change c 0 • x₀ + c 1 • y₀ + c 2 • z₀ = 0 at hc
    have hmk := congrArg D₂'.mkQ hc
    rw [map_add, map_add, map_smul, map_smul, map_smul, hz₀_mk, smul_zero, add_zero, map_zero,
      show D₂'.mkQ x₀ = bQ 0 from hx₀, show D₂'.mkQ y₀ = bQ 1 from hy₀] at hmk
    have hc01 := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hmk)
    have hc0 : c 0 = 0 := hc01 0; have hc1 : c 1 = 0 := hc01 1
    rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hz₀_ne
    intro i; fin_cases i <;> assumption
  have hD₁_equiv : Nonempty (D₁ ≃ₗ⁅ℝ⁆ HeisenbergOdd 1) :=
    ⟨heisenbergOneEquivOfGenerators hfr₁ x₀ y₀ z₀ hli_D₁ (Subtype.ext rfl)
      (Subtype.ext (hcomm X₀ x₀.2 Z₀ hZ₀_mem₂)) (Subtype.ext (hcomm Y₀ y₀.2 Z₀ hZ₀_mem₂))⟩
  refine ⟨hD₁_equiv, ?_⟩
  let bD₁ : Module.Basis (Fin 3) ℝ D₁ :=
    basisOfLinearIndependentOfCardEqFinrank hli_D₁ (by rw [Fintype.card_fin, hfr₁])
  have hbD₁_0 : bD₁ 0 = x₀ := by simp [bD₁]
  have hbD₁_1 : bD₁ 1 = y₀ := by simp [bD₁]
  have hbD₁_2 : bD₁ 2 = z₀ := by simp [bD₁]
  have hD₁_ne_top : D₁.toSubmodule ≠ ⊤ := fun htop ↦ by
    have hfr := hfr₁; change Module.finrank ℝ D₁.toSubmodule = 3 at hfr
    rw [htop, finrank_top, hdim] at hfr; omega
  obtain ⟨T, hT_not⟩ : ∃ T : L, T ∉ D₁ := by
    by_contra! hall; exact hD₁_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have expand_D₁ (w : L) (hw : w ∈ D₁) :
      ∃ a b c : ℝ, w = a • X₀ + b • Y₀ + c • Z₀ := by
    let u : D₁ := ⟨w, hw⟩
    have hsum := congrArg Subtype.val (bD₁.sum_repr u).symm
    rw [Fin.sum_univ_three, hbD₁_0, hbD₁_1, hbD₁_2] at hsum
    exact ⟨bD₁.repr u 0, bD₁.repr u 1, bD₁.repr u 2, by simpa [X₀, Y₀, Z₀, z₀] using hsum⟩
  obtain ⟨a₁₁, a₂₁, c₁, hTX₀⟩ := expand_D₁ ⁅T, X₀⁆ (D₁.lie_mem x₀.2)
  obtain ⟨a₁₂, a₂₂, c₂, hTY₀⟩ := expand_D₁ ⁅T, Y₀⁆ (D₁.lie_mem y₀.2)
  let T' : L := T - c₂ • X₀ + c₁ • Y₀
  have hT'_not : T' ∉ D₁ := fun hm ↦ hT_not <| by
    have hmem : T' + c₂ • X₀ - c₁ • Y₀ ∈ D₁ :=
      D₁.sub_mem (D₁.add_mem hm (D₁.smul_mem c₂ x₀.2)) (D₁.smul_mem c₁ y₀.2)
    have hTeq : T = T' + c₂ • X₀ - c₁ • Y₀ := by dsimp only [T']; abel
    rwa [hTeq]
  have hT'X₀ : ⁅T', X₀⁆ = a₁₁ • X₀ + a₂₁ • Y₀ := by
    have hY₀X₀ : ⁅Y₀, X₀⁆ = -Z₀ := by rw [← lie_skew Y₀ X₀]
    dsimp only [T']; rw [add_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, sub_zero,
      hTX₀, hY₀X₀, smul_neg]; abel
  have hT'Y₀ : ⁅T', Y₀⁆ = a₁₂ • X₀ + a₂₂ • Y₀ := by
    dsimp only [T']; rw [add_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero,
      hTY₀, show ⁅X₀, Y₀⁆ = Z₀ from rfl]; abel
  have hT'Z₀ : ⁅T', Z₀⁆ = (a₁₁ + a₂₂) • Z₀ := by
    dsimp only [Z₀]; rw [leibniz_lie, hT'X₀, hT'Y₀, add_lie, lie_add, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_self, lie_self, smul_zero, smul_zero, add_zero, zero_add,
      show ⁅X₀, Y₀⁆ = Z₀ from rfl, add_smul]
  have hli_L₃ {r s t : ℝ} (hsum : r • X₀ + s • Y₀ + t • Z₀ = 0) :
      r = 0 ∧ s = 0 ∧ t = 0 := by
    have hu : r • x₀ + s • y₀ + t • z₀ = 0 := Subtype.ext hsum
    have hsum' : ∑ i : Fin 3, ![r, s, t] i • ![x₀, y₀, z₀] i = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hu
    have hc := Fintype.linearIndependent_iff.mp hli_D₁ _ hsum'
    exact ⟨hc 0, hc 1, hc 2⟩
  have hli_L₄ : LinearIndependent ℝ ![X₀, Y₀, Z₀, T'] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_four] at hc
    change c 0 • X₀ + c 1 • Y₀ + c 2 • Z₀ + c 3 • T' = 0 at hc
    have hc3 : c 3 = 0 := by
      by_contra hne; apply hT'_not
      have hmem : c 3 • T' ∈ D₁ := by
        rw [eq_neg_of_add_eq_zero_right hc]
        exact D₁.neg_mem (D₁.add_mem (D₁.add_mem (D₁.smul_mem _ x₀.2)
          (D₁.smul_mem _ y₀.2)) (D₁.smul_mem _ (hle₂₁ hZ₀_mem₂)))
      simpa [smul_smul, inv_mul_cancel₀ hne] using D₁.smul_mem (c 3)⁻¹ hmem
    rw [hc3, zero_smul, add_zero] at hc
    obtain ⟨hc0, hc1, hc2⟩ := hli_L₃ hc
    intro i; fin_cases i <;> assumption
  let bL : Module.Basis (Fin 4) ℝ L :=
    basisOfLinearIndependentOfCardEqFinrank hli_L₄ (by rw [Fintype.card_fin, hdim])
  have hbL0 : bL 0 = X₀ := by simp [bL]
  have hbL1 : bL 1 = Y₀ := by simp [bL]
  have hbL2 : bL 2 = Z₀ := by simp [bL]
  have hbL3 : bL 3 = T' := by simp [bL]
  have htr0 : a₁₁ + a₂₂ = 0 := by
    let F : Module.Dual ℝ L := bL.coord 2
    have hFX : F X₀ = 0 := by rw [← hbL0]; simp [F]
    have hFY : F Y₀ = 0 := by rw [← hbL1]; simp [F]
    have hFZ : F Z₀ = 1 := by rw [← hbL2]; simp [F]
    let v : Fin 4 → L := ![X₀, Y₀, Z₀, T']
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ F ⁅v i, v j⁆
    have hskew : Mᵀ = -M := by
      ext i j; simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rw [← lie_skew (v j) (v i), map_neg]
    have hmax : maxCoadjointOrbitDim L = 2 :=
      (maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one hMD
        (by change 0 < Module.finrank ℝ D₁; rw [hfr₁]; decide)
        (by change Module.finrank ℝ D₁ + 1 = Module.finrank ℝ L; rw [hfr₁, hdim])).1
    have horb : coadjointOrbitDim L F ≤ 2 := hmax ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F
    have hdet0 : M.det = 0 := by
      by_contra hne
      have hbd := LieAlgebra.card_add_functionalIndex_le_of_isUnit_gram_det F v
        (isUnit_iff_ne_zero.mpr hne)
      rw [Fintype.card_fin] at hbd
      have heq := coadjointOrbitDim_eq_finrank_sub_functionalIndex (L := L) F; omega
    have hpf := (det_skewSymmetric_fin_four_eq_zero_iff M hskew).mp hdet0
    have h1 : F ⁅X₀, Y₀⁆ = 1 := hFZ
    have h2 : F ⁅Z₀, T'⁆ = -(a₁₁ + a₂₂) := by
      rw [← lie_skew, hT'Z₀, map_neg, map_smul, hFZ, smul_eq_mul, mul_one]
    have h3 : F ⁅X₀, Z₀⁆ = 0 := by rw [hcomm X₀ x₀.2 Z₀ hZ₀_mem₂, map_zero]
    have h4 : F ⁅Y₀, Z₀⁆ = 0 := by rw [hcomm Y₀ y₀.2 Z₀ hZ₀_mem₂, map_zero]
    have h5 : F ⁅X₀, T'⁆ = 0 := by
      rw [← lie_skew, hT'X₀, map_neg, map_add, map_smul, map_smul, hFX, hFY]; simp
    have h6 : F ⁅Y₀, T'⁆ = 0 := by
      rw [← lie_skew, hT'Y₀, map_neg, map_add, map_smul, map_smul, hFX, hFY]; simp
    have hpf' : F ⁅X₀, Y₀⁆ * F ⁅Z₀, T'⁆ - F ⁅X₀, Z₀⁆ * F ⁅Y₀, T'⁆ +
        F ⁅X₀, T'⁆ * F ⁅Y₀, Z₀⁆ = 0 := by
      simpa [M, v] using hpf
    rw [h1, h2, h3, h4, h5, h6] at hpf'; linarith
  have ha₂₂ : a₂₂ = -a₁₁ := eq_neg_of_add_eq_zero_right htr0
  rw [ha₂₂] at hT'Y₀
  rw [htr0, zero_smul] at hT'Z₀
  have hdet_ne : a₁₁ ^ 2 + a₁₂ * a₂₁ ≠ 0 := by
    intro h0
    have hcodim' : Module.finrank ℝ D₁ + 1 = Module.finrank ℝ L := by omega
    by_cases hzero : a₁₁ = 0 ∧ a₂₁ = 0
    · have hTX0 : ⁅T', X₀⁆ = 0 := by simp [hT'X₀, hzero.1, hzero.2]
      have hq : adDerivedQuotientEquiv hcodim' hT'_not (Submodule.Quotient.mk x₀) = 0 := by
        rw [adDerivedQuotientEquiv_mk, Submodule.Quotient.mk_eq_zero]
        change ⁅T', X₀⁆ ∈ D₂; rw [hTX0]; exact zero_mem _
      have hmk0 : (Submodule.Quotient.mk x₀ : D₁ ⧸ D₂') = 0 :=
        (adDerivedQuotientEquiv hcodim' hT'_not).injective (hq.trans (map_zero _).symm)
      have hb0 : bQ 0 = 0 := by simpa [hx₀] using hmk0
      exact bQ.ne_zero 0 hb0
    · let u : D₁ := a₁₁ • x₀ + a₂₁ • y₀
      have hbr0 : ⁅T', (u : L)⁆ = 0 := by
        change ⁅T', a₁₁ • X₀ + a₂₁ • Y₀⁆ = 0
        rw [lie_add, lie_smul, lie_smul, hT'X₀, hT'Y₀]
        have halg : a₁₁ • (a₁₁ • X₀ + a₂₁ • Y₀) + a₂₁ • (a₁₂ • X₀ + (-a₁₁) • Y₀) =
            (a₁₁ ^ 2 + a₁₂ * a₂₁) • X₀ + (a₁₁ * a₂₁ - a₂₁ * a₁₁) • Y₀ := by module
        have hsub0 : a₁₁ * a₂₁ - a₂₁ * a₁₁ = 0 := by ring
        rw [halg, h0, hsub0, zero_smul, zero_smul, add_zero]
      have hq : adDerivedQuotientEquiv hcodim' hT'_not (Submodule.Quotient.mk u) = 0 := by
        rw [adDerivedQuotientEquiv_mk, Submodule.Quotient.mk_eq_zero]
        change ⁅T', (u : L)⁆ ∈ D₂; rw [hbr0]; exact zero_mem _
      have hmk0 : (Submodule.Quotient.mk u : D₁ ⧸ D₂') = 0 :=
        (adDerivedQuotientEquiv hcodim' hT'_not).injective (hq.trans (map_zero _).symm)
      have hcomb : a₁₁ • bQ 0 + a₂₁ • bQ 1 = 0 := by
        simpa [u, hx₀, hy₀] using hmk0
      have hc := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![a₁₁, a₂₁]
        (by simpa [Fin.sum_univ_two] using hcomb)
      exact hzero ⟨hc 0, hc 1⟩
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · left
    let ω : ℝ := Real.sqrt (-(a₁₁ ^ 2 + a₁₂ * a₂₁))
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
    have hω_ne : ω ≠ 0 := hω_pos.ne'
    have hω_sq : ω ^ 2 = -(a₁₁ ^ 2 + a₁₂ * a₂₁) := Real.sq_sqrt (by linarith)
    let T'' : L := ω⁻¹ • T'
    have hT''_not : T'' ∉ D₁ := fun hm ↦ hT'_not <| by
      have hm' := D₁.smul_mem ω hm
      simpa [T'', smul_smul, mul_inv_cancel₀ hω_ne] using hm'
    let b₁₁ := ω⁻¹ * a₁₁; let b₁₂ := ω⁻¹ * a₁₂; let b₂₁ := ω⁻¹ * a₂₁
    have hb_id : b₁₁ ^ 2 + b₁₂ * b₂₁ = -1 := by
      dsimp only [b₁₁, b₁₂, b₂₁]
      calc (ω⁻¹ * a₁₁) ^ 2 + (ω⁻¹ * a₁₂) * (ω⁻¹ * a₂₁)
          = (ω ^ 2)⁻¹ * (a₁₁ ^ 2 + a₁₂ * a₂₁) := by ring
        _ = (ω ^ 2)⁻¹ * (-ω ^ 2) := by rw [hω_sq, neg_neg]
        _ = -1 := by field_simp [hω_ne]
    have hb₂₁_ne : b₂₁ ≠ 0 := fun hb0 ↦ by
      rw [hb0, mul_zero, add_zero] at hb_id
      nlinarith [sq_nonneg b₁₁]
    have hT''X₀ : ⁅T'', X₀⁆ = b₁₁ • X₀ + b₂₁ • Y₀ := by
      dsimp only [T'', b₁₁, b₂₁]; rw [smul_lie, hT'X₀, smul_add, smul_smul, smul_smul]
    have hT''Y₀ : ⁅T'', Y₀⁆ = b₁₂ • X₀ + (-b₁₁) • Y₀ := by
      dsimp only [T'', b₁₁, b₁₂]; rw [smul_lie, hT'Y₀, smul_add, smul_smul, smul_smul]; module
    have hT''Z₀ : ⁅T'', Z₀⁆ = 0 := by dsimp only [T'']; rw [smul_lie, hT'Z₀, smul_zero]
    let X : L := X₀
    let Y : L := -⁅T'', X₀⁆
    let Z : L := ⁅X, Y⁆
    have hY_eq : Y = (-b₁₁) • X₀ + (-b₂₁) • Y₀ := by dsimp only [Y]; rw [hT''X₀]; module
    have hTX : ⁅T'', X⁆ = -Y := by dsimp only [X, Y]; rw [neg_neg]
    have hTY : ⁅T'', Y⁆ = X := by
      rw [hY_eq, lie_add, lie_smul, lie_smul, hT''X₀, hT''Y₀]
      have halg : (-b₁₁) • (b₁₁ • X₀ + b₂₁ • Y₀) + (-b₂₁) • (b₁₂ • X₀ + (-b₁₁) • Y₀) =
          (-(b₁₁ ^ 2 + b₁₂ * b₂₁)) • X₀ + (-b₁₁ * b₂₁ + b₂₁ * b₁₁) • Y₀ := by module
      have hzero : -b₁₁ * b₂₁ + b₂₁ * b₁₁ = 0 := by ring
      rw [halg, hb_id, hzero]; simp [X]
    have hZ_eq : Z = (-b₂₁) • Z₀ := by
      dsimp only [Z, X]; rw [hY_eq, lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add]
    have hZ_ne : Z ≠ 0 := by
      rw [hZ_eq]; exact smul_ne_zero (neg_ne_zero.mpr hb₂₁_ne) hZ₀_ne
    have hZ_mem₂ : Z ∈ D₂ := hZ_eq ▸ D₂.smul_mem (-b₂₁) hZ₀_mem₂
    have hY_mem₁ : Y ∈ D₁ := hY_eq ▸ D₁.add_mem (D₁.smul_mem _ x₀.2) (D₁.smul_mem _ y₀.2)
    have hTZ : ⁅T'', Z⁆ = 0 := by rw [hZ_eq, lie_smul, hT''Z₀, smul_zero]
    have hXZ : ⁅X, Z⁆ = 0 := hcomm X x₀.2 Z hZ_mem₂
    have hYZ : ⁅Y, Z⁆ = 0 := hcomm Y hY_mem₁ Z hZ_mem₂
    have hli : LinearIndependent ℝ ![X, Y, Z, T''] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_four] at hc
      change c 0 • X + c 1 • Y + c 2 • Z + c 3 • T'' = 0 at hc
      have hc3 : c 3 = 0 := by
        by_contra hne; apply hT''_not
        have hmem : c 3 • T'' ∈ D₁ := by
          rw [eq_neg_of_add_eq_zero_right hc]
          exact D₁.neg_mem (D₁.add_mem (D₁.add_mem (D₁.smul_mem _ x₀.2)
            (D₁.smul_mem _ hY_mem₁)) (D₁.smul_mem _ (hle₂₁ hZ_mem₂)))
        simpa [smul_smul, inv_mul_cancel₀ hne] using D₁.smul_mem (c 3)⁻¹ hmem
      rw [hc3, zero_smul, add_zero] at hc
      have hT''c := congrArg (⁅T'', ·⁆) hc
      rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, hTX, hTY, hTZ, smul_zero, add_zero,
        lie_zero] at hT''c
      have hXY0 : (c 1 + c 0 * b₁₁) • X₀ + (c 0 * b₂₁) • Y₀ + (0 : ℝ) • Z₀ = 0 := by
        rw [← hT''c, hY_eq]; module
      obtain ⟨h0, h1, _⟩ := hli_L₃ hXY0
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right hb₂₁_ne
      have hc1 : c 1 = 0 := by simpa [hc0] using h0
      rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hZ_ne
      intro i; fin_cases i <;> assumption
    exact ⟨diamondRot4EquivOfGenerators hdim X Y Z T'' hli rfl hTX hTY hTZ hXZ hYZ⟩
  · right
    let ω : ℝ := Real.sqrt (a₁₁ ^ 2 + a₁₂ * a₂₁)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hpos
    have hω_ne : ω ≠ 0 := hω_pos.ne'
    have hω_sq : ω ^ 2 = a₁₁ ^ 2 + a₁₂ * a₂₁ := Real.sq_sqrt hpos.le
    let T'' : L := ω⁻¹ • T'
    have hT''_not : T'' ∉ D₁ := fun hm ↦ hT'_not <| by
      have hm' := D₁.smul_mem ω hm
      simpa [T'', smul_smul, mul_inv_cancel₀ hω_ne] using hm'
    let b₁₁ := ω⁻¹ * a₁₁; let b₁₂ := ω⁻¹ * a₁₂; let b₂₁ := ω⁻¹ * a₂₁
    have hb_id : b₁₁ ^ 2 + b₁₂ * b₂₁ = 1 := by
      dsimp only [b₁₁, b₁₂, b₂₁]
      calc (ω⁻¹ * a₁₁) ^ 2 + (ω⁻¹ * a₁₂) * (ω⁻¹ * a₂₁)
          = (ω ^ 2)⁻¹ * (a₁₁ ^ 2 + a₁₂ * a₂₁) := by ring
        _ = (ω ^ 2)⁻¹ * ω ^ 2 := by rw [hω_sq]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hω_ne)
    have hT''X₀ : ⁅T'', X₀⁆ = b₁₁ • X₀ + b₂₁ • Y₀ := by
      dsimp only [T'', b₁₁, b₂₁]; rw [smul_lie, hT'X₀, smul_add, smul_smul, smul_smul]
    have hT''Y₀ : ⁅T'', Y₀⁆ = b₁₂ • X₀ + (-b₁₁) • Y₀ := by
      dsimp only [T'', b₁₁, b₁₂]; rw [smul_lie, hT'Y₀, smul_add, smul_smul, smul_smul]; module
    have hT''Z₀ : ⁅T'', Z₀⁆ = 0 := by dsimp only [T'']; rw [smul_lie, hT'Z₀, smul_zero]
    let p₁ : ℝ := if b₁₁ = 1 ∧ b₂₁ = 0 then b₁₂ else b₁₁ - 1
    let p₂ : ℝ := if b₁₁ = 1 ∧ b₂₁ = 0 then -(b₁₁ + 1) else b₂₁
    let q₁ : ℝ := if b₁₁ = -1 ∧ b₂₁ = 0 then b₁₂ else b₁₁ + 1
    let q₂ : ℝ := if b₁₁ = -1 ∧ b₂₁ = 0 then -(b₁₁ - 1) else b₂₁
    have hp_ne : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
      by_cases hp : b₁₁ = 1 ∧ b₂₁ = 0
      · right; simp only [p₂, hp, ↓reduceIte, and_self]; linarith [hp.1]
      · by_cases h1 : b₁₁ - 1 = 0
        · right; simp only [p₂, hp, ↓reduceIte]; exact fun h2 ↦ hp ⟨by linarith, h2⟩
        · left; simp only [p₁, hp, ↓reduceIte]; exact h1
    have hq_ne : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
      by_cases hq : b₁₁ = -1 ∧ b₂₁ = 0
      · right; simp only [q₂, hq, ↓reduceIte, and_self]; linarith [hq.1]
      · by_cases h1 : b₁₁ + 1 = 0
        · right; simp only [q₂, hq, ↓reduceIte]; exact fun h2 ↦ hq ⟨by linarith, h2⟩
        · left; simp only [q₁, hq, ↓reduceIte]; exact h1
    have hp_eig : b₁₁ * p₁ + b₁₂ * p₂ = -p₁ ∧ b₂₁ * p₁ - b₁₁ * p₂ = -p₂ := by
      by_cases hp : b₁₁ = 1 ∧ b₂₁ = 0
      · simp only [p₁, p₂, hp, ↓reduceIte, and_self]
        refine ⟨by ring, by ring⟩
      · simp only [p₁, p₂, hp, ↓reduceIte]
        refine ⟨?_, by ring⟩
        calc b₁₁ * (b₁₁ - 1) + b₁₂ * b₂₁ = (b₁₁ ^ 2 + b₁₂ * b₂₁) - b₁₁ := by ring
          _ = 1 - b₁₁ := by rw [hb_id]
          _ = -(b₁₁ - 1) := by ring
    have hq_eig : b₁₁ * q₁ + b₁₂ * q₂ = q₁ ∧ b₂₁ * q₁ - b₁₁ * q₂ = q₂ := by
      by_cases hq : b₁₁ = -1 ∧ b₂₁ = 0
      · simp only [q₁, q₂, hq, ↓reduceIte, and_self]
        refine ⟨by ring, by ring⟩
      · simp only [q₁, q₂, hq, ↓reduceIte]
        refine ⟨?_, by ring⟩
        calc b₁₁ * (b₁₁ + 1) + b₁₂ * b₂₁ = (b₁₁ ^ 2 + b₁₂ * b₂₁) + b₁₁ := by ring
          _ = b₁₁ + 1 := by rw [hb_id]; ring
    let X : L := p₁ • X₀ + p₂ • Y₀
    let Y : L := q₁ • X₀ + q₂ • Y₀
    let Z : L := ⁅X, Y⁆
    have hX_ne : X ≠ 0 := fun h0 ↦ by
      have h0' : p₁ • X₀ + p₂ • Y₀ + (0 : ℝ) • Z₀ = 0 := by
        simpa [X] using congrArg (· + (0 : ℝ) • Z₀) h0
      obtain ⟨h1, h2, _⟩ := hli_L₃ h0'
      rcases hp_ne with hp1 | hp2 <;> contradiction
    have hY_ne : Y ≠ 0 := fun h0 ↦ by
      have h0' : q₁ • X₀ + q₂ • Y₀ + (0 : ℝ) • Z₀ = 0 := by
        simpa [Y] using congrArg (· + (0 : ℝ) • Z₀) h0
      obtain ⟨h1, h2, _⟩ := hli_L₃ h0'
      rcases hq_ne with hq1 | hq2 <;> contradiction
    have hTX : ⁅T'', X⁆ = -X := by
      dsimp only [X]; rw [lie_add, lie_smul, lie_smul, hT''X₀, hT''Y₀]
      have halg : p₁ • (b₁₁ • X₀ + b₂₁ • Y₀) + p₂ • (b₁₂ • X₀ + (-b₁₁) • Y₀) =
          (b₁₁ * p₁ + b₁₂ * p₂) • X₀ + (b₂₁ * p₁ - b₁₁ * p₂) • Y₀ := by module
      rw [halg, hp_eig.1, hp_eig.2]; module
    have hTY : ⁅T'', Y⁆ = Y := by
      dsimp only [Y]; rw [lie_add, lie_smul, lie_smul, hT''X₀, hT''Y₀]
      have halg : q₁ • (b₁₁ • X₀ + b₂₁ • Y₀) + q₂ • (b₁₂ • X₀ + (-b₁₁) • Y₀) =
          (b₁₁ * q₁ + b₁₂ * q₂) • X₀ + (b₂₁ * q₁ - b₁₁ * q₂) • Y₀ := by module
      rw [halg, hq_eig.1, hq_eig.2]
    have hZ_eq : Z = (p₁ * q₂ - p₂ * q₁) • Z₀ := by
      have hY₀X₀ : ⁅Y₀, X₀⁆ = -Z₀ := by rw [← lie_skew Y₀ X₀]
      dsimp only [Z, X, Y]; rw [add_lie, lie_add, lie_add]
      simp only [smul_lie, lie_smul, lie_self, hY₀X₀, show ⁅X₀, Y₀⁆ = Z₀ from rfl, smul_zero]
      module
    have hdet_pq : p₁ * q₂ - p₂ * q₁ ≠ 0 := by
      intro hdet0
      have kill_pair {r s : ℝ} (hrel : r • X - s • Y = 0) : r = 0 ∧ s = 0 := by
        have hTrel := congrArg (⁅T'', ·⁆) hrel
        rw [lie_sub, lie_smul, lie_smul, hTX, hTY, lie_zero] at hTrel
        have hrX : (2 * r) • X = 0 := by
          have := congrArg₂ (· - ·) hrel hTrel
          rw [sub_zero] at this; rw [← this]; module
        have hsY : (2 * s) • Y = 0 := by
          have := congrArg₂ (· + ·) hrel hTrel
          rw [add_zero] at this; rw [← neg_eq_zero, ← this]; module
        exact ⟨by have := (smul_eq_zero.mp hrX).resolve_right hX_ne; linarith,
          by have := (smul_eq_zero.mp hsY).resolve_right hY_ne; linarith⟩
      have hrel1 : q₁ • X - p₁ • Y = 0 := by
        have halg : q₁ • X - p₁ • Y = -(p₁ * q₂ - p₂ * q₁) • Y₀ := by dsimp only [X, Y]; module
        rw [halg, hdet0, neg_zero, zero_smul]
      have hrel2 : q₂ • X - p₂ • Y = 0 := by
        have halg : q₂ • X - p₂ • Y = (p₁ * q₂ - p₂ * q₁) • X₀ := by dsimp only [X, Y]; module
        rw [halg, hdet0, zero_smul]
      obtain ⟨_, hp1⟩ := kill_pair hrel1
      obtain ⟨_, hp2⟩ := kill_pair hrel2
      rcases hp_ne with h | h <;> contradiction
    have hZ_ne : Z ≠ 0 := by rw [hZ_eq]; exact smul_ne_zero hdet_pq hZ₀_ne
    have hX_mem₁ : X ∈ D₁ := D₁.add_mem (D₁.smul_mem _ x₀.2) (D₁.smul_mem _ y₀.2)
    have hY_mem₁ : Y ∈ D₁ := D₁.add_mem (D₁.smul_mem _ x₀.2) (D₁.smul_mem _ y₀.2)
    have hZ_mem₂ : Z ∈ D₂ := hZ_eq ▸ D₂.smul_mem (p₁ * q₂ - p₂ * q₁) hZ₀_mem₂
    have hTZ : ⁅T'', Z⁆ = 0 := by rw [hZ_eq, lie_smul, hT''Z₀, smul_zero]
    have hXZ : ⁅X, Z⁆ = 0 := hcomm X hX_mem₁ Z hZ_mem₂
    have hYZ : ⁅Y, Z⁆ = 0 := hcomm Y hY_mem₁ Z hZ_mem₂
    have hli : LinearIndependent ℝ ![X, Y, Z, T''] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_four] at hc
      change c 0 • X + c 1 • Y + c 2 • Z + c 3 • T'' = 0 at hc
      have hc3 : c 3 = 0 := by
        by_contra hne; apply hT''_not
        have hmem : c 3 • T'' ∈ D₁ := by
          rw [eq_neg_of_add_eq_zero_right hc]
          exact D₁.neg_mem (D₁.add_mem (D₁.add_mem (D₁.smul_mem _ hX_mem₁)
            (D₁.smul_mem _ hY_mem₁)) (D₁.smul_mem _ (hle₂₁ hZ_mem₂)))
        simpa [smul_smul, inv_mul_cancel₀ hne] using D₁.smul_mem (c 3)⁻¹ hmem
      rw [hc3, zero_smul, add_zero] at hc
      have hT1 := congrArg (⁅T'', ·⁆) hc
      rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, hTX, hTY, hTZ, smul_zero, add_zero,
        lie_zero] at hT1
      have hT2 := congrArg (⁅T'', ·⁆) hT1
      rw [lie_add, lie_smul, lie_smul, lie_neg, hTX, hTY, neg_neg, lie_zero] at hT2
      have hc0 : c 0 = 0 := by
        have hsum0 := congrArg₂ (· - ·) hT2 hT1
        rw [sub_zero] at hsum0
        have hX0 : (2 * c 0) • X = 0 := by rw [← hsum0]; module
        linarith [(smul_eq_zero.mp hX0).resolve_right hX_ne]
      have hc1 : c 1 = 0 := by
        have hsum0 := congrArg₂ (· + ·) hT2 hT1
        rw [add_zero] at hsum0
        have hY0 : (2 * c 1) • Y = 0 := by rw [← hsum0]; module
        linarith [(smul_eq_zero.mp hY0).resolve_right hY_ne]
      rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hZ_ne
      intro i; fin_cases i <;> assumption
    exact ⟨diamondOneEquivOfGenerators hdim X Y Z T'' hli rfl hTX hTY hTZ hXZ hYZ⟩

/-- Every real $\mathrm{MD}(4, 3)$-algebra is indecomposable and is isomorphic either to one of
the four commutative-derived canonical families `InMD43AbelianList` or (when its first derived
ideal is non-abelian, hence isomorphic to `HeisenbergOdd 1`) to `DiamondRot4Algebra` or
`DiamondAlgebra 1`. -/
theorem isMDnmAlgebra_four_three_classification {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 4 3 L) :
    IsIndecomposable L ∧
      ((IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) ∧ InMD43AbelianList L) ∨
       (¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) ∧
         Nonempty (LieAlgebra.derivedSeries ℝ L 1 ≃ₗ⁅ℝ⁆ HeisenbergOdd 1) ∧
         (Nonempty (L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1)))) := by
  refine ⟨h.isIndecomposable_of_codim_one, ?_⟩
  by_cases hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)
  · left; refine ⟨hab, ?_⟩
    rcases (isMDnmAlgebra_def 4 3 L).mp h with ⟨hMDn, _, _, hfr₁⟩
    rcases (isMDnAlgebra_def 4 L).mp hMDn with ⟨hMD, hdim⟩
    let _ : FiniteDimensional ℝ L := ((isMDAlgebra_def L).mp hMD).1
    obtain ⟨A, hA, ⟨e₁⟩⟩ := exists_codimOneAbelianMD_lieEquiv (d := 3) hdim hfr₁ hab
    rcases exists_isPropSimilar_fin_three A hA with
      ⟨l₁, l₂, hl₁, hl₂, hsim⟩ | ⟨l, hl, hsim⟩ | hsim | ⟨l, φ, hl, hφ, hsim⟩
    · left; exact ⟨l₁, l₂, hl₁, hl₂,
        ⟨e₁.trans (codimOneAbelianMDLieEquivOfIsPropSimilar hsim)⟩⟩
    · right; left; exact ⟨l, hl, ⟨e₁.trans (codimOneAbelianMDLieEquivOfIsPropSimilar hsim)⟩⟩
    · right; right; left; exact ⟨e₁.trans (codimOneAbelianMDLieEquivOfIsPropSimilar hsim)⟩
    · right; right; right; exact ⟨l, φ, hl, hφ,
        ⟨e₁.trans (codimOneAbelianMDLieEquivOfIsPropSimilar hsim)⟩⟩
  · right; obtain ⟨hD₁, hL⟩ := exists_diamondEquiv_of_md43_nonabelian h hab
    exact ⟨hab, hD₁, hL⟩

/-- Characterization of real $\mathrm{MD}(4, 3)$-algebras up to Lie algebra isomorphism. -/
theorem isMDnmAlgebra_four_three_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsMDnmAlgebra 4 3 L ↔
      InMD43AbelianList L ∨ Nonempty (L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra) ∨
        Nonempty (L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (isMDnmAlgebra_four_three_classification h).2 with ⟨_, hAb⟩ | ⟨_, _, hD⟩
    · exact Or.inl hAb
    · exact Or.inr hD
  · rcases h with hAb | hR | hD
    · exact (isMDnmAlgebra_four_three_of_inMD43AbelianList hAb).1
    · obtain ⟨e⟩ := hR
      exact (isMDnmAlgebra_iff_of_lieEquiv 4 3 e).mpr isMDnmAlgebra_four_three_diamondRot4Algebra
    · obtain ⟨e⟩ := hD
      exact (isMDnmAlgebra_iff_of_lieEquiv 4 3 e).mpr isMDnmAlgebra_diamondAlgebra_one_codim

/-! ### Part 2: Classification of $\mathrm{MD}(5, 4)$-Algebras and Errata Counterexamples -/

/-- Membership in the fourteen `5`-dimensional semidirect Lie algebra families defined by
`InPaperMD54MatrixList`. -/
def InPaperMD54Algebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
    InPaperMD54MatrixList B ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B)

/-- Definitional unfolding of `InPaperMD54Algebra`. -/
theorem inPaperMD54Algebra_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    InPaperMD54Algebra L ↔
      ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
        InPaperMD54MatrixList B ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B) := Iff.rfl

/-- Membership in the five omitted `5`-dimensional semidirect Lie algebra families defined by
`InOmittedMD54MatrixList`. -/
def InOmittedMD54Algebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
    InOmittedMD54MatrixList B ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B)

/-- Definitional unfolding of `InOmittedMD54Algebra`. -/
theorem inOmittedMD54Algebra_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    InOmittedMD54Algebra L ↔
      ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
        InOmittedMD54MatrixList B ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B) := Iff.rfl

/-- Every Lie algebra in `InPaperMD54Algebra` is an indecomposable $\mathrm{MD}(5, 4)$-algebra. -/
theorem isMDnmAlgebra_five_four_of_inPaperMD54Algebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : InPaperMD54Algebra L) : IsMDnmAlgebra 5 4 L ∧ IsIndecomposable L := by
  rcases h with ⟨B, hB, ⟨e⟩⟩
  obtain ⟨hMD, hInd⟩ :=
    isMDnmAlgebra_codimOneAbelianMD (d := 4) (by decide) (isUnit_of_inPaperMD54MatrixList hB)
  exact ⟨(isMDnmAlgebra_iff_of_lieEquiv 5 4 e).mpr hMD,
    (isIndecomposable_iff_of_lieEquiv e).mpr hInd⟩

/-- Every Lie algebra in `InOmittedMD54Algebra` is an indecomposable $\mathrm{MD}(5, 4)$-algebra.
-/
theorem isMDnmAlgebra_five_four_of_inOmittedMD54Algebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : InOmittedMD54Algebra L) : IsMDnmAlgebra 5 4 L ∧ IsIndecomposable L := by
  rcases h with ⟨B, hB, ⟨e⟩⟩
  obtain ⟨hMD, hInd⟩ :=
    isMDnmAlgebra_codimOneAbelianMD (d := 4) (by decide) (isUnit_of_inOmittedMD54MatrixList hB)
  exact ⟨(isMDnmAlgebra_iff_of_lieEquiv 5 4 e).mpr hMD,
    (isIndecomposable_iff_of_lieEquiv e).mpr hInd⟩

private theorem md54_counterexample_of_not_isPropSimilar {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsUnit A)
    (hnot : ∀ {B : Matrix (Fin 4) (Fin 4) ℝ}, InPaperMD54MatrixList B → ¬ IsPropSimilar A B) :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD A) ∧ IsIndecomposable (CodimOneAbelianMD A) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD A) := by
  obtain ⟨hMD, hInd⟩ := isMDnmAlgebra_codimOneAbelianMD (d := 4) (by decide) hA
  refine ⟨hMD, hInd, inferInstance, ?_⟩
  rintro ⟨B, hB, hEquiv⟩
  exact hnot hB ((nonempty_codimOneAbelianMD_lieEquiv_iff_isPropSimilar hA
    (isUnit_of_inPaperMD54MatrixList hB)).mp hEquiv)

/-- First omitted $\mathrm{MD}(5, 4)$ family: for `lam ≠ 0` and `lam ≠ 1`,
`CodimOneAbelianMD (mat54_omitted_1 lam)` is an indecomposable $\mathrm{MD}(5, 4)$-algebra with
commutative derived ideal that does not belong to `InPaperMD54Algebra`. -/
theorem omitted_md54_counterexample_1 {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD (mat54_omitted_1 lam)) ∧
      IsIndecomposable (CodimOneAbelianMD (mat54_omitted_1 lam)) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD (mat54_omitted_1 lam)) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD (mat54_omitted_1 lam)) :=
  md54_counterexample_of_not_isPropSimilar (isUnit_mat54_omitted_1 h0)
    fun hB ↦ not_isPropSimilar_inPaperMD54MatrixList_omitted_1 h0 h1 hB

/-- Second omitted $\mathrm{MD}(5, 4)$ family: `CodimOneAbelianMD mat54_omitted_2` is an
indecomposable $\mathrm{MD}(5, 4)$-algebra with commutative derived ideal that does not belong to
`InPaperMD54Algebra`. -/
theorem omitted_md54_counterexample_2 :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD mat54_omitted_2) ∧
      IsIndecomposable (CodimOneAbelianMD mat54_omitted_2) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD mat54_omitted_2) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD mat54_omitted_2) :=
  md54_counterexample_of_not_isPropSimilar isUnit_mat54_omitted_2
    fun hB ↦ not_isPropSimilar_inPaperMD54MatrixList_omitted_2 hB

/-- Third omitted $\mathrm{MD}(5, 4)$ family: `CodimOneAbelianMD mat54_omitted_3` is an
indecomposable $\mathrm{MD}(5, 4)$-algebra with commutative derived ideal that does not belong to
`InPaperMD54Algebra`. -/
theorem omitted_md54_counterexample_3 :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD mat54_omitted_3) ∧
      IsIndecomposable (CodimOneAbelianMD mat54_omitted_3) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD mat54_omitted_3) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD mat54_omitted_3) :=
  md54_counterexample_of_not_isPropSimilar isUnit_mat54_omitted_3
    fun hB ↦ not_isPropSimilar_inPaperMD54MatrixList_omitted_3 hB

/-- Fourth omitted $\mathrm{MD}(5, 4)$ family: `CodimOneAbelianMD mat54_omitted_4` is an
indecomposable $\mathrm{MD}(5, 4)$-algebra with commutative derived ideal that does not belong to
`InPaperMD54Algebra`. -/
theorem omitted_md54_counterexample_4 :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD mat54_omitted_4) ∧
      IsIndecomposable (CodimOneAbelianMD mat54_omitted_4) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD mat54_omitted_4) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD mat54_omitted_4) :=
  md54_counterexample_of_not_isPropSimilar isUnit_mat54_omitted_4
    fun hB ↦ not_isPropSimilar_inPaperMD54MatrixList_omitted_4 hB

/-- Fifth omitted $\mathrm{MD}(5, 4)$ family: for `φ ∈ Set.Ioo 0 Real.pi`,
`CodimOneAbelianMD (mat54_omitted_5 φ)` is an indecomposable $\mathrm{MD}(5, 4)$-algebra with
commutative derived ideal that does not belong to `InPaperMD54Algebra`. -/
theorem omitted_md54_counterexample_5 {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    IsMDnmAlgebra 5 4 (CodimOneAbelianMD (mat54_omitted_5 φ)) ∧
      IsIndecomposable (CodimOneAbelianMD (mat54_omitted_5 φ)) ∧
      IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD (mat54_omitted_5 φ)) 1) ∧
      ¬ InPaperMD54Algebra (CodimOneAbelianMD (mat54_omitted_5 φ)) :=
  md54_counterexample_of_not_isPropSimilar (isUnit_mat54_omitted_5 φ)
    fun hB ↦ not_isPropSimilar_inPaperMD54MatrixList_omitted_5 hφ hB

/-- Existence of a real $\mathrm{MD}(5, 4)$-algebra not isomorphic to any algebra in
`InPaperMD54Algebra`. -/
theorem exists_md54_not_inPaperMD54Algebra :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L),
      IsMDnmAlgebra 5 4 L ∧ ¬ InPaperMD54Algebra L :=
  ⟨CodimOneAbelianMD mat54_omitted_2, inferInstance, inferInstance,
    omitted_md54_counterexample_2.1, omitted_md54_counterexample_2.2.2.2⟩

/-- Sharp classification of real $\mathrm{MD}(5, 4)$-algebras: every $\mathrm{MD}(5, 4)$-algebra
is indecomposable, has commutative first derived ideal, and belongs either to `InPaperMD54Algebra`
or to `InOmittedMD54Algebra`. -/
theorem isMDnmAlgebra_five_four_classification {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 5 4 L) :
    IsIndecomposable L ∧ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) ∧
      (InPaperMD54Algebra L ∨ InOmittedMD54Algebra L) := by
  refine ⟨h.isIndecomposable_of_codim_one,
    isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt (n := 5) (by decide) h, ?_⟩
  obtain ⟨A, hA, ⟨e₁⟩⟩ :=
    exists_codimOneAbelianMD_lieEquiv_of_isMDnmAlgebra_of_four_lt (n := 5) (by decide) h
  obtain ⟨B, hB_or, hsim⟩ := exists_isPropSimilar_fin_four A hA
  let e : L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B := e₁.trans (codimOneAbelianMDLieEquivOfIsPropSimilar hsim)
  rcases hB_or with hBp | hBo
  · exact Or.inl ⟨B, hBp, ⟨e⟩⟩
  · exact Or.inr ⟨B, hBo, ⟨e⟩⟩

/-- Complete characterization of real $\mathrm{MD}(5, 4)$-algebras up to Lie algebra isomorphism. -/
theorem isMDnmAlgebra_five_four_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsMDnmAlgebra 5 4 L ↔ InPaperMD54Algebra L ∨ InOmittedMD54Algebra L :=
  ⟨fun h ↦ (isMDnmAlgebra_five_four_classification h).2.2,
    fun h ↦ h.elim (fun hp ↦ (isMDnmAlgebra_five_four_of_inPaperMD54Algebra hp).1)
      (fun ho ↦ (isMDnmAlgebra_five_four_of_inOmittedMD54Algebra ho).1)⟩

end Papers.arxiv_1504_04431
