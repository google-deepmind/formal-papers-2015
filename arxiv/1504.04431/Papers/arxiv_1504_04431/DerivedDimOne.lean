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

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1504_04431.Basic
public import Papers.arxiv_1504_04431.CanonicalAlgebras
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Classification of $\mathrm{MD}(*, 1)$-Algebras and Canonical $\mathrm{MD}$ Families

This module formalizes under standard Lean axioms the $\mathrm{MD}$-class properties of the
canonical Lie algebra families (`aff(ℝ)`, the odd-dimensional Heisenberg algebras, and the real
Diamond algebras), the structure theory of real Lie algebras with one-dimensional derived ideal,
the classification of $\mathrm{MD}(*, 1)$-algebras, the indecomposability characterization of
Heisenberg Lie algebras, and the classifications of $\mathrm{MD}(4, 1)$ and $\mathrm{MD}(5, 1)$.

## Main declarations

* `AbelianLie`, `finrank_abelianLie`, `abelianLieEquivOfIsLieAbelian`, `isMDnmAlgebra_affineLine`,
  `isIndecomposable_affineLine`, `isMDnmAlgebra_heisenbergOdd`, `isMDnmAlgebra_diamondAlgebra_iff`,
  `isMDnmAlgebra_diamondRot4Algebra`.
* `isSolvable_of_finrank_derivedSeries_one_le_one`, `nonCentralDerivedOne_structure`,
  `CentralDerivedOneAlgebra`, `exists_lieEquiv_centralDerivedOneAlgebra`,
  `isMDnmAlgebra_of_derivedSeries_one_le_center`, `isDecomposable_iff_one_lt_finrank_center`,
  `isIndecomposable_heisenbergOdd`, `nonempty_lieEquiv_centralDerivedOneAlgebra_iff`,
  `exists_heisenbergOdd_prod_lieEquiv_centralDerivedOneAlgebra`.
* `isMDStarOne_iff_finrank_derivedSeries_one`, `mdStarOne_classification`,
  `mdStarOne_cases_pairwise_disjoint`, `tfae_isIndecomposable_heisenbergOdd`,
  `isMDnmAlgebra_four_one_classification`, `isMDnmAlgebra_five_one_classification`,
  `isMDnmAlgebra_five_one_heisenbergOdd_one_prod_two_counterexample`.

## Source correspondence

* `main.tex` §§2.3--2.5 (Rem. 2.11, Props. 2.13 & 2.15), §§3.1--3.2 (Props. 3.1 & 3.3),
  §4.1 (Thm. 4.1, Cor. 4.2), §4.2 (Lems. 4.7--4.11, Rems. 4.10 & 4.12).

## Formalization notes

* In `arXiv:1504.04431v2`, Proposition 3.3 (`main.tex` §3.2, lines 357--363) lists two
  $\mathrm{MD}(5, 1)$ isomorphism classes ($\mathfrak{h}_5$ and
  $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^3$). By Theorem 4.1(iv) (`n = 5, m = 1`),
  $\mathfrak{h}_3 \oplus \mathbb{R}^2$ (`HeisenbergOdd 1 × AbelianLie 2`) is a third,
  non-isomorphic $\mathrm{MD}(5, 1)$-algebra (`isMDnmAlgebra_five_one_classification`,
  `isMDnmAlgebra_five_one_heisenbergOdd_one_prod_two_counterexample`).
-/

@[expose] public section

open scoped Matrix
open TauCeti.LieAlgebra (AffineLine)

namespace Papers.arxiv_1504_04431

/-! ### Part 1: Abelian Lie Algebra Carrier and Canonical $\mathrm{MD}$ Families -/

/-- The `k`-dimensional real commutative Lie algebra $\mathbb{R}^k$ with trivial Lie bracket. -/
@[ext] structure AbelianLie (k : ℕ) where
  /-- Coordinate vector in `Fin k → ℝ`. -/
  coords : Fin k → ℝ

namespace AbelianLie
variable {k : ℕ}
instance : Zero (AbelianLie k) := ⟨⟨0⟩⟩
instance : Add (AbelianLie k) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg (AbelianLie k) := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub (AbelianLie k) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (AbelianLie k) := ⟨fun c u ↦ ⟨c • u.coords⟩⟩
@[simp, grind =] theorem zero_coords : (0 : AbelianLie k).coords = 0 := rfl
@[simp, grind =] theorem add_coords (u v : AbelianLie k) :
    (u + v).coords = u.coords + v.coords := rfl
@[simp, grind =] theorem neg_coords (u : AbelianLie k) : (-u).coords = -u.coords := rfl
@[simp, grind =] theorem sub_coords (u v : AbelianLie k) :
    (u - v).coords = u.coords - v.coords := rfl
@[simp, grind =] theorem smul_coords {S : Type*} [SMul S ℝ] (c : S) (u : AbelianLie k) :
    (c • u).coords = c • u.coords := rfl
instance instAddCommGroup : AddCommGroup (AbelianLie k) :=
  Function.Injective.addCommGroup AbelianLie.coords (fun _ _ h ↦ AbelianLie.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (AbelianLie k) :=
  Function.Injective.module ℝ ⟨⟨AbelianLie.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ AbelianLie.ext h) (fun _ _ ↦ rfl)
instance instBracket : Bracket (AbelianLie k) (AbelianLie k) := ⟨fun _ _ ↦ 0⟩
@[simp, grind =] theorem lie_eq_zero (u v : AbelianLie k) : ⁅u, v⁆ = 0 := rfl
instance instLieRing : LieRing (AbelianLie k) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp
instance instLieAlgebra : LieAlgebra ℝ (AbelianLie k) where lie_smul _ _ _ := by simp
instance instIsLieAbelian : IsLieAbelian (AbelianLie k) := ⟨fun _ _ ↦ rfl⟩
/-- Coordinate linear equivalence `AbelianLie k ≃ₗ[ℝ] (Fin k → ℝ)`. -/
def equivFun (k : ℕ) : AbelianLie k ≃ₗ[ℝ] (Fin k → ℝ) :=
  { toFun := AbelianLie.coords, invFun := AbelianLie.mk, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem equivFun_apply (u : AbelianLie k) : equivFun k u = u.coords := rfl
@[simp] theorem equivFun_symm_apply (f : Fin k → ℝ) : (equivFun k).symm f = ⟨f⟩ := rfl
/-- Standard `ℝ`-basis of `AbelianLie k` indexed by `Fin k`. -/
noncomputable def basis (k : ℕ) : Module.Basis (Fin k) ℝ (AbelianLie k) :=
  Module.Basis.ofEquivFun (equivFun k)
instance instFiniteDimensional (k : ℕ) : FiniteDimensional ℝ (AbelianLie k) :=
  Module.Finite.equiv (equivFun k).symm
instance instSubsingletonZero : Subsingleton (AbelianLie 0) :=
  ⟨fun u v ↦ AbelianLie.ext (Subsingleton.elim u.coords v.coords)⟩
/-- `AbelianLie k` is nontrivial whenever `0 < k`. -/
theorem nontrivial_of_pos {k : ℕ} (hk : 0 < k) : Nontrivial (AbelianLie k) :=
  ⟨⟨⟨fun _ ↦ 1⟩, 0, fun h ↦ by simpa using congrFun (congrArg AbelianLie.coords h) ⟨0, hk⟩⟩⟩
instance instNontrivial [NeZero k] : Nontrivial (AbelianLie k) :=
  nontrivial_of_pos (Nat.pos_of_ne_zero (NeZero.ne k))
end AbelianLie
/-- `AbelianLie k` has real dimension `k`. -/
@[simp, grind =] theorem finrank_abelianLie (k : ℕ) : Module.finrank ℝ (AbelianLie k) = k := by
  rw [Module.finrank_eq_card_basis (AbelianLie.basis k), Fintype.card_fin]
/-- Any `k`-dimensional abelian real Lie algebra is Lie-isomorphic to `AbelianLie k`. -/
noncomputable def abelianLieEquivOfIsLieAbelian {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [FiniteDimensional ℝ A] [IsLieAbelian A] {k : ℕ} (hk : Module.finrank ℝ A = k) :
    A ≃ₗ⁅ℝ⁆ AbelianLie k :=
  let eLin := (Module.finBasisOfFinrankEq ℝ A hk).equivFun.trans (AbelianLie.equivFun k).symm
  { eLin with
    map_lie' := fun {x y} ↦ by
      change eLin ⁅x, y⁆ = ⁅eLin x, eLin y⁆
      rw [trivial_lie_zero A A x y, map_zero, AbelianLie.lie_eq_zero] }
/-- Projection onto the first factor gives a Lie isomorphism `(L × A) ≃ₗ⁅ℝ⁆ L` when `A` is
subsingleton. -/
def lieEquivOfSubsingletonRight (L A : Type*) [LieRing L] [LieAlgebra ℝ L]
    [LieRing A] [LieAlgebra ℝ A] [Subsingleton A] : (L × A) ≃ₗ⁅ℝ⁆ L :=
  { toFun := Prod.fst, invFun := fun x ↦ (x, 0)
    left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2), right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
private theorem mem_center_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x : L) :
    x ∈ LieAlgebra.center ℝ L ↔ ∀ y : L, ⁅y, x⁆ = 0 := by rw [LieModule.mem_maxTrivSubmodule]
private theorem nontrivial_affineLine : Nontrivial (AffineLine ℝ) :=
  ⟨⟨AffineLine.translation ℝ, 0, AffineLine.translation_ne_zero ℝ⟩⟩
private theorem finrank_derivedSeries_one_of_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 0 := by
  have hbot : LieAlgebra.derivedSeries ℝ L 1 = ⊥ := by
    rw [eq_bot_iff]; intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    refine Submodule.span_induction (fun _ hz ↦ ?_) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hw'
    rcases hz with ⟨x, y, rfl⟩; rw [trivial_lie_zero]; exact zero_mem _
  rw [hbot]; exact Module.finrank_zero_of_subsingleton
private theorem coe_derivedSeries_one_prod_of_isLieAbelian (L A : Type*) [LieRing L] [LieAlgebra ℝ
    L] [LieRing A] [LieAlgebra ℝ A] [IsLieAbelian A] : (LieAlgebra.derivedSeries ℝ (L × A)
    1).toSubmodule = (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.map (LinearMap.inl ℝ L A) := by
  have h1 : (LieAlgebra.derivedSeries ℝ (L × A) 1).toSubmodule =
      Submodule.span ℝ {x : L × A | ∃ a b : L × A, ⁅a, b⁆ = x} := by
    apply LieAlgebra.coe_derivedSeries_one_eq
  have h2 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule =
      Submodule.span ℝ {x : L | ∃ a b : L, ⁅a, b⁆ = x} := by
    apply LieAlgebra.coe_derivedSeries_one_eq
  rw [h1, h2, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, y, rfl⟩
    have heq : (⁅x, y⁆ : L × A) = LinearMap.inl ℝ L A ⁅x.1, y.1⁆ :=
      Prod.ext rfl (trivial_lie_zero A A x.2 y.2)
    rw [heq]; exact Submodule.subset_span ⟨⁅x.1, y.1⁆, ⟨x.1, y.1, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    have heq : LinearMap.inl ℝ L A ⁅x, y⁆ = ⁅(x, (0 : A)), (y, (0 : A))⁆ :=
      Prod.ext rfl (trivial_lie_zero A A 0 0).symm
    rw [heq]; exact Submodule.subset_span ⟨(x, 0), (y, 0), rfl⟩
private theorem finrank_derivedSeries_one_prod_of_isLieAbelian (L A : Type*) [LieRing L]
    [LieAlgebra ℝ L] [LieRing A] [LieAlgebra ℝ A] [IsLieAbelian A] : Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ (L × A) 1) = Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) :=
    by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (L × A) 1).toSubmodule =
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  rw [coe_derivedSeries_one_prod_of_isLieAbelian]
  exact (Submodule.equivMapOfInjective (LinearMap.inl ℝ L A)
    (fun _ _ h ↦ congrArg Prod.fst h) _).finrank_eq.symm
private theorem derivedSeries_one_le_center_of_lieEquiv {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') (h : (LieAlgebra.derivedSeries ℝ L
    1).toLieSubalgebra ≤ LieAlgebra.center ℝ L) : (LieAlgebra.derivedSeries ℝ L' 1).toLieSubalgebra
    ≤ LieAlgebra.center ℝ L' := by
  intro u hu; refine (mem_center_iff u).mpr ?_
  have hu' : u ∈ (LieAlgebra.derivedSeries ℝ L' 1 : Submodule ℝ L') := hu
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hu'
  refine Submodule.span_induction (p := fun w _ ↦ ∀ y : L', ⁅y, w⁆ = 0)
    (fun _ hz y ↦ ?_) (fun y ↦ lie_zero y)
    (fun _ _ _ _ ha hb y ↦ by rw [lie_add, ha y, hb y, add_zero])
    (fun c _ _ ha y ↦ by rw [lie_smul, ha y, smul_zero]) hu'
  rcases hz with ⟨a, b, rfl⟩
  have hm : ⁅e.symm a, e.symm b⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have h0 : ⁅e.symm y, ⁅e.symm a, e.symm b⁆⁆ = 0 := (mem_center_iff _).mp (h hm) (e.symm y)
  calc ⁅y, ⁅a, b⁆⁆ = ⁅e (e.symm y), e ⁅e.symm a, e.symm b⁆⁆ := by
        rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    _ = e ⁅e.symm y, ⁅e.symm a, e.symm b⁆⁆ := (e.map_lie _ _).symm
    _ = 0 := by rw [h0, map_zero]
private theorem derivedSeries_one_le_center_congr {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') :
    (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L ↔
      (LieAlgebra.derivedSeries ℝ L' 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L' :=
  ⟨derivedSeries_one_le_center_of_lieEquiv e, derivedSeries_one_le_center_of_lieEquiv e.symm⟩
private theorem derivedSeries_one_le_center_prod_of_isLieAbelian (L A : Type*) [LieRing L]
    [LieAlgebra ℝ L] [LieRing A] [LieAlgebra ℝ A] [IsLieAbelian A] : (LieAlgebra.derivedSeries ℝ (L
    × A) 1).toLieSubalgebra ≤ LieAlgebra.center ℝ (L × A) ↔ (LieAlgebra.derivedSeries ℝ L
    1).toLieSubalgebra ≤ LieAlgebra.center ℝ L := by
  refine ⟨fun h u hu ↦ (mem_center_iff u).mpr fun x ↦ ?_,
    fun h p hp ↦ (mem_center_iff p).mpr fun q ↦ ?_⟩
  · have hp : (u, (0 : A)) ∈ (LieAlgebra.derivedSeries ℝ (L × A) 1).toSubmodule := by
      rw [coe_derivedSeries_one_prod_of_isLieAbelian]; exact ⟨u, hu, rfl⟩
    exact congrArg Prod.fst ((mem_center_iff (u, (0 : A))).mp (h hp) (x, 0))
  · have hp' : p ∈ (LieAlgebra.derivedSeries ℝ (L × A) 1).toSubmodule := hp
    rw [coe_derivedSeries_one_prod_of_isLieAbelian] at hp'; rcases hp' with ⟨u, hu, rfl⟩
    exact Prod.ext ((mem_center_iff u).mp (h hu) q.1) (trivial_lie_zero A A q.2 0)

/-! #### Canonical Families: `AffineLine ℝ`, `HeisenbergOdd m`, and `DiamondAlgebra m` -/

/-- Exact coadjoint orbit dimension of `F` on `AffineLine ℝ`. -/
theorem coadjointOrbitDim_affineLine (F : Module.Dual ℝ (AffineLine ℝ)) : coadjointOrbitDim
    (AffineLine ℝ) F = if F (AffineLine.translation ℝ) = 0 then 0 else 2 := by
  rw [coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_affineLine]
/-- The maximal coadjoint orbit dimension of `AffineLine ℝ` equals `2`. -/
@[simp, grind =]
theorem maxCoadjointOrbitDim_affineLine : maxCoadjointOrbitDim (AffineLine ℝ) = 2 := by
  apply le_antisymm (maxCoadjointOrbitDim_le_finrank.trans finrank_affineLine.le)
  let F₀ : Module.Dual ℝ (AffineLine ℝ) := LinearMap.snd ℝ ℝ ℝ
  have h2 : coadjointOrbitDim (AffineLine ℝ) F₀ = 2 := by
    rw [coadjointOrbitDim_affineLine]; have h1 : F₀ (AffineLine.translation ℝ) = 1 := by simp [F₀]
    rw [h1]; norm_num
  exact h2 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
/-- `AffineLine ℝ` is an $\mathrm{MD}(2, 1)$-algebra. -/
theorem isMDnmAlgebra_affineLine : IsMDnmAlgebra 2 1 (AffineLine ℝ) := by
  rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
  refine ⟨⟨⟨inferInstance, inferInstance, fun F ↦ ?_⟩, finrank_affineLine⟩,
    Nat.zero_lt_one, by omega, finrank_derivedSeries_one_affineLine⟩
  rw [coadjointOrbitDim_affineLine, maxCoadjointOrbitDim_affineLine]; split_ifs <;> simp
/-- `AffineLine ℝ` is an indecomposable real Lie algebra. -/
theorem isIndecomposable_affineLine : IsIndecomposable (AffineLine ℝ) := by
  have := nontrivial_affineLine; rw [isIndecomposable_iff_not_isDecomposable, isDecomposable_def]
  rintro ⟨A, B, hA, hB, hcompl⟩
  exact AffineLine.translation_ne_zero ℝ (hcompl.disjoint.le_bot
    ⟨AffineLine.translation_mem_of_ne_bot ℝ hA, AffineLine.translation_mem_of_ne_bot ℝ hB⟩)
private theorem not_derivedSeries_one_le_center_affineLine : ¬ ((LieAlgebra.derivedSeries ℝ
    (AffineLine ℝ) 1).toLieSubalgebra ≤ LieAlgebra.center ℝ (AffineLine ℝ)) := by
  intro hle
  have ht : AffineLine.translation ℝ ∈ LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1 := by
    rw [derivedSeries_one_affineLine, AffineLine.mem_translationIdeal]
    exact AffineLine.fst_translation
  have hc : AffineLine.translation ℝ ∈ LieAlgebra.center ℝ (AffineLine ℝ) := hle ht
  rw [center_affineLine, LieSubmodule.mem_bot] at hc; exact AffineLine.translation_ne_zero ℝ hc
/-- Exact coadjoint orbit dimension of `F` on `HeisenbergOdd m`. -/
theorem coadjointOrbitDim_heisenbergOdd (m : ℕ) (F : Module.Dual ℝ (HeisenbergOdd m)) :
    coadjointOrbitDim (HeisenbergOdd m) F = if F (HeisenbergOdd.Z m) = 0 then 0 else 2 * m := by
  rw [coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_heisenbergOdd]
/-- The maximal coadjoint orbit dimension of `HeisenbergOdd m` equals `2 * m`. -/
@[simp, grind =] theorem maxCoadjointOrbitDim_heisenbergOdd (m : ℕ) : maxCoadjointOrbitDim
    (HeisenbergOdd m) = 2 * m := by
  rw [maxCoadjointOrbitDim_def, finrank_heisenbergOdd, index_heisenbergOdd]; omega
/-- For `0 < m`, `HeisenbergOdd m` is an $\mathrm{MD}(2m + 1, 1)$-algebra. -/
theorem isMDnmAlgebra_heisenbergOdd {m : ℕ} (hm : 0 < m) : IsMDnmAlgebra (2 * m + 1) 1
    (HeisenbergOdd m) := by
  rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
  refine ⟨⟨⟨inferInstance, inferInstance, fun F ↦ ?_⟩, finrank_heisenbergOdd m⟩,
    Nat.zero_lt_one, by omega, finrank_derivedSeries_one_heisenbergOdd hm⟩
  rw [coadjointOrbitDim_heisenbergOdd, maxCoadjointOrbitDim_heisenbergOdd]; split_ifs <;> simp
/-- For `0 < m`, `coadjointOrbitDim (HeisenbergOdd m) F = 0 ↔ F (HeisenbergOdd.Z m) = 0`. -/
theorem coadjointOrbitDim_heisenbergOdd_eq_zero_iff {m : ℕ} (hm : 0 < m)
    (F : Module.Dual ℝ (HeisenbergOdd m)) :
    coadjointOrbitDim (HeisenbergOdd m) F = 0 ↔ F (HeisenbergOdd.Z m) = 0 := by
  rw [coadjointOrbitDim_heisenbergOdd]
  split_ifs with hF <;> [simp [hF]; (simp only [hF, iff_false]; omega)]
/-- For `0 < m`, `coadjointOrbitDim (HeisenbergOdd m) F = 2 * m ↔ F (HeisenbergOdd.Z m) ≠ 0`. -/
theorem coadjointOrbitDim_heisenbergOdd_eq_two_mul_iff {m : ℕ} (hm : 0 < m)
    (F : Module.Dual ℝ (HeisenbergOdd m)) :
    coadjointOrbitDim (HeisenbergOdd m) F = 2 * m ↔ F (HeisenbergOdd.Z m) ≠ 0 := by
  rw [coadjointOrbitDim_heisenbergOdd]
  split_ifs with hF <;> [(simp only [hF, ne_eq, not_true_eq_false, iff_false]; omega); simp [hF]]
/-- The maximal coadjoint orbit dimension of `DiamondAlgebra 1` equals `2`. -/
@[simp, grind =] theorem maxCoadjointOrbitDim_diamondAlgebra_one :
    maxCoadjointOrbitDim (DiamondAlgebra 1) = 2 := by
  apply le_antisymm
  · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := DiamondAlgebra 1)
    rw [← hF, coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_diamondAlgebra_one]
    split_ifs <;> omega
  · obtain ⟨F, hF⟩ := exists_dual_rank_two_diamondAlgebra_one
    have h2 : coadjointOrbitDim (DiamondAlgebra 1) F = 2 := by rw [coadjointOrbitDim_def]; exact hF
    exact h2 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F
/-- `DiamondAlgebra 1` is an $\mathrm{MD}(4, 3)$-algebra. -/
theorem isMDnmAlgebra_diamondAlgebra_one : IsMDnmAlgebra 4 3 (DiamondAlgebra 1) := by
  rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
  refine ⟨⟨⟨inferInstance, inferInstance, fun F ↦ ?_⟩, by simp⟩,
    by omega, by omega, by simpa using finrank_derivedSeries_one_diamondAlgebra (m := 1) (by omega)⟩
  rw [coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_diamondAlgebra_one,
    maxCoadjointOrbitDim_diamondAlgebra_one]; split_ifs <;> simp
/-- For `1 < m`, `DiamondAlgebra m` is not an $\mathrm{MD}$-algebra. -/
theorem not_isMDAlgebra_diamondAlgebra_of_one_lt {m : ℕ} (hm : 1 < m) :
    ¬ IsMDAlgebra (DiamondAlgebra m) := by
  rw [isMDAlgebra_def]; rintro ⟨-, -, horb⟩
  obtain ⟨F₁, F₂, h₁, h₂, hne⟩ := exists_dual_ranks_two_and_two_mul_diamondAlgebra hm
  have ho₁ : coadjointOrbitDim (DiamondAlgebra m) F₁ = 2 := by rw [coadjointOrbitDim_def]; exact h₁
  have ho₂ : coadjointOrbitDim (DiamondAlgebra m) F₂ = 2 * m := by
    rw [coadjointOrbitDim_def]; exact h₂
  have hm₁ : 2 = maxCoadjointOrbitDim (DiamondAlgebra m) := by rcases horb F₁ <;> omega
  have hm₂ : 2 * m = maxCoadjointOrbitDim (DiamondAlgebra m) := by rcases horb F₂ <;> omega
  exact hne (hm₁.trans hm₂.symm)
/-- For `0 < m`, `DiamondAlgebra m` is an $\mathrm{MD}$-algebra iff `m = 1`. -/
theorem isMDAlgebra_diamondAlgebra_iff {m : ℕ} (hm : 0 < m) :
    IsMDAlgebra (DiamondAlgebra m) ↔ m = 1 := by
  refine ⟨fun hMD ↦ by by_contra hne; exact not_isMDAlgebra_diamondAlgebra_of_one_lt (by omega) hMD,
    fun hm1 ↦ ?_⟩
  subst hm1; exact (((isMDnmAlgebra_def 4 3 _).mp isMDnmAlgebra_diamondAlgebra_one).1 |>
    (isMDnAlgebra_def 4 _).mp).1
/-- For `0 < m`, `DiamondAlgebra m` is an $\mathrm{MD}(2m + 2, 2m + 1)$-algebra iff `m = 1`. -/
theorem isMDnmAlgebra_diamondAlgebra_iff {m : ℕ} (hm : 0 < m) :
    IsMDnmAlgebra (2 * m + 2) (2 * m + 1) (DiamondAlgebra m) ↔ m = 1 := by
  refine ⟨fun h ↦ (isMDAlgebra_diamondAlgebra_iff hm).mp
    (((isMDnAlgebra_def _ _).mp ((isMDnmAlgebra_def _ _ _).mp h).1).1), ?_⟩
  rintro rfl; exact isMDnmAlgebra_diamondAlgebra_one
/-- The maximal coadjoint orbit dimension of `DiamondRot4Algebra` equals `2`. -/
@[simp, grind =] theorem maxCoadjointOrbitDim_diamondRot4Algebra :
    maxCoadjointOrbitDim DiamondRot4Algebra = 2 := by
  obtain ⟨hall, ⟨F₀, hF₀⟩⟩ := mem_pair_and_attains_two_diamondRot4Algebra
  apply le_antisymm
  · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := DiamondRot4Algebra)
    rw [← hF, coadjointOrbitDim_def]; rcases hall F with h0 | h2 <;> omega
  · have h2 : coadjointOrbitDim DiamondRot4Algebra F₀ = 2 := (coadjointOrbitDim_def F₀).trans hF₀
    exact h2 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
/-- `DiamondRot4Algebra` is an $\mathrm{MD}(4, 3)$-algebra. -/
theorem isMDnmAlgebra_diamondRot4Algebra : IsMDnmAlgebra 4 3 DiamondRot4Algebra := by
  obtain ⟨hall, -⟩ := mem_pair_and_attains_two_diamondRot4Algebra
  have hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 1) = 3 := by
    rw [diamondRot4DerivedEquiv.toLinearEquiv.finrank_eq, finrank_heisenbergOdd]
  rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
  refine ⟨⟨⟨inferInstance, inferInstance, fun F ↦ ?_⟩, finrank_diamondRot4Algebra⟩,
    by omega, by omega, hd1⟩
  rw [coadjointOrbitDim_def, maxCoadjointOrbitDim_diamondRot4Algebra]; exact hall F

/-! ### Part 2: Structure of Lie Algebras with One-Dimensional Derived Ideal -/

/-- Any finite-dimensional real Lie algebra with derived dimension at most `1` is solvable. -/
theorem isSolvable_of_finrank_derivedSeries_one_le_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1) :
    LieAlgebra.IsSolvable L :=
  LieAlgebra.IsSolvable.mk ((LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mp
    (isLieAbelian_of_finrank_le_one h))
private theorem two_le_finrank_of_finrank_derivedSeries_one_eq_one {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1) : 2 ≤ Module.finrank ℝ L := by
  by_contra! hlt; have : IsLieAbelian L := isLieAbelian_of_finrank_le_one (by omega)
  have h0 := finrank_derivedSeries_one_of_isLieAbelian (L := L); omega
private theorem exists_generator_and_coord_of_finrank_derivedSeries_one {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1) :
    ∃ (z₀ : L) (φ : Module.Dual ℝ L), z₀ ∈ LieAlgebra.derivedSeries ℝ L 1 ∧ z₀ ≠ 0 ∧ φ z₀ = 1 ∧
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {z₀} ∧
      ∀ u v : L, ⁅u, v⁆ = φ ⁅u, v⁆ • z₀ := by
  have hd1' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = 1 := hd1
  obtain ⟨⟨z₀, hz₀⟩, hz_ne, hz_span⟩ := finrank_eq_one_iff'.mp hd1'
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz_ne (Subtype.ext h0)
  have hspan_eq : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {z₀} := by
    refine le_antisymm (fun u hu ↦ ?_) (by rw [Submodule.span_singleton_le_iff_mem]; exact hz₀)
    obtain ⟨c, hc⟩ := hz_span ⟨u, hu⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  let bL := Module.Basis.ofVectorSpace ℝ L
  have hrepr : bL.repr z₀ ≠ 0 := fun h0 ↦ hz₀_ne (bL.repr.injective (by simp [h0]))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrepr
  let φ : Module.Dual ℝ L := (bL.repr z₀ i₀)⁻¹ • bL.coord i₀
  have hφz : φ z₀ = 1 := inv_mul_cancel₀ hi₀
  refine ⟨z₀, φ, hz₀, hz₀_ne, hφz, hspan_eq, fun u v ↦ ?_⟩
  have hmem : ⁅u, v⁆ ∈ Submodule.span ℝ {z₀} :=
    hspan_eq ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hφc : φ ⁅u, v⁆ = c := by rw [← hc, map_smul, hφz, smul_eq_mul, mul_one]
  rw [hφc, hc]

/-! #### Non-Central Derived Ideal Case -/

/-- If `L` has dimension `n ≥ 2`, one-dimensional derived ideal $\mathfrak{g}^1$, and
$\mathfrak{g}^1 \not\subseteq Z(\mathfrak{g})$, then `L` is an $\mathrm{MD}(n, 1)$-algebra with
`maxCoadjointOrbitDim L = 2`, center dimension `n - 2`, and `L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n -
2)`. -/
theorem nonCentralDerivedOne_structure {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional
    ℝ L] {n : ℕ} (hdim : Module.finrank ℝ L = n) (hn : 2 ≤ n) (hd1 : Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ L 1) = 1) (hnc : ¬ ((LieAlgebra.derivedSeries ℝ L
    1).toLieSubalgebra ≤ LieAlgebra.center ℝ L)) : IsMDnmAlgebra n 1 L ∧ maxCoadjointOrbitDim L = 2
    ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = n - 2 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ ×
    AbelianLie (n - 2)) := by
  obtain ⟨z₀, φ, _, hz₀_ne, _, hspan_z₀, hbr_eq⟩ :=
    exists_generator_and_coord_of_finrank_derivedSeries_one hd1
  have hex_x₀ : ∃ x₀ : L, ⁅x₀, z₀⁆ = z₀ := by
    have hex_u : ∃ u₀ : L, φ ⁅u₀, z₀⁆ ≠ 0 := by
      by_contra! hall; apply hnc; intro w hw
      have hw' : w ∈ Submodule.span ℝ {z₀} := by rw [← hspan_z₀]; exact hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
      exact (mem_center_iff _).mpr fun u ↦ by
        rw [lie_smul, hbr_eq u z₀, hall u, zero_smul, smul_zero]
    obtain ⟨u₀, hu₀⟩ := hex_u; set a₀ : ℝ := φ ⁅u₀, z₀⁆
    exact ⟨a₀⁻¹ • u₀, by rw [smul_lie, hbr_eq u₀ z₀, smul_smul, inv_mul_cancel₀ hu₀, one_smul]⟩
  obtain ⟨x₀, hx₀z⟩ := hex_x₀; have hzx₀ : ⁅z₀, x₀⁆ = -z₀ := by rw [← lie_skew z₀ x₀, hx₀z]
  have hjacobi : ∀ y₁ y₂ : L, ⁅y₁, z₀⁆ = 0 → ⁅y₂, z₀⁆ = 0 → ⁅y₁, y₂⁆ = 0 := fun y₁ y₂ hy₁ hy₂ ↦ by
    have h1 : ⁅⁅x₀, y₁⁆, y₂⁆ = 0 := by
      rw [hbr_eq x₀ y₁, smul_lie, ← lie_skew z₀ y₂, hy₂, neg_zero, smul_zero]
    have h2 : ⁅y₁, ⁅x₀, y₂⁆⁆ = 0 := by rw [hbr_eq x₀ y₂, lie_smul, hy₁, smul_zero]
    have hleib := leibniz_lie x₀ y₁ y₂
    rw [h1, h2, add_zero, hbr_eq y₁ y₂, lie_smul, hx₀z] at hleib
    rw [hbr_eq y₁ y₂, (smul_eq_zero.mp hleib).resolve_right hz₀_ne, zero_smul]
  have hyz_sub (u : L) : ⁅u - φ ⁅u, z₀⁆ • x₀, z₀⁆ = 0 := by
    rw [sub_lie, smul_lie, hx₀z, ← hbr_eq u z₀, sub_self]
  have hcenter_iff : ∀ z : L, z ∈ LieAlgebra.center ℝ L ↔ ⁅z, z₀⁆ = 0 ∧ ⁅z, x₀⁆ = 0 := by
    intro z; refine ⟨fun hz ↦ ?_, fun ⟨hzz, hzx⟩ ↦ (mem_center_iff z).mpr fun u ↦ ?_⟩
    · have hz' := (mem_center_iff z).mp hz
      exact ⟨by rw [← lie_skew z z₀, hz' z₀, neg_zero], by rw [← lie_skew z x₀, hz' x₀, neg_zero]⟩
    · let y : L := u - φ ⁅u, z₀⁆ • x₀
      have hu_eq : u = φ ⁅u, z₀⁆ • x₀ + y := by simp [y]
      rw [hu_eq, add_lie, smul_lie, ← lie_skew x₀ z, hzx, neg_zero, smul_zero, zero_add,
        hjacobi y z (hyz_sub u) hzz]
  let A_sub : Submodule ℝ L := Submodule.span ℝ {x₀, z₀}
  have hx₀A : x₀ ∈ A_sub := Submodule.subset_span (Set.mem_insert x₀ {z₀})
  have hz₀A : z₀ ∈ A_sub := Submodule.subset_span (Set.mem_insert_of_mem x₀ rfl)
  have hli_xz : LinearIndependent ℝ ![x₀, z₀] := by
    rw [LinearIndependent.pair_iff]; intro r s hrs; have hbr := congrArg (⁅·, z₀⁆) hrs
    rw [add_lie, smul_lie, smul_lie, hx₀z, lie_self, smul_zero, add_zero, zero_lie] at hbr
    obtain rfl : r = 0 := (smul_eq_zero.mp hbr).resolve_right hz₀_ne
    rw [zero_smul, zero_add] at hrs; exact ⟨rfl, (smul_eq_zero.mp hrs).resolve_right hz₀_ne⟩
  have hcompl : IsCompl A_sub (LieAlgebra.center ℝ L).toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun w hwA hwZ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hwA
      obtain ⟨hzz, hzx⟩ := (hcenter_iff (r • x₀ + s • z₀)).mp hwZ
      rw [add_lie, smul_lie, smul_lie, hx₀z, lie_self, smul_zero, add_zero] at hzz
      obtain rfl : r = 0 := (smul_eq_zero.mp hzz).resolve_right hz₀_ne
      rw [zero_smul, zero_add, smul_lie, hzx₀, smul_neg, neg_eq_zero] at hzx
      simp [(smul_eq_zero.mp hzx).resolve_right hz₀_ne]
    · intro u _; let y : L := u - φ ⁅u, z₀⁆ • x₀; let z : L := y + φ ⁅y, x₀⁆ • z₀
      have hz_mem : z ∈ LieAlgebra.center ℝ L := (hcenter_iff z).mpr
        ⟨by dsimp only [z]; rw [add_lie, hyz_sub u, smul_lie, lie_self, smul_zero, add_zero],
          by dsimp only [z]; rw [add_lie, smul_lie, hzx₀, smul_neg, ← hbr_eq y x₀, add_neg_cancel]⟩
      have ha_mem : φ ⁅u, z₀⁆ • x₀ - φ ⁅y, x₀⁆ • z₀ ∈ A_sub :=
        sub_mem (Submodule.smul_mem _ _ hx₀A) (Submodule.smul_mem _ _ hz₀A)
      have hu_eq : u = (φ ⁅u, z₀⁆ • x₀ - φ ⁅y, x₀⁆ • z₀) + z := by simp [z, y]
      rw [hu_eq]; exact Submodule.add_mem_sup ha_mem hz_mem
  let toA : AffineLine ℝ →ₗ[ℝ] A_sub :=
    { toFun := fun p ↦ ⟨p.1 • x₀ + p.2 • z₀,
        add_mem (Submodule.smul_mem _ _ hx₀A) (Submodule.smul_mem _ _ hz₀A)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul, smul_add]) }
  have hbijA : Function.Bijective toA := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hsub : (p.1 - q.1) • x₀ + (p.2 - q.2) • z₀ = 0 := by
        simpa [toA, sub_smul, add_sub_add_comm] using congrArg Subtype.val (sub_eq_zero.mpr hpq)
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hli_xz _ _ hsub
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    · obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hw; exact ⟨(r, s), rfl⟩
  let eLin : (AffineLine ℝ × LieAlgebra.center ℝ L) ≃ₗ[ℝ] L :=
    (LinearEquiv.prodCongr (LinearEquiv.ofBijective toA hbijA)
      (LinearEquiv.refl ℝ (LieAlgebra.center ℝ L))).trans
      (Submodule.prodEquivOfIsCompl A_sub _ hcompl)
  have heLin_apply (p : AffineLine ℝ × LieAlgebra.center ℝ L) :
      eLin p = (p.1.1 • x₀ + p.1.2 • z₀) + p.2.1 := rfl
  let eLie : (AffineLine ℝ × LieAlgebra.center ℝ L) ≃ₗ⁅ℝ⁆ L :=
    { eLin with
      map_lie' := fun {p q} ↦ by
        change eLin ⁅p, q⁆ = ⁅eLin p, eLin q⁆; rw [heLin_apply, heLin_apply, heLin_apply]
        have hp2 : ∀ y : L, ⁅y, p.2.1⁆ = 0 := (mem_center_iff p.2.1).mp p.2.2
        have hq2 : ∀ y : L, ⁅y, q.2.1⁆ = 0 := (mem_center_iff q.2.1).mp q.2.2
        have hp2' : ∀ y : L, ⁅p.2.1, y⁆ = 0 := fun y ↦ by rw [← lie_skew, hp2 y, neg_zero]
        have hz12 : (⁅p.2, q.2⁆ : LieAlgebra.center ℝ L).1 = 0 := hp2' q.2.1
        rw [lie_add, hq2, add_zero, add_lie, hp2', add_zero]
        have h1 : (⁅p, q⁆ : AffineLine ℝ × LieAlgebra.center ℝ L).1 = ⁅p.1, q.1⁆ := rfl
        have h2 : (⁅p, q⁆ : AffineLine ℝ × LieAlgebra.center ℝ L).2 = ⁅p.2, q.2⁆ := rfl
        rw [h1, h2, hz12, add_zero, AffineLine.fst_lie, AffineLine.snd_lie, zero_smul, zero_add]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hx₀z, hzx₀, smul_zero, smul_neg,
          zero_add, add_zero]
        rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, sub_smul, add_comm,
          sub_eq_add_neg, mul_comm p.1.1 q.1.2, mul_comm p.1.2 q.1.1] }
  have hdimZ : Module.finrank ℝ (LieAlgebra.center ℝ L) = n - 2 := by
    have hp := eLin.finrank_eq; rw [Module.finrank_prod, finrank_affineLine, hdim] at hp; omega
  let eZ : LieAlgebra.center ℝ L ≃ₗ⁅ℝ⁆ AbelianLie (n - 2) := abelianLieEquivOfIsLieAbelian hdimZ
  let eProd : (AffineLine ℝ × LieAlgebra.center ℝ L) ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n - 2) :=
    { LinearEquiv.prodCongr (LinearEquiv.refl ℝ (AffineLine ℝ)) eZ.toLinearEquiv with
      map_lie' := fun {x y} ↦ Prod.ext rfl (eZ.map_lie x.2 y.2) }
  let eTot : L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n - 2) := eLie.symm.trans eProd
  have hMD_aff : IsMDAlgebra (AffineLine ℝ) :=
    (((isMDnmAlgebra_def 2 1 _).mp isMDnmAlgebra_affineLine).1 |> (isMDnAlgebra_def 2 _).mp).1
  have hMD_L : IsMDAlgebra L :=
    (isMDAlgebra_iff_of_lieEquiv eTot).mpr (isMDAlgebra_prod_iff_of_isLieAbelian.mpr hMD_aff)
  have hmax_L : maxCoadjointOrbitDim L = 2 := by
    rw [maxCoadjointOrbitDim_congr eTot, maxCoadjointOrbitDim_prod_of_isLieAbelian,
      maxCoadjointOrbitDim_affineLine]
  exact ⟨by rw [isMDnmAlgebra_def, isMDnAlgebra_def]
            exact ⟨⟨hMD_L, hdim⟩, Nat.zero_lt_one, by omega, hd1⟩, hmax_L, hdimZ, ⟨eTot⟩⟩
/-- For `3 ≤ n`, any `n`-dimensional real Lie algebra with `1`-dimensional non-central derived
ideal is an $\mathrm{MD}(n, 1)$-algebra isomorphic to `AffineLine ℝ × AbelianLie (n - 2)`. -/
theorem isMDnmAlgebra_and_lieEquiv_affineLine_prod_of_not_le_center {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {n : ℕ} (hdim : Module.finrank ℝ L = n) (hn : 3 ≤ n)
    (hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1)
    (hnc : ¬ ((LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L)) :
    IsMDnmAlgebra n 1 L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n - 2)) := by
  obtain ⟨hMD, -, -, he⟩ := nonCentralDerivedOne_structure hdim (by omega) hd1 hnc; exact ⟨hMD, he⟩

/-! #### Central Derived Ideal Case: `CentralDerivedOneAlgebra` -/

/-- Real `(d + 1)`-dimensional Lie algebra on `(Fin d → ℝ) × ℝ` defined by a skew-symmetric matrix
`A : Matrix (Fin d) (Fin d) ℝ` (`Aᵀ = -A`), with bracket `⁅u, v⁆ = ⟨0, u.1 ⬝ᵥ (A *ᵥ v.1)⟩`. -/
@[ext] structure CentralDerivedOneAlgebra {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) where
  /-- Coordinate vector in `Fin d → ℝ` along `X₁, …, X_d`. -/
  fst : Fin d → ℝ
  /-- Coordinate along the central element `X_{d+1}`. -/
  snd : ℝ

namespace CentralDerivedOneAlgebra
section Structure
variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {hskew : Aᵀ = -A}
instance : Zero (CentralDerivedOneAlgebra A hskew) := ⟨⟨0, 0⟩⟩
instance : Add (CentralDerivedOneAlgebra A hskew) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg (CentralDerivedOneAlgebra A hskew) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
instance : Sub (CentralDerivedOneAlgebra A hskew) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (CentralDerivedOneAlgebra A hskew) :=
  ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩
@[simp, grind =] theorem zero_fst : (0 : CentralDerivedOneAlgebra A hskew).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : CentralDerivedOneAlgebra A hskew).snd = 0 := rfl
@[simp, grind =] theorem add_fst (u v : CentralDerivedOneAlgebra A hskew) :
    (u + v).fst = u.fst + v.fst := rfl
@[simp, grind =] theorem add_snd (u v : CentralDerivedOneAlgebra A hskew) :
    (u + v).snd = u.snd + v.snd := rfl
@[simp, grind =] theorem neg_fst (u : CentralDerivedOneAlgebra A hskew) : (-u).fst = -u.fst := rfl
@[simp, grind =] theorem neg_snd (u : CentralDerivedOneAlgebra A hskew) : (-u).snd = -u.snd := rfl
@[simp, grind =] theorem sub_fst (u v : CentralDerivedOneAlgebra A hskew) :
    (u - v).fst = u.fst - v.fst := rfl
@[simp, grind =] theorem sub_snd (u v : CentralDerivedOneAlgebra A hskew) :
    (u - v).snd = u.snd - v.snd := rfl
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S ℝ] (c : S)
    (u : CentralDerivedOneAlgebra A hskew) : (c • u).fst = c • u.fst := rfl
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S ℝ] (c : S)
    (u : CentralDerivedOneAlgebra A hskew) : (c • u).snd = c • u.snd := rfl
instance instAddCommGroup : AddCommGroup (CentralDerivedOneAlgebra A hskew) :=
  Function.Injective.addCommGroup (fun u : CentralDerivedOneAlgebra A hskew ↦ (u.fst, u.snd))
    (fun u v h ↦ by cases u; cases v; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (CentralDerivedOneAlgebra A hskew) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : CentralDerivedOneAlgebra A hskew ↦ (u.fst, u.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun u v h ↦ by cases u; cases v; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h; rfl)
    (fun _ _ ↦ rfl)
instance instBracket : Bracket (CentralDerivedOneAlgebra A hskew)
    (CentralDerivedOneAlgebra A hskew) := ⟨fun u v ↦ ⟨0, u.fst ⬝ᵥ (A *ᵥ v.fst)⟩⟩
@[simp, grind =] theorem lie_fst (u v : CentralDerivedOneAlgebra A hskew) : ⁅u, v⁆.fst = 0 := rfl
@[simp, grind =] theorem lie_snd (u v : CentralDerivedOneAlgebra A hskew) :
    ⁅u, v⁆.snd = u.fst ⬝ᵥ (A *ᵥ v.fst) := rfl
private theorem dotProduct_mulVec_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hskew : Aᵀ = -A) (x
    y : Fin d → ℝ) : x ⬝ᵥ (A *ᵥ y) = -((A *ᵥ x) ⬝ᵥ y) := by
  have hanti (i j : Fin d) : A i j = -A j i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hskew j) i
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hanti i j]; ring
private theorem dotProduct_mulVec_self_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hskew : Aᵀ =
    -A) (x : Fin d → ℝ) : x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h := dotProduct_mulVec_skew hskew x x
  have hcomm : (A *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (A *ᵥ x) := dotProduct_comm (A *ᵥ x) x; linarith
instance instLieRing : LieRing (CentralDerivedOneAlgebra A hskew) where
  add_lie _ _ _ := by ext <;> simp [add_dotProduct]
  lie_add _ _ _ := by ext <;> simp [Matrix.mulVec_add, dotProduct_add]
  lie_self _ := by ext <;> simp [dotProduct_mulVec_self_eq_zero hskew]
  leibniz_lie _ _ _ := by ext <;> simp
instance instLieAlgebra : LieAlgebra ℝ (CentralDerivedOneAlgebra A hskew) where
  lie_smul _ _ _ := by ext <;> simp [Matrix.mulVec_smul, dotProduct_smul]
/-- First coordinate projection as an `ℝ`-linear map. -/
def fstLinearMap (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    CentralDerivedOneAlgebra A hskew →ₗ[ℝ] (Fin d → ℝ) :=
  { toFun := CentralDerivedOneAlgebra.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Second coordinate projection as an `ℝ`-linear map. -/
def sndLinearMap (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    CentralDerivedOneAlgebra A hskew →ₗ[ℝ] ℝ :=
  { toFun := CentralDerivedOneAlgebra.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Coordinate generator `Xᵢ` of `CentralDerivedOneAlgebra A hskew`. -/
def X (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) (i : Fin d) :
    CentralDerivedOneAlgebra A hskew := ⟨Pi.single i 1, 0⟩
/-- Central generator `Z` of `CentralDerivedOneAlgebra A hskew`. -/
def Z (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    CentralDerivedOneAlgebra A hskew := ⟨0, 1⟩
theorem X_def (i : Fin d) : X A hskew i = ⟨Pi.single i 1, 0⟩ := rfl
theorem Z_def : Z A hskew = ⟨0, 1⟩ := rfl
theorem Z_ne_zero : Z A hskew ≠ 0 := fun h ↦ by
  simpa [Z_def] using congrArg CentralDerivedOneAlgebra.snd h
/-- Every Lie bracket in `CentralDerivedOneAlgebra A hskew` is a scalar multiple of `Z`. -/
theorem lie_eq_smul_Z (u v : CentralDerivedOneAlgebra A hskew) :
    ⁅u, v⁆ = (u.fst ⬝ᵥ (A *ᵥ v.fst)) • Z A hskew := by ext <;> simp [Z_def]
@[simp, grind =] theorem lie_X_X (i j : Fin d) : ⁅X A hskew i, X A hskew j⁆ = A i j • Z A hskew :=
    by
  rw [lie_eq_smul_Z]; congr 1; simp [X_def]
@[simp, grind =] theorem lie_Z (u : CentralDerivedOneAlgebra A hskew) :
    ⁅u, Z A hskew⁆ = 0 := by ext <;> simp [Z_def]
@[simp, grind =] theorem Z_lie (u : CentralDerivedOneAlgebra A hskew) :
    ⁅Z A hskew, u⁆ = 0 := by ext <;> simp [Z_def]
/-- Coordinate linear equivalence `CentralDerivedOneAlgebra A hskew ≃ₗ[ℝ] (Fin d ⊕ Unit → ℝ)`. -/
def equivFun (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    CentralDerivedOneAlgebra A hskew ≃ₗ[ℝ] (Fin d ⊕ Unit → ℝ) where
  toFun u := Sum.elim u.fst (fun _ ↦ u.snd)
  invFun f := ⟨fun i ↦ f (Sum.inl i), f (Sum.inr ())⟩
  left_inv _ := rfl
  right_inv f := by ext t; rcases t with i | ⟨⟩ <;> rfl
  map_add' _ _ := by ext t; rcases t with i | ⟨⟩ <;> rfl
  map_smul' _ _ := by ext t; rcases t with i | ⟨⟩ <;> rfl
/-- Standard `ℝ`-basis `(X₁, …, X_d, Z)` of `CentralDerivedOneAlgebra A hskew`. -/
noncomputable def basis (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    Module.Basis (Fin d ⊕ Unit) ℝ (CentralDerivedOneAlgebra A hskew) :=
  Module.Basis.ofEquivFun (equivFun A hskew)
/-- Decomposition of any element into the generators `Xᵢ` and `Z`. -/
theorem eq_sum_X_add_Z (u : CentralDerivedOneAlgebra A hskew) : u = (∑ i : Fin d, u.fst i • X A
    hskew i) + u.snd • Z A hskew := by
  ext k
  · change u.fst k =
      fstLinearMap A hskew ((∑ i : Fin d, u.fst i • X A hskew i) + u.snd • Z A hskew) k
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    simp [fstLinearMap, X_def, Z_def, Pi.single_apply]
  · change u.snd = sndLinearMap A hskew ((∑ i : Fin d, u.fst i • X A hskew i) + u.snd • Z A hskew)
    rw [map_add, map_sum]; simp [sndLinearMap, X_def, Z_def]
instance instFiniteDimensional : FiniteDimensional ℝ (CentralDerivedOneAlgebra A hskew) :=
  Module.Finite.equiv (equivFun A hskew).symm
instance instNontrivial : Nontrivial (CentralDerivedOneAlgebra A hskew) :=
  ⟨⟨Z A hskew, 0, Z_ne_zero⟩⟩
/-- `CentralDerivedOneAlgebra A hskew` is nilpotent of step at most `2`. -/
instance instIsNilpotent : LieRing.IsNilpotent (CentralDerivedOneAlgebra A hskew) := by
  refine (LieModule.isNilpotent_iff ℝ _ _).mpr ⟨2, ?_⟩
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]; intro u _ v hv
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero, ←
    LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
  refine Submodule.span_induction (p := fun w _ ↦ ⁅u, w⁆ = 0) ?_ (lie_zero u)
    (fun _ _ _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [lie_smul, ha, smul_zero]) hv
  rintro _ ⟨a, -, b, -, rfl⟩; rw [lie_eq_smul_Z a b, lie_smul, lie_Z, smul_zero]
/-- `CentralDerivedOneAlgebra A hskew` is solvable. -/
instance instIsSolvable : LieAlgebra.IsSolvable (CentralDerivedOneAlgebra A hskew) := inferInstance

end Structure
end CentralDerivedOneAlgebra

/-- `CentralDerivedOneAlgebra A hskew` has real dimension `d + 1`. -/
@[simp, grind =] theorem finrank_centralDerivedOneAlgebra {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hskew : Aᵀ = -A) : Module.finrank ℝ (CentralDerivedOneAlgebra A hskew) = d + 1 := by
  rw [Module.finrank_eq_card_basis (CentralDerivedOneAlgebra.basis A hskew), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]
/-- For `A ≠ 0`, the first derived ideal of `CentralDerivedOneAlgebra A hskew` is `ℝ ∙ Z`. -/
theorem derivedSeries_one_centralDerivedOneAlgebra_toSubmodule {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hskew : Aᵀ = -A) (hA : A ≠ 0) :
    (LieAlgebra.derivedSeries ℝ (CentralDerivedOneAlgebra A hskew) 1).toSubmodule =
      Submodule.span ℝ {CentralDerivedOneAlgebra.Z A hskew} := by
  refine le_antisymm ?_ ?_
  · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (CentralDerivedOneAlgebra.lie_eq_smul_Z u v).symm⟩
  · have hex : ∃ i j : Fin d, A i j ≠ 0 := by by_contra! hall; exact hA (Matrix.ext hall)
    obtain ⟨i, j, hij⟩ := hex
    rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    have hZ : CentralDerivedOneAlgebra.Z A hskew = (A i j)⁻¹ • ⁅CentralDerivedOneAlgebra.X A hskew
        i, CentralDerivedOneAlgebra.X A hskew j⁆ := by
      rw [CentralDerivedOneAlgebra.lie_X_X, smul_smul, inv_mul_cancel₀ hij, one_smul]
    rw [hZ]; exact Submodule.smul_mem _ _
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
/-- For `A ≠ 0`, `CentralDerivedOneAlgebra A hskew` has one-dimensional first derived ideal. -/
theorem finrank_derivedSeries_one_centralDerivedOneAlgebra {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hskew : Aᵀ = -A) (hA : A ≠ 0) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (CentralDerivedOneAlgebra A hskew) 1) = 1 := by
  change Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ (CentralDerivedOneAlgebra A hskew) 1).toSubmodule = 1
  rw [derivedSeries_one_centralDerivedOneAlgebra_toSubmodule hskew hA]
  exact finrank_span_singleton CentralDerivedOneAlgebra.Z_ne_zero
/-- Every `(d + 1)`-dimensional real Lie algebra `L` whose one-dimensional derived ideal is central
is Lie-isomorphic to `CentralDerivedOneAlgebra A hskew` for a nonzero skew-symmetric `A`. -/
theorem exists_lieEquiv_centralDerivedOneAlgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {d : ℕ} (hdim : Module.finrank ℝ L = d + 1)
    (hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1)
    (hcent : (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A),
      A ≠ 0 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CentralDerivedOneAlgebra A hskew) := by
  obtain ⟨z₀, φ, hz₀, _, hφz, hspan_z₀, hbr_eq⟩ :=
    exists_generator_and_coord_of_finrank_derivedSeries_one hd1
  have hz₀_cent : ∀ u : L, ⁅u, z₀⁆ = 0 := (mem_center_iff z₀).mp (hcent hz₀)
  have hzx_cent : ∀ u : L, ⁅z₀, u⁆ = 0 := fun u ↦ by rw [← lie_skew z₀ u, hz₀_cent u, neg_zero]
  obtain ⟨W, hcompl'⟩ := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.exists_isCompl
  have hcompl : IsCompl W (LieAlgebra.derivedSeries ℝ L 1).toSubmodule := hcompl'.symm
  have hdimW : Module.finrank ℝ W = d := by
    have hprod := (Submodule.prodEquivOfIsCompl W _ hcompl).finrank_eq
    have hd1' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = 1 := hd1
    rw [Module.finrank_prod, hd1', hdim] at hprod; omega
  let bW : Module.Basis (Fin d) ℝ W := Module.finBasisOfFinrankEq ℝ W hdimW
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ φ ⁅(bW i : L), (bW j : L)⁆
  have hskew : Aᵀ = -A := Matrix.ext fun i j ↦ by
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rw [← lie_skew (bW i : L) (bW j : L), map_neg, neg_neg]
  let eD : ℝ ≃ₗ[ℝ] (LieAlgebra.derivedSeries ℝ L 1).toSubmodule :=
    { toFun := fun t ↦ ⟨t • z₀, hspan_z₀ ▸ Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      invFun := fun u ↦ φ u.1, left_inv := fun t ↦ by simp [hφz]
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_z₀ ▸ hu); simp [hφz]
      map_add' := fun a b ↦ Subtype.ext (add_smul a b z₀)
      map_smul' := fun c a ↦ Subtype.ext (mul_smul c a z₀) }
  let eBase : CentralDerivedOneAlgebra A hskew ≃ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ ⟨p.1, p.2⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eLin : CentralDerivedOneAlgebra A hskew ≃ₗ[ℝ] L :=
    eBase.trans ((LinearEquiv.prodCongr bW.equivFun.symm eD).trans
      (Submodule.prodEquivOfIsCompl W _ hcompl))
  have heLin_apply (u : CentralDerivedOneAlgebra A hskew) :
      eLin u = (∑ i : Fin d, u.fst i • (bW i : L)) + u.snd • z₀ := by
    change W.subtype (bW.equivFun.symm u.fst) + u.snd • z₀ = _
    rw [Module.Basis.equivFun_symm_apply, map_sum]; simp
  let eLie : CentralDerivedOneAlgebra A hskew ≃ₗ⁅ℝ⁆ L :=
    { eLin with
      map_lie' := fun {u v} ↦ by
        change eLin ⁅u, v⁆ = ⁅eLin u, eLin v⁆; rw [heLin_apply, heLin_apply, heLin_apply]
        simp only [CentralDerivedOneAlgebra.lie_fst, CentralDerivedOneAlgebra.lie_snd,
          Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        rw [add_lie, lie_add, lie_add]
        simp only [smul_lie, lie_smul, hz₀_cent, hzx_cent, smul_zero, add_zero]
        rw [sum_lie]; simp_rw [smul_lie, lie_sum, lie_smul, Finset.smul_sum]
        rw [dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hbr_eq, smul_smul, smul_smul]; simp [A, mul_comm, mul_assoc] }
  have hA_ne : A ≠ 0 := fun hA0 ↦ by
    have : IsLieAbelian (CentralDerivedOneAlgebra A hskew) := ⟨fun u v ↦ by ext <;> simp [hA0]⟩
    have hd0 := finrank_derivedSeries_one_of_isLieAbelian (L := CentralDerivedOneAlgebra A hskew)
    rw [← finrank_derivedSeries_congr eLie 1, hd0] at hd1; omega
  exact ⟨A, hskew, hA_ne, ⟨eLie.symm⟩⟩
/-- Exact coadjoint orbit dimension on `CentralDerivedOneAlgebra A hskew`: `0` if `F Z = 0`, else
`A.rank`. -/
theorem coadjointOrbitDim_centralDerivedOneAlgebra {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hskew : Aᵀ = -A) (F : Module.Dual ℝ (CentralDerivedOneAlgebra A hskew)) :
    coadjointOrbitDim (CentralDerivedOneAlgebra A hskew) F =
      if F (CentralDerivedOneAlgebra.Z A hskew) = 0 then 0 else A.rank := by
  split_ifs with hF
  · have htop :
        (TauCeti.lieAnnihilator ℝ (CentralDerivedOneAlgebra A hskew) F).toSubmodule = ⊤ := by
      rw [← Module.Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      rw [Module.Dual.kirillovForm_apply, CentralDerivedOneAlgebra.lie_eq_smul_Z, map_smul, hF,
        smul_zero, LinearMap.zero_apply]
    rw [coadjointOrbitDim_def, htop]
    have : Subsingleton
        (CentralDerivedOneAlgebra A hskew ⧸ (⊤ : Submodule ℝ (CentralDerivedOneAlgebra A hskew))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · let π : CentralDerivedOneAlgebra A hskew →ₗ[ℝ] (Fin d → ℝ) :=
      A.mulVecLin.comp (CentralDerivedOneAlgebra.fstLinearMap A hskew)
    have hker : (TauCeti.lieAnnihilator ℝ (CentralDerivedOneAlgebra A hskew) F).toSubmodule =
        LinearMap.ker π := by
      rw [← Module.Dual.ker_kirillovForm]; ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]
      refine ⟨fun hu ↦ ?_, fun hπ ↦ LinearMap.ext fun v ↦ ?_⟩
      · ext i; have hv := LinearMap.congr_fun hu (CentralDerivedOneAlgebra.X A hskew i)
        rw [Module.Dual.kirillovForm_apply, CentralDerivedOneAlgebra.lie_eq_smul_Z, map_smul,
          smul_eq_mul, LinearMap.zero_apply] at hv
        have hd := (mul_eq_zero.mp hv).resolve_right hF
        rw [CentralDerivedOneAlgebra.dotProduct_mulVec_skew hskew] at hd
        simpa [π, CentralDerivedOneAlgebra.fstLinearMap, CentralDerivedOneAlgebra.X_def] using
          neg_eq_zero.mp hd
      · rw [Module.Dual.kirillovForm_apply, CentralDerivedOneAlgebra.lie_eq_smul_Z,
          CentralDerivedOneAlgebra.dotProduct_mulVec_skew hskew, map_smul, LinearMap.zero_apply]
        have hAu : A *ᵥ u.fst = 0 := hπ; rw [hAu, zero_dotProduct, neg_zero, zero_smul]
    have hrange : LinearMap.range π = LinearMap.range A.mulVecLin := by
      ext y; simp only [π, LinearMap.mem_range, LinearMap.comp_apply]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.fst, hu⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, 0⟩, hx⟩⟩
    rw [coadjointOrbitDim_def, hker, (π.quotKerEquivRange).finrank_eq, hrange, Matrix.rank]
/-- The maximal coadjoint orbit dimension of `CentralDerivedOneAlgebra A hskew` equals `A.rank`. -/
@[simp, grind =] theorem maxCoadjointOrbitDim_centralDerivedOneAlgebra {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hskew : Aᵀ = -A) :
    maxCoadjointOrbitDim (CentralDerivedOneAlgebra A hskew) = A.rank := by
  apply le_antisymm
  · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim
      (L := CentralDerivedOneAlgebra A hskew)
    rw [← hF, coadjointOrbitDim_centralDerivedOneAlgebra]; split_ifs <;> omega
  · let F₀ := CentralDerivedOneAlgebra.sndLinearMap A hskew
    have hF₀ : coadjointOrbitDim (CentralDerivedOneAlgebra A hskew) F₀ = A.rank := by
      rw [coadjointOrbitDim_centralDerivedOneAlgebra]
      have h1 : F₀ (CentralDerivedOneAlgebra.Z A hskew) = 1 := rfl; rw [h1]; norm_num
    exact hF₀ ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
/-- For nonzero skew-symmetric `A`, `CentralDerivedOneAlgebra A hskew` is in $\mathrm{MD}(d+1, 1)$.
-/
theorem isMDnmAlgebra_centralDerivedOneAlgebra {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hskew : Aᵀ = -A) (hA : A ≠ 0) :
    IsMDnmAlgebra (d + 1) 1 (CentralDerivedOneAlgebra A hskew) := by
  have hd_pos : 1 ≤ d := by
    by_contra! hd0; obtain rfl : d = 0 := by omega
    exact hA (Subsingleton.elim A 0)
  rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def]
  refine ⟨⟨⟨inferInstance, inferInstance, fun F ↦ ?_⟩, finrank_centralDerivedOneAlgebra A hskew⟩,
    Nat.zero_lt_one, by omega, finrank_derivedSeries_one_centralDerivedOneAlgebra hskew hA⟩
  rw [coadjointOrbitDim_centralDerivedOneAlgebra, maxCoadjointOrbitDim_centralDerivedOneAlgebra]
  split_ifs <;> simp
/-- Every `n`-dimensional real Lie algebra `L` whose one-dimensional first derived ideal is central
is an $\mathrm{MD}(n, 1)$-algebra. -/
theorem isMDnmAlgebra_of_derivedSeries_one_le_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ} (hdim : Module.finrank ℝ L = n) (hd1 : Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ L 1) = 1) (hcent : (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra
    ≤ LieAlgebra.center ℝ L) : IsMDnmAlgebra n 1 L := by
  have hn2 := two_le_finrank_of_finrank_derivedSeries_one_eq_one hd1
  have hdim' : Module.finrank ℝ L = (n - 1) + 1 := by omega
  obtain ⟨A, hskew, hA, ⟨e⟩⟩ := exists_lieEquiv_centralDerivedOneAlgebra hdim' hd1 hcent
  have hMD := (isMDnmAlgebra_iff_of_lieEquiv ((n - 1) + 1) 1 e).mpr
    (isMDnmAlgebra_centralDerivedOneAlgebra hskew hA)
  rwa [show (n - 1) + 1 = n by omega] at hMD

/-! #### Decomposability Criterion and Indecomposability of Heisenberg Algebras -/

/-- For a real Lie algebra `L` of dimension at least `3` whose one-dimensional derived ideal is
central, `L` is decomposable if and only if `1 < Module.finrank ℝ (LieAlgebra.center ℝ L)`. -/
theorem isDecomposable_iff_one_lt_finrank_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (_hn : 3 ≤ Module.finrank ℝ L) (hd1 : Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ L 1) = 1) (hcent : (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra
    ≤ LieAlgebra.center ℝ L) : IsDecomposable L ↔ 1 < Module.finrank ℝ (LieAlgebra.center ℝ L) :=
    by
  obtain ⟨z₀, -, hz₀, hz₀_ne, -, hspan_z₀, -⟩ :=
    exists_generator_and_coord_of_finrank_derivedSeries_one hd1
  have hz₀Z : z₀ ∈ LieAlgebra.center ℝ L := hcent hz₀
  have htwo_le : ∀ {P Q : Submodule ℝ L} {u v : L}, IsCompl P Q → u ∈ LieAlgebra.center ℝ L → v ∈
      LieAlgebra.center ℝ L → u ∈ P → v ∈ Q → u ≠ 0 → v ≠ 0 → 1 < Module.finrank ℝ
      (LieAlgebra.center ℝ L) := by
    intro P Q u v hPQ huZ hvZ huP hvQ hu0 hv0
    let pairZ : Fin 2 → LieAlgebra.center ℝ L := ![(⟨u, huZ⟩), (⟨v, hvZ⟩)]
    have hli : LinearIndependent ℝ pairZ := by
      rw [LinearIndependent.pair_iff]; intro r s hrs
      have hval := congrArg Subtype.val hrs; change r • u + s • v = 0 at hval
      have hr0 : r • u = 0 := hPQ.disjoint.le_bot ⟨Submodule.smul_mem _ r huP,
        by rw [eq_neg_of_add_eq_zero_left hval]; exact neg_mem (Submodule.smul_mem _ s hvQ)⟩
      have hr : r = 0 := (smul_eq_zero.mp hr0).resolve_right hu0
      subst hr; rw [zero_smul, zero_add] at hval
      exact ⟨rfl, (smul_eq_zero.mp hval).resolve_right hv0⟩
    have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hle; omega
  have hideal_side : ∀ {A B : LieIdeal ℝ L}, A ≠ ⊥ → IsCompl A.toSubmodule B.toSubmodule → z₀ ∈
      B.toSubmodule → 1 < Module.finrank ℝ (LieAlgebra.center ℝ L) := by
    intro A B hA hcompl hzB
    have hd_le_B : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ B.toSubmodule := by
      rw [hspan_z₀, Submodule.span_singleton_le_iff_mem]; exact hzB
    obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((LieSubmodule.toSubmodule_eq_bot A).not.mpr hA)
    have hxZ : x ∈ LieAlgebra.center ℝ L := (mem_center_iff x).mpr fun y ↦
      hcompl.disjoint.le_bot ⟨A.lie_mem hxA,
        hd_le_B (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top x))⟩
    exact htwo_le hcompl hxZ hz₀Z hxA hzB hx0 hz₀_ne
  refine ⟨fun hdec ↦ ?_, fun hgt ↦ ?_⟩
  · rw [isDecomposable_def] at hdec; rcases hdec with ⟨A, B, hA, hB, hcompl⟩
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : z₀ ∈ _) with
      ⟨xa, hxa, xb, hxb, hxab⟩
    have hxaZ : xa ∈ LieAlgebra.center ℝ L := (mem_center_iff xa).mpr fun y ↦ by
      have h0 : ⁅y, xa⁆ + ⁅y, xb⁆ = 0 := by
        rw [← lie_add, hxab]; exact (mem_center_iff z₀).mp hz₀Z y
      exact hcompl.disjoint.le_bot ⟨A.lie_mem hxa, by
        rw [eq_neg_of_add_eq_zero_left h0]; exact B.toSubmodule.neg_mem (B.lie_mem hxb)⟩
    have hxbZ : xb ∈ LieAlgebra.center ℝ L := by
      rw [eq_sub_of_add_eq' hxab]; exact sub_mem hz₀Z hxaZ
    by_cases hxa0 : xa = 0
    · subst hxa0; rw [zero_add] at hxab; subst hxab; exact hideal_side hA hcompl hxb
    · by_cases hxb0 : xb = 0
      · subst hxb0; rw [add_zero] at hxab; subst hxab; exact hideal_side hB hcompl.symm hxa
      · exact htwo_le hcompl hxaZ hxbZ hxa hxb hxa0 hxb0
  · set D₁ := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
    have hlt : D₁ < (LieAlgebra.center ℝ L).toSubmodule := by
      refine lt_of_le_of_ne hcent fun heq ↦ ?_
      have hd1' : Module.finrank ℝ D₁ = 1 := hd1
      have hZ' : Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule =
          Module.finrank ℝ (LieAlgebra.center ℝ L) := rfl
      rw [heq, hZ'] at hd1'; omega
    obtain ⟨x, hxZ, hx_not_D₁⟩ := IsConcreteLE.exists_of_lt hlt
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_not_D₁ (h0 ▸ D₁.zero_mem)
    let q : L ⧸ D₁ := Submodule.Quotient.mk x
    have hq_ne : q ≠ 0 := fun h0 ↦ hx_not_D₁ ((Submodule.Quotient.mk_eq_zero D₁).mp h0)
    obtain ⟨Wbar, hcompl_bar⟩ := (Submodule.span ℝ {q}).exists_isCompl
    let W : Submodule ℝ L := Wbar.comap D₁.mkQ
    have hD₁_le_W : D₁ ≤ W := fun u hu ↦ by
      change Submodule.Quotient.mk u ∈ Wbar
      rw [(Submodule.Quotient.mk_eq_zero D₁).mpr hu]; exact Wbar.zero_mem
    let IX : LieIdeal ℝ L :=
      { Submodule.span ℝ {x} with
        lie_mem := fun {y a} ha ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
          rw [lie_smul, (mem_center_iff x).mp hxZ y, smul_zero]
          exact (Submodule.span ℝ {x}).zero_mem }
    let IW : LieIdeal ℝ L :=
      { W with
        lie_mem := fun {y w} _ ↦
          hD₁_le_W (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top w)) }
    rw [isDecomposable_def]
    refine ⟨IX, IW, fun hbot ↦ ?_, fun hbot ↦ ?_,
      Submodule.disjoint_def.mpr fun u huX huW ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ ?_)⟩
    · have hm : x ∈ IX := Submodule.subset_span rfl
      rw [hbot, LieSubmodule.mem_bot] at hm; exact hx_ne hm
    · have hm : z₀ ∈ IW := hD₁_le_W hz₀
      rw [hbot, LieSubmodule.mem_bot] at hm; exact hz₀_ne hm
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huX
      have hmemW : D₁.mkQ (c • x) ∈ Wbar := huW; rw [map_smul] at hmemW
      have hc0 : c • q = 0 := hcompl_bar.disjoint.le_bot
        ⟨Submodule.smul_mem _ c (Submodule.subset_span rfl), hmemW⟩
      rw [(smul_eq_zero.mp hc0).resolve_right hq_ne, zero_smul]
    · rcases Submodule.mem_sup.mp
        (hcompl_bar.sup_eq_top.symm ▸ Submodule.mem_top : D₁.mkQ u ∈ _) with
        ⟨qa, hqa, qb, hqb, hqab⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hqa
      obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective D₁ qb
      have hdiff : u - c • x - w₀ ∈ D₁ := by
        rw [← Submodule.Quotient.mk_eq_zero]; change D₁.mkQ (u - c • x - w₀) = 0
        rw [map_sub, map_sub, map_smul]; change D₁.mkQ u - c • q - Submodule.Quotient.mk w₀ = 0
        rw [← hqab]; abel
      have hu_eq : u = c • x + (w₀ + (u - c • x - w₀)) := by abel
      rw [hu_eq]; exact Submodule.add_mem_sup
        (Submodule.smul_mem _ c (Submodule.subset_span rfl)) (add_mem hqb (hD₁_le_W hdiff))
/-- For `0 < m`, `HeisenbergOdd m` is an indecomposable real Lie algebra. -/
theorem isIndecomposable_heisenbergOdd {m : ℕ} (hm : 0 < m) : IsIndecomposable (HeisenbergOdd m) :=
    by
  rw [isIndecomposable_iff_not_isDecomposable]
  have hn3 : 3 ≤ Module.finrank ℝ (HeisenbergOdd m) := by rw [finrank_heisenbergOdd]; omega
  have hcent : (LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 1).toLieSubalgebra ≤
      LieAlgebra.center ℝ (HeisenbergOdd m) := (derivedSeries_one_heisenbergOdd_eq_center hm).le
  rw [isDecomposable_iff_one_lt_finrank_center hn3 (finrank_derivedSeries_one_heisenbergOdd hm)
    hcent, ← derivedSeries_one_heisenbergOdd_eq_center hm, finrank_derivedSeries_one_heisenbergOdd
    hm]; omega

/-! #### Congruence Criterion and Symplectic Normal Form of `CentralDerivedOneAlgebra` -/

private theorem mulVec_dotProduct_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (x w : Fin d → ℝ) : (C
    *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Cᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem dotProduct_mulVec_congr {d : ℕ} (C B : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ)
    : (C *ᵥ x) ⬝ᵥ (B *ᵥ (C *ᵥ y)) = x ⬝ᵥ ((Cᵀ * B * C) *ᵥ y) := by
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
/-- Two nonzero skew-symmetric structure matrices `A, B : Matrix (Fin d) (Fin d) ℝ` define
isomorphic Lie algebras `CentralDerivedOneAlgebra` iff `c • A = Cᵀ * B * C` (`c ≠ 0`, `IsUnit C`).
-/
theorem nonempty_lieEquiv_centralDerivedOneAlgebra_iff {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    Nonempty (CentralDerivedOneAlgebra A hA ≃ₗ⁅ℝ⁆ CentralDerivedOneAlgebra B hB) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ C : Matrix (Fin d) (Fin d) ℝ, IsUnit C ∧ c • A = Cᵀ * B * C := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f⟩
    have hmapD := LieIdeal.derivedSeries_map_eq 1 f.surjective
    have hZA_mem : f (CentralDerivedOneAlgebra.Z A hA) ∈
        (LieAlgebra.derivedSeries ℝ (CentralDerivedOneAlgebra B hB) 1).toSubmodule := by
      rw [← hmapD]; refine LieIdeal.mem_map ?_
      rw [← LieSubmodule.mem_toSubmodule, derivedSeries_one_centralDerivedOneAlgebra_toSubmodule hA
        hA0]; exact Submodule.subset_span rfl
    rw [derivedSeries_one_centralDerivedOneAlgebra_toSubmodule hB hB0] at hZA_mem
    obtain ⟨c, hcZ⟩ := Submodule.mem_span_singleton.mp hZA_mem
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hcZ
      exact CentralDerivedOneAlgebra.Z_ne_zero (f.injective (hcZ.symm.trans (map_zero f).symm))
    let C : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun k i ↦ (f (CentralDerivedOneAlgebra.X A hA i)).fst k
    have hf_fst : ∀ u : CentralDerivedOneAlgebra A hA, (f u).fst = C *ᵥ u.fst := fun u ↦ by
      change CentralDerivedOneAlgebra.fstLinearMap B hB (f u) = C *ᵥ u.fst
      conv_lhs => rw [CentralDerivedOneAlgebra.eq_sum_X_add_Z u]
      rw [map_add, map_add, map_sum, map_sum, map_smul, map_smul, ← hcZ]
      ext k; simp [CentralDerivedOneAlgebra.fstLinearMap, C, Matrix.mulVec, dotProduct,
        CentralDerivedOneAlgebra.Z_def, Finset.sum_apply, mul_comm]
    have hinjC : Function.Injective C.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have hfx_fst : (f ⟨x, 0⟩).fst = 0 := by rw [hf_fst]; exact hx
      let r : ℝ := (f ⟨x, 0⟩).snd
      have hfx_eq : f ⟨x, 0⟩ = f ((r / c) • CentralDerivedOneAlgebra.Z A hA) := by
        rw [map_smul, ← hcZ, smul_smul, div_mul_cancel₀ r hc_ne]
        ext <;> simp [hfx_fst, r, CentralDerivedOneAlgebra.Z_def]
      simpa [CentralDerivedOneAlgebra.Z_def] using
        congrArg CentralDerivedOneAlgebra.fst (f.injective hfx_eq)
    have hrangeC : LinearMap.range C.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hr := C.mulVecLin.finrank_range_add_finrank_ker
      have hk0 : Module.finrank ℝ (LinearMap.ker C.mulVecLin) = 0 :=
        Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinjC)
      omega
    have hsurjC : ∀ j : Fin d, ∃ v : Fin d → ℝ, C *ᵥ v = Pi.single j 1 := fun j ↦
      LinearMap.mem_range.mp (hrangeC ▸ Submodule.mem_top)
    choose dCol hdCol using hsurjC
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k j ↦ dCol j k
    have hCD : C * D = 1 := Matrix.ext fun i j ↦ by
      have h1 := congrFun (hdCol j) i; simp only [Matrix.mulVec, dotProduct] at h1
      simp only [Matrix.mul_apply, D, Matrix.of_apply, h1, Pi.single_apply, Matrix.one_apply]
    have hDC : D * C = 1 := Matrix.ext fun i j ↦ by
      have hcol : C.mulVecLin ((D * C) *ᵥ Pi.single j 1) = C.mulVecLin (Pi.single j 1) := by
        change C *ᵥ ((D * C) *ᵥ Pi.single j 1) = C *ᵥ Pi.single j 1
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCD, Matrix.one_mul]
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hinjC hcol) i
    refine ⟨c, hc_ne, C, ⟨⟨C, D, hCD, hDC⟩, rfl⟩, Matrix.ext fun i j ↦ ?_⟩
    have hbr := f.map_lie (CentralDerivedOneAlgebra.X A hA i) (CentralDerivedOneAlgebra.X A hA j)
    rw [CentralDerivedOneAlgebra.lie_X_X, map_smul, ← hcZ, smul_smul] at hbr
    have hsnd := congrArg CentralDerivedOneAlgebra.snd hbr
    simp only [CentralDerivedOneAlgebra.smul_snd, CentralDerivedOneAlgebra.Z_def, smul_eq_mul,
      mul_one, CentralDerivedOneAlgebra.lie_snd, hf_fst, dotProduct_mulVec_congr] at hsnd
    rw [mul_comm (A i j) c] at hsnd; change c * A i j = (Cᵀ * B * C) i j
    simpa [CentralDerivedOneAlgebra.X_def] using hsnd
  · rintro ⟨c, hc_ne, C, ⟨Cu, rfl⟩, hcong⟩
    let Cinv : Matrix (Fin d) (Fin d) ℝ := ↑Cu⁻¹
    have hCCinv : (Cu : Matrix (Fin d) (Fin d) ℝ) * Cinv = 1 := Units.mul_inv Cu
    have hCinvC : Cinv * (Cu : Matrix (Fin d) (Fin d) ℝ) = 1 := Units.inv_mul Cu
    refine ⟨{
      toFun := fun u ↦ ⟨(Cu : Matrix (Fin d) (Fin d) ℝ) *ᵥ u.fst, c * u.snd⟩
      invFun := fun v ↦ ⟨Cinv *ᵥ v.fst, c⁻¹ * v.snd⟩
      left_inv := fun _ ↦ by ext <;> simp [Matrix.mulVec_mulVec, hCinvC, inv_mul_cancel_left₀ hc_ne]
      right_inv := fun _ ↦ by
        ext <;> simp [Matrix.mulVec_mulVec, hCCinv, mul_inv_cancel_left₀ hc_ne]
      map_add' := fun _ _ ↦ by ext <;> simp [Matrix.mulVec_add, mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [Matrix.mulVec_smul]; ring
      map_lie' := fun {u v} ↦ by
        ext
        · simp
        · simp only [CentralDerivedOneAlgebra.lie_snd, dotProduct_mulVec_congr, ← hcong,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] }⟩
/-- Symplectic canonical form for `CentralDerivedOneAlgebra`: for any nonzero skew-symmetric
`A : Matrix (Fin d) (Fin d) ℝ`, there exists `0 < m` with `2 * m ≤ d` and `A.rank = 2 * m` such
that `CentralDerivedOneAlgebra A hA ≃ₗ⁅ℝ⁆ HeisenbergOdd m × AbelianLie (d - 2 * m)`. -/
theorem exists_heisenbergOdd_prod_lieEquiv_centralDerivedOneAlgebra {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (hA0 : A ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ 2 * m ≤ d ∧ A.rank = 2 * m ∧
      Nonempty (CentralDerivedOneAlgebra A hA ≃ₗ⁅ℝ⁆ HeisenbergOdd m × AbelianLie (d - 2 * m)) := by
  let ω : LinearMap.BilinForm ℝ (Fin d → ℝ) := LinearMap.mk₂ ℝ (fun x y ↦ x ⬝ᵥ (A *ᵥ y))
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
    (fun _ _ _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul])
  have hAlt : ω.IsAlt := fun x ↦ CentralDerivedOneAlgebra.dotProduct_mulVec_self_eq_zero hA x
  let K : Submodule ℝ (Fin d → ℝ) := LinearMap.ker A.mulVecLin
  have hker_ω : ∀ x : Fin d → ℝ, (∀ y, ω x y = 0) ↔ x ∈ K := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
    · ext i; have hi := hx (Pi.single i 1); change x ⬝ᵥ (A *ᵥ Pi.single i 1) = 0 at hi
      rw [CentralDerivedOneAlgebra.dotProduct_mulVec_skew hA] at hi; simpa using neg_eq_zero.mp hi
    · change x ⬝ᵥ (A *ᵥ y) = 0; rw [CentralDerivedOneAlgebra.dotProduct_mulVec_skew hA]
      have hAx : A *ᵥ x = 0 := hx; rw [hAx, zero_dotProduct, neg_zero]
  obtain ⟨U, hcompl'⟩ := K.exists_isCompl; have hcompl : IsCompl U K := hcompl'.symm
  have hdimUK : Module.finrank ℝ U + Module.finrank ℝ K = d := by
    have hp := (Submodule.prodEquivOfIsCompl U K hcompl).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at hp; exact hp
  have hrk : A.rank + Module.finrank ℝ K = d := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at h; rw [Matrix.rank]; exact h
  have hdimU : Module.finrank ℝ U = A.rank := by omega
  let ωU : LinearMap.BilinForm ℝ U := ω.restrict U; have hAltU : ωU.IsAlt := fun u ↦ hAlt u.1
  have hsepL : ωU.SeparatingLeft := fun u hu ↦ Subtype.ext <| by
    have huK : u.1 ∈ K := (hker_ω u.1).mp fun y ↦ by
      rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : y ∈ _) with
        ⟨vy, hvy, ky, hky, rfl⟩
      have h1 : ω u.1 vy = 0 := hu ⟨vy, hvy⟩
      have h2 : ω u.1 ky = 0 := by
        change u.1 ⬝ᵥ (A *ᵥ ky) = 0; have hAk : A *ᵥ ky = 0 := hky; rw [hAk, dotProduct_zero]
      rw [map_add, h1, h2, add_zero]
    exact hcompl.disjoint.le_bot ⟨u.2, huK⟩
  have hndU : ωU.Nondegenerate :=
    ⟨hsepL, fun v hv ↦ hsepL v fun u ↦ neg_eq_zero.mp (by rw [hAltU.neg_eq]; exact hv u)⟩
  obtain ⟨m, bU, hbU⟩ := hAltU.exists_basis_toMatrix_eq_J hndU
  have hcardU : Module.finrank ℝ U = 2 * m := by
    rw [Module.finrank_eq_card_basis bU, Fintype.card_sum, Fintype.card_fin]; omega
  have hrk2m : A.rank = 2 * m := hdimU.symm.trans hcardU
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    apply hA0; ext i j; have hj : Pi.single j (1 : ℝ) ∈ K := hK_top ▸ Submodule.mem_top
    have hAj : A *ᵥ Pi.single j (1 : ℝ) = 0 := hj; simpa [Matrix.mulVec] using congrFun hAj i
  have h2m_le : 2 * m ≤ d := by omega
  let bK : Module.Basis (Fin (d - 2 * m)) ℝ K := Module.finBasisOfFinrankEq ℝ K (by omega)
  have hω_J (a b : Fin m ⊕ Fin m) : ω (bU a).1 (bU b).1 = Matrix.J (Fin m) ℝ a b := by
    simpa [ωU, LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hbU a) b
  have hω_rl (i j : Fin m) : ω (bU (Sum.inr i)).1 (bU (Sum.inl j)).1 = if i = j then 1 else 0 := by
    rw [hω_J]; simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
  have hω_lr (i j : Fin m) : ω (bU (Sum.inl i)).1 (bU (Sum.inr j)).1 = if i = j then -1 else 0 := by
    rw [← hAlt.neg_eq, hω_rl j i]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hω_ll (i j : Fin m) : ω (bU (Sum.inl i)).1 (bU (Sum.inl j)).1 = 0 := by
    rw [hω_J]; simp [Matrix.J, Matrix.fromBlocks]
  have hω_rr (i j : Fin m) : ω (bU (Sum.inr i)).1 (bU (Sum.inr j)).1 = 0 := by
    rw [hω_J]; simp [Matrix.J, Matrix.fromBlocks]
  let eSplit : (HeisenbergOdd m × AbelianLie (d - 2 * m)) ≃ₗ[ℝ]
      ((Fin m ⊕ Fin m → ℝ) × (Fin (d - 2 * m) → ℝ)) × ℝ :=
    { toFun := fun p ↦ ((Sum.elim p.1.y p.1.x, p.2.coords), p.1.z)
      invFun := fun q ↦ (⟨fun i ↦ q.1.1 (Sum.inr i), fun i ↦ q.1.1 (Sum.inl i), q.2⟩, ⟨q.1.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by refine Prod.ext (Prod.ext ?_ rfl) rfl; ext (_ | _) <;> rfl
      map_add' := fun _ _ ↦ by refine Prod.ext (Prod.ext ?_ rfl) rfl; ext (_ | _) <;> rfl
      map_smul' := fun _ _ ↦ by refine Prod.ext (Prod.ext ?_ rfl) rfl; ext (_ | _) <;> rfl }
  let eUK : ((Fin m ⊕ Fin m → ℝ) × (Fin (d - 2 * m) → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.prodCongr bU.equivFun.symm bK.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl U K hcompl)
  let eTarget : ((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] CentralDerivedOneAlgebra A hA :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun u ↦ (u.fst, u.snd), left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eLin : (HeisenbergOdd m × AbelianLie (d - 2 * m)) ≃ₗ[ℝ] CentralDerivedOneAlgebra A hA :=
    eSplit.trans ((LinearEquiv.prodCongr eUK (LinearEquiv.refl ℝ ℝ)).trans eTarget)
  have heLin_fst (p : HeisenbergOdd m × AbelianLie (d - 2 * m)) :
      (eLin p).fst = U.subtype (bU.equivFun.symm (Sum.elim p.1.y p.1.x)) +
        K.subtype (bK.equivFun.symm p.2.coords) := rfl
  have heLin_snd (p : HeisenbergOdd m × AbelianLie (d - 2 * m)) : (eLin p).snd = p.1.z := rfl
  have hdecomp (x y : Fin m → ℝ) : (bU.equivFun.symm (Sum.elim y x)).1 =
      (∑ i : Fin m, y i • (bU (Sum.inl i)).1) + (∑ i : Fin m, x i • (bU (Sum.inr i)).1) := by
    change U.subtype (bU.equivFun.symm (Sum.elim y x)) = _
    rw [Module.Basis.equivFun_symm_apply, map_sum, Fintype.sum_sum_type]; simp
  let eLie : (HeisenbergOdd m × AbelianLie (d - 2 * m)) ≃ₗ⁅ℝ⁆ CentralDerivedOneAlgebra A hA :=
    { eLin with
      map_lie' := fun {p q} ↦ by
        ext k
        · change (eLin ⁅p, q⁆).fst k = 0; rw [heLin_fst]
          have hxy : Sum.elim (⁅p, q⁆.1).y (⁅p, q⁆.1).x = 0 := by ext (_ | _) <;> rfl
          have hc0 : (⁅p, q⁆.2).coords = 0 := rfl; rw [hxy, hc0]; simp
        · change (eLin ⁅p, q⁆).snd = ⁅eLin p, eLin q⁆.snd
          rw [heLin_snd, CentralDerivedOneAlgebra.lie_snd]
          change ∑ i : Fin m, (p.1.x i * q.1.y i - p.1.y i * q.1.x i) = ω (eLin p).fst (eLin q).fst
          rw [heLin_fst, heLin_fst]
          set up := bU.equivFun.symm (Sum.elim p.1.y p.1.x)
          set kp := bK.equivFun.symm p.2.coords
          set uq := bU.equivFun.symm (Sum.elim q.1.y q.1.x)
          set kq := bK.equivFun.symm q.2.coords
          have hkp : ∀ y, ω (K.subtype kp) y = 0 := (hker_ω kp.1).mpr kp.2
          have hkq : ∀ x, ω x (K.subtype kq) = 0 := fun x ↦ by
            rw [← hAlt.neg_eq]; exact neg_eq_zero.mpr ((hker_ω kq.1).mpr kq.2 x)
          simp only [map_add, LinearMap.add_apply, hkp, hkq, add_zero]
          change _ = ω up.1 uq.1
          rw [hdecomp p.1.x p.1.y, hdecomp q.1.x q.1.y]
          simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hω_ll, hω_rr, hω_rl, hω_lr, mul_zero,
            Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, mul_neg]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
  exact ⟨m, hm_pos, h2m_le, hrk2m, ⟨eLie.symm⟩⟩

/-! ### Part 3: Classification of $\mathrm{MD}(*, 1)$, Heisenberg Characterization, and
Small-Dimensional Specializations -/
/-- `AffineLine ℝ × AbelianLie k` is never Lie-isomorphic to `HeisenbergOdd m × AbelianLie l`. -/
theorem isEmpty_affineLine_prod_lieEquiv_heisenbergOdd_prod (k m l : ℕ) : IsEmpty ((AffineLine ℝ ×
    AbelianLie k) ≃ₗ⁅ℝ⁆ (HeisenbergOdd m × AbelianLie l)) := by
  refine ⟨fun e ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsLieAbelian (HeisenbergOdd 0) :=
      isLieAbelian_of_finrank_le_one (by rw [finrank_heisenbergOdd])
    have habP : IsLieAbelian (HeisenbergOdd 0 × AbelianLie l) :=
      ⟨fun p q ↦ Prod.ext (trivial_lie_zero _ _ p.1 q.1) (AbelianLie.lie_eq_zero p.2 q.2)⟩
    have hmax := maxCoadjointOrbitDim_congr e
    rw [maxCoadjointOrbitDim_prod_of_isLieAbelian, maxCoadjointOrbitDim_affineLine,
      (maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian (L := HeisenbergOdd 0 × AbelianLie l)).mpr
      habP] at hmax; omega
  · have hc : (LieAlgebra.derivedSeries ℝ (HeisenbergOdd m × AbelianLie l) 1).toLieSubalgebra ≤
        LieAlgebra.center ℝ (HeisenbergOdd m × AbelianLie l) :=
      (derivedSeries_one_le_center_prod_of_isLieAbelian _ _).mpr
        (derivedSeries_one_heisenbergOdd_eq_center hm).le
    rw [← derivedSeries_one_le_center_congr e, derivedSeries_one_le_center_prod_of_isLieAbelian]
      at hc
    exact not_derivedSeries_one_le_center_affineLine hc
/-- `AffineLine ℝ × AbelianLie k` is never Lie-isomorphic to `HeisenbergOdd m`. -/
theorem isEmpty_affineLine_prod_lieEquiv_heisenbergOdd (k m : ℕ) :
    IsEmpty ((AffineLine ℝ × AbelianLie k) ≃ₗ⁅ℝ⁆ HeisenbergOdd m) :=
  ⟨fun e ↦ (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd_prod k m 0).false
    (e.trans (lieEquivOfSubsingletonRight (HeisenbergOdd m) (AbelianLie 0)).symm)⟩
/-- `AffineLine ℝ` is never Lie-isomorphic to `HeisenbergOdd m`. -/
theorem isEmpty_affineLine_lieEquiv_heisenbergOdd (m : ℕ) :
    IsEmpty (AffineLine ℝ ≃ₗ⁅ℝ⁆ HeisenbergOdd m) :=
  ⟨fun e ↦ (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd 0 m).false
    ((lieEquivOfSubsingletonRight (AffineLine ℝ) (AbelianLie 0)).trans e)⟩
/-- For `0 < k`, `HeisenbergOdd m₁` is never Lie-isomorphic to `HeisenbergOdd m₂ × AbelianLie k`.
-/
theorem isEmpty_heisenbergOdd_lieEquiv_heisenbergOdd_prod {m₁ m₂ k : ℕ} (hk : 0 < k) : IsEmpty
    (HeisenbergOdd m₁ ≃ₗ⁅ℝ⁆ HeisenbergOdd m₂ × AbelianLie k) := by
  refine ⟨fun e ↦ ?_⟩
  have hmax := maxCoadjointOrbitDim_congr e
  rw [maxCoadjointOrbitDim_heisenbergOdd, maxCoadjointOrbitDim_prod_of_isLieAbelian,
    maxCoadjointOrbitDim_heisenbergOdd] at hmax
  have hdim := e.toLinearEquiv.finrank_eq
  rw [finrank_heisenbergOdd, Module.finrank_prod, finrank_heisenbergOdd, finrank_abelianLie] at hdim
  omega
/-- Two odd-dimensional Heisenberg Lie algebras `HeisenbergOdd m₁` and `HeisenbergOdd m₂` are
Lie-isomorphic if and only if `m₁ = m₂`. -/
theorem heisenbergOdd_lieEquiv_iff (m₁ m₂ : ℕ) : Nonempty (HeisenbergOdd m₁ ≃ₗ⁅ℝ⁆ HeisenbergOdd m₂)
    ↔ m₁ = m₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨LieEquiv.refl⟩⟩
  have hdim := e.toLinearEquiv.finrank_eq
  rw [finrank_heisenbergOdd, finrank_heisenbergOdd] at hdim; omega
/-- Direct products `HeisenbergOdd m₁ × AbelianLie k₁` and `HeisenbergOdd m₂ × AbelianLie k₂` are
Lie-isomorphic if and only if `m₁ = m₂` and `k₁ = k₂`. -/
theorem heisenbergOdd_prod_abelianLie_lieEquiv_iff (m₁ k₁ m₂ k₂ : ℕ) : Nonempty ((HeisenbergOdd m₁
    × AbelianLie k₁) ≃ₗ⁅ℝ⁆ HeisenbergOdd m₂ × AbelianLie k₂) ↔ m₁ = m₂ ∧ k₁ = k₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hm, hk⟩ ↦ hm ▸ hk ▸ ⟨LieEquiv.refl⟩⟩
  have hmax := maxCoadjointOrbitDim_congr e
  rw [maxCoadjointOrbitDim_prod_of_isLieAbelian, maxCoadjointOrbitDim_prod_of_isLieAbelian,
    maxCoadjointOrbitDim_heisenbergOdd, maxCoadjointOrbitDim_heisenbergOdd] at hmax
  have hdim := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, finrank_heisenbergOdd, finrank_heisenbergOdd,
    finrank_abelianLie, finrank_abelianLie] at hdim
  exact ⟨by omega, by omega⟩
/-- The class $\mathrm{MD}(*, 1)$ coincides with the class of all finite-dimensional real solvable
Lie algebras whose first derived ideal is one-dimensional. -/
theorem isMDStarOne_iff_finrank_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsMDStarOne L ↔ FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧ Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ L 1) = 1 := by
  rw [isMDStarOne_def]
  refine ⟨fun ⟨hMD, hd1⟩ ↦ ?_, fun ⟨hfd, _, hd1⟩ ↦ ?_⟩
  · rw [isMDAlgebra_def] at hMD; exact ⟨hMD.1, hMD.2.1, hd1⟩
  · let _ := hfd; have hn2 := two_le_finrank_of_finrank_derivedSeries_one_eq_one hd1
    by_cases hcent : (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L
    · have hnm := isMDnmAlgebra_of_derivedSeries_one_le_center rfl hd1 hcent
      exact ⟨(((isMDnmAlgebra_def _ 1 L).mp hnm).1 |> (isMDnAlgebra_def _ L).mp).1, hd1⟩
    · obtain ⟨hnm, -⟩ := nonCentralDerivedOne_structure rfl hn2 hd1 hcent
      exact ⟨(((isMDnmAlgebra_def _ 1 L).mp hnm).1 |> (isMDnAlgebra_def _ L).mp).1, hd1⟩
/-- Solvability-free characterization of $\mathrm{MD}(*, 1)$-algebras: `IsMDStarOne L` holds iff
`L` is finite-dimensional and `finrank ℝ (derivedSeries ℝ L 1) = 1`. -/
theorem isMDStarOne_iff_finrank_derivedSeries_one' {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsMDStarOne L ↔ FiniteDimensional ℝ L ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1
    := by
  rw [isMDStarOne_iff_finrank_derivedSeries_one]
  exact ⟨fun ⟨hfd, _, hd1⟩ ↦ ⟨hfd, hd1⟩, fun ⟨hfd, hd1⟩ ↦
    ⟨hfd, @isSolvable_of_finrank_derivedSeries_one_le_one L _ _ hfd hd1.le, hd1⟩⟩

/-- **Complete classification of $\mathrm{MD}(*, 1)$-algebras**: every `n`-dimensional (`2 ≤ n`)
real solvable Lie algebra `L` with one-dimensional first derived ideal is an $\mathrm{MD}(n,
1)$-algebra and belongs to one of the four canonical families: `AffineLine ℝ` (`n = 2`),
`AffineLine ℝ × AbelianLie (n - 2)` (`3 ≤ n`), `HeisenbergOdd m` (`n = 2 * m + 1`), or
`HeisenbergOdd m × AbelianLie (n - (2 * m + 1))` (`2 * m + 1 < n`). -/
theorem mdStarOne_classification {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L] {n : ℕ} (hdim : Module.finrank ℝ L = n) (hn : 2 ≤ n) (hd1 :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1) : IsMDnmAlgebra n 1 L ∧ ((n = 2 ∧
    Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ)) ∨ (3 ≤ n ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n -
    2))) ∨ (∃ m : ℕ, 0 < m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m)) ∨ (∃ m : ℕ, 0 < m
    ∧ 2 * m + 1 < n ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m × AbelianLie (n - (2 * m + 1))))) := by
  have hsolv : LieAlgebra.IsSolvable L := inferInstance
  by_cases hcent : (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L
  · have hdim' : Module.finrank ℝ L = (n - 1) + 1 := by omega
    obtain ⟨A, hskew, hA0, ⟨eA⟩⟩ := exists_lieEquiv_centralDerivedOneAlgebra hdim' hd1 hcent
    obtain ⟨m, hm_pos, h2m_le, -, ⟨eH⟩⟩ :=
      exists_heisenbergOdd_prod_lieEquiv_centralDerivedOneAlgebra hskew hA0
    have hMD : IsMDnmAlgebra n 1 L := by
      have h1 := isMDnmAlgebra_of_derivedSeries_one_le_center hdim hd1 hcent
      rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def] at h1 ⊢
      exact ⟨⟨⟨h1.1.1.1, hsolv, h1.1.1.2.2⟩, hdim⟩, Nat.zero_lt_one, by omega, hd1⟩
    refine ⟨hMD, ?_⟩
    rcases eq_or_lt_of_le h2m_le with h2m_eq | h2m_lt
    · right; right; left; have hsub0 : (n - 1) - 2 * m = 0 := by omega
      let eZ0 : (HeisenbergOdd m × AbelianLie ((n - 1) - 2 * m)) ≃ₗ⁅ℝ⁆ HeisenbergOdd m := by
        rw [hsub0]; exact lieEquivOfSubsingletonRight (HeisenbergOdd m) (AbelianLie 0)
      exact ⟨m, hm_pos, by omega, ⟨eA.trans (eH.trans eZ0)⟩⟩
    · right; right; right; have hsub : (n - 1) - 2 * m = n - (2 * m + 1) := by omega
      refine ⟨m, hm_pos, by omega, ?_⟩; rw [hsub] at eH; exact ⟨eA.trans eH⟩
  · obtain ⟨hMD, -, -, ⟨eTot⟩⟩ := nonCentralDerivedOne_structure hdim hn hd1 hcent
    have hMD' : IsMDnmAlgebra n 1 L := by
      rw [isMDnmAlgebra_def, isMDnAlgebra_def, isMDAlgebra_def] at hMD ⊢
      exact ⟨⟨⟨hMD.1.1.1, hsolv, hMD.1.1.2.2⟩, hdim⟩, Nat.zero_lt_one, by omega, hd1⟩
    refine ⟨hMD', ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hn3
    · left; exact ⟨rfl, ⟨eTot.trans (lieEquivOfSubsingletonRight (AffineLine ℝ) (AbelianLie 0))⟩⟩
    · right; left; exact ⟨by omega, ⟨eTot⟩⟩

/-- **Mutual exclusivity of the four $\mathrm{MD}(*, 1)$ classification branches**: for any real
Lie algebra `L` and `n : ℕ`, at most one of the four canonical classification cases holds. -/
theorem mdStarOne_cases_pairwise_disjoint (L : Type*) [LieRing L] [LieAlgebra ℝ L] (n : ℕ) :
    let P₁ := n = 2 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ)
    let P₂ := 3 ≤ n ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie (n - 2))
    let P₃ := ∃ m : ℕ, 0 < m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m)
    let P₄ := ∃ m : ℕ, 0 < m ∧ 2 * m + 1 < n ∧
      Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m × AbelianLie (n - (2 * m + 1)))
    (¬ (P₁ ∧ P₂)) ∧ (¬ (P₁ ∧ P₃)) ∧ (¬ (P₁ ∧ P₄)) ∧
      (¬ (P₂ ∧ P₃)) ∧ (¬ (P₂ ∧ P₄)) ∧ (¬ (P₃ ∧ P₄)) :=
  ⟨by rintro ⟨⟨rfl, -⟩, ⟨h3, -⟩⟩; omega,
   by rintro ⟨⟨rfl, -⟩, ⟨m, hm, hn, -⟩⟩; omega,
   by rintro ⟨⟨rfl, -⟩, ⟨m, hm, hn, -⟩⟩; omega,
   by rintro ⟨⟨-, ⟨e₂⟩⟩, ⟨m, -, -, ⟨e₃⟩⟩⟩
      exact (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd (n - 2) m).false (e₂.symm.trans e₃),
   by rintro ⟨⟨-, ⟨e₂⟩⟩, ⟨m, -, -, ⟨e₄⟩⟩⟩
      exact (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd_prod (n - 2) m (n - (2 * m + 1))).false
        (e₂.symm.trans e₄),
   by rintro ⟨⟨m₁, -, hn₁, ⟨e₃⟩⟩, ⟨m₂, -, hn₂, ⟨e₄⟩⟩⟩
      exact (isEmpty_heisenbergOdd_lieEquiv_heisenbergOdd_prod (m₁ := m₁) (m₂ := m₂)
        (k := n - (2 * m₂ + 1)) (by omega)).false (e₃.symm.trans e₄)⟩

/-- **Uniqueness of the Heisenberg parameter `m`**: whenever `L` is Lie-isomorphic to
`HeisenbergOdd m` or `HeisenbergOdd m × AbelianLie k`, the parameter `m` is uniquely determined by
`2 * m = maxCoadjointOrbitDim L`. -/
theorem mdStarOne_heisenberg_param_eq_maxCoadjointOrbitDim {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {m k : ℕ} (h : Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd m ×
    AbelianLie k)) : 2 * m = maxCoadjointOrbitDim L := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [maxCoadjointOrbitDim_congr e, maxCoadjointOrbitDim_heisenbergOdd]
  · rw [maxCoadjointOrbitDim_congr e, maxCoadjointOrbitDim_prod_of_isLieAbelian,
      maxCoadjointOrbitDim_heisenbergOdd]
private theorem unpack_isMDnmAlgebra {n m : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L] (h :
    IsMDnmAlgebra n m L) : FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧ Module.finrank ℝ L = n
    ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = m := by
  have h' := (isMDnmAlgebra_def n m L).mp h; have hn' := (isMDnAlgebra_def n L).mp h'.1
  have hMD := (isMDAlgebra_def L).mp hn'.1; exact ⟨hMD.1, hMD.2.1, hn'.2, h'.2.2.2⟩

/-- **Characterization of the real Heisenberg Lie algebras**: for any `n`-dimensional (`3 ≤ n`)
real Lie algebra `L` (without assuming solvability upfront), the following are equivalent:
1. `L` is indecomposable and has one-dimensional first derived ideal;
2. `L` is an indecomposable $\mathrm{MD}(n, 1)$-algebra;
3. `L` is Lie-isomorphic to `HeisenbergOdd m` with `n = 2 * m + 1` (`0 < m`). -/
theorem tfae_isIndecomposable_heisenbergOdd {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ} (hdim : Module.finrank ℝ L = n) (hn : 3 ≤ n) :
    [IsIndecomposable L ∧ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1, IsIndecomposable L
    ∧ IsMDnmAlgebra n 1 L, ∃ m : ℕ, 0 < m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd
    m)].TFAE := by
  tfae_have 1 → 2 := fun ⟨hind, hd1⟩ ↦ by
    have : LieAlgebra.IsSolvable L := isSolvable_of_finrank_derivedSeries_one_le_one hd1.le
    exact ⟨hind, (mdStarOne_classification hdim (by omega) hd1).1⟩
  tfae_have 2 → 3 := fun ⟨hind, hMD⟩ ↦ by
    obtain ⟨_, hsolv, _, hd1⟩ := unpack_isMDnmAlgebra hMD; let _ := hsolv
    obtain ⟨-, ⟨rfl, -⟩ | ⟨-, ⟨e⟩⟩ | h3 | ⟨m, _, _, ⟨e⟩⟩⟩ :=
      mdStarOne_classification hdim (by omega) hd1
    · omega
    · exfalso; have := nontrivial_affineLine
      have : Nontrivial (AbelianLie (n - 2)) := AbelianLie.nontrivial_of_pos (by omega)
      exact ((isIndecomposable_def L).mp hind).2 ((isDecomposable_iff_of_lieEquiv e).mpr
        isDecomposable_prod)
    · exact h3
    · exfalso
      have : Nontrivial (AbelianLie (n - (2 * m + 1))) := AbelianLie.nontrivial_of_pos (by omega)
      exact ((isIndecomposable_def L).mp hind).2 ((isDecomposable_iff_of_lieEquiv e).mpr
        isDecomposable_prod)
  tfae_have 3 → 1 := fun ⟨m, hm, _, ⟨e⟩⟩ ↦
    ⟨(isIndecomposable_iff_of_lieEquiv e).mpr (isIndecomposable_heisenbergOdd hm),
      by rw [finrank_derivedSeries_congr e 1, finrank_derivedSeries_one_heisenbergOdd hm]⟩
  tfae_finish

/-! #### Small-Dimensional Classifications: $\mathrm{MD}(4, 1)$ and $\mathrm{MD}(5, 1)$ -/

/-- **Classification of $\mathrm{MD}(4, 1)$-algebras**: every $\mathrm{MD}(4, 1)$-algebra `L` is
decomposable and Lie-isomorphic to `HeisenbergOdd 1 × AbelianLie 1` or
`AffineLine ℝ × AbelianLie 2`. -/
theorem isMDnmAlgebra_four_one_classification {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 4 1 L) :
    IsDecomposable L ∧ (Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd 1 × AbelianLie 1) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 2)) := by
  obtain ⟨hfd, hsolv, hdim, hd1⟩ := unpack_isMDnmAlgebra h
  let _ := hfd; let _ := hsolv; have := nontrivial_affineLine
  obtain ⟨-, ⟨h42, -⟩ | ⟨-, ⟨e⟩⟩ | ⟨m, _, h4odd, -⟩ | ⟨m, hm, hlt, ⟨e⟩⟩⟩ :=
    mdStarOne_classification hdim (by omega) hd1
  · omega
  · exact ⟨(isDecomposable_iff_of_lieEquiv e).mpr isDecomposable_prod, Or.inr ⟨e⟩⟩
  · omega
  · obtain rfl : m = 1 := by omega
    exact ⟨(isDecomposable_iff_of_lieEquiv e).mpr isDecomposable_prod, Or.inl ⟨e⟩⟩
/-- `HeisenbergOdd 1 × AbelianLie 1` and `AffineLine ℝ × AbelianLie 2` are non-isomorphic. -/
theorem isEmpty_heisenbergOdd_one_prod_one_lieEquiv_affineLine_prod_two :
    IsEmpty ((HeisenbergOdd 1 × AbelianLie 1) ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 2) :=
  ⟨fun e ↦ (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd_prod 2 1 1).false e.symm⟩
/-- **Complete classification of $\mathrm{MD}(5, 1)$-algebras**: every $\mathrm{MD}(5, 1)$-algebra
`L` is isomorphic to `HeisenbergOdd 2` (indecomposable), `HeisenbergOdd 1 × AbelianLie 2`
(decomposable), or `AffineLine ℝ × AbelianLie 3` (decomposable). -/
theorem isMDnmAlgebra_five_one_classification {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 5 1 L) :
    (IsIndecomposable L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd 2)) ∨
      (IsDecomposable L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd 1 × AbelianLie 2)) ∨
      (IsDecomposable L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 3)) := by
  obtain ⟨hfd, hsolv, hdim, hd1⟩ := unpack_isMDnmAlgebra h
  let _ := hfd; let _ := hsolv; have := nontrivial_affineLine
  obtain ⟨-, ⟨h52, -⟩ | ⟨-, ⟨e⟩⟩ | ⟨m, _, h5eq, ⟨e⟩⟩ | ⟨m, hm, hlt, ⟨e⟩⟩⟩ :=
    mdStarOne_classification hdim (by omega) hd1
  · omega
  · right; right; exact ⟨(isDecomposable_iff_of_lieEquiv e).mpr isDecomposable_prod, ⟨e⟩⟩
  · left; obtain rfl : m = 2 := by omega
    exact ⟨(isIndecomposable_iff_of_lieEquiv e).mpr
      (isIndecomposable_heisenbergOdd (by omega)), ⟨e⟩⟩
  · right; left; obtain rfl : m = 1 := by omega
    exact ⟨(isDecomposable_iff_of_lieEquiv e).mpr isDecomposable_prod, ⟨e⟩⟩
/-- An $\mathrm{MD}(5, 1)$-algebra that is indecomposable or has non-central derived ideal is
isomorphic to `HeisenbergOdd 2` (indecomposable) or `AffineLine ℝ × AbelianLie 3` (decomposable). -/
theorem isMDnmAlgebra_five_one_of_indecomposable_or_not_le_center {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (h : IsMDnmAlgebra 5 1 L)
    (hcond : IsIndecomposable L ∨
      ¬ ((LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra ≤ LieAlgebra.center ℝ L)) :
    (IsIndecomposable L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd 2)) ∨
      (IsDecomposable L ∧ Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 3)) := by
  rcases isMDnmAlgebra_five_one_classification h with h1 | ⟨hdec, ⟨e⟩⟩ | h3
  · exact Or.inl h1
  · exfalso; rcases hcond with hind | hnc
    · exact ((isIndecomposable_def L).mp hind).2 hdec
    · apply hnc
      rw [derivedSeries_one_le_center_congr e, derivedSeries_one_le_center_prod_of_isLieAbelian]
      exact (derivedSeries_one_heisenbergOdd_eq_center (m := 1) (by omega)).le
  · exact Or.inr h3
/-- `HeisenbergOdd 2` and `AffineLine ℝ × AbelianLie 3` are non-isomorphic. -/
theorem isEmpty_heisenbergOdd_two_lieEquiv_affineLine_prod_three :
    IsEmpty (HeisenbergOdd 2 ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 3) :=
  ⟨fun e ↦ (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd 3 2).false e.symm⟩
/-- `HeisenbergOdd 2` and `HeisenbergOdd 1 × AbelianLie 2` are non-isomorphic. -/
theorem isEmpty_heisenbergOdd_two_lieEquiv_heisenbergOdd_one_prod_two :
    IsEmpty (HeisenbergOdd 2 ≃ₗ⁅ℝ⁆ HeisenbergOdd 1 × AbelianLie 2) :=
  isEmpty_heisenbergOdd_lieEquiv_heisenbergOdd_prod (by omega)
/-- `HeisenbergOdd 1 × AbelianLie 2` and `AffineLine ℝ × AbelianLie 3` are non-isomorphic. -/
theorem isEmpty_heisenbergOdd_one_prod_two_lieEquiv_affineLine_prod_three :
    IsEmpty ((HeisenbergOdd 1 × AbelianLie 2) ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 3) :=
  ⟨fun e ↦ (isEmpty_affineLine_prod_lieEquiv_heisenbergOdd_prod 3 1 2).false e.symm⟩
/-- Explicit $\mathrm{MD}(5, 1)$ witness `HeisenbergOdd 1 × AbelianLie 2`
($\mathfrak{h}_3 \oplus \mathbb{R}^2$): decomposable $\mathrm{MD}(5, 1)$-algebra with maximal
coadjoint orbit dimension `2`, isomorphic to neither `HeisenbergOdd 2` nor
`AffineLine ℝ × AbelianLie 3`. -/
theorem isMDnmAlgebra_five_one_heisenbergOdd_one_prod_two_counterexample :
    IsMDnmAlgebra 5 1 (HeisenbergOdd 1 × AbelianLie 2) ∧
      IsDecomposable (HeisenbergOdd 1 × AbelianLie 2) ∧
      maxCoadjointOrbitDim (HeisenbergOdd 1 × AbelianLie 2) = 2 ∧
      IsEmpty ((HeisenbergOdd 1 × AbelianLie 2) ≃ₗ⁅ℝ⁆ HeisenbergOdd 2) ∧
      IsEmpty ((HeisenbergOdd 1 × AbelianLie 2) ≃ₗ⁅ℝ⁆ AffineLine ℝ × AbelianLie 3) := by
  have hH1 := isMDnmAlgebra_heisenbergOdd (m := 1) (by omega)
  have hMD_H1 : IsMDAlgebra (HeisenbergOdd 1) :=
    (((isMDnmAlgebra_def 3 1 _).mp hH1).1 |> (isMDnAlgebra_def 3 _).mp).1
  have hMD : IsMDAlgebra (HeisenbergOdd 1 × AbelianLie 2) :=
    isMDAlgebra_prod_iff_of_isLieAbelian.mpr hMD_H1
  have hdim : Module.finrank ℝ (HeisenbergOdd 1 × AbelianLie 2) = 5 := by
    rw [Module.finrank_prod, finrank_heisenbergOdd, finrank_abelianLie]
  have hd1 : Module.finrank ℝ
      (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie 2) 1) = 1 := by
    rw [finrank_derivedSeries_one_prod_of_isLieAbelian,
      finrank_derivedSeries_one_heisenbergOdd (by omega)]
  have hmax : maxCoadjointOrbitDim (HeisenbergOdd 1 × AbelianLie 2) = 2 := by
    rw [maxCoadjointOrbitDim_prod_of_isLieAbelian, maxCoadjointOrbitDim_heisenbergOdd]
  refine ⟨by rw [isMDnmAlgebra_def, isMDnAlgebra_def]; exact ⟨⟨hMD, hdim⟩, by omega, by omega, hd1⟩,
    isDecomposable_prod, hmax,
    ⟨fun e ↦ isEmpty_heisenbergOdd_two_lieEquiv_heisenbergOdd_one_prod_two.false e.symm⟩,
    isEmpty_heisenbergOdd_one_prod_two_lieEquiv_affineLine_prod_three⟩

end Papers.arxiv_1504_04431
