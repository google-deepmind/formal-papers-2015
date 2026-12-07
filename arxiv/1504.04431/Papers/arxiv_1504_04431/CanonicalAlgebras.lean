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
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Solvable Lie Algebras and Their Coadjoint Orbit Ranks

This module formalizes under standard Lean axioms the canonical real solvable Lie algebra
families studied in `arXiv:1504.04431`, together with their derived series, centers, Kirillov
Gram matrices, and exact coadjoint orbit-model dimensions:

1. **The real affine line Lie algebra** (`TauCeti.LieAlgebra.AffineLine ℝ`): explicit basis,
   dimension `2`, `derivedSeries 1 = translationIdeal ℝ` of dimension `1`, trivial center,
   solvability, uniqueness up to isomorphism of the two-dimensional non-abelian real Lie algebra,
   and Kirillov orbit-model dimension `0` or `2`.
2. **The `(2m + 1)`-dimensional real Heisenberg Lie algebra** `HeisenbergOdd m`: explicit basis,
   dimension `2 * m + 1`, isomorphism `HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ`, derived ideal
   and center spanned by `Z m` for `0 < m`, nilpotency and solvability, Kirillov Gram matrix
   entries, Kirillov orbit-model dimension `0` or `2 * m`, and Lie index `1`.
3. **The `(2m + 2)`-dimensional real Diamond Lie algebra** `DiamondAlgebra m` and its
   **four-dimensional rotational counterpart** `DiamondRot4Algebra`: basis, dimensions,
   isomorphism of `derivedSeries 1` with `HeisenbergOdd`, centers, solvability, Kirillov Gram
   matrices, orbit-model ranks (`0` or `2` when `m = 1`; explicit ranks `2` and `2 * m` when
   `1 < m`), and non-isomorphism between `DiamondRot4Algebra` and `DiamondAlgebra 1`.

## Main declarations

* `Papers.arxiv_1504_04431.affineLineBasis`, `Papers.arxiv_1504_04431.finrank_affineLine`,
  `Papers.arxiv_1504_04431.derivedSeries_one_affineLine`,
  `Papers.arxiv_1504_04431.finrank_derivedSeries_one_affineLine`,
  `Papers.arxiv_1504_04431.center_affineLine`,
  `Papers.arxiv_1504_04431.nonempty_lieEquiv_affineLine_of_finrank_eq_two`,
  `Papers.arxiv_1504_04431.finrank_quotient_lieAnnihilator_affineLine`.
* `Papers.arxiv_1504_04431.HeisenbergOdd`, `Papers.arxiv_1504_04431.heisenbergOddOneEquiv`,
  `Papers.arxiv_1504_04431.derivedSeries_one_heisenbergOdd_eq_center`,
  `Papers.arxiv_1504_04431.finrank_quotient_lieAnnihilator_heisenbergOdd`,
  `Papers.arxiv_1504_04431.index_heisenbergOdd`.
* `Papers.arxiv_1504_04431.DiamondAlgebra`, `Papers.arxiv_1504_04431.diamondDerivedEquiv`,
  `Papers.arxiv_1504_04431.finrank_quotient_lieAnnihilator_diamondAlgebra_one`,
  `Papers.arxiv_1504_04431.exists_dual_ranks_two_and_two_mul_diamondAlgebra`,
  `Papers.arxiv_1504_04431.DiamondRot4Algebra`,
  `Papers.arxiv_1504_04431.diamondRot4DerivedEquiv`,
  `Papers.arxiv_1504_04431.isEmpty_diamondRot4_lieEquiv_diamondOne`.

## Source correspondence

* Section 2.3 and Remark 2.11 (`aff(ℝ)`): `affineLineBasis`, `finrank_affineLine`,
  `derivedSeries_one_affineLine`, `finrank_derivedSeries_one_affineLine`, `center_affineLine`,
  `instIsSolvableAffineLine`, `nonempty_lieEquiv_affineLine_of_finrank_eq_two`,
  `finrank_quotient_lieAnnihilator_affineLine`.
* Section 2.4, Remark 2.12, and Proposition 2.13 (`HeisenbergOdd m`): `HeisenbergOdd`,
  `HeisenbergOdd.basis`, `finrank_heisenbergOdd`, `heisenbergOddOneEquiv`,
  `derivedSeries_one_heisenbergOdd_toSubmodule`, `derivedSeries_one_heisenbergOdd_eq_center`,
  `finrank_quotient_lieAnnihilator_heisenbergOdd`, `index_heisenbergOdd`.
* Section 2.5, Remark 2.14, Proposition 2.15, and Proposition 3.2(2.1) (`DiamondAlgebra m`,
  `DiamondRot4Algebra`): `DiamondAlgebra`, `diamondDerivedEquiv`,
  `finrank_quotient_lieAnnihilator_diamondAlgebra_one`,
  `exists_dual_ranks_two_and_two_mul_diamondAlgebra`, `DiamondRot4Algebra`,
  `diamondRot4DerivedEquiv`, `finrank_quotient_lieAnnihilator_diamondRot4Algebra`,
  `isEmpty_diamondRot4_lieEquiv_diamondOne`.
-/

@[expose] public section

namespace Papers.arxiv_1504_04431

open Module
open TauCeti.LieAlgebra (AffineLine)

/-! ### Part 1: The Real Affine Line Lie Algebra `aff(ℝ)` -/

/-- Coordinate linear equivalence `AffineLine ℝ ≃ₗ[ℝ] (Fin 2 → ℝ)` sending `(a, b)` to `![a, b]`. -/
def affineLineEquivFun : AffineLine ℝ ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := ![u.1, u.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp] theorem affineLineEquivFun_symm_apply (v : Fin 2 → ℝ) :
    affineLineEquivFun.symm v = (v 0, v 1) := rfl

/-- Explicit `ℝ`-basis of `AffineLine ℝ` sending `0 ↦ dilation ℝ` and `1 ↦ translation ℝ`. -/
noncomputable def affineLineBasis : Basis (Fin 2) ℝ (AffineLine ℝ) :=
  Basis.ofEquivFun affineLineEquivFun
/-- First basis vector of `affineLineBasis` is `dilation ℝ`. -/
@[simp, grind =] theorem affineLineBasis_zero : affineLineBasis 0 = AffineLine.dilation ℝ := by
  rw [affineLineBasis, Basis.coe_ofEquivFun]; ext <;> simp
/-- Second basis vector of `affineLineBasis` is `translation ℝ`. -/
@[simp, grind =] theorem affineLineBasis_one : affineLineBasis 1 = AffineLine.translation ℝ := by
  rw [affineLineBasis, Basis.coe_ofEquivFun]; ext <;> simp
/-- Finite-dimensionality of `AffineLine ℝ` over `ℝ`. -/
instance instFiniteDimensionalAffineLine : FiniteDimensional ℝ (AffineLine ℝ) :=
  Module.Finite.equiv affineLineEquivFun.symm
/-- `AffineLine ℝ` has real dimension `2`. -/
theorem finrank_affineLine : finrank ℝ (AffineLine ℝ) = 2 := by
  rw [finrank_eq_card_basis affineLineBasis, Fintype.card_fin]

/-- The first derived ideal of `AffineLine ℝ` is `translationIdeal ℝ`. -/
theorem derivedSeries_one_affineLine :
    LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1 = AffineLine.translationIdeal ℝ := by
  refine le_antisymm ?_ ?_
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩
    rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, AffineLine.mem_translationIdeal]
    exact AffineLine.fst_lie u v
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule, AffineLine.translationIdeal_toSubmodule,
      Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      ← AffineLine.lie_dilation_translation, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial

/-- The first derived ideal of `AffineLine ℝ` has real dimension `1`. -/
@[simp] theorem finrank_derivedSeries_one_affineLine :
    finrank ℝ (LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1) = 1 := by
  change finrank ℝ (LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1).toSubmodule = 1
  rw [derivedSeries_one_affineLine, AffineLine.translationIdeal_toSubmodule]
  exact finrank_span_singleton (AffineLine.translation_ne_zero ℝ)

/-- The second derived ideal of `AffineLine ℝ` is trivial. -/
theorem derivedSeries_two_affineLine : LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 2 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  change ⁅LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1,
    LieAlgebra.derivedSeries ℝ (AffineLine ℝ) 1⁆ = ⊥
  rw [derivedSeries_one_affineLine]; exact AffineLine.lie_translationIdeal_translationIdeal

/-- `AffineLine ℝ` is a solvable real Lie algebra. -/
instance instIsSolvableAffineLine : LieAlgebra.IsSolvable (AffineLine ℝ) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) derivedSeries_two_affineLine

/-- The center of `AffineLine ℝ` is trivial. -/
@[simp] theorem center_affineLine : LieAlgebra.center ℝ (AffineLine ℝ) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
  have hd := hu (AffineLine.dilation ℝ); have ht := hu (AffineLine.translation ℝ)
  ext
  · simpa using congrArg Prod.snd ht
  · simpa using congrArg Prod.snd hd

/-- Every two-dimensional non-abelian real Lie algebra is isomorphic to `AffineLine ℝ`. -/
theorem nonempty_lieEquiv_affineLine_of_finrank_eq_two {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : finrank ℝ L = 2) (hnc : ¬ IsLieAbelian L) :
    Nonempty (L ≃ₗ⁅ℝ⁆ AffineLine ℝ) := by
  have hex : ∃ u v : L, ⁅u, v⁆ ≠ 0 := by by_contra! hall; exact hnc ⟨hall⟩
  obtain ⟨u, v, huv⟩ := hex
  have hspan_top : Submodule.span ℝ {u, v} = ⊤ := by
    have hli : LinearIndependent ℝ ![u, v] := by
      rw [LinearIndependent.pair_iff]; intro c d hcd; by_contra hne
      rcases not_and_or.mp hne with hc | hd
      · have hu : u = (-c⁻¹ * d) • v := by
          simpa [smul_smul, neg_mul, hc] using
            congrArg (c⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcd)
        rw [hu, smul_lie, lie_self, smul_zero] at huv; exact huv rfl
      · have hv : v = (-d⁻¹ * c) • u := by
          simpa [smul_smul, neg_mul, hd] using
            congrArg (d⁻¹ • ·) (eq_neg_of_add_eq_zero_right hcd)
        rw [hv, lie_smul, lie_self, smul_zero] at huv; exact huv rfl
    apply Submodule.eq_top_of_finrank_eq
    have hfr := finrank_span_eq_card hli
    have hrange : Set.range ![u, v] = {u, v} := by ext w; simp [or_comm]
    rw [hrange, Fintype.card_fin] at hfr; omega
  let z := ⁅u, v⁆
  have hz_mem : z ∈ (⊤ : Submodule ℝ L) := trivial
  rw [← hspan_top, Submodule.mem_span_pair] at hz_mem; obtain ⟨a, c, hzac⟩ := hz_mem
  have hbr_uz : ⁅u, z⁆ = c • z := by
    calc ⁅u, z⁆ = ⁅u, a • u + c • v⁆ := by rw [← hzac]
      _ = a • ⁅u, u⁆ + c • ⁅u, v⁆ := by rw [lie_add, lie_smul, lie_smul]
      _ = c • z := by simp [z]
  have hbr_vz : ⁅v, z⁆ = (-a) • z := by
    calc ⁅v, z⁆ = ⁅v, a • u + c • v⁆ := by rw [← hzac]
      _ = a • ⁅v, u⁆ + c • ⁅v, v⁆ := by rw [lie_add, lie_smul, lie_smul]
      _ = a • (-z) + 0 := by rw [← lie_skew v u, lie_self, smul_zero]
      _ = (-a) • z := by rw [add_zero, smul_neg, neg_smul]
  have hnotboth : ¬ (a = 0 ∧ c = 0) := by
    rintro ⟨rfl, rfl⟩; exact huv (by simpa [z] using hzac.symm)
  have hex_x : ∃ x : L, ⁅x, z⁆ = z ∧ LinearIndependent ℝ ![x, z] := by
    by_cases hc : c ≠ 0
    · refine ⟨c⁻¹ • u, by rw [smul_lie, hbr_uz, smul_smul, inv_mul_cancel₀ hc, one_smul], ?_⟩
      rw [LinearIndependent.pair_iff]; intro r s hrs
      have hbr := congrArg (⁅c⁻¹ • u, ·⁆) hrs
      rw [lie_add, lie_smul, lie_smul, lie_smul, smul_lie, smul_lie, lie_self, smul_zero,
        smul_zero, smul_zero, zero_add, lie_zero, hbr_uz, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ hc, mul_one] at hbr
      have hs : s = 0 := (smul_eq_zero.mp hbr).resolve_right huv
      subst hs; rw [zero_smul, add_zero] at hrs
      have hcu : c⁻¹ • u ≠ 0 :=
        smul_ne_zero (inv_ne_zero hc) (fun hu0 ↦ huv (by rw [hu0, zero_lie]))
      exact ⟨(smul_eq_zero.mp hrs).resolve_right hcu, rfl⟩
    · push Not at hc; have ha : a ≠ 0 := fun ha ↦ hnotboth ⟨ha, hc⟩
      refine ⟨(-a)⁻¹ • v, by
        rw [smul_lie, hbr_vz, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ha), one_smul], ?_⟩
      rw [LinearIndependent.pair_iff]; intro r s hrs
      have hbr := congrArg (⁅(-a)⁻¹ • v, ·⁆) hrs
      rw [lie_add, lie_smul, lie_smul, lie_smul, smul_lie, smul_lie, lie_self, smul_zero,
        smul_zero, smul_zero, zero_add, lie_zero, hbr_vz, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha), mul_one] at hbr
      have hs : s = 0 := (smul_eq_zero.mp hbr).resolve_right huv
      subst hs; rw [zero_smul, add_zero] at hrs
      have hav : (-a)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (neg_ne_zero.mpr ha))
        (fun hv0 ↦ huv (by rw [hv0, lie_zero]))
      exact ⟨(smul_eq_zero.mp hrs).resolve_right hav, rfl⟩
  obtain ⟨x, hxz, hlixz⟩ := hex_x
  have hspan_xz : Submodule.span ℝ (Set.range ![x, z]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hlixz, Fintype.card_fin, hdim]
  let bxz : Basis (Fin 2) ℝ L := Basis.mk hlixz hspan_xz.ge
  have hbx : bxz 0 = x := by simp [bxz]
  have hbz : bxz 1 = z := by simp [bxz]
  let eLin : L ≃ₗ[ℝ] AffineLine ℝ := bxz.equiv affineLineBasis (Equiv.refl (Fin 2))
  have hex : eLin x = AffineLine.dilation ℝ := by rw [← hbx]; simp [eLin]
  have hez : eLin z = AffineLine.translation ℝ := by rw [← hbz]; simp [eLin]
  have hzx : ⁅z, x⁆ = -z := by rw [← lie_skew z x, hxz]
  refine ⟨{ eLin with
    map_lie' := fun {p q} ↦ by
      conv_lhs => rw [(bxz.sum_repr p).symm, (bxz.sum_repr q).symm]
      conv_rhs => rw [(bxz.sum_repr p).symm, (bxz.sum_repr q).symm]
      simp only [Fin.sum_univ_two, hbx, hbz, add_lie, lie_add, smul_lie, lie_smul, lie_self,
        hxz, hzx, smul_zero, add_zero, zero_add, smul_neg]
      change eLin _ = ⁅eLin _, eLin _⁆
      simp only [map_add, map_smul, map_neg, hex, hez]; ext <;> simp }⟩

/-- Exact coadjoint orbit-model dimension for `AffineLine ℝ`: `0` when `F` vanishes on
`translation ℝ` and `2` otherwise. -/
theorem finrank_quotient_lieAnnihilator_affineLine (F : Dual ℝ (AffineLine ℝ)) :
    finrank ℝ (AffineLine ℝ ⧸ (TauCeti.lieAnnihilator ℝ (AffineLine ℝ) F).toSubmodule) =
      if F (AffineLine.translation ℝ) = 0 then 0 else 2 := by
  split_ifs with hF
  · have htop : (TauCeti.lieAnnihilator ℝ (AffineLine ℝ) F).toSubmodule = ⊤ := by
      rw [← Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hl : ⁅u, v⁆ = (u.1 * v.2 - u.2 * v.1) • AffineLine.translation ℝ := by ext <;> simp
      rw [Dual.kirillovForm_apply, hl, map_smul, hF, smul_zero, LinearMap.zero_apply]
    have hadd := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℝ (AffineLine ℝ))
    rw [htop]; rw [finrank_top, finrank_affineLine] at hadd; omega
  · have hbot : (TauCeti.lieAnnihilator ℝ (AffineLine ℝ) F).toSubmodule = ⊥ := by
      rw [← Dual.ker_kirillovForm, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
      have hd := LinearMap.congr_fun hu (AffineLine.dilation ℝ)
      have ht := LinearMap.congr_fun hu (AffineLine.translation ℝ)
      have hd' : (-u.2) * F (AffineLine.translation ℝ) = 0 := by
        have h1 : ⁅u, AffineLine.dilation ℝ⁆ = (-u.2) • AffineLine.translation ℝ := by ext <;> simp
        simpa [Dual.kirillovForm_apply, h1] using hd
      have ht' : u.1 * F (AffineLine.translation ℝ) = 0 := by
        have h1 : ⁅u, AffineLine.translation ℝ⁆ = u.1 • AffineLine.translation ℝ := by ext <;> simp
        simpa [Dual.kirillovForm_apply, h1] using ht
      ext
      · exact (mul_eq_zero.mp ht').resolve_right hF
      · exact neg_eq_zero.mp ((mul_eq_zero.mp hd').resolve_right hF)
    have hadd := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ (AffineLine ℝ))
    rw [hbot]; rw [finrank_bot, finrank_affineLine] at hadd; omega

/-! ### Part 2: The `(2m + 1)`-Dimensional Real Heisenberg Lie Algebra `HeisenbergOdd m` -/

/-- The `(2m + 1)`-dimensional real Heisenberg Lie algebra on `x, y : Fin m → ℝ` and central
coordinate `z : ℝ`, with bracket `⁅u, v⁆ = ⟨0, 0, ∑ i, (u.x i * v.y i - u.y i * v.x i)⟩`. -/
@[ext]
structure HeisenbergOdd (m : ℕ) where
  /-- Coordinates along `X₁, …, Xₘ`. -/
  x : Fin m → ℝ
  /-- Coordinates along `Y₁, …, Yₘ`. -/
  y : Fin m → ℝ
  /-- Coordinate along central `Z`. -/
  z : ℝ

namespace HeisenbergOdd
section ModuleAndLie
variable {m : ℕ}
instance : Zero (HeisenbergOdd m) := ⟨⟨0, 0, 0⟩⟩
instance : Add (HeisenbergOdd m) := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Neg (HeisenbergOdd m) := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z⟩⟩
instance : Sub (HeisenbergOdd m) := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (HeisenbergOdd m) :=
  ⟨fun c u ↦ ⟨c • u.x, c • u.y, c • u.z⟩⟩
@[simp, grind =] theorem zero_x : (0 : HeisenbergOdd m).x = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : HeisenbergOdd m).y = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : HeisenbergOdd m).z = 0 := rfl
@[simp, grind =] theorem add_x (u v : HeisenbergOdd m) : (u + v).x = u.x + v.x := rfl
@[simp, grind =] theorem add_y (u v : HeisenbergOdd m) : (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem add_z (u v : HeisenbergOdd m) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem neg_x (u : HeisenbergOdd m) : (-u).x = -u.x := rfl
@[simp, grind =] theorem neg_y (u : HeisenbergOdd m) : (-u).y = -u.y := rfl
@[simp, grind =] theorem neg_z (u : HeisenbergOdd m) : (-u).z = -u.z := rfl
@[simp, grind =] theorem sub_x (u v : HeisenbergOdd m) : (u - v).x = u.x - v.x := rfl
@[simp, grind =] theorem sub_y (u v : HeisenbergOdd m) : (u - v).y = u.y - v.y := rfl
@[simp, grind =] theorem sub_z (u v : HeisenbergOdd m) : (u - v).z = u.z - v.z := rfl
@[simp, grind =] theorem smul_x {S : Type*} [SMul S ℝ] (c : S) (u : HeisenbergOdd m) :
    (c • u).x = c • u.x := rfl
@[simp, grind =] theorem smul_y {S : Type*} [SMul S ℝ] (c : S) (u : HeisenbergOdd m) :
    (c • u).y = c • u.y := rfl
@[simp, grind =] theorem smul_z {S : Type*} [SMul S ℝ] (c : S) (u : HeisenbergOdd m) :
    (c • u).z = c • u.z := rfl
instance instAddCommGroup : AddCommGroup (HeisenbergOdd m) :=
  Function.Injective.addCommGroup (fun u : HeisenbergOdd m ↦ (u.x, u.y, u.z))
    (fun u v h ↦ by cases u; cases v; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (HeisenbergOdd m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp
instance instBracket : Bracket (HeisenbergOdd m) (HeisenbergOdd m) where
  bracket u v := ⟨0, 0, ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i)⟩
@[simp, grind =] theorem lie_x (u v : HeisenbergOdd m) : ⁅u, v⁆.x = 0 := rfl
@[simp, grind =] theorem lie_y (u v : HeisenbergOdd m) : ⁅u, v⁆.y = 0 := rfl
@[simp, grind =] theorem lie_z (u v : HeisenbergOdd m) :
    ⁅u, v⁆.z = ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i) := rfl

instance instLieRing : LieRing (HeisenbergOdd m) where
  add_lie u v w := by
    ext
    · simp
    · simp
    · simp only [lie_z, add_x, add_y, add_z, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_add u v w := by
    ext
    · simp
    · simp
    · simp only [lie_z, add_x, add_y, add_z, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_self u := by
    ext
    · simp
    · simp
    · simp only [lie_z, zero_z]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  leibniz_lie u v w := by ext <;> simp

instance instLieAlgebra : LieAlgebra ℝ (HeisenbergOdd m) where
  lie_smul c u v := by
    ext
    · simp
    · simp
    · simp only [lie_z, smul_x, smul_y, smul_z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ModuleAndLie

section GeneratorsAndBasis
variable (m : ℕ)

/-- Generator `Xᵢ` of `HeisenbergOdd m`. -/
def X (i : Fin m) : HeisenbergOdd m := ⟨Pi.single i 1, 0, 0⟩
/-- Generator `Yᵢ` of `HeisenbergOdd m`. -/
def Y (i : Fin m) : HeisenbergOdd m := ⟨0, Pi.single i 1, 0⟩
/-- Central generator `Z` of `HeisenbergOdd m`. -/
def Z : HeisenbergOdd m := ⟨0, 0, 1⟩

theorem X_def (i : Fin m) : X m i = ⟨Pi.single i 1, 0, 0⟩ := rfl
theorem Y_def (i : Fin m) : Y m i = ⟨0, Pi.single i 1, 0⟩ := rfl
theorem Z_def : Z m = ⟨0, 0, 1⟩ := rfl
theorem Z_ne_zero : Z m ≠ 0 := fun h ↦ by simpa [Z_def] using congrArg HeisenbergOdd.z h

/-- Every bracket in `HeisenbergOdd m` is a scalar multiple of `Z m`. -/
theorem lie_eq_smul_Z (u v : HeisenbergOdd m) :
    ⁅u, v⁆ = (∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i)) • Z m := by ext <;> simp [Z_def]

@[simp, grind =] theorem lie_X_Y (i j : Fin m) :
    ⁅X m i, Y m j⁆ = if i = j then Z m else 0 := by
  rw [lie_eq_smul_Z]; split_ifs with hij
  · subst hij
    have hsum : (∑ k : Fin m, ((X m i).x k * (Y m i).y k - (X m i).y k * (Y m i).x k)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [X_def, Y_def]
      · intro k _ hki; simp [X_def, Y_def, Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, one_smul]
  · have hsum : (∑ k : Fin m, ((X m i).x k * (Y m j).y k - (X m i).y k * (Y m j).x k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [X_def, Y_def, Pi.single_eq_of_ne hij]
      · simp [X_def, Y_def, Pi.single_eq_of_ne hki]
    rw [hsum, zero_smul]

@[simp, grind =] theorem lie_Y_X (i j : Fin m) :
    ⁅Y m i, X m j⁆ = if i = j then -Z m else 0 := by
  rw [← lie_skew (Y m i) (X m j), lie_X_Y]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp, grind =] theorem lie_X_X (i j : Fin m) : ⁅X m i, X m j⁆ = 0 := by ext <;> simp [X_def]
@[simp, grind =] theorem lie_Y_Y (i j : Fin m) : ⁅Y m i, Y m j⁆ = 0 := by ext <;> simp [Y_def]
@[simp, grind =] theorem lie_Z (u : HeisenbergOdd m) : ⁅u, Z m⁆ = 0 := by ext <;> simp [Z_def]
@[simp, grind =] theorem Z_lie (u : HeisenbergOdd m) : ⁅Z m, u⁆ = 0 := by ext <;> simp [Z_def]

/-- Coordinate linear equivalence `HeisenbergOdd m ≃ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Unit → ℝ)`. -/
def equivFun : HeisenbergOdd m ≃ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Unit → ℝ) where
  toFun u := Sum.elim u.x (Sum.elim u.y (fun _ ↦ u.z))
  invFun f := ⟨fun i ↦ f (Sum.inl i), fun i ↦ f (Sum.inr (Sum.inl i)), f (Sum.inr (Sum.inr ()))⟩
  left_inv _ := rfl
  right_inv f := by ext t; rcases t with i | (i | ⟨⟩) <;> rfl
  map_add' _ _ := by ext t; rcases t with i | (i | ⟨⟩) <;> rfl
  map_smul' _ _ := by ext t; rcases t with i | (i | ⟨⟩) <;> rfl

@[simp] theorem equivFun_apply_inl (u : HeisenbergOdd m) (i : Fin m) :
    equivFun m u (Sum.inl i) = u.x i := rfl
@[simp] theorem equivFun_apply_inr_inl (u : HeisenbergOdd m) (i : Fin m) :
    equivFun m u (Sum.inr (Sum.inl i)) = u.y i := rfl
@[simp] theorem equivFun_apply_inr_inr (u : HeisenbergOdd m) (t : Unit) :
    equivFun m u (Sum.inr (Sum.inr t)) = u.z := rfl
@[simp] theorem equivFun_symm_apply (f : Fin m ⊕ Fin m ⊕ Unit → ℝ) :
    (equivFun m).symm f =
      ⟨fun i ↦ f (Sum.inl i), fun i ↦ f (Sum.inr (Sum.inl i)), f (Sum.inr (Sum.inr ()))⟩ := rfl

/-- Standard `ℝ`-basis `(X₁, …, Xₘ, Y₁, …, Yₘ, Z)` of `HeisenbergOdd m`. -/
noncomputable def basis : Basis (Fin m ⊕ Fin m ⊕ Unit) ℝ (HeisenbergOdd m) :=
  Basis.ofEquivFun (equivFun m)

@[simp] theorem basis_equivFun : (basis m).equivFun = equivFun m := Basis.equivFun_ofEquivFun _
@[simp, grind =] theorem basis_inl (i : Fin m) : basis m (Sum.inl i) = X m i := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [X_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem basis_inr_inl (i : Fin m) : basis m (Sum.inr (Sum.inl i)) = Y m i := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [Y_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem basis_inr_inr (u : Unit) : basis m (Sum.inr (Sum.inr u)) = Z m := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [Z_def]

/-- Every element of `HeisenbergOdd m` expands in the generators `X`, `Y`, `Z`. -/
theorem eq_sum_X_Y_Z (u : HeisenbergOdd m) :
    u = (∑ i : Fin m, u.x i • X m i) + (∑ i : Fin m, u.y i • Y m i) + u.z • Z m := by
  conv_lhs => rw [← (basis m).sum_equivFun u]
  simp only [basis_equivFun, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, equivFun_apply_inl, equivFun_apply_inr_inl, equivFun_apply_inr_inr,
    basis_inl, basis_inr_inl, basis_inr_inr]; abel

instance instFiniteDimensional : FiniteDimensional ℝ (HeisenbergOdd m) :=
  Module.Finite.equiv (equivFun m).symm
instance instNontrivial : Nontrivial (HeisenbergOdd m) := ⟨⟨Z m, 0, Z_ne_zero m⟩⟩

end GeneratorsAndBasis
end HeisenbergOdd

/-- `HeisenbergOdd m` has real dimension `2 * m + 1`. -/
@[simp] theorem finrank_heisenbergOdd (m : ℕ) : finrank ℝ (HeisenbergOdd m) = 2 * m + 1 := by
  rw [finrank_eq_card_basis (HeisenbergOdd.basis m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]; omega

/-- Explicit Lie algebra isomorphism `HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ`. -/
def heisenbergOddOneEquiv : HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ where
  toFun u := u.x 0 • TauCeti.heisenbergX ℝ + u.y 0 • TauCeti.heisenbergY ℝ +
    u.z • TauCeti.heisenbergZ ℝ
  invFun A := ⟨fun _ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1,
    fun _ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2, (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2⟩
  left_inv u := by
    ext k
    · rw [Fin.eq_zero k]; simp
    · rw [Fin.eq_zero k]; simp
    · simp
  right_inv A := (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm
  map_add' u v := by
    simp only [HeisenbergOdd.add_x, HeisenbergOdd.add_y, HeisenbergOdd.add_z, Pi.add_apply,
      add_smul]; abel
  map_smul' c u := by
    simp only [HeisenbergOdd.smul_x, HeisenbergOdd.smul_y, HeisenbergOdd.smul_z, Pi.smul_apply,
      RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]
  map_lie' {u v} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    simp only [HeisenbergOdd.lie_x, HeisenbergOdd.lie_y, HeisenbergOdd.lie_z, Pi.zero_apply,
      zero_smul, zero_add, Fin.sum_univ_one]; congr 1; simp; ring

/-- For `0 < m`, the first derived ideal of `HeisenbergOdd m` is spanned by `Z m`. -/
theorem derivedSeries_one_heisenbergOdd_toSubmodule {m : ℕ} (hm : 0 < m) :
    (LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 1).toSubmodule =
      Submodule.span ℝ {HeisenbergOdd.Z m} := by
  refine le_antisymm ?_ ?_
  · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (HeisenbergOdd.lie_eq_smul_Z m u v).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    let i0 : Fin m := ⟨0, hm⟩
    have hZ : HeisenbergOdd.Z m = ⁅HeisenbergOdd.X m i0, HeisenbergOdd.Y m i0⁆ := by simp
    rw [hZ, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]; exact LieSubmodule.lie_mem_lie trivial trivial

/-- For `0 < m`, the first derived ideal of `HeisenbergOdd m` has real dimension `1`. -/
theorem finrank_derivedSeries_one_heisenbergOdd {m : ℕ} (hm : 0 < m) :
    finrank ℝ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 1) = 1 := by
  change finrank ℝ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 1).toSubmodule = 1
  rw [derivedSeries_one_heisenbergOdd_toSubmodule hm]
  exact finrank_span_singleton (HeisenbergOdd.Z_ne_zero m)

/-- The center of `HeisenbergOdd m` is spanned by `Z m`. -/
theorem center_heisenbergOdd_toSubmodule (m : ℕ) :
    (LieAlgebra.center ℝ (HeisenbergOdd m)).toSubmodule =
      Submodule.span ℝ {HeisenbergOdd.Z m} := by
  refine le_antisymm ?_ ?_
  · intro u hu; rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hu
    have hx : u.x = 0 := by
      ext i; have hi := congrArg HeisenbergOdd.z (hu (HeisenbergOdd.Y m i))
      have hsum : (∑ k : Fin m,
          ((HeisenbergOdd.Y m i).x k * u.y k - (HeisenbergOdd.Y m i).y k * u.x k)) = -u.x i := by
        rw [Finset.sum_eq_single i]
        · simp [HeisenbergOdd.Y_def]
        · intro k _ hki; simp [HeisenbergOdd.Y_def, Pi.single_eq_of_ne hki]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simpa [hsum] using hi
    have hy : u.y = 0 := by
      ext i; have hi := congrArg HeisenbergOdd.z (hu (HeisenbergOdd.X m i))
      have hsum : (∑ k : Fin m,
          ((HeisenbergOdd.X m i).x k * u.y k - (HeisenbergOdd.X m i).y k * u.x k)) = u.y i := by
        rw [Finset.sum_eq_single i]
        · simp [HeisenbergOdd.X_def]
        · intro k _ hki; simp [HeisenbergOdd.X_def, Pi.single_eq_of_ne hki]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simpa [hsum] using hi
    exact Submodule.mem_span_singleton.mpr ⟨u.z, by ext <;> simp [hx, hy, HeisenbergOdd.Z_def]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.mem_maxTrivSubmodule]; exact HeisenbergOdd.lie_Z m

/-- For `0 < m`, the first derived ideal of `HeisenbergOdd m` coincides with its center. -/
theorem derivedSeries_one_heisenbergOdd_eq_center {m : ℕ} (hm : 0 < m) :
    LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 1 = LieAlgebra.center ℝ (HeisenbergOdd m) := by
  rw [← LieSubmodule.toSubmodule_inj, derivedSeries_one_heisenbergOdd_toSubmodule hm,
    center_heisenbergOdd_toSubmodule]

/-- The second term of the lower central series of `HeisenbergOdd m` is trivial. -/
theorem lowerCentralSeries_two_heisenbergOdd (m : ℕ) :
    LieModule.lowerCentralSeries ℝ (HeisenbergOdd m) (HeisenbergOdd m) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]; intro u _ v hv
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
  refine Submodule.span_induction (p := fun w _ ↦ ⁅u, w⁆ = 0) ?_ (lie_zero u)
    (fun _ _ _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [lie_smul, ha, smul_zero]) hv
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [HeisenbergOdd.lie_eq_smul_Z m a b, lie_smul, HeisenbergOdd.lie_Z, smul_zero]

/-- `HeisenbergOdd m` is nilpotent for every `m : ℕ`. -/
instance instIsNilpotentHeisenbergOdd (m : ℕ) : LieRing.IsNilpotent (HeisenbergOdd m) :=
  (LieModule.isNilpotent_iff ℝ _ _).mpr ⟨2, lowerCentralSeries_two_heisenbergOdd m⟩

/-- The second derived ideal of `HeisenbergOdd m` vanishes for every `m : ℕ`. -/
theorem derivedSeries_two_heisenbergOdd (m : ℕ) :
    LieAlgebra.derivedSeries ℝ (HeisenbergOdd m) 2 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]; intro u hu v _
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  refine Submodule.span_induction (p := fun w _ ↦ ⁅w, v⁆ = 0) ?_ (zero_lie v)
    (fun _ _ _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [smul_lie, ha, smul_zero]) hu
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [HeisenbergOdd.lie_eq_smul_Z m a b, smul_lie, HeisenbergOdd.Z_lie, smul_zero]

/-- `HeisenbergOdd m` is solvable for every `m : ℕ`. -/
instance instIsSolvableHeisenbergOdd (m : ℕ) : LieAlgebra.IsSolvable (HeisenbergOdd m) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_two_heisenbergOdd m)

/-- Kirillov Gram matrix entries `B_F(Xᵢ, Yⱼ) = δᵢⱼ F(Z)` on `HeisenbergOdd m`. -/
theorem toMatrix_kirillovForm_heisenbergOdd_X_Y (m : ℕ)
    (F : Dual ℝ (HeisenbergOdd m)) (i j : Fin m) :
    LinearMap.BilinForm.toMatrix (HeisenbergOdd.basis m) F.kirillovForm
        (Sum.inl i) (Sum.inr (Sum.inl j)) =
      if i = j then F (HeisenbergOdd.Z m) else 0 := by
  rw [LinearMap.BilinForm.toMatrix_apply, HeisenbergOdd.basis_inl, HeisenbergOdd.basis_inr_inl,
    Dual.kirillovForm_apply, HeisenbergOdd.lie_X_Y]; split_ifs <;> simp

/-- Kirillov Gram matrix entries `B_F(Yᵢ, Xⱼ) = -δᵢⱼ F(Z)` on `HeisenbergOdd m`. -/
theorem toMatrix_kirillovForm_heisenbergOdd_Y_X (m : ℕ)
    (F : Dual ℝ (HeisenbergOdd m)) (i j : Fin m) :
    LinearMap.BilinForm.toMatrix (HeisenbergOdd.basis m) F.kirillovForm
        (Sum.inr (Sum.inl i)) (Sum.inl j) =
      if i = j then -F (HeisenbergOdd.Z m) else 0 := by
  rw [LinearMap.BilinForm.toMatrix_apply, HeisenbergOdd.basis_inr_inl, HeisenbergOdd.basis_inl,
    Dual.kirillovForm_apply, HeisenbergOdd.lie_Y_X]; split_ifs <;> simp

theorem toMatrix_kirillovForm_heisenbergOdd_X_X (m : ℕ)
    (F : Dual ℝ (HeisenbergOdd m)) (i j : Fin m) :
    LinearMap.BilinForm.toMatrix (HeisenbergOdd.basis m) F.kirillovForm
        (Sum.inl i) (Sum.inl j) = 0 := by simp [LinearMap.BilinForm.toMatrix_apply]

theorem toMatrix_kirillovForm_heisenbergOdd_Y_Y (m : ℕ)
    (F : Dual ℝ (HeisenbergOdd m)) (i j : Fin m) :
    LinearMap.BilinForm.toMatrix (HeisenbergOdd.basis m) F.kirillovForm
        (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by
  simp [LinearMap.BilinForm.toMatrix_apply]

theorem toMatrix_kirillovForm_heisenbergOdd_Z_right (m : ℕ)
    (F : Dual ℝ (HeisenbergOdd m)) (p : Fin m ⊕ Fin m ⊕ Unit) (u : Unit) :
    LinearMap.BilinForm.toMatrix (HeisenbergOdd.basis m) F.kirillovForm
        p (Sum.inr (Sum.inr u)) = 0 := by simp [LinearMap.BilinForm.toMatrix_apply]

/-- Exact coadjoint stabilizer submodule of `F` on `HeisenbergOdd m` when `F (Z m) ≠ 0`. -/
theorem lieAnnihilator_heisenbergOdd_eq_span_Z {m : ℕ} {F : Dual ℝ (HeisenbergOdd m)}
    (hF : F (HeisenbergOdd.Z m) ≠ 0) :
    (TauCeti.lieAnnihilator ℝ (HeisenbergOdd m) F).toSubmodule =
      Submodule.span ℝ {HeisenbergOdd.Z m} := by
  rw [← Dual.ker_kirillovForm]; refine le_antisymm ?_ ?_
  · intro u hu; rw [LinearMap.mem_ker] at hu
    have hx : u.x = 0 := by
      ext i; have hi := LinearMap.congr_fun hu (HeisenbergOdd.Y m i)
      rw [Dual.kirillovForm_apply, HeisenbergOdd.lie_eq_smul_Z, map_smul, smul_eq_mul,
        LinearMap.zero_apply] at hi
      have hsum : (∑ k : Fin m,
          (u.x k * (HeisenbergOdd.Y m i).y k - u.y k * (HeisenbergOdd.Y m i).x k)) = u.x i := by
        rw [Finset.sum_eq_single i]
        · simp [HeisenbergOdd.Y_def]
        · intro k _ hki; simp [HeisenbergOdd.Y_def, Pi.single_eq_of_ne hki]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum] at hi; exact (mul_eq_zero.mp hi).resolve_right hF
    have hy : u.y = 0 := by
      ext i; have hi := LinearMap.congr_fun hu (HeisenbergOdd.X m i)
      rw [Dual.kirillovForm_apply, HeisenbergOdd.lie_eq_smul_Z, map_smul, smul_eq_mul,
        LinearMap.zero_apply] at hi
      have hsum : (∑ k : Fin m,
          (u.x k * (HeisenbergOdd.X m i).y k - u.y k * (HeisenbergOdd.X m i).x k)) = -u.y i := by
        rw [Finset.sum_eq_single i]
        · simp [HeisenbergOdd.X_def]
        · intro k _ hki; simp [HeisenbergOdd.X_def, Pi.single_eq_of_ne hki]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum] at hi; exact neg_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hF)
    exact Submodule.mem_span_singleton.mpr ⟨u.z, by ext <;> simp [hx, hy, HeisenbergOdd.Z_def]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact LinearMap.ext fun _ ↦ by simp

/-- Exact coadjoint orbit-model dimension for `HeisenbergOdd m`: `0` if `F (Z m) = 0`, and
`2 * m` otherwise. -/
theorem finrank_quotient_lieAnnihilator_heisenbergOdd (m : ℕ) (F : Dual ℝ (HeisenbergOdd m)) :
    finrank ℝ (HeisenbergOdd m ⧸ (TauCeti.lieAnnihilator ℝ (HeisenbergOdd m) F).toSubmodule) =
      if F (HeisenbergOdd.Z m) = 0 then 0 else 2 * m := by
  split_ifs with hF
  · have htop : (TauCeti.lieAnnihilator ℝ (HeisenbergOdd m) F).toSubmodule = ⊤ := by
      rw [← Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      rw [Dual.kirillovForm_apply, HeisenbergOdd.lie_eq_smul_Z, map_smul, hF, smul_zero,
        LinearMap.zero_apply]
    have hadd := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℝ (HeisenbergOdd m))
    rw [htop]; rw [finrank_top, finrank_heisenbergOdd] at hadd; omega
  · have hadd := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {HeisenbergOdd.Z m})
    rw [lieAnnihilator_heisenbergOdd_eq_span_Z hF]
    rw [finrank_span_singleton (HeisenbergOdd.Z_ne_zero m), finrank_heisenbergOdd] at hadd; omega

/-- Functional index of `F` on `HeisenbergOdd m`: `2 * m + 1` if `F (Z m) = 0`, and `1`
otherwise. -/
theorem functionalIndex_heisenbergOdd (m : ℕ) (F : Dual ℝ (HeisenbergOdd m)) :
    LieAlgebra.functionalIndex F = if F (HeisenbergOdd.Z m) = 0 then 2 * m + 1 else 1 := by
  have hadd := Submodule.finrank_quotient_add_finrank
    (TauCeti.lieAnnihilator ℝ (HeisenbergOdd m) F).toSubmodule
  rw [finrank_quotient_lieAnnihilator_heisenbergOdd, finrank_heisenbergOdd] at hadd
  rw [LieAlgebra.functionalIndex_def, Dual.ker_kirillovForm]; split_ifs at hadd ⊢ <;> omega

/-- The Lie index of `HeisenbergOdd m` over `ℝ` equals `1`. -/
@[simp] theorem index_heisenbergOdd (m : ℕ) : LieAlgebra.index ℝ (HeisenbergOdd m) = 1 := by
  refine le_antisymm ?_ ?_
  · let F₀ : Dual ℝ (HeisenbergOdd m) := ⟨⟨fun u ↦ u.z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hidx : LieAlgebra.functionalIndex F₀ = 1 := by
      rw [functionalIndex_heisenbergOdd]; change (if (1 : ℝ) = 0 then 2 * m + 1 else 1) = 1
      norm_num
    exact hidx ▸ LieAlgebra.index_le_functionalIndex F₀
  · obtain ⟨F, hF⟩ := LieAlgebra.exists_functionalIndex_eq_index (K := ℝ) (L := HeisenbergOdd m)
    rw [← hF, functionalIndex_heisenbergOdd]; split_ifs <;> omega

/-! ### Part 3: The `(2m + 2)`-Dimensional Real Diamond Lie Algebra and Its Rotational Variant -/

/-- The `(2m + 2)`-dimensional real Diamond Lie algebra on `x, y : Fin m → ℝ`, central `z : ℝ`,
and semidirect scaling coordinate `t : ℝ`, with `[Xᵢ, Yᵢ] = Z`, `[T, Xᵢ] = -Xᵢ`, `[T, Yᵢ] = Yᵢ`. -/
@[ext]
structure DiamondAlgebra (m : ℕ) where
  /-- Coordinates along `X₁, …, Xₘ`. -/
  x : Fin m → ℝ
  /-- Coordinates along `Y₁, …, Yₘ`. -/
  y : Fin m → ℝ
  /-- Coordinate along central `Z`. -/
  z : ℝ
  /-- Coordinate along acting element `T`. -/
  t : ℝ

namespace DiamondAlgebra
section ModuleAndLie
variable {m : ℕ}
instance : Zero (DiamondAlgebra m) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (DiamondAlgebra m) := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z, u.t + v.t⟩⟩
instance : Neg (DiamondAlgebra m) := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z, -u.t⟩⟩
instance : Sub (DiamondAlgebra m) := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z, u.t - v.t⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (DiamondAlgebra m) :=
  ⟨fun c u ↦ ⟨c • u.x, c • u.y, c • u.z, c • u.t⟩⟩
@[simp, grind =] theorem zero_x : (0 : DiamondAlgebra m).x = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : DiamondAlgebra m).y = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : DiamondAlgebra m).z = 0 := rfl
@[simp, grind =] theorem zero_t : (0 : DiamondAlgebra m).t = 0 := rfl
@[simp, grind =] theorem add_x (u v : DiamondAlgebra m) : (u + v).x = u.x + v.x := rfl
@[simp, grind =] theorem add_y (u v : DiamondAlgebra m) : (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem add_z (u v : DiamondAlgebra m) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem add_t (u v : DiamondAlgebra m) : (u + v).t = u.t + v.t := rfl
@[simp, grind =] theorem neg_x (u : DiamondAlgebra m) : (-u).x = -u.x := rfl
@[simp, grind =] theorem neg_y (u : DiamondAlgebra m) : (-u).y = -u.y := rfl
@[simp, grind =] theorem neg_z (u : DiamondAlgebra m) : (-u).z = -u.z := rfl
@[simp, grind =] theorem neg_t (u : DiamondAlgebra m) : (-u).t = -u.t := rfl
@[simp, grind =] theorem sub_x (u v : DiamondAlgebra m) : (u - v).x = u.x - v.x := rfl
@[simp, grind =] theorem sub_y (u v : DiamondAlgebra m) : (u - v).y = u.y - v.y := rfl
@[simp, grind =] theorem sub_z (u v : DiamondAlgebra m) : (u - v).z = u.z - v.z := rfl
@[simp, grind =] theorem sub_t (u v : DiamondAlgebra m) : (u - v).t = u.t - v.t := rfl
@[simp, grind =] theorem smul_x {S : Type*} [SMul S ℝ] (c : S) (u : DiamondAlgebra m) :
    (c • u).x = c • u.x := rfl
@[simp, grind =] theorem smul_y {S : Type*} [SMul S ℝ] (c : S) (u : DiamondAlgebra m) :
    (c • u).y = c • u.y := rfl
@[simp, grind =] theorem smul_z {S : Type*} [SMul S ℝ] (c : S) (u : DiamondAlgebra m) :
    (c • u).z = c • u.z := rfl
@[simp, grind =] theorem smul_t {S : Type*} [SMul S ℝ] (c : S) (u : DiamondAlgebra m) :
    (c • u).t = c • u.t := rfl
instance instAddCommGroup : AddCommGroup (DiamondAlgebra m) :=
  Function.Injective.addCommGroup (fun u : DiamondAlgebra m ↦ ((u.x, u.y), (u.z, u.t)))
    (fun u v h ↦ by cases u; cases v; obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (DiamondAlgebra m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp
instance instBracket : Bracket (DiamondAlgebra m) (DiamondAlgebra m) where
  bracket u v := ⟨fun i ↦ -u.t * v.x i + v.t * u.x i, fun i ↦ u.t * v.y i - v.t * u.y i,
    ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i), 0⟩
@[simp, grind =] theorem lie_x (u v : DiamondAlgebra m) (i : Fin m) :
    ⁅u, v⁆.x i = -u.t * v.x i + v.t * u.x i := rfl
@[simp, grind =] theorem lie_y (u v : DiamondAlgebra m) (i : Fin m) :
    ⁅u, v⁆.y i = u.t * v.y i - v.t * u.y i := rfl
@[simp, grind =] theorem lie_z (u v : DiamondAlgebra m) :
    ⁅u, v⁆.z = ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i) := rfl
@[simp, grind =] theorem lie_t (u v : DiamondAlgebra m) : ⁅u, v⁆.t = 0 := rfl
instance instLieRing : LieRing (DiamondAlgebra m) where
  add_lie u v w := by
    ext i
    · simp only [lie_x, add_x, add_t, Pi.add_apply]; ring
    · simp only [lie_y, add_y, add_t, Pi.add_apply]; ring
    · simp only [lie_z, add_z, add_x, add_y, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
  lie_add u v w := by
    ext i
    · simp only [lie_x, add_x, add_t, Pi.add_apply]; ring
    · simp only [lie_y, add_y, add_t, Pi.add_apply]; ring
    · simp only [lie_z, add_z, add_x, add_y, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
  lie_self u := by
    ext i
    · simp only [lie_x, zero_x, Pi.zero_apply]; ring
    · simp only [lie_y, zero_y, Pi.zero_apply]; ring
    · simp only [lie_z, zero_z]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
    · simp
  leibniz_lie u v w := by
    ext i
    · simp only [lie_x, add_x, lie_t, Pi.add_apply]; ring
    · simp only [lie_y, add_y, lie_t, Pi.add_apply]; ring
    · simp only [lie_z, add_z, lie_x, lie_y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
instance instLieAlgebra : LieAlgebra ℝ (DiamondAlgebra m) where
  lie_smul c u v := by
    ext i
    · simp only [lie_x, smul_x, smul_t, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [lie_y, smul_y, smul_t, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [lie_z, smul_x, smul_y, smul_z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
end ModuleAndLie

section GeneratorsAndBasis
variable (m : ℕ)

/-- Generator `Xᵢ` of `DiamondAlgebra m`. -/
def X (i : Fin m) : DiamondAlgebra m := ⟨Pi.single i 1, 0, 0, 0⟩
/-- Generator `Yᵢ` of `DiamondAlgebra m`. -/
def Y (i : Fin m) : DiamondAlgebra m := ⟨0, Pi.single i 1, 0, 0⟩
/-- Central generator `Z` of `DiamondAlgebra m`. -/
def Z : DiamondAlgebra m := ⟨0, 0, 1, 0⟩
/-- Semidirect scaling generator `T` of `DiamondAlgebra m`. -/
def T : DiamondAlgebra m := ⟨0, 0, 0, 1⟩

theorem X_def (i : Fin m) : X m i = ⟨Pi.single i 1, 0, 0, 0⟩ := rfl
theorem Y_def (i : Fin m) : Y m i = ⟨0, Pi.single i 1, 0, 0⟩ := rfl
theorem Z_def : Z m = ⟨0, 0, 1, 0⟩ := rfl
theorem T_def : T m = ⟨0, 0, 0, 1⟩ := rfl
theorem Z_ne_zero : Z m ≠ 0 := fun h ↦ by simpa [Z_def] using congrArg DiamondAlgebra.z h

@[simp, grind =] theorem lie_X_Y (i j : Fin m) :
    ⁅X m i, Y m j⁆ = if i = j then Z m else 0 := by
  split_ifs with hij
  · subst hij
    ext k
    · simp [X_def, Y_def, Z_def]
    · simp [X_def, Y_def, Z_def]
    · simp only [lie_z, Z_def]
      rw [Finset.sum_eq_single i]
      · simp [X_def, Y_def]
      · intro r _ hri; simp [X_def, Y_def, Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [Z_def]
  · ext k
    · simp [X_def, Y_def]
    · simp [X_def, Y_def]
    · simp only [lie_z, zero_z]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [X_def, Y_def, Pi.single_eq_of_ne hij]
      · simp [X_def, Y_def, Pi.single_eq_of_ne hri]
    · simp

@[simp, grind =] theorem lie_Y_X (i j : Fin m) :
    ⁅Y m i, X m j⁆ = if i = j then -Z m else 0 := by
  rw [← lie_skew (Y m i) (X m j), lie_X_Y]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp, grind =] theorem lie_T_X (i : Fin m) : ⁅T m, X m i⁆ = -X m i := by
  ext k <;> simp [T_def, X_def]
@[simp, grind =] theorem lie_X_T (i : Fin m) : ⁅X m i, T m⁆ = X m i := by
  ext k <;> simp [T_def, X_def]
@[simp, grind =] theorem lie_T_Y (i : Fin m) : ⁅T m, Y m i⁆ = Y m i := by
  ext k <;> simp [T_def, Y_def]
@[simp, grind =] theorem lie_Y_T (i : Fin m) : ⁅Y m i, T m⁆ = -Y m i := by
  ext k <;> simp [T_def, Y_def]
@[simp, grind =] theorem lie_X_X (i j : Fin m) : ⁅X m i, X m j⁆ = 0 := by ext k <;> simp [X_def]
@[simp, grind =] theorem lie_Y_Y (i j : Fin m) : ⁅Y m i, Y m j⁆ = 0 := by ext k <;> simp [Y_def]
@[simp, grind =] theorem lie_Z (u : DiamondAlgebra m) : ⁅u, Z m⁆ = 0 := by ext k <;> simp [Z_def]
@[simp, grind =] theorem Z_lie (u : DiamondAlgebra m) : ⁅Z m, u⁆ = 0 := by ext k <;> simp [Z_def]
theorem lie_T_T : ⁅T m, T m⁆ = 0 := lie_self _

/-- Coordinate linear equivalence `DiamondAlgebra m ≃ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Fin 2 → ℝ)`. -/
def equivFun : DiamondAlgebra m ≃ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Fin 2 → ℝ) where
  toFun u := Sum.elim u.x (Sum.elim u.y ![u.z, u.t])
  invFun f := ⟨fun i ↦ f (Sum.inl i), fun i ↦ f (Sum.inr (Sum.inl i)),
    f (Sum.inr (Sum.inr 0)), f (Sum.inr (Sum.inr 1))⟩
  left_inv _ := rfl
  right_inv f := by
    ext p; rcases p with i | (i | k)
    · rfl
    · rfl
    · fin_cases k <;> rfl
  map_add' _ _ := by
    ext p; rcases p with i | (i | k)
    · rfl
    · rfl
    · fin_cases k <;> rfl
  map_smul' _ _ := by
    ext p; rcases p with i | (i | k)
    · rfl
    · rfl
    · fin_cases k <;> rfl

@[simp] theorem equivFun_symm_apply (f : Fin m ⊕ Fin m ⊕ Fin 2 → ℝ) :
    (equivFun m).symm f = ⟨fun i ↦ f (Sum.inl i), fun i ↦ f (Sum.inr (Sum.inl i)),
      f (Sum.inr (Sum.inr 0)), f (Sum.inr (Sum.inr 1))⟩ := rfl

/-- Standard `ℝ`-basis `(X₁, …, Xₘ, Y₁, …, Yₘ, Z, T)` of `DiamondAlgebra m`. -/
noncomputable def basis : Basis (Fin m ⊕ Fin m ⊕ Fin 2) ℝ (DiamondAlgebra m) :=
  Basis.ofEquivFun (equivFun m)

@[simp, grind =] theorem basis_inl (i : Fin m) : basis m (Sum.inl i) = X m i := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [X_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem basis_inr_inl (i : Fin m) : basis m (Sum.inr (Sum.inl i)) = Y m i := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [Y_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem basis_inr_inr_zero : basis m (Sum.inr (Sum.inr 0)) = Z m := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [Z_def]
@[simp, grind =] theorem basis_inr_inr_one : basis m (Sum.inr (Sum.inr 1)) = T m := by
  rw [basis, Basis.coe_ofEquivFun]; ext k <;> simp [T_def]

instance instFiniteDimensional : FiniteDimensional ℝ (DiamondAlgebra m) :=
  Module.Finite.equiv (equivFun m).symm

end GeneratorsAndBasis
end DiamondAlgebra

/-- `DiamondAlgebra m` has real dimension `2 * m + 2`. -/
@[simp] theorem finrank_diamondAlgebra (m : ℕ) : finrank ℝ (DiamondAlgebra m) = 2 * m + 2 := by
  rw [finrank_eq_card_basis (DiamondAlgebra.basis m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]; omega

/-- For `0 < m`, `u ∈ derivedSeries ℝ (DiamondAlgebra m) 1` if and only if `u.t = 0`. -/
theorem mem_derivedSeries_one_diamondAlgebra_iff {m : ℕ} (hm : 0 < m) (u : DiamondAlgebra m) :
    u ∈ LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 1 ↔ u.t = 0 := by
  refine ⟨fun hu ↦ ?_, fun ht ↦ ?_⟩
  · rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    exact Submodule.span_induction (p := fun w _ ↦ w.t = 0) (by rintro _ ⟨a, -, b, -, rfl⟩; rfl)
      rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hu
  · let i0 : Fin m := ⟨0, hm⟩
    let vx : DiamondAlgebra m := ⟨u.x, 0, 0, 0⟩
    let vy : DiamondAlgebra m := ⟨0, u.y, 0, 0⟩
    have hx : ⁅vx, DiamondAlgebra.T m⁆ = vx := by ext k <;> simp [vx, DiamondAlgebra.T_def]
    have hy : ⁅DiamondAlgebra.T m, vy⁆ = vy := by ext k <;> simp [vy, DiamondAlgebra.T_def]
    have hz : u.z • ⁅DiamondAlgebra.X m i0, DiamondAlgebra.Y m i0⁆ = ⟨0, 0, u.z, 0⟩ := by
      simp only [DiamondAlgebra.lie_X_Y, ↓reduceIte]; ext k <;> simp [DiamondAlgebra.Z_def]
    have hu_eq : u = ⁅vx, DiamondAlgebra.T m⁆ + ⁅DiamondAlgebra.T m, vy⁆ +
        u.z • ⁅DiamondAlgebra.X m i0, DiamondAlgebra.Y m i0⁆ := by
      rw [hx, hy, hz]; ext k <;> simp [vx, vy, ht]
    rw [hu_eq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact add_mem (add_mem (LieSubmodule.lie_mem_lie trivial trivial)
      (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Explicit Lie algebra isomorphism `derivedSeries ℝ (DiamondAlgebra m) 1 ≃ₗ⁅ℝ⁆ HeisenbergOdd m`
for `0 < m`. -/
def diamondDerivedEquiv {m : ℕ} (hm : 0 < m) :
    LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 1 ≃ₗ⁅ℝ⁆ HeisenbergOdd m where
  toFun u := ⟨u.1.x, u.1.y, u.1.z⟩
  invFun v := ⟨⟨v.x, v.y, v.z, 0⟩,
    (mem_derivedSeries_one_diamondAlgebra_iff hm ⟨v.x, v.y, v.z, 0⟩).mpr rfl⟩
  left_inv u := by
    have ht := (mem_derivedSeries_one_diamondAlgebra_iff hm u.1).mp u.2; ext k <;> simp [ht]
  right_inv _ := by ext k <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {u v} := by
    have hut := (mem_derivedSeries_one_diamondAlgebra_iff hm u.1).mp u.2
    have hvt := (mem_derivedSeries_one_diamondAlgebra_iff hm v.1).mp v.2
    ext k
    · change (⁅u.1, v.1⁆).x k = 0; simp [hut, hvt]
    · change (⁅u.1, v.1⁆).y k = 0; simp [hut, hvt]
    · rfl

/-- For `0 < m`, `derivedSeries ℝ (DiamondAlgebra m) 1` has real dimension `2 * m + 1`. -/
theorem finrank_derivedSeries_one_diamondAlgebra {m : ℕ} (hm : 0 < m) :
    finrank ℝ (LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 1) = 2 * m + 1 := by
  rw [(diamondDerivedEquiv hm).toLinearEquiv.finrank_eq, finrank_heisenbergOdd]

/-- For `0 < m`, `derivedSeries ℝ (DiamondAlgebra m) 2` is spanned by `Z m`. -/
theorem derivedSeries_two_diamondAlgebra_toSubmodule {m : ℕ} (hm : 0 < m) :
    (LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 2).toSubmodule =
      Submodule.span ℝ {DiamondAlgebra.Z m} := by
  refine le_antisymm ?_ ?_
  · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hut := (mem_derivedSeries_one_diamondAlgebra_iff hm u).mp hu
    have hvt := (mem_derivedSeries_one_diamondAlgebra_iff hm v).mp hv
    exact Submodule.mem_span_singleton.mpr ⟨∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i),
      by ext k <;> simp [hut, hvt, DiamondAlgebra.Z_def]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    let i0 : Fin m := ⟨0, hm⟩
    have hX := (mem_derivedSeries_one_diamondAlgebra_iff hm (DiamondAlgebra.X m i0)).mpr rfl
    have hY := (mem_derivedSeries_one_diamondAlgebra_iff hm (DiamondAlgebra.Y m i0)).mpr rfl
    have hZ : DiamondAlgebra.Z m = ⁅DiamondAlgebra.X m i0, DiamondAlgebra.Y m i0⁆ := by simp
    rw [hZ, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hX hY

/-- For `0 < m`, `derivedSeries ℝ (DiamondAlgebra m) 2` has real dimension `1`. -/
theorem finrank_derivedSeries_two_diamondAlgebra {m : ℕ} (hm : 0 < m) :
    finrank ℝ (LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 2) = 1 := by
  change finrank ℝ (LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 2).toSubmodule = 1
  rw [derivedSeries_two_diamondAlgebra_toSubmodule hm]
  exact finrank_span_singleton (DiamondAlgebra.Z_ne_zero m)

/-- The third derived ideal of `DiamondAlgebra m` vanishes for every `m : ℕ`. -/
theorem derivedSeries_three_diamondAlgebra (m : ℕ) :
    LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 3 = ⊥ := by
  have h1_t : ∀ u ∈ LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 1, u.t = 0 := fun u hu ↦ by
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    exact Submodule.span_induction (p := fun w _ ↦ w.t = 0) (by rintro _ ⟨a, -, b, -, rfl⟩; rfl)
      rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hu
  have h2_xy : ∀ u ∈ LieAlgebra.derivedSeries ℝ (DiamondAlgebra m) 2,
      u.x = 0 ∧ u.y = 0 ∧ u.t = 0 := fun u hu ↦ by
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction (p := fun w _ ↦ w.x = 0 ∧ w.y = 0 ∧ w.t = 0)
      ?_ ⟨rfl, rfl, rfl⟩ ?_ ?_ hu
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨by ext i; simp [h1_t a ha, h1_t b hb], by ext i; simp [h1_t a ha, h1_t b hb], rfl⟩
    · intro a b _ _ ⟨hax, hay, hat⟩ ⟨hbx, hby, hbt⟩
      exact ⟨by simp [hax, hbx], by simp [hay, hby], by simp [hat, hbt]⟩
    · intro c a _ ⟨hax, hay, hat⟩; exact ⟨by simp [hax], by simp [hay], by simp [hat]⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]; intro u hu v hv
  obtain ⟨hux, huy, hut⟩ := h2_xy u hu; obtain ⟨hvx, hvy, hvt⟩ := h2_xy v hv
  ext i <;> simp [hux, huy, hut, hvx, hvy, hvt]

/-- `DiamondAlgebra m` is solvable for every `m : ℕ`. -/
instance instIsSolvableDiamondAlgebra (m : ℕ) : LieAlgebra.IsSolvable (DiamondAlgebra m) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_three_diamondAlgebra m)

/-- For `0 < m`, the center of `DiamondAlgebra m` is spanned by `Z m`. -/
theorem center_diamondAlgebra_toSubmodule {m : ℕ} (hm : 0 < m) :
    (LieAlgebra.center ℝ (DiamondAlgebra m)).toSubmodule =
      Submodule.span ℝ {DiamondAlgebra.Z m} := by
  refine le_antisymm ?_ ?_
  · intro u hu; rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hu
    let i0 : Fin m := ⟨0, hm⟩
    have ht : u.t = 0 := by
      simpa [DiamondAlgebra.X_def] using
        congrArg (fun w : DiamondAlgebra m ↦ w.x i0) (hu (DiamondAlgebra.X m i0))
    have hx : u.x = 0 := by
      ext i; simpa [DiamondAlgebra.T_def, ht] using
        congrArg (fun w : DiamondAlgebra m ↦ w.x i) (hu (DiamondAlgebra.T m))
    have hy : u.y = 0 := by
      ext i; simpa [DiamondAlgebra.T_def, ht] using
        congrArg (fun w : DiamondAlgebra m ↦ w.y i) (hu (DiamondAlgebra.T m))
    exact Submodule.mem_span_singleton.mpr
      ⟨u.z, by ext k <;> simp [hx, hy, ht, DiamondAlgebra.Z_def]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.mem_maxTrivSubmodule]; exact DiamondAlgebra.lie_Z m

/-- For `0 < m`, the center of `DiamondAlgebra m` has real dimension `1`. -/
theorem finrank_center_diamondAlgebra {m : ℕ} (hm : 0 < m) :
    finrank ℝ (LieAlgebra.center ℝ (DiamondAlgebra m)) = 1 := by
  change finrank ℝ (LieAlgebra.center ℝ (DiamondAlgebra m)).toSubmodule = 1
  rw [center_diamondAlgebra_toSubmodule hm]
  exact finrank_span_singleton (DiamondAlgebra.Z_ne_zero m)

theorem toMatrix_kirillovForm_diamondAlgebra_X_Y (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (i j : Fin m) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        (Sum.inl i) (Sum.inr (Sum.inl j)) =
      if i = j then F (DiamondAlgebra.Z m) else 0 := by
  rw [LinearMap.BilinForm.toMatrix_apply, DiamondAlgebra.basis_inl, DiamondAlgebra.basis_inr_inl,
    Dual.kirillovForm_apply, DiamondAlgebra.lie_X_Y]; split_ifs <;> simp
theorem toMatrix_kirillovForm_diamondAlgebra_X_T (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (i : Fin m) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        (Sum.inl i) (Sum.inr (Sum.inr 1)) = F (DiamondAlgebra.X m i) := by
  simp [LinearMap.BilinForm.toMatrix_apply]
theorem toMatrix_kirillovForm_diamondAlgebra_Y_T (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (i : Fin m) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr 1)) = -F (DiamondAlgebra.Y m i) := by
  simp [LinearMap.BilinForm.toMatrix_apply]
theorem toMatrix_kirillovForm_diamondAlgebra_T_X (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (i : Fin m) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        (Sum.inr (Sum.inr 1)) (Sum.inl i) = -F (DiamondAlgebra.X m i) := by
  simp [LinearMap.BilinForm.toMatrix_apply]
theorem toMatrix_kirillovForm_diamondAlgebra_T_Y (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (i : Fin m) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl i)) = F (DiamondAlgebra.Y m i) := by
  simp [LinearMap.BilinForm.toMatrix_apply]
theorem toMatrix_kirillovForm_diamondAlgebra_Z_right (m : ℕ)
    (F : Dual ℝ (DiamondAlgebra m)) (p : Fin m ⊕ Fin m ⊕ Fin 2) :
    LinearMap.BilinForm.toMatrix (DiamondAlgebra.basis m) F.kirillovForm
        p (Sum.inr (Sum.inr 0)) = 0 := by simp [LinearMap.BilinForm.toMatrix_apply]

/-- Exact coadjoint orbit-model dimension for `DiamondAlgebra 1`: `0` if `F` vanishes on
`X`, `Y`, and `Z`, and `2` otherwise. -/
theorem finrank_quotient_lieAnnihilator_diamondAlgebra_one (F : Dual ℝ (DiamondAlgebra 1)) :
    finrank ℝ (DiamondAlgebra 1 ⧸ (TauCeti.lieAnnihilator ℝ (DiamondAlgebra 1) F).toSubmodule) =
      if (∀ i, F (DiamondAlgebra.X 1 i) = 0 ∧ F (DiamondAlgebra.Y 1 i) = 0) ∧
          F (DiamondAlgebra.Z 1) = 0 then 0 else 2 := by
  split_ifs with hF
  · obtain ⟨hXY, hZ⟩ := hF; have hX0 := (hXY 0).1; have hY0 := (hXY 0).2
    have htop : (TauCeti.lieAnnihilator ℝ (DiamondAlgebra 1) F).toSubmodule = ⊤ := by
      rw [← Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hl : ⁅u, v⁆ = (-u.t * v.x 0 + v.t * u.x 0) • DiamondAlgebra.X 1 0 +
          (u.t * v.y 0 - v.t * u.y 0) • DiamondAlgebra.Y 1 0 +
          (u.x 0 * v.y 0 - u.y 0 * v.x 0) • DiamondAlgebra.Z 1 := by
        ext k
        · rw [Fin.eq_zero k]; simp [DiamondAlgebra.X_def, DiamondAlgebra.Y_def,
            DiamondAlgebra.Z_def]
        · rw [Fin.eq_zero k]; simp [DiamondAlgebra.X_def, DiamondAlgebra.Y_def,
            DiamondAlgebra.Z_def]
        · simp [DiamondAlgebra.X_def, DiamondAlgebra.Y_def, DiamondAlgebra.Z_def]
        · simp [DiamondAlgebra.X_def, DiamondAlgebra.Y_def, DiamondAlgebra.Z_def]
      rw [Dual.kirillovForm_apply, hl, map_add, map_add, map_smul, map_smul, map_smul,
        hX0, hY0, hZ]; simp
    have hadd := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℝ (DiamondAlgebra 1))
    rw [htop]; rw [finrank_top, finrank_diamondAlgebra] at hadd; omega
  · set Ksub := (TauCeti.lieAnnihilator ℝ (DiamondAlgebra 1) F).toSubmodule with hKsub
    have heven : Even (finrank ℝ (DiamondAlgebra 1 ⧸ Ksub)) :=
      Dual.even_finrank_quotient_lieAnnihilator F
    have hZ_le : Submodule.span ℝ {DiamondAlgebra.Z 1} ≤ Ksub := by
      rw [Submodule.span_singleton_le_iff_mem, hKsub, ← Dual.ker_kirillovForm, LinearMap.mem_ker]
      exact LinearMap.ext fun _ ↦ by simp
    have hpos_K : 1 ≤ finrank ℝ Ksub :=
      (finrank_span_singleton (DiamondAlgebra.Z_ne_zero 1)).symm.trans_le
        (Submodule.finrank_mono hZ_le)
    have hadd := Submodule.finrank_quotient_add_finrank Ksub
    rw [finrank_diamondAlgebra] at hadd
    have hne_top : Ksub ≠ ⊤ := by
      intro htop; apply hF
      have hall : ∀ u v : DiamondAlgebra 1, F ⁅u, v⁆ = 0 := fun u v ↦ by
        have hu : u ∈ Ksub := by rw [htop]; trivial
        rw [hKsub, ← Dual.ker_kirillovForm, LinearMap.mem_ker] at hu
        simpa [Dual.kirillovForm_apply] using LinearMap.congr_fun hu v
      refine ⟨fun i ↦ ?_, by simpa using hall (DiamondAlgebra.X 1 0) (DiamondAlgebra.Y 1 0)⟩
      rw [Fin.eq_zero i]; exact ⟨by simpa using hall (DiamondAlgebra.X 1 0) (DiamondAlgebra.T 1),
        by simpa using hall (DiamondAlgebra.T 1) (DiamondAlgebra.Y 1 0)⟩
    have hlt_K : finrank ℝ Ksub < 4 := by
      by_contra hge; apply hne_top; apply Submodule.eq_top_of_finrank_eq
      rw [finrank_diamondAlgebra]; omega
    obtain ⟨r, hr⟩ := heven; omega

/-- The coadjoint orbit-model dimension `2` is attained on `DiamondAlgebra 1` by `u ↦ u.z`. -/
theorem exists_dual_rank_two_diamondAlgebra_one :
    ∃ F : Dual ℝ (DiamondAlgebra 1),
      finrank ℝ (DiamondAlgebra 1 ⧸
        (TauCeti.lieAnnihilator ℝ (DiamondAlgebra 1) F).toSubmodule) = 2 := by
  let F : Dual ℝ (DiamondAlgebra 1) := ⟨⟨fun u ↦ u.z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨F, ?_⟩; rw [finrank_quotient_lieAnnihilator_diamondAlgebra_one]
  have hZ : F (DiamondAlgebra.Z 1) = 1 := rfl
  split_ifs with h
  · exfalso; linarith [h.2, hZ]
  · rfl

/-- For `1 < m`, `DiamondAlgebra m` admits dual functionals whose coadjoint orbit models have
dimensions `2` and `2 * m` (so `2 ≠ 2 * m`). -/
theorem exists_dual_ranks_two_and_two_mul_diamondAlgebra {m : ℕ} (hm : 1 < m) :
    ∃ F₁ F₂ : Dual ℝ (DiamondAlgebra m),
      finrank ℝ (DiamondAlgebra m ⧸
        (TauCeti.lieAnnihilator ℝ (DiamondAlgebra m) F₁).toSubmodule) = 2 ∧
      finrank ℝ (DiamondAlgebra m ⧸
        (TauCeti.lieAnnihilator ℝ (DiamondAlgebra m) F₂).toSubmodule) = 2 * m ∧
      2 ≠ 2 * m := by
  let i0 : Fin m := ⟨0, by omega⟩
  let F₁ : Dual ℝ (DiamondAlgebra m) := ⟨⟨fun u ↦ u.x i0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let F₂ : Dual ℝ (DiamondAlgebra m) := ⟨⟨fun u ↦ u.z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨F₁, F₂, ?_, ?_, by omega⟩
  · let proj₁ : DiamondAlgebra m →ₗ[ℝ] (Fin 2 → ℝ) :=
      ⟨⟨fun u ↦ ![u.x i0, u.t], fun _ _ ↦ by ext k; fin_cases k <;> rfl⟩,
        fun _ _ ↦ by ext k; fin_cases k <;> rfl⟩
    have hker₁ : (TauCeti.lieAnnihilator ℝ (DiamondAlgebra m) F₁).toSubmodule =
        LinearMap.ker proj₁ := by
      rw [← Dual.ker_kirillovForm]; ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
      · intro hu
        have hx0 : u.x i0 = 0 := by
          simpa [F₁, DiamondAlgebra.T_def] using LinearMap.congr_fun hu (DiamondAlgebra.T m)
        have ht0 : u.t = 0 := by
          simpa [F₁, DiamondAlgebra.X_def] using LinearMap.congr_fun hu (DiamondAlgebra.X m i0)
        ext k; fin_cases k <;> simp [proj₁, hx0, ht0]
      · intro hp
        have hx0 : u.x i0 = 0 := by simpa [proj₁] using congrFun hp 0
        have ht0 : u.t = 0 := by simpa [proj₁] using congrFun hp 1
        refine LinearMap.ext fun v ↦ ?_; rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
        change -u.t * v.x i0 + v.t * u.x i0 = 0; simp [hx0, ht0]
    have hsurj₁ : Function.Surjective proj₁ := fun w ↦
      ⟨w 0 • DiamondAlgebra.X m i0 + w 1 • DiamondAlgebra.T m, by
        ext k; fin_cases k <;> simp [proj₁, DiamondAlgebra.X_def, DiamondAlgebra.T_def]⟩
    rw [hker₁, (proj₁.quotKerEquivOfSurjective hsurj₁).finrank_eq, Module.finrank_fin_fun]
  · let proj₂ : DiamondAlgebra m →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) :=
      ⟨⟨fun u ↦ (u.x, u.y), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hker₂ : (TauCeti.lieAnnihilator ℝ (DiamondAlgebra m) F₂).toSubmodule =
        LinearMap.ker proj₂ := by
      rw [← Dual.ker_kirillovForm]; ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
      · intro hu
        have hx : u.x = 0 := by
          ext i; have hi := LinearMap.congr_fun hu (DiamondAlgebra.Y m i)
          rw [Dual.kirillovForm_apply, LinearMap.zero_apply] at hi
          change ∑ k : Fin m,
            (u.x k * (DiamondAlgebra.Y m i).y k - u.y k * (DiamondAlgebra.Y m i).x k) = 0 at hi
          rw [Finset.sum_eq_single i] at hi
          · simpa [DiamondAlgebra.Y_def] using hi
          · intro k _ hki; simp [DiamondAlgebra.Y_def, Pi.single_eq_of_ne hki]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        have hy : u.y = 0 := by
          ext i; have hi := LinearMap.congr_fun hu (DiamondAlgebra.X m i)
          rw [Dual.kirillovForm_apply, LinearMap.zero_apply] at hi
          change ∑ k : Fin m,
            (u.x k * (DiamondAlgebra.X m i).y k - u.y k * (DiamondAlgebra.X m i).x k) = 0 at hi
          rw [Finset.sum_eq_single i] at hi
          · simpa [DiamondAlgebra.X_def] using hi
          · intro k _ hki; simp [DiamondAlgebra.X_def, Pi.single_eq_of_ne hki]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        simp [proj₂, hx, hy]
      · intro hp
        have hx : u.x = 0 := congrArg Prod.fst hp; have hy : u.y = 0 := congrArg Prod.snd hp
        refine LinearMap.ext fun v ↦ ?_; rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
        change ∑ k : Fin m, (u.x k * v.y k - u.y k * v.x k) = 0; simp [hx, hy]
    have hsurj₂ : Function.Surjective proj₂ := fun p ↦ ⟨⟨p.1, p.2, 0, 0⟩, rfl⟩
    rw [hker₂, (proj₂.quotKerEquivOfSurjective hsurj₂).finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun]; omega

/-- The four-dimensional rotational Diamond Lie algebra (`G_{4,4,1}`): `[X, Y] = Z`,
`[T, X] = -Y`, `[T, Y] = X`, `[T, Z] = 0`. -/
@[ext]
structure DiamondRot4Algebra where
  /-- Coordinate along `X`. -/
  x : ℝ
  /-- Coordinate along `Y`. -/
  y : ℝ
  /-- Coordinate along central `Z`. -/
  z : ℝ
  /-- Coordinate along rotational acting element `T`. -/
  t : ℝ

namespace DiamondRot4Algebra
instance : Zero DiamondRot4Algebra := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add DiamondRot4Algebra := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z, u.t + v.t⟩⟩
instance : Neg DiamondRot4Algebra := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z, -u.t⟩⟩
instance : Sub DiamondRot4Algebra := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z, u.t - v.t⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S DiamondRot4Algebra :=
  ⟨fun c u ↦ ⟨c • u.x, c • u.y, c • u.z, c • u.t⟩⟩
@[simp, grind =] theorem zero_x : (0 : DiamondRot4Algebra).x = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : DiamondRot4Algebra).y = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : DiamondRot4Algebra).z = 0 := rfl
@[simp, grind =] theorem zero_t : (0 : DiamondRot4Algebra).t = 0 := rfl
@[simp, grind =] theorem add_x (u v : DiamondRot4Algebra) : (u + v).x = u.x + v.x := rfl
@[simp, grind =] theorem add_y (u v : DiamondRot4Algebra) : (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem add_z (u v : DiamondRot4Algebra) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem add_t (u v : DiamondRot4Algebra) : (u + v).t = u.t + v.t := rfl
@[simp, grind =] theorem neg_x (u : DiamondRot4Algebra) : (-u).x = -u.x := rfl
@[simp, grind =] theorem neg_y (u : DiamondRot4Algebra) : (-u).y = -u.y := rfl
@[simp, grind =] theorem neg_z (u : DiamondRot4Algebra) : (-u).z = -u.z := rfl
@[simp, grind =] theorem neg_t (u : DiamondRot4Algebra) : (-u).t = -u.t := rfl
@[simp, grind =] theorem sub_x (u v : DiamondRot4Algebra) : (u - v).x = u.x - v.x := rfl
@[simp, grind =] theorem sub_y (u v : DiamondRot4Algebra) : (u - v).y = u.y - v.y := rfl
@[simp, grind =] theorem sub_z (u v : DiamondRot4Algebra) : (u - v).z = u.z - v.z := rfl
@[simp, grind =] theorem sub_t (u v : DiamondRot4Algebra) : (u - v).t = u.t - v.t := rfl
@[simp, grind =] theorem smul_x {S : Type*} [SMul S ℝ] (c : S) (u : DiamondRot4Algebra) :
    (c • u).x = c • u.x := rfl
@[simp, grind =] theorem smul_y {S : Type*} [SMul S ℝ] (c : S) (u : DiamondRot4Algebra) :
    (c • u).y = c • u.y := rfl
@[simp, grind =] theorem smul_z {S : Type*} [SMul S ℝ] (c : S) (u : DiamondRot4Algebra) :
    (c • u).z = c • u.z := rfl
@[simp, grind =] theorem smul_t {S : Type*} [SMul S ℝ] (c : S) (u : DiamondRot4Algebra) :
    (c • u).t = c • u.t := rfl
instance instAddCommGroup : AddCommGroup DiamondRot4Algebra :=
  Function.Injective.addCommGroup (fun u : DiamondRot4Algebra ↦ ((u.x, u.y), (u.z, u.t)))
    (fun u v h ↦ by cases u; cases v; obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ DiamondRot4Algebra where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp
instance instBracket : Bracket DiamondRot4Algebra DiamondRot4Algebra where
  bracket u v := ⟨u.t * v.y - v.t * u.y, -u.t * v.x + v.t * u.x, u.x * v.y - u.y * v.x, 0⟩
@[simp, grind =] theorem lie_x (u v : DiamondRot4Algebra) :
    ⁅u, v⁆.x = u.t * v.y - v.t * u.y := rfl
@[simp, grind =] theorem lie_y (u v : DiamondRot4Algebra) :
    ⁅u, v⁆.y = -u.t * v.x + v.t * u.x := rfl
@[simp, grind =] theorem lie_z (u v : DiamondRot4Algebra) :
    ⁅u, v⁆.z = u.x * v.y - u.y * v.x := rfl
@[simp, grind =] theorem lie_t (u v : DiamondRot4Algebra) : ⁅u, v⁆.t = 0 := rfl
instance instLieRing : LieRing DiamondRot4Algebra where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext <;> simp <;> ring
instance instLieAlgebra : LieAlgebra ℝ DiamondRot4Algebra where
  lie_smul _ _ _ := by ext <;> simp <;> ring
/-- Generator `X` of `DiamondRot4Algebra`. -/
def X : DiamondRot4Algebra := ⟨1, 0, 0, 0⟩
/-- Generator `Y` of `DiamondRot4Algebra`. -/
def Y : DiamondRot4Algebra := ⟨0, 1, 0, 0⟩
/-- Central generator `Z` of `DiamondRot4Algebra`. -/
def Z : DiamondRot4Algebra := ⟨0, 0, 1, 0⟩
/-- Rotational generator `T` of `DiamondRot4Algebra`. -/
def T : DiamondRot4Algebra := ⟨0, 0, 0, 1⟩
theorem X_def : X = ⟨1, 0, 0, 0⟩ := rfl
theorem Y_def : Y = ⟨0, 1, 0, 0⟩ := rfl
theorem Z_def : Z = ⟨0, 0, 1, 0⟩ := rfl
theorem T_def : T = ⟨0, 0, 0, 1⟩ := rfl
theorem Z_ne_zero : Z ≠ 0 := fun h ↦ by simpa [Z_def] using congrArg DiamondRot4Algebra.z h

@[simp, grind =] theorem lie_X_Y : ⁅X, Y⁆ = Z := by ext <;> simp [X_def, Y_def, Z_def]
@[simp, grind =] theorem lie_T_X : ⁅T, X⁆ = -Y := by ext <;> simp [T_def, X_def, Y_def]
@[simp, grind =] theorem lie_T_Y : ⁅T, Y⁆ = X := by ext <;> simp [T_def, X_def, Y_def]
@[simp, grind =] theorem lie_Z (u : DiamondRot4Algebra) : ⁅u, Z⁆ = 0 := by ext <;> simp [Z_def]
@[simp, grind =] theorem Z_lie (u : DiamondRot4Algebra) : ⁅Z, u⁆ = 0 := by ext <;> simp [Z_def]

/-- Coordinate linear equivalence `DiamondRot4Algebra ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : DiamondRot4Algebra ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![u.x, u.y, u.z, u.t]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp] theorem equivFun_symm_apply (v : Fin 4 → ℝ) :
    equivFun.symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- Standard `ℝ`-basis `(X, Y, Z, T)` of `DiamondRot4Algebra`. -/
noncomputable def basis : Basis (Fin 4) ℝ DiamondRot4Algebra := Basis.ofEquivFun equivFun

instance instFiniteDimensional : FiniteDimensional ℝ DiamondRot4Algebra :=
  Module.Finite.equiv equivFun.symm

end DiamondRot4Algebra

/-- `DiamondRot4Algebra` has real dimension `4`. -/
@[simp] theorem finrank_diamondRot4Algebra : finrank ℝ DiamondRot4Algebra = 4 := by
  rw [finrank_eq_card_basis DiamondRot4Algebra.basis, Fintype.card_fin]

/-- `u ∈ derivedSeries ℝ DiamondRot4Algebra 1` if and only if `u.t = 0`. -/
theorem mem_derivedSeries_one_diamondRot4Algebra_iff (u : DiamondRot4Algebra) :
    u ∈ LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 1 ↔ u.t = 0 := by
  refine ⟨fun hu ↦ ?_, fun ht ↦ ?_⟩
  · rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    exact Submodule.span_induction (p := fun w _ ↦ w.t = 0) (by rintro _ ⟨a, -, b, -, rfl⟩; rfl)
      rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hu
  · have hu_eq : u = u.x • ⁅DiamondRot4Algebra.T, DiamondRot4Algebra.Y⁆ +
        (-u.y) • ⁅DiamondRot4Algebra.T, DiamondRot4Algebra.X⁆ +
        u.z • ⁅DiamondRot4Algebra.X, DiamondRot4Algebra.Y⁆ := by
      rw [DiamondRot4Algebra.lie_T_Y, DiamondRot4Algebra.lie_T_X, DiamondRot4Algebra.lie_X_Y]
      ext <;> simp [DiamondRot4Algebra.X_def, DiamondRot4Algebra.Y_def, DiamondRot4Algebra.Z_def,
        ht]
    rw [hu_eq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Explicit Lie algebra isomorphism between `derivedSeries ℝ DiamondRot4Algebra 1` and
`HeisenbergOdd 1`. -/
def diamondRot4DerivedEquiv :
    LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 1 ≃ₗ⁅ℝ⁆ HeisenbergOdd 1 where
  toFun u := ⟨fun _ ↦ u.1.x, fun _ ↦ u.1.y, u.1.z⟩
  invFun v := ⟨⟨v.x 0, v.y 0, v.z, 0⟩,
    (mem_derivedSeries_one_diamondRot4Algebra_iff ⟨v.x 0, v.y 0, v.z, 0⟩).mpr rfl⟩
  left_inv u := by
    have ht := (mem_derivedSeries_one_diamondRot4Algebra_iff u.1).mp u.2; ext <;> simp [ht]
  right_inv v := by
    ext k
    · rw [Fin.eq_zero k]
    · rw [Fin.eq_zero k]
    · rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {u v} := by
    have hut := (mem_derivedSeries_one_diamondRot4Algebra_iff u.1).mp u.2
    have hvt := (mem_derivedSeries_one_diamondRot4Algebra_iff v.1).mp v.2
    ext k
    · change (⁅u.1, v.1⁆).x = 0; simp [hut, hvt]
    · change (⁅u.1, v.1⁆).y = 0; simp [hut, hvt]
    · simp

/-- The third derived ideal of `DiamondRot4Algebra` vanishes. -/
theorem derivedSeries_three_diamondRot4Algebra :
    LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 3 = ⊥ := by
  have h2_xy : ∀ u ∈ LieAlgebra.derivedSeries ℝ DiamondRot4Algebra 2,
      u.x = 0 ∧ u.y = 0 ∧ u.t = 0 := fun u hu ↦ by
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction (p := fun w _ ↦ w.x = 0 ∧ w.y = 0 ∧ w.t = 0)
      ?_ ⟨rfl, rfl, rfl⟩ ?_ ?_ hu
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have hat := (mem_derivedSeries_one_diamondRot4Algebra_iff a).mp ha
      have hbt := (mem_derivedSeries_one_diamondRot4Algebra_iff b).mp hb
      exact ⟨by simp [hat, hbt], by simp [hat, hbt], rfl⟩
    · intro a b _ _ ⟨hax, hay, hat⟩ ⟨hbx, hby, hbt⟩
      exact ⟨by simp [hax, hbx], by simp [hay, hby], by simp [hat, hbt]⟩
    · intro c a _ ⟨hax, hay, hat⟩; exact ⟨by simp [hax], by simp [hay], by simp [hat]⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]; intro u hu v hv
  obtain ⟨hux, huy, hut⟩ := h2_xy u hu; obtain ⟨hvx, hvy, hvt⟩ := h2_xy v hv
  ext <;> simp [hux, huy, hut, hvx, hvy, hvt]

/-- `DiamondRot4Algebra` is solvable. -/
instance instIsSolvableDiamondRot4Algebra : LieAlgebra.IsSolvable DiamondRot4Algebra :=
  LieAlgebra.IsSolvable.mk (R := ℝ) derivedSeries_three_diamondRot4Algebra

/-- The center of `DiamondRot4Algebra` is spanned by `Z`. -/
theorem center_diamondRot4Algebra_toSubmodule :
    (LieAlgebra.center ℝ DiamondRot4Algebra).toSubmodule =
      Submodule.span ℝ {DiamondRot4Algebra.Z} := by
  refine le_antisymm ?_ ?_
  · intro u hu; rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hu
    have ht : u.t = 0 := by
      simpa [DiamondRot4Algebra.X_def] using
        congrArg DiamondRot4Algebra.y (hu DiamondRot4Algebra.X)
    have hy : u.y = 0 := by
      simpa [DiamondRot4Algebra.T_def, ht] using
        congrArg DiamondRot4Algebra.x (hu DiamondRot4Algebra.T)
    have hx : u.x = 0 := by
      simpa [DiamondRot4Algebra.T_def, ht] using
        congrArg DiamondRot4Algebra.y (hu DiamondRot4Algebra.T)
    exact Submodule.mem_span_singleton.mpr
      ⟨u.z, by ext <;> simp [hx, hy, ht, DiamondRot4Algebra.Z_def]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.mem_maxTrivSubmodule]; exact DiamondRot4Algebra.lie_Z

/-- Exact coadjoint orbit-model dimension for `DiamondRot4Algebra`: `0` when `F` vanishes on
`X`, `Y`, and `Z`, and `2` otherwise. -/
theorem finrank_quotient_lieAnnihilator_diamondRot4Algebra (F : Dual ℝ DiamondRot4Algebra) :
    finrank ℝ (DiamondRot4Algebra ⧸
      (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule) =
      if F DiamondRot4Algebra.X = 0 ∧ F DiamondRot4Algebra.Y = 0 ∧
          F DiamondRot4Algebra.Z = 0 then 0 else 2 := by
  split_ifs with hF
  · obtain ⟨hX, hY, hZ⟩ := hF
    have htop : (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule = ⊤ := by
      rw [← Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hl : ⁅u, v⁆ = (u.t * v.y - v.t * u.y) • DiamondRot4Algebra.X +
          (-u.t * v.x + v.t * u.x) • DiamondRot4Algebra.Y +
          (u.x * v.y - u.y * v.x) • DiamondRot4Algebra.Z := by
        ext <;> simp [DiamondRot4Algebra.X_def, DiamondRot4Algebra.Y_def, DiamondRot4Algebra.Z_def]
      rw [Dual.kirillovForm_apply, hl, map_add, map_add, map_smul, map_smul, map_smul,
        hX, hY, hZ]; simp
    have hadd := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℝ DiamondRot4Algebra)
    rw [htop]; rw [finrank_top, finrank_diamondRot4Algebra] at hadd; omega
  · set Ksub := (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule with hKsub
    have heven : Even (finrank ℝ (DiamondRot4Algebra ⧸ Ksub)) :=
      Dual.even_finrank_quotient_lieAnnihilator F
    have hZ_le : Submodule.span ℝ {DiamondRot4Algebra.Z} ≤ Ksub := by
      rw [Submodule.span_singleton_le_iff_mem, hKsub, ← Dual.ker_kirillovForm, LinearMap.mem_ker]
      exact LinearMap.ext fun _ ↦ by simp
    have hpos_K : 1 ≤ finrank ℝ Ksub :=
      (finrank_span_singleton DiamondRot4Algebra.Z_ne_zero).symm.trans_le
        (Submodule.finrank_mono hZ_le)
    have hadd := Submodule.finrank_quotient_add_finrank Ksub
    rw [finrank_diamondRot4Algebra] at hadd
    have hne_top : Ksub ≠ ⊤ := by
      intro htop; apply hF
      have hall : ∀ u v : DiamondRot4Algebra, F ⁅u, v⁆ = 0 := fun u v ↦ by
        have hu : u ∈ Ksub := by rw [htop]; trivial
        rw [hKsub, ← Dual.ker_kirillovForm, LinearMap.mem_ker] at hu
        simpa [Dual.kirillovForm_apply] using LinearMap.congr_fun hu v
      exact ⟨by simpa using hall DiamondRot4Algebra.T DiamondRot4Algebra.Y,
        by simpa using hall DiamondRot4Algebra.T DiamondRot4Algebra.X,
        by simpa using hall DiamondRot4Algebra.X DiamondRot4Algebra.Y⟩
    have hlt_K : finrank ℝ Ksub < 4 := by
      by_contra hge; apply hne_top; apply Submodule.eq_top_of_finrank_eq
      rw [finrank_diamondRot4Algebra]; omega
    obtain ⟨r, hr⟩ := heven; omega

/-- Every coadjoint orbit model of `DiamondRot4Algebra` has dimension `0` or `2`, and `2` is
attained. -/
theorem mem_pair_and_attains_two_diamondRot4Algebra :
    (∀ F : Dual ℝ DiamondRot4Algebra,
      finrank ℝ (DiamondRot4Algebra ⧸
        (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule) = 0 ∨
      finrank ℝ (DiamondRot4Algebra ⧸
        (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule) = 2) ∧
    ∃ F : Dual ℝ DiamondRot4Algebra,
      finrank ℝ (DiamondRot4Algebra ⧸
        (TauCeti.lieAnnihilator ℝ DiamondRot4Algebra F).toSubmodule) = 2 := by
  refine ⟨fun F ↦ ?_, ?_⟩
  · rw [finrank_quotient_lieAnnihilator_diamondRot4Algebra]; split_ifs <;> simp
  · let F : Dual ℝ DiamondRot4Algebra := ⟨⟨fun u ↦ u.z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine ⟨F, ?_⟩; rw [finrank_quotient_lieAnnihilator_diamondRot4Algebra]
    have hZ : F DiamondRot4Algebra.Z = 1 := rfl
    split_ifs with h
    · exfalso; linarith [h.2.2, hZ]
    · rfl

/-- `DiamondRot4Algebra` and `DiamondAlgebra 1` are non-isomorphic over `ℝ`: in `DiamondAlgebra 1`
there exist `w` and `v` with `⁅w, v⁆ = v ≠ 0` (`w = -T`, `v = X`), whereas in `DiamondRot4Algebra`
every eigenvalue equation `⁅w, v⁆ = v` forces `v = 0`. -/
theorem isEmpty_diamondRot4_lieEquiv_diamondOne :
    IsEmpty (DiamondRot4Algebra ≃ₗ⁅ℝ⁆ DiamondAlgebra 1) := by
  refine ⟨fun e ↦ ?_⟩
  let w := e.symm (-DiamondAlgebra.T 1)
  let v := e.symm (DiamondAlgebra.X 1 0)
  have hbr : ⁅w, v⁆ = v := by
    dsimp only [w, v]; rw [← e.symm.map_lie, neg_lie, DiamondAlgebra.lie_T_X, neg_neg]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hX0 : DiamondAlgebra.X 1 0 = 0 := by simpa [v] using congrArg e hv0
    simpa [DiamondAlgebra.X_def] using congrArg (fun u : DiamondAlgebra 1 ↦ u.x 0) hX0
  have hvt : v.t = 0 := by simpa using (congrArg DiamondRot4Algebra.t hbr).symm
  have hvx : w.t * v.y = v.x := by simpa [hvt] using congrArg DiamondRot4Algebra.x hbr
  have hvy : -w.t * v.x = v.y := by simpa [hvt] using congrArg DiamondRot4Algebra.y hbr
  have hxy0 : v.x = 0 ∧ v.y = 0 := by
    have hsq : v.x ^ 2 + v.y ^ 2 + (w.t * v.x) ^ 2 + (w.t * v.y) ^ 2 = 0 := by nlinarith [hvx, hvy]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg (w.t * v.x),
      sq_nonneg (w.t * v.y), hsq]
  have hvz : v.z = 0 := by
    simpa [hxy0.1, hxy0.2] using (congrArg DiamondRot4Algebra.z hbr).symm
  apply hv_ne; ext <;> simp [hxy0.1, hxy0.2, hvz, hvt]

end Papers.arxiv_1504_04431
