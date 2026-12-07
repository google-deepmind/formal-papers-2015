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
public import Papers.arxiv_1504_04431.DerivedDimOne
public import Papers.arxiv_1504_04431.LowDimCodimOne
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Arnal--Cahen--Ludwig Orbit-Dimension-Two Classification

This module formalizes under standard Lean axioms Section 3.3 (Proposition 3.5 and Remark 3.6)
of `arXiv:1504.04431`:

1. **`ACLFiveStepTwo` (Proposition 3.5(iii))**: the `5`-dimensional solvable step-`3` nilpotent
   Lie algebra on `(X₁, X₂, X₃, Y₁, Y₂)` with brackets `[X₁, X₂] = X₃`, `[X₁, X₃] = Y₁`,
   `[X₂, X₃] = Y₂`, proved to be an `MD`-algebra with `maxCoadjointOrbitDim = 2`.
2. **`ACLSixSo3Semidirect` (Proposition 3.5(iv))**: the `6`-dimensional step-`2` nilpotent Lie
   algebra on `(X₁, X₂, X₃, Y₁, Y₂, Y₃)` with `[X₁, X₂] = Y₃`, `[X₂, X₃] = Y₁`,
   `[X₃, X₁] = Y₂`, proved to be an `MD`-algebra with `maxCoadjointOrbitDim = 2`.
3. **The list `InACLOrbitDimTwoList` and inclusions (Proposition 3.5 & Remark 3.6)**:
   * `coadjointOrbitDim_le_two_of_inACLOrbitDimTwoList`: every algebra in
     `InACLOrbitDimTwoList` is finite-dimensional, solvable, and has coadjoint orbits of
     dimension `0` or `2`.
   * `affR_in_acl_class_one`, `affR_prod_abelian_in_acl_class_one`,
     `heisenbergOdd_one_in_acl_class_one`, `heisenbergOdd_one_prod_abelian_in_acl_class_one`:
     both `aff(ℝ) ⊕ ℝ^k` (`A = !![1]`) and `h_3 ⊕ ℝ^k` (`A = !![0, 1; 0, 0]`) belong to
     family (i) `CodimOneAbelianMD A × AbelianLie k` when general `A ∈ End(a)` are allowed.
   * `inACLOrbitDimTwoList_of_isMDnmAlgebra_four_one`,
     `inACLOrbitDimTwoList_of_isMDnmAlgebra_five_one_ne_heisenbergOdd_two`,
     `inACLOrbitDimTwoList_of_isMDnmAlgebra_four_three`,
     `inACLOrbitDimTwoList_of_isMDnmAlgebra_five_four`: all `MD(4, 1)`, `MD(5, 1)` (except `h_5`),
     `MD(4, 3)`, and `MD(5, 4)` algebras belong to `InACLOrbitDimTwoList`.
   * `isEmpty_heisenbergOdd_one_prod_lieEquiv_codimOneAbelianMD_of_isUnit`: when `A` in
     family (i) is restricted to invertible matrices (`IsUnit A`), `h_3 ⊕ ℝ^k` cannot occur.

## Main declarations

* `Papers.arxiv_1504_04431.ACLFiveStepTwo`, `Papers.arxiv_1504_04431.ACLSixSo3Semidirect`,
  `Papers.arxiv_1504_04431.InACLOrbitDimTwoList`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_le_two_of_inACLOrbitDimTwoList`,
  `Papers.arxiv_1504_04431.affR_in_acl_class_one`,
  `Papers.arxiv_1504_04431.heisenbergOdd_one_in_acl_class_one`,
  `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_of_isMDnmAlgebra_four_one`,
  `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_of_isMDnmAlgebra_five_one_ne_heisenbergOdd_two`,
  `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_of_isMDnmAlgebra_four_three`,
  `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_of_isMDnmAlgebra_five_four`,
  `Papers.arxiv_1504_04431.isEmpty_heisenbergOdd_one_prod_lieEquiv_codimOneAbelianMD_of_isUnit`.

## Source correspondence

* `main.tex` §3.3 (Proposition 3.5, Remark 3.6).

## Formalization notes

* In `arXiv:1504.04431v2`, §3.3 Remark 3.6(ii) (`main.tex` lines 470--472) asserts that
  $\mathrm{aff}(\mathbb{R})$, $\mathfrak{h}_3$, $\mathfrak{h}_3 \oplus \mathbb{R}$,
  $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^2$, and $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^3$
  are not included in the list of Proposition 3.5. In fact, all five belong to family (i)
  $\mathbb{R} \cdot T \oplus \mathfrak{a}$ up to a direct central factor: `AffineLine ℝ` is
  `CodimOneAbelianMD !![1]` (`affR_in_acl_class_one`) and `HeisenbergOdd 1` is
  `CodimOneAbelianMD !![0, 1; 0, 0]` (`heisenbergOdd_one_in_acl_class_one`, with singular
  `ad_T ∈ End(ℝ²)`, though not achievable with `IsUnit A`).
-/

@[expose] public section

open scoped Matrix
open TauCeti.LieAlgebra (AffineLine)

namespace Papers.arxiv_1504_04431

/-- The `5`-dimensional solvable step-`3` nilpotent real Lie algebra on basis `(X₁, X₂, X₃, Y₁,
Y₂)` with brackets `[X₁, X₂] = X₃`, `[X₁, X₃] = Y₁`, `[X₂, X₃] = Y₂`. -/
@[ext]
structure ACLFiveStepTwo where
  /-- Coordinate along `X₁`. -/
  x₁ : ℝ
  /-- Coordinate along `X₂`. -/
  x₂ : ℝ
  /-- Coordinate along `X₃`. -/
  x₃ : ℝ
  /-- Coordinate along central `Y₁`. -/
  y₁ : ℝ
  /-- Coordinate along central `Y₂`. -/
  y₂ : ℝ

namespace ACLFiveStepTwo

instance : Zero ACLFiveStepTwo := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add ACLFiveStepTwo :=
  ⟨fun u v ↦ ⟨u.x₁ + v.x₁, u.x₂ + v.x₂, u.x₃ + v.x₃, u.y₁ + v.y₁, u.y₂ + v.y₂⟩⟩
instance : Neg ACLFiveStepTwo := ⟨fun u ↦ ⟨-u.x₁, -u.x₂, -u.x₃, -u.y₁, -u.y₂⟩⟩
instance : Sub ACLFiveStepTwo :=
  ⟨fun u v ↦ ⟨u.x₁ - v.x₁, u.x₂ - v.x₂, u.x₃ - v.x₃, u.y₁ - v.y₁, u.y₂ - v.y₂⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S ACLFiveStepTwo :=
  ⟨fun c u ↦ ⟨c • u.x₁, c • u.x₂, c • u.x₃, c • u.y₁, c • u.y₂⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : ACLFiveStepTwo).x₁ = 0 := rfl
@[simp, grind =] theorem zero_x₂ : (0 : ACLFiveStepTwo).x₂ = 0 := rfl
@[simp, grind =] theorem zero_x₃ : (0 : ACLFiveStepTwo).x₃ = 0 := rfl
@[simp, grind =] theorem zero_y₁ : (0 : ACLFiveStepTwo).y₁ = 0 := rfl
@[simp, grind =] theorem zero_y₂ : (0 : ACLFiveStepTwo).y₂ = 0 := rfl
@[simp, grind =] theorem add_x₁ (u v : ACLFiveStepTwo) : (u + v).x₁ = u.x₁ + v.x₁ := rfl
@[simp, grind =] theorem add_x₂ (u v : ACLFiveStepTwo) : (u + v).x₂ = u.x₂ + v.x₂ := rfl
@[simp, grind =] theorem add_x₃ (u v : ACLFiveStepTwo) : (u + v).x₃ = u.x₃ + v.x₃ := rfl
@[simp, grind =] theorem add_y₁ (u v : ACLFiveStepTwo) : (u + v).y₁ = u.y₁ + v.y₁ := rfl
@[simp, grind =] theorem add_y₂ (u v : ACLFiveStepTwo) : (u + v).y₂ = u.y₂ + v.y₂ := rfl
@[simp, grind =] theorem neg_x₁ (u : ACLFiveStepTwo) : (-u).x₁ = -u.x₁ := rfl
@[simp, grind =] theorem neg_x₂ (u : ACLFiveStepTwo) : (-u).x₂ = -u.x₂ := rfl
@[simp, grind =] theorem neg_x₃ (u : ACLFiveStepTwo) : (-u).x₃ = -u.x₃ := rfl
@[simp, grind =] theorem neg_y₁ (u : ACLFiveStepTwo) : (-u).y₁ = -u.y₁ := rfl
@[simp, grind =] theorem neg_y₂ (u : ACLFiveStepTwo) : (-u).y₂ = -u.y₂ := rfl
@[simp, grind =] theorem sub_x₁ (u v : ACLFiveStepTwo) : (u - v).x₁ = u.x₁ - v.x₁ := rfl
@[simp, grind =] theorem sub_x₂ (u v : ACLFiveStepTwo) : (u - v).x₂ = u.x₂ - v.x₂ := rfl
@[simp, grind =] theorem sub_x₃ (u v : ACLFiveStepTwo) : (u - v).x₃ = u.x₃ - v.x₃ := rfl
@[simp, grind =] theorem sub_y₁ (u v : ACLFiveStepTwo) : (u - v).y₁ = u.y₁ - v.y₁ := rfl
@[simp, grind =] theorem sub_y₂ (u v : ACLFiveStepTwo) : (u - v).y₂ = u.y₂ - v.y₂ := rfl
@[simp, grind =] theorem smul_x₁ {S : Type*} [SMul S ℝ] (c : S) (u : ACLFiveStepTwo) :
    (c • u).x₁ = c • u.x₁ := rfl
@[simp, grind =] theorem smul_x₂ {S : Type*} [SMul S ℝ] (c : S) (u : ACLFiveStepTwo) :
    (c • u).x₂ = c • u.x₂ := rfl
@[simp, grind =] theorem smul_x₃ {S : Type*} [SMul S ℝ] (c : S) (u : ACLFiveStepTwo) :
    (c • u).x₃ = c • u.x₃ := rfl
@[simp, grind =] theorem smul_y₁ {S : Type*} [SMul S ℝ] (c : S) (u : ACLFiveStepTwo) :
    (c • u).y₁ = c • u.y₁ := rfl
@[simp, grind =] theorem smul_y₂ {S : Type*} [SMul S ℝ] (c : S) (u : ACLFiveStepTwo) :
    (c • u).y₂ = c • u.y₂ := rfl

instance instAddCommGroup : AddCommGroup ACLFiveStepTwo :=
  Function.Injective.addCommGroup
    (fun u : ACLFiveStepTwo ↦ ((u.x₁, u.x₂), (u.x₃, u.y₁, u.y₂)))
    (fun u v h ↦ by
      cases u; cases v
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ ACLFiveStepTwo where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket ACLFiveStepTwo ACLFiveStepTwo where
  bracket u v :=
    ⟨0, 0, u.x₁ * v.x₂ - u.x₂ * v.x₁, u.x₁ * v.x₃ - u.x₃ * v.x₁, u.x₂ * v.x₃ - u.x₃ * v.x₂⟩

@[simp, grind =] theorem lie_x₁ (u v : ACLFiveStepTwo) : ⁅u, v⁆.x₁ = 0 := rfl
@[simp, grind =] theorem lie_x₂ (u v : ACLFiveStepTwo) : ⁅u, v⁆.x₂ = 0 := rfl
@[simp, grind =] theorem lie_x₃ (u v : ACLFiveStepTwo) :
    ⁅u, v⁆.x₃ = u.x₁ * v.x₂ - u.x₂ * v.x₁ := rfl
@[simp, grind =] theorem lie_y₁ (u v : ACLFiveStepTwo) :
    ⁅u, v⁆.y₁ = u.x₁ * v.x₃ - u.x₃ * v.x₁ := rfl
@[simp, grind =] theorem lie_y₂ (u v : ACLFiveStepTwo) :
    ⁅u, v⁆.y₂ = u.x₂ * v.x₃ - u.x₃ * v.x₂ := rfl

instance instLieRing : LieRing ACLFiveStepTwo where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance instLieAlgebra : LieAlgebra ℝ ACLFiveStepTwo where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Coordinate linear equivalence `ACLFiveStepTwo ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def equivFun : ACLFiveStepTwo ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun u := ![u.x₁, u.x₂, u.x₃, u.y₁, u.y₂]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Standard basis `(X₁, X₂, X₃, Y₁, Y₂)` of `ACLFiveStepTwo`. -/
noncomputable def basis : Module.Basis (Fin 5) ℝ ACLFiveStepTwo :=
  Module.Basis.ofEquivFun equivFun

instance instFiniteDimensional : FiniteDimensional ℝ ACLFiveStepTwo :=
  Module.Finite.equiv equivFun.symm

/-- Generator `X₁` of `ACLFiveStepTwo`. -/
def X₁ : ACLFiveStepTwo := ⟨1, 0, 0, 0, 0⟩
/-- Generator `X₂` of `ACLFiveStepTwo`. -/
def X₂ : ACLFiveStepTwo := ⟨0, 1, 0, 0, 0⟩
/-- Generator `X₃` of `ACLFiveStepTwo`. -/
def X₃ : ACLFiveStepTwo := ⟨0, 0, 1, 0, 0⟩
/-- Central generator `Y₁` of `ACLFiveStepTwo`. -/
def Y₁ : ACLFiveStepTwo := ⟨0, 0, 0, 1, 0⟩
/-- Central generator `Y₂` of `ACLFiveStepTwo`. -/
def Y₂ : ACLFiveStepTwo := ⟨0, 0, 0, 0, 1⟩

@[simp, grind =] theorem lie_X₁_X₂ : ⁅X₁, X₂⁆ = X₃ := by ext <;> simp [X₁, X₂, X₃]
@[simp, grind =] theorem lie_X₁_X₃ : ⁅X₁, X₃⁆ = Y₁ := by ext <;> simp [X₁, X₃, Y₁]
@[simp, grind =] theorem lie_X₂_X₃ : ⁅X₂, X₃⁆ = Y₂ := by ext <;> simp [X₂, X₃, Y₂]

end ACLFiveStepTwo

/-- `ACLFiveStepTwo` has real dimension `5`. -/
theorem finrank_aclFiveStepTwo : Module.finrank ℝ ACLFiveStepTwo = 5 := by
  rw [Module.finrank_eq_card_basis ACLFiveStepTwo.basis, Fintype.card_fin]

/-- `ACLFiveStepTwo` is solvable (`derivedSeries ℝ ACLFiveStepTwo 2 = ⊥`). -/
instance instIsSolvableACLFiveStepTwo : LieAlgebra.IsSolvable ACLFiveStepTwo := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  have h1 : ∀ w : ACLFiveStepTwo, w ∈ LieAlgebra.derivedSeries ℝ ACLFiveStepTwo 1 →
      w.x₁ = 0 ∧ w.x₂ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ ACLFiveStepTwo 1 :
        Submodule ℝ ACLFiveStepTwo) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.x₁ = 0 ∧ z.x₂ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw'
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := h1 u hu
  obtain ⟨hv1, hv2⟩ := h1 v hv
  ext <;> simp [hu1, hu2, hv1, hv2]

/-- Every coadjoint orbit on `ACLFiveStepTwo` has dimension `0` or `2`. -/
theorem coadjointOrbitDim_aclFiveStepTwo (F : Module.Dual ℝ ACLFiveStepTwo) :
    coadjointOrbitDim ACLFiveStepTwo F = 0 ∨ coadjointOrbitDim ACLFiveStepTwo F = 2 := by
  let S : Submodule ℝ ACLFiveStepTwo := LinearMap.ker
    ({ toFun := fun u ↦ (F ⁅u, ACLFiveStepTwo.X₁⁆, F ⁅u, ACLFiveStepTwo.X₂⁆,
        F ⁅u, ACLFiveStepTwo.X₃⁆)
       map_add' := fun _ _ ↦ by simp [add_lie]
       map_smul' := fun _ _ ↦ by simp [smul_lie] } :
      ACLFiveStepTwo →ₗ[ℝ] ℝ × ℝ × ℝ)
  have hker_eq : (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F).toSubmodule = S := by
    rw [← Module.Dual.ker_kirillovForm]
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
    · intro hu; ext
      · simpa using LinearMap.congr_fun hu ACLFiveStepTwo.X₁
      · simpa using LinearMap.congr_fun hu ACLFiveStepTwo.X₂
      · simpa using LinearMap.congr_fun hu ACLFiveStepTwo.X₃
    · intro hu; refine LinearMap.ext fun v ↦ ?_
      have hv_eq : v = v.x₁ • ACLFiveStepTwo.X₁ + v.x₂ • ACLFiveStepTwo.X₂ +
          v.x₃ • ACLFiveStepTwo.X₃ + v.y₁ • ACLFiveStepTwo.Y₁ +
          v.y₂ • ACLFiveStepTwo.Y₂ := by
        ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃,
          ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂]
      have hY₁ : ⁅u, ACLFiveStepTwo.Y₁⁆ = 0 := by ext <;> simp [ACLFiveStepTwo.Y₁]
      have hY₂ : ⁅u, ACLFiveStepTwo.Y₂⁆ = 0 := by ext <;> simp [ACLFiveStepTwo.Y₂]
      have h1 : F ⁅u, ACLFiveStepTwo.X₁⁆ = 0 := congrArg Prod.fst hu
      have h2 : F ⁅u, ACLFiveStepTwo.X₂⁆ = 0 := congrArg (fun p ↦ p.2.1) hu
      have h3 : F ⁅u, ACLFiveStepTwo.X₃⁆ = 0 := congrArg (fun p ↦ p.2.2) hu
      rw [Module.Dual.kirillovForm_apply, hv_eq, lie_add, lie_add, lie_add, lie_add,
        lie_smul, lie_smul, lie_smul, lie_smul, lie_smul, hY₁, hY₂, smul_zero, smul_zero,
        add_zero, add_zero, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
      simp
  let a := F ACLFiveStepTwo.X₃
  let b := F ACLFiveStepTwo.Y₁
  let c := F ACLFiveStepTwo.Y₂
  have hY_le : Submodule.span ℝ {ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} ≤ S := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hY1 : ∀ z : ACLFiveStepTwo, ⁅ACLFiveStepTwo.Y₁, z⁆ = 0 := fun z ↦ by
        ext <;> simp [ACLFiveStepTwo.Y₁]
      ext <;> simp [hY1]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hY2 : ∀ z : ACLFiveStepTwo, ⁅ACLFiveStepTwo.Y₂, z⁆ = 0 := fun z ↦ by
        ext <;> simp [ACLFiveStepTwo.Y₂]
      ext <;> simp [hY2]
  have hY_li : LinearIndependent ℝ ![ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂] := by
    rw [LinearIndependent.pair_iff]; intro r s hrs
    have hr := congrArg ACLFiveStepTwo.y₁ hrs
    have hs := congrArg ACLFiveStepTwo.y₂ hrs
    simp only [ACLFiveStepTwo.add_y₁, ACLFiveStepTwo.add_y₂, ACLFiveStepTwo.smul_y₁,
      ACLFiveStepTwo.smul_y₂, ACLFiveStepTwo.zero_y₁, ACLFiveStepTwo.zero_y₂,
      ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at hr hs
    exact ⟨hr, hs⟩
  have hY_fr : Module.finrank ℝ (Submodule.span ℝ
      ({ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} : Set ACLFiveStepTwo)) = 2 := by
    rw [show ({ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} : Set ACLFiveStepTwo) =
        Set.range ![ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂] by ext z; simp [or_comm],
      finrank_span_eq_card hY_li, Fintype.card_fin]
  have hcomb_mem : (-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ +
      (-a) • ACLFiveStepTwo.X₃ ∈ S := by
    rw [LinearMap.mem_ker]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have e1 : ⁅(-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ + (-a) • ACLFiveStepTwo.X₃,
        ACLFiveStepTwo.X₁⁆ = (-b) • ACLFiveStepTwo.X₃ + a • ACLFiveStepTwo.Y₁ := by
      ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₁]
    have e2 : ⁅(-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ + (-a) • ACLFiveStepTwo.X₃,
        ACLFiveStepTwo.X₂⁆ = (-c) • ACLFiveStepTwo.X₃ + a • ACLFiveStepTwo.Y₂ := by
      ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₂]
    have e3 : ⁅(-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ + (-a) • ACLFiveStepTwo.X₃,
        ACLFiveStepTwo.X₃⁆ = (-c) • ACLFiveStepTwo.Y₁ + b • ACLFiveStepTwo.Y₂ := by
      ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₁,
        ACLFiveStepTwo.Y₂]
    ext
    · rw [e1, map_add, map_smul, map_smul]; change (-b) * a + a * b = 0; ring
    · rw [e2, map_add, map_smul, map_smul]; change (-c) * a + a * c = 0; ring
    · rw [e3, map_add, map_smul, map_smul]; change (-c) * b + b * c = 0; ring
  by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
  · have htop : S = ⊤ := eq_top_iff.mpr fun u _ ↦ by
      rw [LinearMap.mem_ker]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have f1 : ⁅u, ACLFiveStepTwo.X₁⁆ = (-u.x₂) • ACLFiveStepTwo.X₃ +
          (-u.x₃) • ACLFiveStepTwo.Y₁ := by
        ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₁]
      have f2 : ⁅u, ACLFiveStepTwo.X₂⁆ = u.x₁ • ACLFiveStepTwo.X₃ +
          (-u.x₃) • ACLFiveStepTwo.Y₂ := by
        ext <;> simp [ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₂]
      have f3 : ⁅u, ACLFiveStepTwo.X₃⁆ = u.x₁ • ACLFiveStepTwo.Y₁ +
          u.x₂ • ACLFiveStepTwo.Y₂ := by
        ext <;> simp [ACLFiveStepTwo.X₃, ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂]
      ext
      · rw [f1, map_add, map_smul, map_smul]; change (-u.x₂) * a + (-u.x₃) * b = 0
        rw [habc.1, habc.2.1]; ring
      · rw [f2, map_add, map_smul, map_smul]; change u.x₁ * a + (-u.x₃) * c = 0
        rw [habc.1, habc.2.2]; ring
      · rw [f3, map_add, map_smul, map_smul]; change u.x₁ * b + u.x₂ * c = 0
        rw [habc.2.1, habc.2.2]; ring
    left; rw [coadjointOrbitDim_def, hker_eq, htop]
    exact Module.finrank_zero_of_subsingleton
  · have hnz : (-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ + (-a) • ACLFiveStepTwo.X₃ ≠ 0 := by
      intro h0; apply habc
      have h1 : -c = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using
          congrArg ACLFiveStepTwo.x₁ h0
      have h2 : b = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using
          congrArg ACLFiveStepTwo.x₂ h0
      have h3 : -a = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using
          congrArg ACLFiveStepTwo.x₃ h0
      exact ⟨neg_eq_zero.mp h3, h2, neg_eq_zero.mp h1⟩
    have hnot : (-c) • ACLFiveStepTwo.X₁ + b • ACLFiveStepTwo.X₂ + (-a) • ACLFiveStepTwo.X₃ ∉
        Submodule.span ℝ ({ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} : Set ACLFiveStepTwo) := by
      intro hm
      have hspan_mem : ∀ z ∈ Submodule.span ℝ
          ({ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} : Set ACLFiveStepTwo),
          z.x₁ = 0 ∧ z.x₂ = 0 ∧ z.x₃ = 0 := fun z hz ↦ by
        rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨r, s, rfl⟩
        simp [ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂]
      obtain ⟨h1, h2, h3⟩ := hspan_mem _ hm
      have hc : -c = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using h1
      have hb : b = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using h2
      have ha : -a = 0 := by
        simpa [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃] using h3
      exact hnz (by ext <;> simp [ACLFiveStepTwo.X₁, ACLFiveStepTwo.X₂, ACLFiveStepTwo.X₃,
        ha, hb, hc])
    have hlt : Submodule.span ℝ ({ACLFiveStepTwo.Y₁, ACLFiveStepTwo.Y₂} : Set ACLFiveStepTwo) < S :=
      lt_of_le_of_ne hY_le fun heq ↦ hnot (heq.symm ▸ hcomb_mem)
    have h3_le : 3 ≤ Module.finrank ℝ S := by
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have horb_le : coadjointOrbitDim ACLFiveStepTwo F ≤ 2 := by
      have hfr : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F) =
          Module.finrank ℝ S := by
        change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F).toSubmodule = _
        rw [hker_eq]
      rw [coadjointOrbitDim_eq_finrank_sub, hfr, finrank_aclFiveStepTwo]; omega
    have hne0 : coadjointOrbitDim ACLFiveStepTwo F ≠ 0 := by
      intro h0
      have htop : (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have := Submodule.finrank_quotient_add_finrank
            (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F).toSubmodule
          rw [coadjointOrbitDim_def] at h0; omega)
      have hall : ∀ u v : ACLFiveStepTwo, F ⁅u, v⁆ = 0 := fun u v ↦ by
        have hu : u ∈ (TauCeti.lieAnnihilator ℝ ACLFiveStepTwo F).toSubmodule := by
          rw [htop]; trivial
        rw [← Module.Dual.ker_kirillovForm, LinearMap.mem_ker] at hu
        simpa [Module.Dual.kirillovForm_apply] using LinearMap.congr_fun hu v
      exact habc ⟨by simpa using hall ACLFiveStepTwo.X₁ ACLFiveStepTwo.X₂,
        by simpa using hall ACLFiveStepTwo.X₁ ACLFiveStepTwo.X₃,
        by simpa using hall ACLFiveStepTwo.X₂ ACLFiveStepTwo.X₃⟩
    obtain ⟨r, hr⟩ := even_coadjointOrbitDim F
    right; omega

/-- `ACLFiveStepTwo` is an $\mathrm{MD}$-algebra with `maxCoadjointOrbitDim = 2`. -/
theorem isMDAlgebra_aclFiveStepTwo :
    IsMDAlgebra ACLFiveStepTwo ∧ maxCoadjointOrbitDim ACLFiveStepTwo = 2 := by
  have hmax : maxCoadjointOrbitDim ACLFiveStepTwo = 2 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := ACLFiveStepTwo)
      rcases coadjointOrbitDim_aclFiveStepTwo F with h0 | h2 <;> omega
    · let F₀ : Module.Dual ℝ ACLFiveStepTwo := ⟨⟨fun u ↦ u.x₃, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hne0 : coadjointOrbitDim ACLFiveStepTwo F₀ ≠ 0 := fun h0 ↦ by
        have hfx := (coadjointOrbitDim_eq_zero_iff F₀).mp h0 ACLFiveStepTwo.X₃
          (by rw [← ACLFiveStepTwo.lie_X₁_X₂]
              exact LieSubmodule.lie_mem_lie trivial trivial)
        have : F₀ ACLFiveStepTwo.X₃ = 1 := rfl
        linarith
      have h2 : coadjointOrbitDim ACLFiveStepTwo F₀ = 2 :=
        (coadjointOrbitDim_aclFiveStepTwo F₀).resolve_left hne0
      exact h2 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
  refine ⟨(isMDAlgebra_def _).mpr ⟨inferInstance, inferInstance, fun F ↦ ?_⟩, hmax⟩
  rw [hmax]; exact coadjointOrbitDim_aclFiveStepTwo F

/-- The `6`-dimensional step-`2` nilpotent real Lie algebra on basis `(X₁, X₂, X₃, Y₁, Y₂, Y₃)`
with `[X₁, X₂] = Y₃`, `[X₂, X₃] = Y₁`, `[X₃, X₁] = Y₂`. -/
@[ext]
structure ACLSixSo3Semidirect where
  /-- Coordinate along `X₁`. -/
  x₁ : ℝ
  /-- Coordinate along `X₂`. -/
  x₂ : ℝ
  /-- Coordinate along `X₃`. -/
  x₃ : ℝ
  /-- Coordinate along `Y₁`. -/
  y₁ : ℝ
  /-- Coordinate along `Y₂`. -/
  y₂ : ℝ
  /-- Coordinate along `Y₃`. -/
  y₃ : ℝ

namespace ACLSixSo3Semidirect

instance : Zero ACLSixSo3Semidirect := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add ACLSixSo3Semidirect :=
  ⟨fun u v ↦ ⟨u.x₁ + v.x₁, u.x₂ + v.x₂, u.x₃ + v.x₃, u.y₁ + v.y₁, u.y₂ + v.y₂, u.y₃ + v.y₃⟩⟩
instance : Neg ACLSixSo3Semidirect := ⟨fun u ↦ ⟨-u.x₁, -u.x₂, -u.x₃, -u.y₁, -u.y₂, -u.y₃⟩⟩
instance : Sub ACLSixSo3Semidirect :=
  ⟨fun u v ↦ ⟨u.x₁ - v.x₁, u.x₂ - v.x₂, u.x₃ - v.x₃, u.y₁ - v.y₁, u.y₂ - v.y₂, u.y₃ - v.y₃⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S ACLSixSo3Semidirect :=
  ⟨fun c u ↦ ⟨c • u.x₁, c • u.x₂, c • u.x₃, c • u.y₁, c • u.y₂, c • u.y₃⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : ACLSixSo3Semidirect).x₁ = 0 := rfl
@[simp, grind =] theorem zero_x₂ : (0 : ACLSixSo3Semidirect).x₂ = 0 := rfl
@[simp, grind =] theorem zero_x₃ : (0 : ACLSixSo3Semidirect).x₃ = 0 := rfl
@[simp, grind =] theorem zero_y₁ : (0 : ACLSixSo3Semidirect).y₁ = 0 := rfl
@[simp, grind =] theorem zero_y₂ : (0 : ACLSixSo3Semidirect).y₂ = 0 := rfl
@[simp, grind =] theorem zero_y₃ : (0 : ACLSixSo3Semidirect).y₃ = 0 := rfl
@[simp, grind =] theorem add_x₁ (u v : ACLSixSo3Semidirect) : (u + v).x₁ = u.x₁ + v.x₁ := rfl
@[simp, grind =] theorem add_x₂ (u v : ACLSixSo3Semidirect) : (u + v).x₂ = u.x₂ + v.x₂ := rfl
@[simp, grind =] theorem add_x₃ (u v : ACLSixSo3Semidirect) : (u + v).x₃ = u.x₃ + v.x₃ := rfl
@[simp, grind =] theorem add_y₁ (u v : ACLSixSo3Semidirect) : (u + v).y₁ = u.y₁ + v.y₁ := rfl
@[simp, grind =] theorem add_y₂ (u v : ACLSixSo3Semidirect) : (u + v).y₂ = u.y₂ + v.y₂ := rfl
@[simp, grind =] theorem add_y₃ (u v : ACLSixSo3Semidirect) : (u + v).y₃ = u.y₃ + v.y₃ := rfl
@[simp, grind =] theorem neg_x₁ (u : ACLSixSo3Semidirect) : (-u).x₁ = -u.x₁ := rfl
@[simp, grind =] theorem neg_x₂ (u : ACLSixSo3Semidirect) : (-u).x₂ = -u.x₂ := rfl
@[simp, grind =] theorem neg_x₃ (u : ACLSixSo3Semidirect) : (-u).x₃ = -u.x₃ := rfl
@[simp, grind =] theorem neg_y₁ (u : ACLSixSo3Semidirect) : (-u).y₁ = -u.y₁ := rfl
@[simp, grind =] theorem neg_y₂ (u : ACLSixSo3Semidirect) : (-u).y₂ = -u.y₂ := rfl
@[simp, grind =] theorem neg_y₃ (u : ACLSixSo3Semidirect) : (-u).y₃ = -u.y₃ := rfl
@[simp, grind =] theorem sub_x₁ (u v : ACLSixSo3Semidirect) : (u - v).x₁ = u.x₁ - v.x₁ := rfl
@[simp, grind =] theorem sub_x₂ (u v : ACLSixSo3Semidirect) : (u - v).x₂ = u.x₂ - v.x₂ := rfl
@[simp, grind =] theorem sub_x₃ (u v : ACLSixSo3Semidirect) : (u - v).x₃ = u.x₃ - v.x₃ := rfl
@[simp, grind =] theorem sub_y₁ (u v : ACLSixSo3Semidirect) : (u - v).y₁ = u.y₁ - v.y₁ := rfl
@[simp, grind =] theorem sub_y₂ (u v : ACLSixSo3Semidirect) : (u - v).y₂ = u.y₂ - v.y₂ := rfl
@[simp, grind =] theorem sub_y₃ (u v : ACLSixSo3Semidirect) : (u - v).y₃ = u.y₃ - v.y₃ := rfl
@[simp, grind =] theorem smul_x₁ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).x₁ = c • u.x₁ := rfl
@[simp, grind =] theorem smul_x₂ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).x₂ = c • u.x₂ := rfl
@[simp, grind =] theorem smul_x₃ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).x₃ = c • u.x₃ := rfl
@[simp, grind =] theorem smul_y₁ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).y₁ = c • u.y₁ := rfl
@[simp, grind =] theorem smul_y₂ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).y₂ = c • u.y₂ := rfl
@[simp, grind =] theorem smul_y₃ {S : Type*} [SMul S ℝ] (c : S) (u : ACLSixSo3Semidirect) :
    (c • u).y₃ = c • u.y₃ := rfl

instance instAddCommGroup : AddCommGroup ACLSixSo3Semidirect :=
  Function.Injective.addCommGroup
    (fun u : ACLSixSo3Semidirect ↦ ((u.x₁, u.x₂, u.x₃), (u.y₁, u.y₂, u.y₃)))
    (fun u v h ↦ by
      cases u; cases v
      obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ ACLSixSo3Semidirect where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket ACLSixSo3Semidirect ACLSixSo3Semidirect where
  bracket u v :=
    ⟨0, 0, 0, u.x₂ * v.x₃ - u.x₃ * v.x₂, u.x₃ * v.x₁ - u.x₁ * v.x₃, u.x₁ * v.x₂ - u.x₂ * v.x₁⟩

@[simp, grind =] theorem lie_x₁ (u v : ACLSixSo3Semidirect) : ⁅u, v⁆.x₁ = 0 := rfl
@[simp, grind =] theorem lie_x₂ (u v : ACLSixSo3Semidirect) : ⁅u, v⁆.x₂ = 0 := rfl
@[simp, grind =] theorem lie_x₃ (u v : ACLSixSo3Semidirect) : ⁅u, v⁆.x₃ = 0 := rfl
@[simp, grind =] theorem lie_y₁ (u v : ACLSixSo3Semidirect) :
    ⁅u, v⁆.y₁ = u.x₂ * v.x₃ - u.x₃ * v.x₂ := rfl
@[simp, grind =] theorem lie_y₂ (u v : ACLSixSo3Semidirect) :
    ⁅u, v⁆.y₂ = u.x₃ * v.x₁ - u.x₁ * v.x₃ := rfl
@[simp, grind =] theorem lie_y₃ (u v : ACLSixSo3Semidirect) :
    ⁅u, v⁆.y₃ = u.x₁ * v.x₂ - u.x₂ * v.x₁ := rfl

instance instLieRing : LieRing ACLSixSo3Semidirect where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self x := by
    ext <;> simp only [lie_x₁, lie_x₂, lie_x₃, lie_y₁, lie_y₂, lie_y₃, zero_x₁, zero_x₂,
      zero_x₃, zero_y₁, zero_y₂, zero_y₃, mul_comm, sub_self]
  leibniz_lie _ _ _ := by ext <;> simp

instance instLieAlgebra : LieAlgebra ℝ ACLSixSo3Semidirect where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Coordinate linear equivalence `ACLSixSo3Semidirect ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def equivFun : ACLSixSo3Semidirect ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := ![u.x₁, u.x₂, u.x₃, u.y₁, u.y₂, u.y₃]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Standard basis `(X₁, X₂, X₃, Y₁, Y₂, Y₃)` of `ACLSixSo3Semidirect`. -/
noncomputable def basis : Module.Basis (Fin 6) ℝ ACLSixSo3Semidirect :=
  Module.Basis.ofEquivFun equivFun

instance instFiniteDimensional : FiniteDimensional ℝ ACLSixSo3Semidirect :=
  Module.Finite.equiv equivFun.symm

/-- Generator `X₁` of `ACLSixSo3Semidirect`. -/
def X₁ : ACLSixSo3Semidirect := ⟨1, 0, 0, 0, 0, 0⟩
/-- Generator `X₂` of `ACLSixSo3Semidirect`. -/
def X₂ : ACLSixSo3Semidirect := ⟨0, 1, 0, 0, 0, 0⟩
/-- Generator `X₃` of `ACLSixSo3Semidirect`. -/
def X₃ : ACLSixSo3Semidirect := ⟨0, 0, 1, 0, 0, 0⟩
/-- Generator `Y₁` of `ACLSixSo3Semidirect`. -/
def Y₁ : ACLSixSo3Semidirect := ⟨0, 0, 0, 1, 0, 0⟩
/-- Generator `Y₂` of `ACLSixSo3Semidirect`. -/
def Y₂ : ACLSixSo3Semidirect := ⟨0, 0, 0, 0, 1, 0⟩
/-- Generator `Y₃` of `ACLSixSo3Semidirect`. -/
def Y₃ : ACLSixSo3Semidirect := ⟨0, 0, 0, 0, 0, 1⟩

@[simp, grind =] theorem lie_X₁_X₂ : ⁅X₁, X₂⁆ = Y₃ := by ext <;> simp [X₁, X₂, Y₃]
@[simp, grind =] theorem lie_X₂_X₃ : ⁅X₂, X₃⁆ = Y₁ := by ext <;> simp [X₂, X₃, Y₁]
@[simp, grind =] theorem lie_X₃_X₁ : ⁅X₃, X₁⁆ = Y₂ := by ext <;> simp [X₃, X₁, Y₂]

end ACLSixSo3Semidirect

/-- `ACLSixSo3Semidirect` has real dimension `6`. -/
theorem finrank_aclSixSo3Semidirect : Module.finrank ℝ ACLSixSo3Semidirect = 6 := by
  rw [Module.finrank_eq_card_basis ACLSixSo3Semidirect.basis, Fintype.card_fin]

/-- `ACLSixSo3Semidirect` is `2`-step nilpotent, hence solvable. -/
instance instIsSolvableACLSixSo3Semidirect : LieAlgebra.IsSolvable ACLSixSo3Semidirect := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  have h1 : ∀ w : ACLSixSo3Semidirect, w ∈ LieAlgebra.derivedSeries ℝ ACLSixSo3Semidirect 1 →
      w.x₁ = 0 ∧ w.x₂ = 0 ∧ w.x₃ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ ACLSixSo3Semidirect 1 :
        Submodule ℝ ACLSixSo3Semidirect) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.x₁ = 0 ∧ z.x₂ = 0 ∧ z.x₃ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2, hb.2.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩) hw'
  intro u hu v hv
  obtain ⟨hu1, hu2, hu3⟩ := h1 u hu
  obtain ⟨hv1, hv2, hv3⟩ := h1 v hv
  ext <;> simp [hu1, hu2, hu3, hv1, hv2, hv3]

/-- Every coadjoint orbit on `ACLSixSo3Semidirect` has dimension `0` or `2`. -/
theorem coadjointOrbitDim_aclSixSo3Semidirect (F : Module.Dual ℝ ACLSixSo3Semidirect) :
    coadjointOrbitDim ACLSixSo3Semidirect F = 0 ∨ coadjointOrbitDim ACLSixSo3Semidirect F = 2 := by
  let S : Submodule ℝ ACLSixSo3Semidirect := LinearMap.ker
    ({ toFun := fun u ↦ (F ⁅u, ACLSixSo3Semidirect.X₁⁆, F ⁅u, ACLSixSo3Semidirect.X₂⁆,
        F ⁅u, ACLSixSo3Semidirect.X₃⁆)
       map_add' := fun _ _ ↦ by simp [add_lie]
       map_smul' := fun _ _ ↦ by simp [smul_lie] } :
      ACLSixSo3Semidirect →ₗ[ℝ] ℝ × ℝ × ℝ)
  have hker_eq : (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F).toSubmodule = S := by
    rw [← Module.Dual.ker_kirillovForm]
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
    · intro hu; ext
      · simpa using LinearMap.congr_fun hu ACLSixSo3Semidirect.X₁
      · simpa using LinearMap.congr_fun hu ACLSixSo3Semidirect.X₂
      · simpa using LinearMap.congr_fun hu ACLSixSo3Semidirect.X₃
    · intro hu; refine LinearMap.ext fun v ↦ ?_
      have hv_eq : v = v.x₁ • ACLSixSo3Semidirect.X₁ + v.x₂ • ACLSixSo3Semidirect.X₂ +
          v.x₃ • ACLSixSo3Semidirect.X₃ + v.y₁ • ACLSixSo3Semidirect.Y₁ +
          v.y₂ • ACLSixSo3Semidirect.Y₂ + v.y₃ • ACLSixSo3Semidirect.Y₃ := by
        ext <;> simp [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃,
          ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃]
      have hY₁ : ⁅u, ACLSixSo3Semidirect.Y₁⁆ = 0 := by ext <;> simp [ACLSixSo3Semidirect.Y₁]
      have hY₂ : ⁅u, ACLSixSo3Semidirect.Y₂⁆ = 0 := by ext <;> simp [ACLSixSo3Semidirect.Y₂]
      have hY₃ : ⁅u, ACLSixSo3Semidirect.Y₃⁆ = 0 := by ext <;> simp [ACLSixSo3Semidirect.Y₃]
      have h1 : F ⁅u, ACLSixSo3Semidirect.X₁⁆ = 0 := congrArg Prod.fst hu
      have h2 : F ⁅u, ACLSixSo3Semidirect.X₂⁆ = 0 := congrArg (fun p ↦ p.2.1) hu
      have h3 : F ⁅u, ACLSixSo3Semidirect.X₃⁆ = 0 := congrArg (fun p ↦ p.2.2) hu
      rw [Module.Dual.kirillovForm_apply, hv_eq, lie_add, lie_add, lie_add, lie_add, lie_add,
        lie_smul, lie_smul, lie_smul, lie_smul, lie_smul, lie_smul, hY₁, hY₂, hY₃,
        smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero,
        map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
      simp
  let y₁ := F ACLSixSo3Semidirect.Y₁
  let y₂ := F ACLSixSo3Semidirect.Y₂
  let y₃ := F ACLSixSo3Semidirect.Y₃
  have hY_le : Submodule.span ℝ
      {ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} ≤ S := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hY : ∀ z : ACLSixSo3Semidirect, ⁅ACLSixSo3Semidirect.Y₁, z⁆ = 0 := fun z ↦ by
        ext <;> simp [ACLSixSo3Semidirect.Y₁]
      ext <;> simp [hY]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hY : ∀ z : ACLSixSo3Semidirect, ⁅ACLSixSo3Semidirect.Y₂, z⁆ = 0 := fun z ↦ by
        ext <;> simp [ACLSixSo3Semidirect.Y₂]
      ext <;> simp [hY]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hY : ∀ z : ACLSixSo3Semidirect, ⁅ACLSixSo3Semidirect.Y₃, z⁆ = 0 := fun z ↦ by
        ext <;> simp [ACLSixSo3Semidirect.Y₃]
      ext <;> simp [hY]
  have hY_li : LinearIndependent ℝ
      ![ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    rw [Fin.sum_univ_three] at ha
    have h1 := congrArg ACLSixSo3Semidirect.y₁ ha
    have h2 := congrArg ACLSixSo3Semidirect.y₂ ha
    have h3 := congrArg ACLSixSo3Semidirect.y₃ ha
    simp [ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃] at h1 h2 h3
    intro i; fin_cases i <;> assumption
  have hY_fr : Module.finrank ℝ (Submodule.span ℝ
      ({ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} :
        Set ACLSixSo3Semidirect)) = 3 := by
    rw [show ({ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} :
          Set ACLSixSo3Semidirect) =
        Set.range ![ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃] by
          ext z; simp; tauto,
      finrank_span_eq_card hY_li, Fintype.card_fin]
  have hcomb_mem : y₁ • ACLSixSo3Semidirect.X₁ + y₂ • ACLSixSo3Semidirect.X₂ +
      y₃ • ACLSixSo3Semidirect.X₃ ∈ S := by
    rw [LinearMap.mem_ker]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have e1 : ⁅y₁ • ACLSixSo3Semidirect.X₁ + y₂ • ACLSixSo3Semidirect.X₂ +
        y₃ • ACLSixSo3Semidirect.X₃, ACLSixSo3Semidirect.X₁⁆ =
        y₃ • ACLSixSo3Semidirect.Y₂ + (-y₂) • ACLSixSo3Semidirect.Y₃ := by
      ext <;> simp [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃,
        ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃]
    have e2 : ⁅y₁ • ACLSixSo3Semidirect.X₁ + y₂ • ACLSixSo3Semidirect.X₂ +
        y₃ • ACLSixSo3Semidirect.X₃, ACLSixSo3Semidirect.X₂⁆ =
        (-y₃) • ACLSixSo3Semidirect.Y₁ + y₁ • ACLSixSo3Semidirect.Y₃ := by
      ext <;> simp [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃,
        ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₃]
    have e3 : ⁅y₁ • ACLSixSo3Semidirect.X₁ + y₂ • ACLSixSo3Semidirect.X₂ +
        y₃ • ACLSixSo3Semidirect.X₃, ACLSixSo3Semidirect.X₃⁆ =
        y₂ • ACLSixSo3Semidirect.Y₁ + (-y₁) • ACLSixSo3Semidirect.Y₂ := by
      ext <;> simp [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃,
        ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂]
    ext
    · rw [e1, map_add, map_smul, map_smul]; change y₃ * y₂ + (-y₂) * y₃ = 0; ring
    · rw [e2, map_add, map_smul, map_smul]; change (-y₃) * y₁ + y₁ * y₃ = 0; ring
    · rw [e3, map_add, map_smul, map_smul]; change y₂ * y₁ + (-y₁) * y₂ = 0; ring
  by_cases hy : y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0
  · have htop : S = ⊤ := eq_top_iff.mpr fun u _ ↦ by
      rw [LinearMap.mem_ker]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have f1 : ⁅u, ACLSixSo3Semidirect.X₁⁆ = u.x₃ • ACLSixSo3Semidirect.Y₂ +
          (-u.x₂) • ACLSixSo3Semidirect.Y₃ := by
        ext <;> simp [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃]
      have f2 : ⁅u, ACLSixSo3Semidirect.X₂⁆ = (-u.x₃) • ACLSixSo3Semidirect.Y₁ +
          u.x₁ • ACLSixSo3Semidirect.Y₃ := by
        ext <;> simp [ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₃]
      have f3 : ⁅u, ACLSixSo3Semidirect.X₃⁆ = u.x₂ • ACLSixSo3Semidirect.Y₁ +
          (-u.x₁) • ACLSixSo3Semidirect.Y₂ := by
        ext <;> simp [ACLSixSo3Semidirect.X₃, ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂]
      ext
      · rw [f1, map_add, map_smul, map_smul]; change u.x₃ * y₂ + (-u.x₂) * y₃ = 0
        rw [hy.2.1, hy.2.2]; ring
      · rw [f2, map_add, map_smul, map_smul]; change (-u.x₃) * y₁ + u.x₁ * y₃ = 0
        rw [hy.1, hy.2.2]; ring
      · rw [f3, map_add, map_smul, map_smul]; change u.x₂ * y₁ + (-u.x₁) * y₂ = 0
        rw [hy.1, hy.2.1]; ring
    left; rw [coadjointOrbitDim_def, hker_eq, htop]
    exact Module.finrank_zero_of_subsingleton
  · have hnot : y₁ • ACLSixSo3Semidirect.X₁ + y₂ • ACLSixSo3Semidirect.X₂ +
        y₃ • ACLSixSo3Semidirect.X₃ ∉ Submodule.span ℝ
          ({ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} :
            Set ACLSixSo3Semidirect) := by
      intro hm
      have hz : ∀ z ∈ Submodule.span ℝ
          ({ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} :
            Set ACLSixSo3Semidirect), z.x₁ = 0 ∧ z.x₂ = 0 ∧ z.x₃ = 0 := fun z hz ↦ by
        rw [Submodule.mem_span_insert] at hz
        rcases hz with ⟨a, w, hw, rfl⟩
        rw [Submodule.mem_span_pair] at hw
        rcases hw with ⟨b, c, rfl⟩
        simp [ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃]
      obtain ⟨h1, h2, h3⟩ := hz _ hm
      have hy1 : y₁ = 0 := by
        simpa [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃] using h1
      have hy2 : y₂ = 0 := by
        simpa [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃] using h2
      have hy3 : y₃ = 0 := by
        simpa [ACLSixSo3Semidirect.X₁, ACLSixSo3Semidirect.X₂, ACLSixSo3Semidirect.X₃] using h3
      exact hy ⟨hy1, hy2, hy3⟩
    have hlt : Submodule.span ℝ
        ({ACLSixSo3Semidirect.Y₁, ACLSixSo3Semidirect.Y₂, ACLSixSo3Semidirect.Y₃} :
          Set ACLSixSo3Semidirect) < S :=
      lt_of_le_of_ne hY_le fun heq ↦ hnot (heq.symm ▸ hcomb_mem)
    have h4_le : 4 ≤ Module.finrank ℝ S := by
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have horb_le : coadjointOrbitDim ACLSixSo3Semidirect F ≤ 2 := by
      have hfr : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F) =
          Module.finrank ℝ S := by
        change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F).toSubmodule = _
        rw [hker_eq]
      rw [coadjointOrbitDim_eq_finrank_sub, hfr, finrank_aclSixSo3Semidirect]; omega
    have hne0 : coadjointOrbitDim ACLSixSo3Semidirect F ≠ 0 := by
      intro h0
      have htop : (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have := Submodule.finrank_quotient_add_finrank
            (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F).toSubmodule
          rw [coadjointOrbitDim_def] at h0; omega)
      have hall : ∀ u v : ACLSixSo3Semidirect, F ⁅u, v⁆ = 0 := fun u v ↦ by
        have hu : u ∈ (TauCeti.lieAnnihilator ℝ ACLSixSo3Semidirect F).toSubmodule := by
          rw [htop]; trivial
        rw [← Module.Dual.ker_kirillovForm, LinearMap.mem_ker] at hu
        simpa [Module.Dual.kirillovForm_apply] using LinearMap.congr_fun hu v
      exact hy ⟨by simpa using hall ACLSixSo3Semidirect.X₂ ACLSixSo3Semidirect.X₃,
        by simpa using hall ACLSixSo3Semidirect.X₃ ACLSixSo3Semidirect.X₁,
        by simpa using hall ACLSixSo3Semidirect.X₁ ACLSixSo3Semidirect.X₂⟩
    obtain ⟨r, hr⟩ := even_coadjointOrbitDim F
    right; omega

/-- `ACLSixSo3Semidirect` is an $\mathrm{MD}$-algebra with `maxCoadjointOrbitDim = 2`. -/
theorem isMDAlgebra_aclSixSo3Semidirect :
    IsMDAlgebra ACLSixSo3Semidirect ∧ maxCoadjointOrbitDim ACLSixSo3Semidirect = 2 := by
  have hmax : maxCoadjointOrbitDim ACLSixSo3Semidirect = 2 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := ACLSixSo3Semidirect)
      rcases coadjointOrbitDim_aclSixSo3Semidirect F with h0 | h2 <;> omega
    · let F₀ : Module.Dual ℝ ACLSixSo3Semidirect :=
        ⟨⟨fun u ↦ u.y₁, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hne0 : coadjointOrbitDim ACLSixSo3Semidirect F₀ ≠ 0 := fun h0 ↦ by
        have hfx := (coadjointOrbitDim_eq_zero_iff F₀).mp h0 ACLSixSo3Semidirect.Y₁
          (by rw [← ACLSixSo3Semidirect.lie_X₂_X₃]
              exact LieSubmodule.lie_mem_lie trivial trivial)
        have : F₀ ACLSixSo3Semidirect.Y₁ = 1 := rfl
        linarith
      have h2 : coadjointOrbitDim ACLSixSo3Semidirect F₀ = 2 :=
        (coadjointOrbitDim_aclSixSo3Semidirect F₀).resolve_left hne0
      exact h2 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
  refine ⟨(isMDAlgebra_def _).mpr ⟨inferInstance, inferInstance, fun F ↦ ?_⟩, hmax⟩
  rw [hmax]; exact coadjointOrbitDim_aclSixSo3Semidirect F

/-- Membership in the Arnal--Cahen--Ludwig orbit-dimension-`≤ 2` classification list up to a
direct central factor `AbelianLie k`. -/
def InACLOrbitDimTwoList (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  (∃ d k : ℕ, ∃ A : Matrix (Fin d) (Fin d) ℝ,
    Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A × AbelianLie k)) ∨
  (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1 × AbelianLie k)) ∨
  (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra × AbelianLie k)) ∨
  (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ ACLFiveStepTwo × AbelianLie k)) ∨
  (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ ACLSixSo3Semidirect × AbelianLie k))

/-- Definitional unfolding of `InACLOrbitDimTwoList`. -/
theorem inACLOrbitDimTwoList_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    InACLOrbitDimTwoList L ↔
      (∃ d k : ℕ, ∃ A : Matrix (Fin d) (Fin d) ℝ,
        Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A × AbelianLie k)) ∨
      (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ DiamondAlgebra 1 × AbelianLie k)) ∨
      (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ DiamondRot4Algebra × AbelianLie k)) ∨
      (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ ACLFiveStepTwo × AbelianLie k)) ∨
      (∃ k : ℕ, Nonempty (L ≃ₗ⁅ℝ⁆ ACLSixSo3Semidirect × AbelianLie k)) := Iff.rfl

private theorem coadjointOrbitDim_le_two_codimOneAbelianMD {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Module.Dual ℝ (CodimOneAbelianMD A)) :
    coadjointOrbitDim (CodimOneAbelianMD A) F = 0 ∨
      coadjointOrbitDim (CodimOneAbelianMD A) F = 2 := by
  let S : Submodule ℝ (CodimOneAbelianMD A) := LinearMap.ker
    ({ toFun := fun u ↦ u.snd
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : CodimOneAbelianMD A →ₗ[ℝ] ℝ)
  have hcodim : Module.finrank ℝ S + 1 = Module.finrank ℝ (CodimOneAbelianMD A) := by
    let eS : S ≃ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun u ↦ u.1.fst
        invFun := fun v ↦ ⟨⟨v, 0⟩, rfl⟩
        left_inv := fun u ↦ Subtype.ext <| by
          have h0 : u.1.snd = 0 := u.2; ext <;> simp [h0]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eS.finrank_eq, Module.finrank_fin_fun, finrank_codimOneAbelianMD]
  let φ : S →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ F ⁅(u : CodimOneAbelianMD A), CodimOneAbelianMD.T A⁆
      map_add' := fun _ _ ↦ by simp [add_lie]
      map_smul' := fun _ _ ↦ by simp [smul_lie] }
  have hker_le : (LinearMap.ker φ).map S.subtype ≤
      (TauCeti.lieAnnihilator ℝ (CodimOneAbelianMD A) F).toSubmodule := by
    rw [← Module.Dual.ker_kirillovForm]
    rintro w ⟨u, hu, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun v ↦ ?_
    rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, Submodule.coe_subtype]
    have hv_eq : v = ⟨v.fst, 0⟩ + v.snd • CodimOneAbelianMD.T A := by
      ext <;> simp [CodimOneAbelianMD.T_def]
    have hu0 : u.1.snd = 0 := u.2
    have h1 : ⁅u.1, (⟨v.fst, 0⟩ : CodimOneAbelianMD A)⁆ = 0 := by ext <;> simp [hu0]
    have h2 : F ⁅u.1, CodimOneAbelianMD.T A⁆ = 0 := LinearMap.mem_ker.mp hu
    rw [hv_eq, lie_add, lie_smul, h1, zero_add, map_smul, h2, smul_zero]
  have hmap_eq : Module.finrank ℝ ((LinearMap.ker φ).map S.subtype) =
      Module.finrank ℝ (LinearMap.ker φ) :=
    (Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrng : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hmono : Module.finrank ℝ (LinearMap.ker φ) ≤
      Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (CodimOneAbelianMD A) F) := by
    rw [← hmap_eq]; exact Submodule.finrank_mono hker_le
  have horb : coadjointOrbitDim (CodimOneAbelianMD A) F ≤ 2 := by
    rw [coadjointOrbitDim_eq_finrank_sub]; omega
  obtain ⟨r, hr⟩ := even_coadjointOrbitDim F
  omega

/-- Every algebra in `InACLOrbitDimTwoList` is a finite-dimensional solvable real Lie algebra
whose coadjoint orbits all have dimension `0` or `2`. -/
theorem coadjointOrbitDim_le_two_of_inACLOrbitDimTwoList {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : InACLOrbitDimTwoList L) :
    FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
      ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 := by
  have helper : ∀ {M : Type} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
      [LieAlgebra.IsSolvable M]
      (_hM : ∀ G : Module.Dual ℝ M, coadjointOrbitDim M G = 0 ∨ coadjointOrbitDim M G = 2)
      (k : ℕ) (_e : L ≃ₗ⁅ℝ⁆ M × AbelianLie k),
      FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
        ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 := by
    intro M _ _ _ _ hM k e
    have hfdL : FiniteDimensional ℝ L := Module.Finite.equiv e.symm.toLinearEquiv
    have habKer : IsLieAbelian ↥(LieHom.fst ℝ M (AbelianLie k)).ker :=
      ⟨fun ⟨x, hx⟩ ⟨y, _⟩ ↦ Subtype.ext <| Prod.ext
        (by have hx1 : x.1 = 0 := by simpa using hx
            simp [hx1])
        (trivial_lie_zero _ _ x.2 y.2)⟩
    have hsolvP : LieAlgebra.IsSolvable (M × AbelianLie k) :=
      LieAlgebra.isSolvable_of_isSolvable_ker (f := LieHom.fst ℝ M (AbelianLie k))
        inferInstance inferInstance
    have hsolv : LieAlgebra.IsSolvable L :=
      (LieAlgebra.solvable_iff_equiv_solvable e).mpr hsolvP
    refine ⟨hfdL, hsolv, fun F ↦ ?_⟩
    rw [← coadjointOrbitDim_comp_lieEquiv e.symm F, coadjointOrbitDim_prod_of_isLieAbelian]
    exact hM _
  rcases h with ⟨d, k, A, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
  · exact helper (coadjointOrbitDim_le_two_codimOneAbelianMD A) k e
  · exact helper (fun F ↦ by
      rw [coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_diamondAlgebra_one]
      split_ifs <;> simp) k e
  · exact helper (fun F ↦ by
      rw [coadjointOrbitDim_def]
      exact mem_pair_and_attains_two_diamondRot4Algebra.1 F) k e
  · exact helper coadjointOrbitDim_aclFiveStepTwo k e
  · exact helper coadjointOrbitDim_aclSixSo3Semidirect k e

/-- `AffineLine ℝ` belongs to `InACLOrbitDimTwoList` via the semidirect family (`d = 1, k = 0,
A = !![1]`). -/
theorem affR_in_acl_class_one :
    InACLOrbitDimTwoList (AffineLine ℝ) ∧
      Nonempty (AffineLine ℝ ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let e : AffineLine ℝ ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ) :=
    { toFun := fun p ↦ ⟨fun _ ↦ p.2, p.1⟩
      invFun := fun u ↦ (u.snd, u.fst 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by
        ext i
        · exact congrArg u.fst (Fin.eq_zero i).symm
        · rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      map_lie' := fun {p q} ↦ by
        ext k
        · rw [Fin.eq_zero k]
          simp [CodimOneAbelianMD.lie_fst, dotProduct]
          ring
        · rfl }
  refine ⟨Or.inl ⟨1, 0, !![1], ⟨e.trans
    (lieEquivOfSubsingletonRight (CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ))
      (AbelianLie 0)).symm⟩⟩, ⟨e⟩⟩

/-- `AffineLine ℝ × AbelianLie k` belongs to `InACLOrbitDimTwoList` via the semidirect family
(`d = 1`, `A = !![1]`). -/
theorem affR_prod_abelian_in_acl_class_one (k : ℕ) :
    InACLOrbitDimTwoList (AffineLine ℝ × AbelianLie k) := by
  obtain ⟨-, ⟨e₁⟩⟩ := affR_in_acl_class_one
  let e : (AffineLine ℝ × AbelianLie k) ≃ₗ⁅ℝ⁆
      CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ) × AbelianLie k :=
    { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie k)) with
      map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
  exact Or.inl ⟨1, k, !![1], ⟨e⟩⟩

/-- `HeisenbergOdd 1` (`h_3`) belongs to `InACLOrbitDimTwoList` via the semidirect family with
singular `2 × 2` nilpotent matrix `A = !![0, 1; 0, 0]`. -/
theorem heisenbergOdd_one_in_acl_class_one :
    InACLOrbitDimTwoList (HeisenbergOdd 1) ∧
      Nonempty (HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![0, 1; 0, 0] :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  let e : HeisenbergOdd 1 ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) :=
    { toFun := fun u ↦ ⟨![u.z, u.y 0], u.x 0⟩
      invFun := fun v ↦ ⟨fun _ ↦ v.snd, fun _ ↦ v.fst 1, v.fst 0⟩
      left_inv := fun u ↦ by
        ext i
        · exact congrArg u.x (Fin.eq_zero i).symm
        · exact congrArg u.y (Fin.eq_zero i).symm
        · rfl
      right_inv := fun v ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      map_add' := fun _ _ ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      map_smul' := fun _ _ ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      map_lie' := fun {u v} ↦ by
        ext i
        · fin_cases i
          · simp [CodimOneAbelianMD.lie_fst]
            ring
          · simp [CodimOneAbelianMD.lie_fst]
        · rfl }
  refine ⟨Or.inl ⟨2, 0, !![0, 1; 0, 0], ⟨e.trans
    (lieEquivOfSubsingletonRight (CodimOneAbelianMD (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      (AbelianLie 0)).symm⟩⟩, ⟨e⟩⟩

/-- `HeisenbergOdd 1 × AbelianLie k` (`h_3 ⊕ ℝ^k`) belongs to `InACLOrbitDimTwoList` via the
semidirect family with `A = !![0, 1; 0, 0]`. -/
theorem heisenbergOdd_one_prod_abelian_in_acl_class_one (k : ℕ) :
    InACLOrbitDimTwoList (HeisenbergOdd 1 × AbelianLie k) := by
  obtain ⟨-, ⟨e₁⟩⟩ := heisenbergOdd_one_in_acl_class_one
  let e : (HeisenbergOdd 1 × AbelianLie k) ≃ₗ⁅ℝ⁆
      CodimOneAbelianMD (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) × AbelianLie k :=
    { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie k)) with
      map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
  exact Or.inl ⟨2, k, !![0, 1; 0, 0], ⟨e⟩⟩

/-- Every $\mathrm{MD}(4, 1)$-algebra belongs to `InACLOrbitDimTwoList`. -/
theorem inACLOrbitDimTwoList_of_isMDnmAlgebra_four_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 4 1 L) : InACLOrbitDimTwoList L := by
  rcases (isMDnmAlgebra_four_one_classification h).2 with ⟨⟨eH⟩⟩ | ⟨⟨eA⟩⟩
  · obtain ⟨-, ⟨e₁⟩⟩ := heisenbergOdd_one_in_acl_class_one
    let e : L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ×
        AbelianLie 1 :=
      eH.trans
        { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie 1)) with
          map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
    exact Or.inl ⟨2, 1, !![0, 1; 0, 0], ⟨e⟩⟩
  · obtain ⟨-, ⟨e₁⟩⟩ := affR_in_acl_class_one
    let e : L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ) × AbelianLie 2 :=
      eA.trans
        { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie 2)) with
          map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
    exact Or.inl ⟨1, 2, !![1], ⟨e⟩⟩

/-- Every $\mathrm{MD}(5, 1)$-algebra other than `HeisenbergOdd 2` belongs to
`InACLOrbitDimTwoList`. -/
theorem inACLOrbitDimTwoList_of_isMDnmAlgebra_five_one_ne_heisenbergOdd_two {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] (h : IsMDnmAlgebra 5 1 L)
    (hnot : IsEmpty (L ≃ₗ⁅ℝ⁆ HeisenbergOdd 2)) : InACLOrbitDimTwoList L := by
  rcases isMDnmAlgebra_five_one_classification h with ⟨-, ⟨e⟩⟩ | ⟨-, ⟨eH⟩⟩ | ⟨-, ⟨eA⟩⟩
  · exact absurd ⟨e⟩ (not_nonempty_iff.mpr hnot)
  · obtain ⟨-, ⟨e₁⟩⟩ := heisenbergOdd_one_in_acl_class_one
    let e' : L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ×
        AbelianLie 2 :=
      eH.trans
        { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie 2)) with
          map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
    exact Or.inl ⟨2, 2, !![0, 1; 0, 0], ⟨e'⟩⟩
  · obtain ⟨-, ⟨e₁⟩⟩ := affR_in_acl_class_one
    let e' : L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD (!![1] : Matrix (Fin 1) (Fin 1) ℝ) × AbelianLie 3 :=
      eA.trans
        { LinearEquiv.prodCongr e₁.toLinearEquiv (LinearEquiv.refl ℝ (AbelianLie 3)) with
          map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) rfl }
    exact Or.inl ⟨1, 3, !![1], ⟨e'⟩⟩

/-- Every $\mathrm{MD}(4, 3)$-algebra belongs to `InACLOrbitDimTwoList`. -/
theorem inACLOrbitDimTwoList_of_isMDnmAlgebra_four_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 4 3 L) : InACLOrbitDimTwoList L := by
  have toZero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
      CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A × AbelianLie 0 :=
    (lieEquivOfSubsingletonRight (CodimOneAbelianMD A) (AbelianLie 0)).symm
  rcases isMDnmAlgebra_four_three_iff.mp h with hAb | ⟨⟨eR⟩⟩ | ⟨⟨eD⟩⟩
  · rcases (inMD43AbelianList_def L).mp hAb with
        ⟨l₁, l₂, -, -, ⟨e⟩⟩ | ⟨l, -, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨l, φ, -, -, ⟨e⟩⟩
    · exact Or.inl ⟨3, 0, mat43_1 l₁ l₂, ⟨e.trans toZero⟩⟩
    · exact Or.inl ⟨3, 0, mat43_2 l, ⟨e.trans toZero⟩⟩
    · exact Or.inl ⟨3, 0, mat43_3, ⟨e.trans toZero⟩⟩
    · exact Or.inl ⟨3, 0, mat43_4 l φ, ⟨e.trans toZero⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨0,
      ⟨eR.trans (lieEquivOfSubsingletonRight DiamondRot4Algebra (AbelianLie 0)).symm⟩⟩))
  · exact Or.inr (Or.inl ⟨0,
      ⟨eD.trans (lieEquivOfSubsingletonRight (DiamondAlgebra 1) (AbelianLie 0)).symm⟩⟩)

/-- Every $\mathrm{MD}(5, 4)$-algebra belongs to `InACLOrbitDimTwoList` via case (i). -/
theorem inACLOrbitDimTwoList_of_isMDnmAlgebra_five_four {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : IsMDnmAlgebra 5 4 L) : InACLOrbitDimTwoList L := by
  obtain ⟨A, -, ⟨e⟩⟩ := exists_codimOneAbelianMD_lieEquiv_of_isMDnmAlgebra_of_four_lt (by decide) h
  exact Or.inl ⟨4, 0, A,
    ⟨e.trans (lieEquivOfSubsingletonRight (CodimOneAbelianMD A) (AbelianLie 0)).symm⟩⟩

/-- In case (i) (`CodimOneAbelianMD A × AbelianLie k`), if `A` is restricted to invertible
matrices (`IsUnit A`), then `HeisenbergOdd 1 × AbelianLie k'` is never isomorphic to
`CodimOneAbelianMD A × AbelianLie k`. -/
theorem isEmpty_heisenbergOdd_one_prod_lieEquiv_codimOneAbelianMD_of_isUnit {d k k' : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    IsEmpty ((HeisenbergOdd 1 × AbelianLie k') ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A × AbelianLie k) := by
  refine ⟨fun e ↦ ?_⟩
  have hd1 := finrank_derivedSeries_congr e 1
  have hL : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1) =
      1 := by
    have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) 1
      (LieHom.fst_surjective (R := ℝ) (L₁ := HeisenbergOdd 1) (L₂ := AbelianLie k'))
    have hker : ∀ x ∈ LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1, x.2 = 0 := by
      intro x hx
      have hx' : x ∈ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1 :
          Submodule ℝ (HeisenbergOdd 1 × AbelianLie k')) := hx
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hx'
      exact Submodule.span_induction (p := fun w _ ↦ w.2 = 0)
        (by rintro _ ⟨a, b, rfl⟩; exact trivial_lie_zero _ _ a.2 b.2) rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx'
    let eD : LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1 ≃ₗ[ℝ]
        LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1) 1 :=
      { toFun := fun u ↦ ⟨u.1.1, hmap ▸ LieIdeal.mem_map (f := LieHom.fst ℝ _ _) u.2⟩
        invFun := fun v ↦ ⟨(v.1, 0), by
          have hv : v.1 ∈ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1) 1).toSubmodule := v.2
          rw [derivedSeries_one_heisenbergOdd_toSubmodule (m := 1) (by decide),
            Submodule.mem_span_singleton] at hv
          obtain ⟨c, hc⟩ := hv
          have hc' : (v.1, (0 : AbelianLie k')) =
              c • ⁅(HeisenbergOdd.X 1 0, (0 : AbelianLie k')),
                (HeisenbergOdd.Y 1 0, (0 : AbelianLie k'))⁆ := by
            refine Prod.ext ?_ (by simp)
            change v.1 = c • ⁅HeisenbergOdd.X 1 0, HeisenbergOdd.Y 1 0⁆
            simp [HeisenbergOdd.lie_X_Y, hc]
          rw [hc']
          exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)⟩
        left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (hker u.1 u.2).symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eD.finrank_eq, finrank_derivedSeries_one_heisenbergOdd (by decide)]
  have hR : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k) 1) =
      d := by
    have hker : ∀ x ∈ LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k) 1,
        x.2 = 0 := by
      intro x hx
      have hx' : x ∈ (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k) 1 :
          Submodule ℝ (CodimOneAbelianMD A × AbelianLie k)) := hx
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hx'
      exact Submodule.span_induction (p := fun w _ ↦ w.2 = 0)
        (by rintro _ ⟨a, b, rfl⟩; exact trivial_lie_zero _ _ a.2 b.2) rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx'
    have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) 1
      (LieHom.fst_surjective (R := ℝ) (L₁ := CodimOneAbelianMD A) (L₂ := AbelianLie k))
    let eD : LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k) 1 ≃ₗ[ℝ]
        LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1 :=
      { toFun := fun u ↦ ⟨u.1.1, hmap ▸ LieIdeal.mem_map (f := LieHom.fst ℝ _ _) u.2⟩
        invFun := fun v ↦ ⟨(v.1, 0), by
          have hv : v.1.snd = 0 := (mem_derivedSeries_one_codimOneAbelianMD_iff hA v.1).mp v.2
          obtain ⟨U, rfl⟩ := hA
          have hbr : (v.1, (0 : AbelianLie k)) =
              ⁅(CodimOneAbelianMD.T U.val, (0 : AbelianLie k)),
                (⟨U.inv *ᵥ v.1.fst, 0⟩, (0 : AbelianLie k))⁆ := by
            refine Prod.ext (by
              ext j <;> [skip; simp [hv]]
              simp [CodimOneAbelianMD.T_def, Matrix.mulVec_mulVec]) rfl
          rw [hbr]
          exact LieSubmodule.lie_mem_lie trivial trivial⟩
        left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (hker u.1 u.2).symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eD.finrank_eq, finrank_derivedSeries_one_codimOneAbelianMD hA]
  have hd1' : d = 1 := by omega
  subst hd1'
  have hA00 : A 0 0 ≠ 0 := fun h0 ↦ by
    have hdet : A.det = 0 := by rw [Matrix.det_fin_one]; exact h0
    exact (Matrix.isUnit_iff_isUnit_det A |>.mp hA).ne_zero hdet
  have hnc_left : (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1).toSubmodule ≤
      (LieAlgebra.center ℝ (HeisenbergOdd 1 × AbelianLie k')).toSubmodule := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1 :
        Submodule ℝ (HeisenbergOdd 1 × AbelianLie k')) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    refine Submodule.span_induction (p := fun z _ ↦ z ∈ LieAlgebra.center ℝ _)
      (by rintro _ ⟨a, b, rfl⟩
          rw [LieModule.mem_maxTrivSubmodule]; intro y
          exact Prod.ext (by ext <;> simp) (trivial_lie_zero _ _ y.2 _))
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ _ ha ↦ Submodule.smul_mem _ _ ha) hw'
  have hnc_right : ¬ ((LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k)
      1).toSubmodule ≤ (LieAlgebra.center ℝ (CodimOneAbelianMD A × AbelianLie k)).toSubmodule) := by
    intro hle
    have hx_mem : (CodimOneAbelianMD.X A 0, (0 : AbelianLie k)) ∈
        LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A × AbelianLie k) 1 := by
      have hbr : (CodimOneAbelianMD.X A 0, (0 : AbelianLie k)) =
          (A 0 0)⁻¹ • ⁅(CodimOneAbelianMD.T A, (0 : AbelianLie k)),
            (CodimOneAbelianMD.X A 0, (0 : AbelianLie k))⁆ := by
        refine Prod.ext (by
          ext j
          · rw [Fin.eq_zero j]
            simp [CodimOneAbelianMD.T_def, CodimOneAbelianMD.X_def, inv_mul_cancel₀ hA00]
          · simp [CodimOneAbelianMD.X_def]) (by simp)
      rw [hbr]
      exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)
    have hcent := (LieModule.mem_maxTrivSubmodule (R := ℝ) (L := CodimOneAbelianMD A × AbelianLie k)
      (M := CodimOneAbelianMD A × AbelianLie k)
      (m := (CodimOneAbelianMD.X A 0, (0 : AbelianLie k)))).mp (hle hx_mem)
      (CodimOneAbelianMD.T A, (0 : AbelianLie k))
    have h0 : A 0 0 = 0 := by
      simpa [CodimOneAbelianMD.T_def, CodimOneAbelianMD.X_def] using
        congrArg (fun p : CodimOneAbelianMD A × AbelianLie k ↦ p.1.fst 0) hcent
    exact hA00 h0
  apply hnc_right
  intro y hy
  have hy_pre : e.symm y ∈ LieAlgebra.derivedSeries ℝ (HeisenbergOdd 1 × AbelianLie k') 1 := by
    have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) 1 e.symm.surjective
    rw [← hmap]; exact LieIdeal.mem_map hy
  have hz_pre := (LieModule.mem_maxTrivSubmodule (R := ℝ) (L := HeisenbergOdd 1 × AbelianLie k')
    (M := HeisenbergOdd 1 × AbelianLie k') (m := e.symm y)).mp (hnc_left hy_pre)
  change y ∈ LieAlgebra.center ℝ (CodimOneAbelianMD A × AbelianLie k)
  rw [LieModule.mem_maxTrivSubmodule]; intro z
  have h1 := congrArg e (hz_pre (e.symm z))
  rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply, map_zero] at h1
  exact h1

end Papers.arxiv_1504_04431
