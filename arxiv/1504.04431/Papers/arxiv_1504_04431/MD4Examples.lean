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
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples of $\mathrm{MD}^4$-Algebras (`aff(ℂ)`, $\mathcal{G}_{2m}$, and $\mathcal{G}_{2m+1}$)

This module formalizes under standard Lean axioms Section 5.1--5.2 (Definitions 5.1--5.2 and
Proposition 5.3) of `arXiv:1504.04431`:

1. **`AffComplexLie` (`aff(ℂ)`)**: the `4`-dimensional real Lie algebra of the affine group of
   the complex line, proved to be an indecomposable $\mathrm{MD}^4 4$-algebra
   (`isMD2knAlgebra_affComplexLie`).
2. **`MD4EvenFamily m` ($\mathcal{G}_{2m}$, `2 ≤ m`)**: the `2m`-dimensional real solvable Lie
   algebra with brackets `[X₁, X_k] = X_k` (`3 ≤ k ≤ 2m`), `[X₂, X_{2j-1}] = X_{2j}`,
   `[X₂, X_{2j}] = -X_{2j-1}` (`2 ≤ j ≤ m`), proved to be an indecomposable
   $\mathrm{MD}^4(2m)$-algebra (`coadjointOrbitDim_md4EvenFamily`, `isMD2knAlgebra_md4EvenFamily`).
3. **`MD4OddFamily m` ($\mathcal{G}_{2m+1}$, `2 ≤ m`)**: the `(2m + 1)`-dimensional real solvable
   Lie algebra extending `MD4EvenFamily m` by `[X₃, X₄] = X_{2m+1}` and `[X₁, X_{2m+1}] =
   2 X_{2m+1}`. It is indecomposable for all `2 ≤ m` (`isIndecomposable_md4OddFamily`), and for
   `m = 2` ($\mathcal{G}_5$) is an indecomposable $\mathrm{MD}^4 5$-algebra
   (`coadjointOrbitDim_md4OddFamily_two`, `isMD2knAlgebra_md4OddFamily_two`). However, for every
   `3 ≤ m` it admits a `6`-dimensional coadjoint orbit and therefore fails to be an
   $\mathrm{MD}^4$-algebra (`coadjointOrbitDim_md4OddFamily_eq_six_of_three_le`).

## Main declarations

* `Papers.arxiv_1504_04431.AffComplexLie`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_affComplexLie`,
  `Papers.arxiv_1504_04431.isMD2knAlgebra_affComplexLie`.
* `Papers.arxiv_1504_04431.MD4EvenFamily`, `Papers.arxiv_1504_04431.finrank_md4EvenFamily`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_md4EvenFamily`,
  `Papers.arxiv_1504_04431.isMD2knAlgebra_md4EvenFamily`.
* `Papers.arxiv_1504_04431.MD4OddFamily`, `Papers.arxiv_1504_04431.finrank_md4OddFamily`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_md4OddFamily_two`,
  `Papers.arxiv_1504_04431.isMD2knAlgebra_md4OddFamily_two`,
  `Papers.arxiv_1504_04431.isIndecomposable_md4OddFamily`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_md4OddFamily_eq_six_of_three_le`.

## Source correspondence

* `main.tex` §5.1--5.2 (Definitions 5.1--5.2, `aff(ℂ)`, $\mathcal{G}_{2m}$, $\mathcal{G}_{2m+1}$,
  Proposition 5.3).

## Formalization notes

* In `arXiv:1504.04431v2`, §5.2 Proposition 5.3 (`main.tex` lines 994--996) claims that
  $\mathcal{G}_{2m + 1}$ is an indecomposable $(2m + 1)$-dimensional $\mathrm{MD}^4$-algebra for
  every $m \ge 2$. While this holds for $m = 2$ ($\mathcal{G}_5$, proved in
  `isMD2knAlgebra_md4OddFamily_two`), it is false for every $m \ge 3$: the linear functional
  `F(u) = u.a 1 + u.z` (i.e. $F = X_5^* + X_{2m+1}^*$) has a `6`-dimensional coadjoint orbit
  (`coadjointOrbitDim_md4OddFamily_eq_six_of_three_le`), because the $2 \times 2$ Kirillov block
  on $(X_3, X_4)$ decouples from $(X_1, X_2, X_5, X_6, X_{2m+1})$ where the `4 × 4` block on
  $(X_1, X_2, X_6, X_{2m+1})$ already has full rank `4`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1504_04431

private theorem isIndecomposable_of_center_eq_bot_of_mdFour {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [Nontrivial L]
    (hMD : IsMDAlgebra L) (hmax : maxCoadjointOrbitDim L = 4)
    (hcent : LieAlgebra.center ℝ L = ⊥) : IsIndecomposable L := by
  rw [isIndecomposable_def]; refine ⟨inferInstance, ?_⟩
  rw [isDecomposable_iff_exists_prod_lieEquiv]
  rintro ⟨L₁, L₂, iLR₁, iLA₁, iLR₂, iLA₂, hnt₁, hnt₂, ⟨e⟩⟩
  let _ := iLR₁; let _ := iLA₁; let _ := iLR₂; let _ := iLA₂
  have hfd : FiniteDimensional ℝ (L₁ × L₂) := Module.Finite.equiv e.toLinearEquiv
  have hfd₁ : FiniteDimensional ℝ L₁ :=
    Module.Finite.of_surjective (LinearMap.fst ℝ L₁ L₂) LinearMap.fst_surjective
  have hfd₂ : FiniteDimensional ℝ L₂ :=
    Module.Finite.of_surjective (LinearMap.snd ℝ L₁ L₂) LinearMap.snd_surjective
  have hMDprod : IsMDAlgebra (L₁ × L₂) := (isMDAlgebra_iff_of_lieEquiv e).mp hMD
  have hmax4 : maxCoadjointOrbitDim (L₁ × L₂) = 4 := (maxCoadjointOrbitDim_congr e).symm.trans hmax
  obtain ⟨F₁, hF₁⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L₁)
  obtain ⟨F₂, hF₂⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L₂)
  have hcop₁ := ((isMDAlgebra_def _).mp hMDprod).2.2 (F₁.coprod 0)
  have hcop₂ := ((isMDAlgebra_def _).mp hMDprod).2.2 ((0 : Module.Dual ℝ L₁).coprod F₂)
  rw [coadjointOrbitDim_coprod, coadjointOrbitDim_zero, add_zero, hF₁, hmax4] at hcop₁
  rw [coadjointOrbitDim_coprod, coadjointOrbitDim_zero, zero_add, hF₂, hmax4] at hcop₂
  rw [maxCoadjointOrbitDim_prod] at hmax4
  have h01 : maxCoadjointOrbitDim L₁ = 0 ∨ maxCoadjointOrbitDim L₂ = 0 := by omega
  rcases h01 with hm1_0 | hm2_0
  · have hab₁ : IsLieAbelian L₁ := maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hm1_0
    obtain ⟨x, hx⟩ := exists_ne (0 : L₁)
    have hx_cent : (x, (0 : L₂)) ∈ LieAlgebra.center ℝ (L₁ × L₂) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro y
      exact Prod.ext (trivial_lie_zero L₁ L₁ y.1 x) (lie_zero y.2)
    have he_cent : e.symm (x, 0) ∈ LieAlgebra.center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro z
      have hz := (LieModule.mem_maxTrivSubmodule (R := ℝ) (L := L₁ × L₂)
        (M := L₁ × L₂) (m := (x, 0))).mp hx_cent (e z)
      calc ⁅z, e.symm (x, 0)⁆
          = ⁅e.symm (e z), e.symm (x, 0)⁆ := by rw [e.symm_apply_apply]
        _ = e.symm ⁅e z, (x, 0)⁆ := (e.symm.map_lie (e z) (x, 0)).symm
        _ = 0 := by rw [hz, map_zero]
    rw [hcent, LieSubmodule.mem_bot] at he_cent
    have h0' : (x, (0 : L₂)) = 0 := e.symm.injective (he_cent.trans (map_zero e.symm).symm)
    exact hx (congrArg Prod.fst h0')
  · have hab₂ : IsLieAbelian L₂ := maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hm2_0
    obtain ⟨y, hy⟩ := exists_ne (0 : L₂)
    have hy_cent : ((0 : L₁), y) ∈ LieAlgebra.center ℝ (L₁ × L₂) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro x
      exact Prod.ext (lie_zero x.1) (trivial_lie_zero L₂ L₂ x.2 y)
    have he_cent : e.symm (0, y) ∈ LieAlgebra.center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro z
      have hz := (LieModule.mem_maxTrivSubmodule (R := ℝ) (L := L₁ × L₂)
        (M := L₁ × L₂) (m := (0, y))).mp hy_cent (e z)
      calc ⁅z, e.symm (0, y)⁆
          = ⁅e.symm (e z), e.symm (0, y)⁆ := by rw [e.symm_apply_apply]
        _ = e.symm ⁅e z, (0, y)⁆ := (e.symm.map_lie (e z) (0, y)).symm
        _ = 0 := by rw [hz, map_zero]
    rw [hcent, LieSubmodule.mem_bot] at he_cent
    have h0' : ((0 : L₁), y) = 0 := e.symm.injective (he_cent.trans (map_zero e.symm).symm)
    exact hy (congrArg Prod.snd h0')

/-- The `4`-dimensional real Lie algebra `aff(ℂ)` of the affine group of the complex line:
coordinates `(a₁, a₂, b₁, b₂)` corresponding to dilation/rotation `a₁ + i a₂` and
translation `b₁ + i b₂`. -/
@[ext]
structure AffComplexLie where
  /-- Real dilation coordinate (`Re a`). -/
  a₁ : ℝ
  /-- Imaginary rotation coordinate (`Im a`). -/
  a₂ : ℝ
  /-- Real translation coordinate (`Re b`). -/
  b₁ : ℝ
  /-- Imaginary translation coordinate (`Im b`). -/
  b₂ : ℝ

namespace AffComplexLie

instance : Zero AffComplexLie := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add AffComplexLie := ⟨fun u v ↦ ⟨u.a₁ + v.a₁, u.a₂ + v.a₂, u.b₁ + v.b₁, u.b₂ + v.b₂⟩⟩
instance : Neg AffComplexLie := ⟨fun u ↦ ⟨-u.a₁, -u.a₂, -u.b₁, -u.b₂⟩⟩
instance : Sub AffComplexLie := ⟨fun u v ↦ ⟨u.a₁ - v.a₁, u.a₂ - v.a₂, u.b₁ - v.b₁, u.b₂ - v.b₂⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S AffComplexLie :=
  ⟨fun c u ↦ ⟨c • u.a₁, c • u.a₂, c • u.b₁, c • u.b₂⟩⟩

@[simp, grind =] theorem zero_a₁ : (0 : AffComplexLie).a₁ = 0 := rfl
@[simp, grind =] theorem zero_a₂ : (0 : AffComplexLie).a₂ = 0 := rfl
@[simp, grind =] theorem zero_b₁ : (0 : AffComplexLie).b₁ = 0 := rfl
@[simp, grind =] theorem zero_b₂ : (0 : AffComplexLie).b₂ = 0 := rfl
@[simp, grind =] theorem add_a₁ (u v : AffComplexLie) : (u + v).a₁ = u.a₁ + v.a₁ := rfl
@[simp, grind =] theorem add_a₂ (u v : AffComplexLie) : (u + v).a₂ = u.a₂ + v.a₂ := rfl
@[simp, grind =] theorem add_b₁ (u v : AffComplexLie) : (u + v).b₁ = u.b₁ + v.b₁ := rfl
@[simp, grind =] theorem add_b₂ (u v : AffComplexLie) : (u + v).b₂ = u.b₂ + v.b₂ := rfl
@[simp, grind =] theorem neg_a₁ (u : AffComplexLie) : (-u).a₁ = -u.a₁ := rfl
@[simp, grind =] theorem neg_a₂ (u : AffComplexLie) : (-u).a₂ = -u.a₂ := rfl
@[simp, grind =] theorem neg_b₁ (u : AffComplexLie) : (-u).b₁ = -u.b₁ := rfl
@[simp, grind =] theorem neg_b₂ (u : AffComplexLie) : (-u).b₂ = -u.b₂ := rfl
@[simp, grind =] theorem sub_a₁ (u v : AffComplexLie) : (u - v).a₁ = u.a₁ - v.a₁ := rfl
@[simp, grind =] theorem sub_a₂ (u v : AffComplexLie) : (u - v).a₂ = u.a₂ - v.a₂ := rfl
@[simp, grind =] theorem sub_b₁ (u v : AffComplexLie) : (u - v).b₁ = u.b₁ - v.b₁ := rfl
@[simp, grind =] theorem sub_b₂ (u v : AffComplexLie) : (u - v).b₂ = u.b₂ - v.b₂ := rfl
@[simp, grind =]
theorem smul_a₁ {S : Type*} [SMul S ℝ] (c : S) (u : AffComplexLie) : (c • u).a₁ = c • u.a₁ := rfl
@[simp, grind =]
theorem smul_a₂ {S : Type*} [SMul S ℝ] (c : S) (u : AffComplexLie) : (c • u).a₂ = c • u.a₂ := rfl
@[simp, grind =]
theorem smul_b₁ {S : Type*} [SMul S ℝ] (c : S) (u : AffComplexLie) : (c • u).b₁ = c • u.b₁ := rfl
@[simp, grind =]
theorem smul_b₂ {S : Type*} [SMul S ℝ] (c : S) (u : AffComplexLie) : (c • u).b₂ = c • u.b₂ := rfl

instance instAddCommGroup : AddCommGroup AffComplexLie :=
  Function.Injective.addCommGroup
    (fun u : AffComplexLie ↦ ((u.a₁, u.a₂), (u.b₁, u.b₂)))
    (fun u v h ↦ by
      cases u; cases v
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ AffComplexLie where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket AffComplexLie AffComplexLie where
  bracket u v :=
    ⟨0, 0,
      (u.a₁ * v.b₁ - u.a₂ * v.b₂) - (v.a₁ * u.b₁ - v.a₂ * u.b₂),
      (u.a₁ * v.b₂ + u.a₂ * v.b₁) - (v.a₁ * u.b₂ + v.a₂ * u.b₁)⟩

@[simp, grind =] theorem lie_a₁ (u v : AffComplexLie) : ⁅u, v⁆.a₁ = 0 := rfl
@[simp, grind =] theorem lie_a₂ (u v : AffComplexLie) : ⁅u, v⁆.a₂ = 0 := rfl
@[simp, grind =] theorem lie_b₁ (u v : AffComplexLie) :
    ⁅u, v⁆.b₁ = (u.a₁ * v.b₁ - u.a₂ * v.b₂) - (v.a₁ * u.b₁ - v.a₂ * u.b₂) := rfl
@[simp, grind =] theorem lie_b₂ (u v : AffComplexLie) :
    ⁅u, v⁆.b₂ = (u.a₁ * v.b₂ + u.a₂ * v.b₁) - (v.a₁ * u.b₂ + v.a₂ * u.b₁) := rfl

instance instLieRing : LieRing AffComplexLie where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance instLieAlgebra : LieAlgebra ℝ AffComplexLie where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Coordinate linear equivalence `AffComplexLie ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : AffComplexLie ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![u.a₁, u.a₂, u.b₁, u.b₂]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Standard `ℝ`-basis `(E₁, E₂, F₁, F₂)` of `AffComplexLie`. -/
noncomputable def basis : Module.Basis (Fin 4) ℝ AffComplexLie :=
  Module.Basis.ofEquivFun equivFun

instance instFiniteDimensional : FiniteDimensional ℝ AffComplexLie :=
  Module.Finite.equiv equivFun.symm

/-- Real dilation generator `E₁`. -/
def E₁ : AffComplexLie := ⟨1, 0, 0, 0⟩
/-- Imaginary rotation generator `E₂`. -/
def E₂ : AffComplexLie := ⟨0, 1, 0, 0⟩
/-- Real translation generator `F₁`. -/
def F₁ : AffComplexLie := ⟨0, 0, 1, 0⟩
/-- Imaginary translation generator `F₂`. -/
def F₂ : AffComplexLie := ⟨0, 0, 0, 1⟩

@[simp, grind =] theorem lie_E₁_F₁ : ⁅E₁, F₁⁆ = F₁ := by ext <;> simp [E₁, F₁]
@[simp, grind =] theorem lie_E₁_F₂ : ⁅E₁, F₂⁆ = F₂ := by ext <;> simp [E₁, F₂]
@[simp, grind =] theorem lie_E₂_F₁ : ⁅E₂, F₁⁆ = F₂ := by ext <;> simp [E₂, F₁, F₂]
@[simp, grind =] theorem lie_E₂_F₂ : ⁅E₂, F₂⁆ = -F₁ := by ext <;> simp [E₂, F₁, F₂]

end AffComplexLie

/-- `AffComplexLie` has real dimension `4`. -/
theorem finrank_affComplexLie : Module.finrank ℝ AffComplexLie = 4 := by
  rw [Module.finrank_eq_card_basis AffComplexLie.basis, Fintype.card_fin]

/-- `AffComplexLie` is solvable (`derivedSeries ℝ AffComplexLie 2 = ⊥`). -/
instance instIsSolvableAffComplexLie : LieAlgebra.IsSolvable AffComplexLie := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  have h1 : ∀ w : AffComplexLie, w ∈ LieAlgebra.derivedSeries ℝ AffComplexLie 1 →
      w.a₁ = 0 ∧ w.a₂ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ AffComplexLie 1 : Submodule ℝ AffComplexLie) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.a₁ = 0 ∧ z.a₂ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw'
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := h1 u hu
  obtain ⟨hv1, hv2⟩ := h1 v hv
  ext <;> simp [hu1, hu2, hv1, hv2]

/-- Exact coadjoint orbit dimension on `AffComplexLie`: `0` when `F` vanishes on `F₁` and `F₂`,
and `4` otherwise. -/
theorem coadjointOrbitDim_affComplexLie (F : Module.Dual ℝ AffComplexLie) :
    coadjointOrbitDim AffComplexLie F =
      if F AffComplexLie.F₁ = 0 ∧ F AffComplexLie.F₂ = 0 then 0 else 4 := by
  split_ifs with hF
  · have htop : (TauCeti.lieAnnihilator ℝ AffComplexLie F).toSubmodule = ⊤ := by
      rw [← Module.Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hbr : ⁅u, v⁆ = ⁅u, v⁆.b₁ • AffComplexLie.F₁ + ⁅u, v⁆.b₂ • AffComplexLie.F₂ := by
        ext <;> simp [AffComplexLie.F₁, AffComplexLie.F₂]
      rw [Module.Dual.kirillovForm_apply, hbr, map_add, map_smul, map_smul, hF.1, hF.2]
      simp
    rw [coadjointOrbitDim_def, htop]
    exact Module.finrank_zero_of_subsingleton
  · let p₁ := F AffComplexLie.F₁
    let p₂ := F AffComplexLie.F₂
    have hsq : p₁ ^ 2 + p₂ ^ 2 ≠ 0 := fun h0 ↦ hF
      ⟨by nlinarith [sq_nonneg p₁, sq_nonneg p₂], by nlinarith [sq_nonneg p₁, sq_nonneg p₂]⟩
    have hbot : (TauCeti.lieAnnihilator ℝ AffComplexLie F).toSubmodule = ⊥ := by
      rw [← Module.Dual.ker_kirillovForm, Submodule.eq_bot_iff]; intro u hu
      rw [LinearMap.mem_ker] at hu
      have h1 : F ⁅u, AffComplexLie.E₁⁆ = 0 := by
        simpa using LinearMap.congr_fun hu AffComplexLie.E₁
      have h2 : F ⁅u, AffComplexLie.E₂⁆ = 0 := by
        simpa using LinearMap.congr_fun hu AffComplexLie.E₂
      have h3 : F ⁅u, AffComplexLie.F₁⁆ = 0 := by
        simpa using LinearMap.congr_fun hu AffComplexLie.F₁
      have h4 : F ⁅u, AffComplexLie.F₂⁆ = 0 := by
        simpa using LinearMap.congr_fun hu AffComplexLie.F₂
      have eE₁ : ⁅u, AffComplexLie.E₁⁆ = (-u.b₁) • AffComplexLie.F₁ + (-u.b₂) • AffComplexLie.F₂ :=
        by ext <;> simp [AffComplexLie.E₁, AffComplexLie.F₁, AffComplexLie.F₂]
      have eE₂ : ⁅u, AffComplexLie.E₂⁆ = u.b₂ • AffComplexLie.F₁ + (-u.b₁) • AffComplexLie.F₂ :=
        by ext <;> simp [AffComplexLie.E₂, AffComplexLie.F₁, AffComplexLie.F₂]
      have eF₁ : ⁅u, AffComplexLie.F₁⁆ = u.a₁ • AffComplexLie.F₁ + u.a₂ • AffComplexLie.F₂ :=
        by ext <;> simp [AffComplexLie.F₁, AffComplexLie.F₂]
      have eF₂ : ⁅u, AffComplexLie.F₂⁆ = (-u.a₂) • AffComplexLie.F₁ + u.a₁ • AffComplexLie.F₂ :=
        by ext <;> simp [AffComplexLie.F₁, AffComplexLie.F₂]
      rw [eE₁, map_add, map_smul, map_smul] at h1
      rw [eE₂, map_add, map_smul, map_smul] at h2
      rw [eF₁, map_add, map_smul, map_smul] at h3
      rw [eF₂, map_add, map_smul, map_smul] at h4
      change (-u.b₁) * p₁ + (-u.b₂) * p₂ = 0 at h1
      change u.b₂ * p₁ + (-u.b₁) * p₂ = 0 at h2
      change u.a₁ * p₁ + u.a₂ * p₂ = 0 at h3
      change (-u.a₂) * p₁ + u.a₁ * p₂ = 0 at h4
      have ha1 : u.a₁ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination p₁ * h3 + p₂ * h4
      have ha2 : u.a₂ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination p₂ * h3 - p₁ * h4
      have hb1 : u.b₁ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination (-p₁) * h1 - p₂ * h2
      have hb2 : u.b₂ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination (-p₂) * h1 + p₁ * h2
      ext
      · exact (mul_eq_zero.mp ha1).resolve_right hsq
      · exact (mul_eq_zero.mp ha2).resolve_right hsq
      · exact (mul_eq_zero.mp hb1).resolve_right hsq
      · exact (mul_eq_zero.mp hb2).resolve_right hsq
    have hfr_ann : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ AffComplexLie F) = 0 := by
      change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ AffComplexLie F).toSubmodule = 0
      rw [hbot, finrank_bot]
    rw [coadjointOrbitDim_eq_finrank_sub, hfr_ann, finrank_affComplexLie]

/-- `AffComplexLie` (`aff(ℂ)`) is an indecomposable `4`-dimensional $\mathrm{MD}$-algebra with
`maxCoadjointOrbitDim AffComplexLie = 4` (its nonzero orbits equal the whole dimension `4`, so it
lies at the boundary `2 * 2 = 4` rather than strict `< 4`). -/
theorem isMD2knAlgebra_affComplexLie :
    IsMDnAlgebra 4 AffComplexLie ∧ maxCoadjointOrbitDim AffComplexLie = 4 ∧
      IsIndecomposable AffComplexLie := by
  have hmax : maxCoadjointOrbitDim AffComplexLie = 4 := by
    apply le_antisymm
    · exact maxCoadjointOrbitDim_le_finrank.trans finrank_affComplexLie.le
    · let F₀ : Module.Dual ℝ AffComplexLie := ⟨⟨fun u ↦ u.b₁, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have h4 : coadjointOrbitDim AffComplexLie F₀ = 4 := by
        rw [coadjointOrbitDim_affComplexLie]
        have hF : F₀ AffComplexLie.F₁ = 1 := rfl
        split_ifs with h
        · exfalso; linarith [h.1, hF]
        · rfl
      exact h4 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
  have hMD : IsMDAlgebra AffComplexLie := by
    rw [isMDAlgebra_def]; refine ⟨inferInstance, inferInstance, fun F ↦ ?_⟩
    rw [coadjointOrbitDim_affComplexLie, hmax]; split_ifs <;> simp
  have hcent : LieAlgebra.center ℝ AffComplexLie = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
    have h1 := hu AffComplexLie.E₁
    have h2 := hu AffComplexLie.F₁
    have hb1 : u.b₁ = 0 := by simpa [AffComplexLie.E₁] using congrArg AffComplexLie.b₁ h1
    have hb2 : u.b₂ = 0 := by simpa [AffComplexLie.E₁] using congrArg AffComplexLie.b₂ h1
    have ha1 : u.a₁ = 0 := by simpa [AffComplexLie.F₁] using congrArg AffComplexLie.b₁ h2
    have ha2 : u.a₂ = 0 := by simpa [AffComplexLie.F₁] using congrArg AffComplexLie.b₂ h2
    ext <;> simp [ha1, ha2, hb1, hb2]
  have hnt : Nontrivial AffComplexLie :=
    ⟨⟨AffComplexLie.E₁, 0, fun h ↦ by
      simpa [AffComplexLie.E₁] using congrArg AffComplexLie.a₁ h⟩⟩
  refine ⟨?_, hmax, isIndecomposable_of_center_eq_bot_of_mdFour hMD hmax hcent⟩
  rw [isMDnAlgebra_def]; exact ⟨hMD, finrank_affComplexLie⟩

/-- The `2m`-dimensional real Lie algebra `G_{2m}` (`2 ≤ m`), modeled on
`(t₁, t₂, a, b)` with `t₁, t₂ : ℝ` (`X₁, X₂`) and `a, b : Fin (m - 1) → ℝ`
(`X_{2j-1}, X_{2j}` for `2 ≤ j ≤ m`). -/
@[ext]
structure MD4EvenFamily (m : ℕ) where
  /-- Coordinate along `X₁`. -/
  t₁ : ℝ
  /-- Coordinate along `X₂`. -/
  t₂ : ℝ
  /-- Coordinates along `X_{2j-1}` (`2 ≤ j ≤ m`). -/
  a : Fin (m - 1) → ℝ
  /-- Coordinates along `X_{2j}` (`2 ≤ j ≤ m`). -/
  b : Fin (m - 1) → ℝ

namespace MD4EvenFamily
section ModuleAndLie
variable {m : ℕ}

instance : Zero (MD4EvenFamily m) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (MD4EvenFamily m) :=
  ⟨fun u v ↦ ⟨u.t₁ + v.t₁, u.t₂ + v.t₂, u.a + v.a, u.b + v.b⟩⟩
instance : Neg (MD4EvenFamily m) := ⟨fun u ↦ ⟨-u.t₁, -u.t₂, -u.a, -u.b⟩⟩
instance : Sub (MD4EvenFamily m) :=
  ⟨fun u v ↦ ⟨u.t₁ - v.t₁, u.t₂ - v.t₂, u.a - v.a, u.b - v.b⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (MD4EvenFamily m) :=
  ⟨fun c u ↦ ⟨c • u.t₁, c • u.t₂, c • u.a, c • u.b⟩⟩

@[simp, grind =] theorem zero_t₁ : (0 : MD4EvenFamily m).t₁ = 0 := rfl
@[simp, grind =] theorem zero_t₂ : (0 : MD4EvenFamily m).t₂ = 0 := rfl
@[simp, grind =] theorem zero_a : (0 : MD4EvenFamily m).a = 0 := rfl
@[simp, grind =] theorem zero_b : (0 : MD4EvenFamily m).b = 0 := rfl
@[simp, grind =] theorem add_t₁ (u v : MD4EvenFamily m) : (u + v).t₁ = u.t₁ + v.t₁ := rfl
@[simp, grind =] theorem add_t₂ (u v : MD4EvenFamily m) : (u + v).t₂ = u.t₂ + v.t₂ := rfl
@[simp, grind =] theorem add_a (u v : MD4EvenFamily m) : (u + v).a = u.a + v.a := rfl
@[simp, grind =] theorem add_b (u v : MD4EvenFamily m) : (u + v).b = u.b + v.b := rfl
@[simp, grind =] theorem neg_t₁ (u : MD4EvenFamily m) : (-u).t₁ = -u.t₁ := rfl
@[simp, grind =] theorem neg_t₂ (u : MD4EvenFamily m) : (-u).t₂ = -u.t₂ := rfl
@[simp, grind =] theorem neg_a (u : MD4EvenFamily m) : (-u).a = -u.a := rfl
@[simp, grind =] theorem neg_b (u : MD4EvenFamily m) : (-u).b = -u.b := rfl
@[simp, grind =] theorem sub_t₁ (u v : MD4EvenFamily m) : (u - v).t₁ = u.t₁ - v.t₁ := rfl
@[simp, grind =] theorem sub_t₂ (u v : MD4EvenFamily m) : (u - v).t₂ = u.t₂ - v.t₂ := rfl
@[simp, grind =] theorem sub_a (u v : MD4EvenFamily m) : (u - v).a = u.a - v.a := rfl
@[simp, grind =] theorem sub_b (u v : MD4EvenFamily m) : (u - v).b = u.b - v.b := rfl
@[simp, grind =]
theorem smul_t₁ {S : Type*} [SMul S ℝ] (c : S) (u : MD4EvenFamily m) :
    (c • u).t₁ = c • u.t₁ := rfl
@[simp, grind =]
theorem smul_t₂ {S : Type*} [SMul S ℝ] (c : S) (u : MD4EvenFamily m) :
    (c • u).t₂ = c • u.t₂ := rfl
@[simp, grind =]
theorem smul_a {S : Type*} [SMul S ℝ] (c : S) (u : MD4EvenFamily m) :
    (c • u).a = c • u.a := rfl
@[simp, grind =]
theorem smul_b {S : Type*} [SMul S ℝ] (c : S) (u : MD4EvenFamily m) :
    (c • u).b = c • u.b := rfl

instance instAddCommGroup : AddCommGroup (MD4EvenFamily m) :=
  Function.Injective.addCommGroup
    (fun u : MD4EvenFamily m ↦ ((u.t₁, u.t₂), (u.a, u.b)))
    (fun u v h ↦ by
      cases u; cases v
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem sum_t₁ {ι : Type*} (s : Finset ι) (f : ι → MD4EvenFamily m) :
    (∑ i ∈ s, f i).t₁ = ∑ i ∈ s, (f i).t₁ := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [Finset.sum_insert h, ih]
@[simp] theorem sum_t₂ {ι : Type*} (s : Finset ι) (f : ι → MD4EvenFamily m) :
    (∑ i ∈ s, f i).t₂ = ∑ i ∈ s, (f i).t₂ := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [Finset.sum_insert h, ih]
@[simp] theorem sum_a {ι : Type*} (s : Finset ι) (f : ι → MD4EvenFamily m) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [Finset.sum_insert h, ih]
@[simp] theorem sum_b {ι : Type*} (s : Finset ι) (f : ι → MD4EvenFamily m) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [Finset.sum_insert h, ih]

instance instModule : Module ℝ (MD4EvenFamily m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket (MD4EvenFamily m) (MD4EvenFamily m) where
  bracket u v :=
    ⟨0, 0,
      fun i ↦ (u.t₁ * v.a i - v.t₁ * u.a i) - (u.t₂ * v.b i - v.t₂ * u.b i),
      fun i ↦ (u.t₁ * v.b i - v.t₁ * u.b i) + (u.t₂ * v.a i - v.t₂ * u.a i)⟩

@[simp, grind =] theorem lie_t₁ (u v : MD4EvenFamily m) : ⁅u, v⁆.t₁ = 0 := rfl
@[simp, grind =] theorem lie_t₂ (u v : MD4EvenFamily m) : ⁅u, v⁆.t₂ = 0 := rfl
@[simp, grind =] theorem lie_a (u v : MD4EvenFamily m) (i : Fin (m - 1)) :
    ⁅u, v⁆.a i = (u.t₁ * v.a i - v.t₁ * u.a i) - (u.t₂ * v.b i - v.t₂ * u.b i) := rfl
@[simp, grind =] theorem lie_b (u v : MD4EvenFamily m) (i : Fin (m - 1)) :
    ⁅u, v⁆.b i = (u.t₁ * v.b i - v.t₁ * u.b i) + (u.t₂ * v.a i - v.t₂ * u.a i) := rfl

instance instLieRing : LieRing (MD4EvenFamily m) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance instLieAlgebra : LieAlgebra ℝ (MD4EvenFamily m) where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Coordinate linear equivalence `MD4EvenFamily m ≃ₗ[ℝ] (Fin 2 ⊕ Fin (m - 1) ⊕ Fin (m - 1) → ℝ)`.
-/
def equivFun (m : ℕ) :
    MD4EvenFamily m ≃ₗ[ℝ] (Fin 2 ⊕ Fin (m - 1) ⊕ Fin (m - 1) → ℝ) where
  toFun u := Sum.elim ![u.t₁, u.t₂] (Sum.elim u.a u.b)
  invFun f :=
    ⟨f (Sum.inl 0), f (Sum.inl 1), fun i ↦ f (Sum.inr (Sum.inl i)),
      fun i ↦ f (Sum.inr (Sum.inr i))⟩
  left_inv _ := rfl
  right_inv f := by rcases funext_iff with _; ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl
  map_add' _ _ := by ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl
  map_smul' _ _ := by ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl

/-- Standard basis of `MD4EvenFamily m`. -/
noncomputable def basis (m : ℕ) :
    Module.Basis (Fin 2 ⊕ Fin (m - 1) ⊕ Fin (m - 1)) ℝ (MD4EvenFamily m) :=
  Module.Basis.ofEquivFun (equivFun m)

instance instFiniteDimensional (m : ℕ) : FiniteDimensional ℝ (MD4EvenFamily m) :=
  Module.Finite.equiv (equivFun m).symm

/-- Acting generator `X₁` of `MD4EvenFamily m`. -/
def X₁ (m : ℕ) : MD4EvenFamily m := ⟨1, 0, 0, 0⟩
/-- Acting generator `X₂` of `MD4EvenFamily m`. -/
def X₂ (m : ℕ) : MD4EvenFamily m := ⟨0, 1, 0, 0⟩
/-- Generator `X_{2j-1}` indexed by `i : Fin (m - 1)`. -/
def A (m : ℕ) (i : Fin (m - 1)) : MD4EvenFamily m := ⟨0, 0, Pi.single i 1, 0⟩
/-- Generator `X_{2j}` indexed by `i : Fin (m - 1)`. -/
def B (m : ℕ) (i : Fin (m - 1)) : MD4EvenFamily m := ⟨0, 0, 0, Pi.single i 1⟩

@[simp, grind =] theorem lie_X₁_X₂ : ⁅X₁ m, X₂ m⁆ = 0 := by ext <;> simp [X₁, X₂]
@[simp, grind =] theorem lie_X₁_A (i : Fin (m - 1)) : ⁅X₁ m, A m i⁆ = A m i := by
  ext <;> simp [X₁, A]
@[simp, grind =] theorem lie_X₁_B (i : Fin (m - 1)) : ⁅X₁ m, B m i⁆ = B m i := by
  ext <;> simp [X₁, B]
@[simp, grind =] theorem lie_X₂_A (i : Fin (m - 1)) : ⁅X₂ m, A m i⁆ = B m i := by
  ext <;> simp [X₂, A, B]
@[simp, grind =] theorem lie_X₂_B (i : Fin (m - 1)) : ⁅X₂ m, B m i⁆ = -A m i := by
  ext <;> simp [X₂, A, B]
@[simp, grind =] theorem lie_A_A (i j : Fin (m - 1)) : ⁅A m i, A m j⁆ = 0 := by
  ext <;> simp [A]
@[simp, grind =] theorem lie_A_B (i j : Fin (m - 1)) : ⁅A m i, B m j⁆ = 0 := by
  ext <;> simp [A, B]
@[simp, grind =] theorem lie_B_B (i j : Fin (m - 1)) : ⁅B m i, B m j⁆ = 0 := by
  ext <;> simp [B]

end ModuleAndLie
end MD4EvenFamily

/-- For `1 ≤ m`, `MD4EvenFamily m` has real dimension `2 * m`. -/
theorem finrank_md4EvenFamily {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (MD4EvenFamily m) = 2 * m := by
  rw [Module.finrank_eq_card_basis (MD4EvenFamily.basis m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- `MD4EvenFamily m` is solvable (`derivedSeries ℝ (MD4EvenFamily m) 2 = ⊥`). -/
instance instIsSolvableMD4EvenFamily (m : ℕ) : LieAlgebra.IsSolvable (MD4EvenFamily m) := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  have h1 : ∀ w : MD4EvenFamily m, w ∈ LieAlgebra.derivedSeries ℝ (MD4EvenFamily m) 1 →
      w.t₁ = 0 ∧ w.t₂ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ (MD4EvenFamily m) 1 :
        Submodule ℝ (MD4EvenFamily m)) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.t₁ = 0 ∧ z.t₂ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw'
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := h1 u hu
  obtain ⟨hv1, hv2⟩ := h1 v hv
  ext <;> simp [hu1, hu2, hv1, hv2]

/-- Exact coadjoint orbit dimension on `MD4EvenFamily m`: `0` when `F` vanishes on all `A i` and
`B i`, and `4` otherwise. -/
theorem coadjointOrbitDim_md4EvenFamily {m : ℕ} (hm : 2 ≤ m)
    (F : Module.Dual ℝ (MD4EvenFamily m)) :
    coadjointOrbitDim (MD4EvenFamily m) F =
      if ∀ i : Fin (m - 1),
          F (MD4EvenFamily.A m i) = 0 ∧ F (MD4EvenFamily.B m i) = 0 then 0 else 4 := by
  let S : Submodule ℝ (MD4EvenFamily m) := LinearMap.ker
    ({ toFun := fun u ↦ (u.t₁, u.t₂)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : MD4EvenFamily m →ₗ[ℝ] ℝ × ℝ)
  have hS_fr : Module.finrank ℝ S = 2 * m - 2 := by
    let eS : S ≃ₗ[ℝ] (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ) :=
      { toFun := fun u ↦ (u.1.a, u.1.b)
        invFun := fun p ↦ ⟨⟨0, 0, p.1, p.2⟩, rfl⟩
        left_inv := fun u ↦ Subtype.ext <| by
          have h1 : u.1.t₁ = 0 := congrArg Prod.fst u.2
          have h2 : u.1.t₂ = 0 := congrArg Prod.snd u.2
          ext <;> simp [h1, h2]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eS.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]; omega
  split_ifs with hF
  · have htop : (TauCeti.lieAnnihilator ℝ (MD4EvenFamily m) F).toSubmodule = ⊤ := by
      rw [← Module.Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hbr : ⁅u, v⁆ = (∑ i : Fin (m - 1), ⁅u, v⁆.a i • MD4EvenFamily.A m i) +
          (∑ i : Fin (m - 1), ⁅u, v⁆.b i • MD4EvenFamily.B m i) := by
        ext k
        · simp [MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [MD4EvenFamily.A, MD4EvenFamily.B, Finset.sum_apply, Pi.single_apply]
        · simp [MD4EvenFamily.A, MD4EvenFamily.B, Finset.sum_apply, Pi.single_apply]
      rw [Module.Dual.kirillovForm_apply, hbr, map_add, map_sum, map_sum]
      simp [map_smul, fun i ↦ (hF i).1, fun i ↦ (hF i).2]
    rw [coadjointOrbitDim_def, htop]
    exact Module.finrank_zero_of_subsingleton
  · push Not at hF
    obtain ⟨i₀, hi₀⟩ := hF
    let p₁ := F (MD4EvenFamily.A m i₀)
    let p₂ := F (MD4EvenFamily.B m i₀)
    have hsq : p₁ ^ 2 + p₂ ^ 2 ≠ 0 := fun h0 ↦ by
      apply hi₀
      · nlinarith [sq_nonneg p₁, sq_nonneg p₂]
      · nlinarith [sq_nonneg p₁, sq_nonneg p₂]
    let φ : S →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun u ↦
          (F ⁅u.1, MD4EvenFamily.X₁ m⁆, F ⁅u.1, MD4EvenFamily.X₂ m⁆)
        map_add' := fun _ _ ↦ by simp [add_lie]
        map_smul' := fun _ _ ↦ by simp [smul_lie] }
    have hker_S : (LinearMap.ker φ).map S.subtype =
        (TauCeti.lieAnnihilator ℝ (MD4EvenFamily m) F).toSubmodule := by
      rw [← Module.Dual.ker_kirillovForm]; apply le_antisymm
      · rintro w ⟨u, hu, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun v ↦ ?_
        rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        have hu1 : u.1.t₁ = 0 := congrArg Prod.fst u.2
        have hu2 : u.1.t₂ = 0 := congrArg Prod.snd u.2
        have hv_eq : v = v.t₁ • MD4EvenFamily.X₁ m + v.t₂ • MD4EvenFamily.X₂ m +
            (⟨0, 0, v.a, v.b⟩ : MD4EvenFamily m) := by
          ext <;> simp [MD4EvenFamily.X₁, MD4EvenFamily.X₂]
        have hS0 : ⁅u.1, (⟨0, 0, v.a, v.b⟩ : MD4EvenFamily m)⁆ = 0 := by
          ext <;> simp [hu1, hu2]
        have hf1 : F ⁅u.1, MD4EvenFamily.X₁ m⁆ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hu)
        have hf2 : F ⁅u.1, MD4EvenFamily.X₂ m⁆ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hu)
        rw [hv_eq, lie_add, lie_add, lie_smul, lie_smul, hS0, add_zero, map_add, map_smul,
          map_smul, hf1, hf2, smul_zero, smul_zero, add_zero]
      · intro u hu; rw [LinearMap.mem_ker] at hu
        have hu1_mem : u ∈ S := by
          have hA : F ⁅u, MD4EvenFamily.A m i₀⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4EvenFamily.A m i₀)
          have hB : F ⁅u, MD4EvenFamily.B m i₀⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4EvenFamily.B m i₀)
          have eA : ⁅u, MD4EvenFamily.A m i₀⁆ =
              u.t₁ • MD4EvenFamily.A m i₀ + u.t₂ • MD4EvenFamily.B m i₀ := by
            ext k
            · simp [MD4EvenFamily.A, MD4EvenFamily.B]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
          have eB : ⁅u, MD4EvenFamily.B m i₀⁆ =
              (-u.t₂) • MD4EvenFamily.A m i₀ + u.t₁ • MD4EvenFamily.B m i₀ := by
            ext k
            · simp [MD4EvenFamily.A, MD4EvenFamily.B]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
            · simp [MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
          rw [eA, map_add, map_smul, map_smul] at hA
          rw [eB, map_add, map_smul, map_smul] at hB
          change u.t₁ * p₁ + u.t₂ * p₂ = 0 at hA
          change (-u.t₂) * p₁ + u.t₁ * p₂ = 0 at hB
          have ht1 : u.t₁ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination p₁ * hA + p₂ * hB
          have ht2 : u.t₂ * (p₁ ^ 2 + p₂ ^ 2) = 0 := by linear_combination p₂ * hA - p₁ * hB
          rw [LinearMap.mem_ker]
          exact Prod.ext ((mul_eq_zero.mp ht1).resolve_right hsq)
            ((mul_eq_zero.mp ht2).resolve_right hsq)
        refine Submodule.mem_map.mpr ⟨⟨u, hu1_mem⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        exact Prod.ext (by simpa [φ] using LinearMap.congr_fun hu (MD4EvenFamily.X₁ m))
          (by simpa [φ] using LinearMap.congr_fun hu (MD4EvenFamily.X₂ m))
    have hsurj : Function.Surjective φ := by
      rintro ⟨c₁, c₂⟩
      let d := p₁ ^ 2 + p₂ ^ 2
      let u : S := ⟨⟨0, 0,
        fun i ↦ if i = i₀ then (-c₁ * p₁ - c₂ * p₂) / d else 0,
        fun i ↦ if i = i₀ then (-c₁ * p₂ + c₂ * p₁) / d else 0⟩, rfl⟩
      refine ⟨u, ?_⟩
      have eX₁ : ⁅u.1, MD4EvenFamily.X₁ m⁆ =
          ((-c₁ * p₁ - c₂ * p₂) / d) • (-MD4EvenFamily.A m i₀) +
          ((-c₁ * p₂ + c₂ * p₁) / d) • (-MD4EvenFamily.B m i₀) := by
        ext k
        · simp [u, MD4EvenFamily.X₁, MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [u, MD4EvenFamily.X₁, MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [u, MD4EvenFamily.X₁, MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
        · simp [u, MD4EvenFamily.X₁, MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
      have eX₂ : ⁅u.1, MD4EvenFamily.X₂ m⁆ =
          ((-c₁ * p₂ + c₂ * p₁) / d) • MD4EvenFamily.A m i₀ +
          ((-c₁ * p₁ - c₂ * p₂) / d) • (-MD4EvenFamily.B m i₀) := by
        ext k
        · simp [u, MD4EvenFamily.X₂, MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [u, MD4EvenFamily.X₂, MD4EvenFamily.A, MD4EvenFamily.B]
        · simp [u, MD4EvenFamily.X₂, MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
        · simp [u, MD4EvenFamily.X₂, MD4EvenFamily.A, MD4EvenFamily.B, Pi.single_apply]
      ext
      · change F ⁅u.1, MD4EvenFamily.X₁ m⁆ = c₁
        rw [eX₁, map_add, map_smul, map_smul, map_neg, map_neg]
        change ((-c₁ * p₁ - c₂ * p₂) / d) * (-p₁) + ((-c₁ * p₂ + c₂ * p₁) / d) * (-p₂) = c₁
        dsimp only [d]; field_simp [hsq]; ring
      · change F ⁅u.1, MD4EvenFamily.X₂ m⁆ = c₂
        rw [eX₂, map_add, map_smul, map_smul, map_neg]
        change ((-c₁ * p₂ + c₂ * p₁) / d) * p₁ + ((-c₁ * p₁ - c₂ * p₂) / d) * (-p₂) = c₂
        dsimp only [d]; field_simp [hsq]; ring
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      hS_fr] at hrk
    have hker_fr : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4EvenFamily m) F) = 2 * m - 4 := by
      change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4EvenFamily m) F).toSubmodule = 2 * m - 4
      rw [← hker_S,
        (Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq.symm]
      omega
    rw [coadjointOrbitDim_eq_finrank_sub, finrank_md4EvenFamily (by omega), hker_fr]
    omega

/-- For `2 ≤ m`, `MD4EvenFamily m` ($\mathcal{G}_{2m}$) is an `MD`-algebra of dimension `2m`
with maximal coadjoint orbit dimension `4`, and is indecomposable (when `3 ≤ m`, it satisfies
`IsMD2knAlgebra 2 (2 * m) (MD4EvenFamily m)`). -/
theorem isMD2knAlgebra_md4EvenFamily {m : ℕ} (hm : 2 ≤ m) :
    IsMDnAlgebra (2 * m) (MD4EvenFamily m) ∧ maxCoadjointOrbitDim (MD4EvenFamily m) = 4 ∧
      IsIndecomposable (MD4EvenFamily m) := by
  let i0 : Fin (m - 1) := ⟨0, by omega⟩
  have hmax : maxCoadjointOrbitDim (MD4EvenFamily m) = 4 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := MD4EvenFamily m)
      rw [← hF, coadjointOrbitDim_md4EvenFamily hm]; split_ifs <;> omega
    · let F₀ : Module.Dual ℝ (MD4EvenFamily m) :=
        ⟨⟨fun u ↦ u.a i0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have h4 : coadjointOrbitDim (MD4EvenFamily m) F₀ = 4 := by
        rw [coadjointOrbitDim_md4EvenFamily hm]
        have hF : F₀ (MD4EvenFamily.A m i0) = 1 := by simp [F₀, MD4EvenFamily.A]
        split_ifs with h
        · exfalso; linarith [(h i0).1, hF]
        · rfl
      exact h4 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
  have hMD : IsMDAlgebra (MD4EvenFamily m) := by
    rw [isMDAlgebra_def]; refine ⟨inferInstance, inferInstance, fun F ↦ ?_⟩
    rw [coadjointOrbitDim_md4EvenFamily hm, hmax]; split_ifs <;> simp
  have hcent : LieAlgebra.center ℝ (MD4EvenFamily m) = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
    have h1 := hu (MD4EvenFamily.X₁ m)
    have hA := hu (MD4EvenFamily.A m i0)
    have hta : u.a = 0 := by
      ext i; simpa [MD4EvenFamily.X₁] using congrArg (fun w : MD4EvenFamily m ↦ w.a i) h1
    have htb : u.b = 0 := by
      ext i; simpa [MD4EvenFamily.X₁] using congrArg (fun w : MD4EvenFamily m ↦ w.b i) h1
    have ht1 : u.t₁ = 0 := by
      simpa [MD4EvenFamily.A, Pi.single_apply] using
        congrArg (fun w : MD4EvenFamily m ↦ w.a i0) hA
    have ht2 : u.t₂ = 0 := by
      simpa [MD4EvenFamily.A, Pi.single_apply] using
        congrArg (fun w : MD4EvenFamily m ↦ w.b i0) hA
    ext <;> simp [hta, htb, ht1, ht2]
  have hnt : Nontrivial (MD4EvenFamily m) :=
    ⟨⟨MD4EvenFamily.X₁ m, 0, fun h ↦ by
      simpa [MD4EvenFamily.X₁] using congrArg MD4EvenFamily.t₁ h⟩⟩
  refine ⟨?_, hmax, isIndecomposable_of_center_eq_bot_of_mdFour hMD hmax hcent⟩
  rw [isMDnAlgebra_def]
  exact ⟨hMD, finrank_md4EvenFamily (by omega)⟩

/-- For `3 ≤ m`, `MD4EvenFamily m` ($\mathcal{G}_{2m}$) satisfies
`IsMD2knAlgebra 2 (2 * m) (MD4EvenFamily m)` and `IsIndecomposable (MD4EvenFamily m)`. -/
theorem isMD2knAlgebra_md4EvenFamily_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    IsMD2knAlgebra 2 (2 * m) (MD4EvenFamily m) ∧ IsIndecomposable (MD4EvenFamily m) := by
  obtain ⟨hMDn, hmax, hInd⟩ := isMD2knAlgebra_md4EvenFamily (by omega : 2 ≤ m)
  rw [isMD2knAlgebra_def]
  exact ⟨⟨hMDn, by decide, by omega, hmax⟩, hInd⟩

/-- The `(2m + 1)`-dimensional real Lie algebra `G_{2m + 1}` (`2 ≤ m`), modeled
on `(t₁, t₂, a, b, z)` with `t₁, t₂, z : ℝ` (`X₁, X₂, X_{2m+1}`) and `a, b : Fin (m - 1) → ℝ`
(`X_{2j-1}, X_{2j}` for `2 ≤ j ≤ m`). -/
@[ext]
structure MD4OddFamily (m : ℕ) where
  /-- Coordinate along `X₁`. -/
  t₁ : ℝ
  /-- Coordinate along `X₂`. -/
  t₂ : ℝ
  /-- Coordinates along `X_{2j-1}` (`2 ≤ j ≤ m`). -/
  a : Fin (m - 1) → ℝ
  /-- Coordinates along `X_{2j}` (`2 ≤ j ≤ m`). -/
  b : Fin (m - 1) → ℝ
  /-- Coordinate along `X_{2m+1}`. -/
  z : ℝ

namespace MD4OddFamily
section ModuleAndLie
variable {m : ℕ}

instance : Zero (MD4OddFamily m) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add (MD4OddFamily m) :=
  ⟨fun u v ↦ ⟨u.t₁ + v.t₁, u.t₂ + v.t₂, u.a + v.a, u.b + v.b, u.z + v.z⟩⟩
instance : Neg (MD4OddFamily m) := ⟨fun u ↦ ⟨-u.t₁, -u.t₂, -u.a, -u.b, -u.z⟩⟩
instance : Sub (MD4OddFamily m) :=
  ⟨fun u v ↦ ⟨u.t₁ - v.t₁, u.t₂ - v.t₂, u.a - v.a, u.b - v.b, u.z - v.z⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (MD4OddFamily m) :=
  ⟨fun c u ↦ ⟨c • u.t₁, c • u.t₂, c • u.a, c • u.b, c • u.z⟩⟩

@[simp, grind =] theorem zero_t₁ : (0 : MD4OddFamily m).t₁ = 0 := rfl
@[simp, grind =] theorem zero_t₂ : (0 : MD4OddFamily m).t₂ = 0 := rfl
@[simp, grind =] theorem zero_a : (0 : MD4OddFamily m).a = 0 := rfl
@[simp, grind =] theorem zero_b : (0 : MD4OddFamily m).b = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : MD4OddFamily m).z = 0 := rfl
@[simp, grind =] theorem add_t₁ (u v : MD4OddFamily m) : (u + v).t₁ = u.t₁ + v.t₁ := rfl
@[simp, grind =] theorem add_t₂ (u v : MD4OddFamily m) : (u + v).t₂ = u.t₂ + v.t₂ := rfl
@[simp, grind =] theorem add_a (u v : MD4OddFamily m) : (u + v).a = u.a + v.a := rfl
@[simp, grind =] theorem add_b (u v : MD4OddFamily m) : (u + v).b = u.b + v.b := rfl
@[simp, grind =] theorem add_z (u v : MD4OddFamily m) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem neg_t₁ (u : MD4OddFamily m) : (-u).t₁ = -u.t₁ := rfl
@[simp, grind =] theorem neg_t₂ (u : MD4OddFamily m) : (-u).t₂ = -u.t₂ := rfl
@[simp, grind =] theorem neg_a (u : MD4OddFamily m) : (-u).a = -u.a := rfl
@[simp, grind =] theorem neg_b (u : MD4OddFamily m) : (-u).b = -u.b := rfl
@[simp, grind =] theorem neg_z (u : MD4OddFamily m) : (-u).z = -u.z := rfl
@[simp, grind =] theorem sub_t₁ (u v : MD4OddFamily m) : (u - v).t₁ = u.t₁ - v.t₁ := rfl
@[simp, grind =] theorem sub_t₂ (u v : MD4OddFamily m) : (u - v).t₂ = u.t₂ - v.t₂ := rfl
@[simp, grind =] theorem sub_a (u v : MD4OddFamily m) : (u - v).a = u.a - v.a := rfl
@[simp, grind =] theorem sub_b (u v : MD4OddFamily m) : (u - v).b = u.b - v.b := rfl
@[simp, grind =] theorem sub_z (u v : MD4OddFamily m) : (u - v).z = u.z - v.z := rfl
@[simp, grind =] theorem smul_t₁ {S : Type*} [SMul S ℝ] (c : S) (u : MD4OddFamily m) :
    (c • u).t₁ = c • u.t₁ := rfl
@[simp, grind =] theorem smul_t₂ {S : Type*} [SMul S ℝ] (c : S) (u : MD4OddFamily m) :
    (c • u).t₂ = c • u.t₂ := rfl
@[simp, grind =] theorem smul_a {S : Type*} [SMul S ℝ] (c : S) (u : MD4OddFamily m) :
    (c • u).a = c • u.a := rfl
@[simp, grind =] theorem smul_b {S : Type*} [SMul S ℝ] (c : S) (u : MD4OddFamily m) :
    (c • u).b = c • u.b := rfl
@[simp, grind =] theorem smul_z {S : Type*} [SMul S ℝ] (c : S) (u : MD4OddFamily m) :
    (c • u).z = c • u.z := rfl

instance instAddCommGroup : AddCommGroup (MD4OddFamily m) :=
  Function.Injective.addCommGroup
    (fun u : MD4OddFamily m ↦ ((u.t₁, u.t₂, u.z), (u.a, u.b)))
    (fun u v h ↦ by
      cases u; cases v
      obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (MD4OddFamily m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket (MD4OddFamily m) (MD4OddFamily m) where
  bracket u v :=
    ⟨0, 0,
      fun i ↦ (u.t₁ * v.a i - v.t₁ * u.a i) - (u.t₂ * v.b i - v.t₂ * u.b i),
      fun i ↦ (u.t₁ * v.b i - v.t₁ * u.b i) + (u.t₂ * v.a i - v.t₂ * u.a i),
      2 * (u.t₁ * v.z - v.t₁ * u.z) +
        if hm : 0 < m - 1 then u.a ⟨0, hm⟩ * v.b ⟨0, hm⟩ - u.b ⟨0, hm⟩ * v.a ⟨0, hm⟩ else 0⟩

@[simp, grind =] theorem lie_t₁ (u v : MD4OddFamily m) : ⁅u, v⁆.t₁ = 0 := rfl
@[simp, grind =] theorem lie_t₂ (u v : MD4OddFamily m) : ⁅u, v⁆.t₂ = 0 := rfl
@[simp, grind =] theorem lie_a (u v : MD4OddFamily m) (i : Fin (m - 1)) :
    ⁅u, v⁆.a i = (u.t₁ * v.a i - v.t₁ * u.a i) - (u.t₂ * v.b i - v.t₂ * u.b i) := rfl
@[simp, grind =] theorem lie_b (u v : MD4OddFamily m) (i : Fin (m - 1)) :
    ⁅u, v⁆.b i = (u.t₁ * v.b i - v.t₁ * u.b i) + (u.t₂ * v.a i - v.t₂ * u.a i) := rfl
@[simp, grind =] theorem lie_z (u v : MD4OddFamily m) :
    ⁅u, v⁆.z = 2 * (u.t₁ * v.z - v.t₁ * u.z) +
      if hm : 0 < m - 1 then u.a ⟨0, hm⟩ * v.b ⟨0, hm⟩ - u.b ⟨0, hm⟩ * v.a ⟨0, hm⟩ else 0 := rfl

instance instLieRing : LieRing (MD4OddFamily m) where
  add_lie _ _ _ := by
    ext <;> [simp; simp; (simp; ring); (simp; ring); (simp; split_ifs <;> ring)]
  lie_add _ _ _ := by
    ext <;> [simp; simp; (simp; ring); (simp; ring); (simp; split_ifs <;> ring)]
  lie_self x := by
    ext
    · simp
    · simp
    · simp
    · simp
    · change 2 * (x.t₁ * x.z - x.t₁ * x.z) +
        (if hm : 0 < m - 1 then x.a ⟨0, hm⟩ * x.b ⟨0, hm⟩ - x.b ⟨0, hm⟩ * x.a ⟨0, hm⟩ else 0) = 0
      split_ifs <;> ring
  leibniz_lie _ _ _ := by
    ext <;> [simp; simp; (simp; ring); (simp; ring); (simp; split_ifs <;> ring)]

instance instLieAlgebra : LieAlgebra ℝ (MD4OddFamily m) where
  lie_smul _ _ _ := by
    ext <;> [simp; simp; (simp; ring); (simp; ring); (simp; split_ifs <;> ring)]

/-- Coordinate linear equivalence `MD4OddFamily m ≃ₗ[ℝ] (Fin 3 ⊕ Fin (m - 1) ⊕ Fin (m - 1) → ℝ)`.
-/
def equivFun (m : ℕ) :
    MD4OddFamily m ≃ₗ[ℝ] (Fin 3 ⊕ Fin (m - 1) ⊕ Fin (m - 1) → ℝ) where
  toFun u := Sum.elim ![u.t₁, u.t₂, u.z] (Sum.elim u.a u.b)
  invFun f :=
    ⟨f (Sum.inl 0), f (Sum.inl 1), fun i ↦ f (Sum.inr (Sum.inl i)),
      fun i ↦ f (Sum.inr (Sum.inr i)), f (Sum.inl 2)⟩
  left_inv _ := rfl
  right_inv f := by ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl
  map_add' _ _ := by ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl
  map_smul' _ _ := by ext p; rcases p with k | (i | i) <;>
    first | (fin_cases k <;> rfl) | rfl

/-- Standard basis of `MD4OddFamily m`. -/
noncomputable def basis (m : ℕ) :
    Module.Basis (Fin 3 ⊕ Fin (m - 1) ⊕ Fin (m - 1)) ℝ (MD4OddFamily m) :=
  Module.Basis.ofEquivFun (equivFun m)

instance instFiniteDimensional (m : ℕ) : FiniteDimensional ℝ (MD4OddFamily m) :=
  Module.Finite.equiv (equivFun m).symm

/-- Acting generator `X₁` of `MD4OddFamily m`. -/
def X₁ (m : ℕ) : MD4OddFamily m := ⟨1, 0, 0, 0, 0⟩
/-- Acting generator `X₂` of `MD4OddFamily m`. -/
def X₂ (m : ℕ) : MD4OddFamily m := ⟨0, 1, 0, 0, 0⟩
/-- Derived generator `X_{2m+1}` of `MD4OddFamily m`. -/
def Z (m : ℕ) : MD4OddFamily m := ⟨0, 0, 0, 0, 1⟩
/-- Generator `X_{2j-1}` indexed by `i : Fin (m - 1)`. -/
def A (m : ℕ) (i : Fin (m - 1)) : MD4OddFamily m := ⟨0, 0, Pi.single i 1, 0, 0⟩
/-- Generator `X_{2j}` indexed by `i : Fin (m - 1)`. -/
def B (m : ℕ) (i : Fin (m - 1)) : MD4OddFamily m := ⟨0, 0, 0, Pi.single i 1, 0⟩

@[simp, grind =] theorem lie_X₁_X₂ : ⁅X₁ m, X₂ m⁆ = 0 := by ext <;> simp [X₁, X₂]
@[simp, grind =] theorem lie_X₁_Z : ⁅X₁ m, Z m⁆ = (2 : ℝ) • Z m := by
  ext <;> [simp [X₁, Z]; simp [X₁, Z]; simp [X₁, Z]; simp [X₁, Z]; simp [X₁, Z]]
@[simp, grind =] theorem lie_X₂_Z : ⁅X₂ m, Z m⁆ = 0 := by ext <;> simp [X₂, Z]
@[simp, grind =] theorem lie_X₁_A (i : Fin (m - 1)) : ⁅X₁ m, A m i⁆ = A m i := by
  ext <;> [simp [X₁, A]; simp [X₁, A]; simp [X₁, A]; simp [X₁, A]; simp [X₁, A]]
@[simp, grind =] theorem lie_X₁_B (i : Fin (m - 1)) : ⁅X₁ m, B m i⁆ = B m i := by
  ext <;> [simp [X₁, B]; simp [X₁, B]; simp [X₁, B]; simp [X₁, B]; simp [X₁, B]]
@[simp, grind =] theorem lie_X₂_A (i : Fin (m - 1)) : ⁅X₂ m, A m i⁆ = B m i := by
  ext <;> [simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]]
@[simp, grind =] theorem lie_X₂_B (i : Fin (m - 1)) : ⁅X₂ m, B m i⁆ = -A m i := by
  ext <;> [simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]; simp [X₂, A, B]]
@[simp, grind =] theorem lie_A0_B0 (hm : 0 < m - 1) :
    ⁅A m ⟨0, hm⟩, B m ⟨0, hm⟩⁆ = Z m := by
  ext <;> [simp [A, B, Z]; simp [A, B, Z]; simp [A, B, Z]; simp [A, B, Z];
    simp [A, B, Z, hm]]

end ModuleAndLie
end MD4OddFamily

/-- For `1 ≤ m`, `MD4OddFamily m` has real dimension `2 * m + 1`. -/
theorem finrank_md4OddFamily {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (MD4OddFamily m) = 2 * m + 1 := by
  rw [Module.finrank_eq_card_basis (MD4OddFamily.basis m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- `MD4OddFamily m` is solvable (`derivedSeries ℝ (MD4OddFamily m) 3 = ⊥`). -/
instance instIsSolvableMD4OddFamily (m : ℕ) : LieAlgebra.IsSolvable (MD4OddFamily m) := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 3) ?_
  have h1 : ∀ w : MD4OddFamily m, w ∈ LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 →
      w.t₁ = 0 ∧ w.t₂ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 :
        Submodule ℝ (MD4OddFamily m)) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.t₁ = 0 ∧ z.t₂ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw'
  have h2_le : (LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 2).toSubmodule ≤
      LinearMap.ker
        ({ toFun := fun w : MD4OddFamily m ↦ ((w.t₁, w.t₂), (w.a, w.b))
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          MD4OddFamily m →ₗ[ℝ] (ℝ × ℝ) × ((Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ))) := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hu1, hu2⟩ := h1 u hu
    obtain ⟨hv1, hv2⟩ := h1 v hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext <;> simp [hu1, hu2, hv1, hv2]
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  have hu' := LinearMap.mem_ker.mp (h2_le hu)
  have hv' := LinearMap.mem_ker.mp (h2_le hv)
  have hu1 : u.t₁ = 0 := congrArg (fun p ↦ p.1.1) hu'
  have hu2 : u.t₂ = 0 := congrArg (fun p ↦ p.1.2) hu'
  have hua : u.a = 0 := congrArg (fun p ↦ p.2.1) hu'
  have hub : u.b = 0 := congrArg (fun p ↦ p.2.2) hu'
  have hv1 : v.t₁ = 0 := congrArg (fun p ↦ p.1.1) hv'
  have hv2 : v.t₂ = 0 := congrArg (fun p ↦ p.1.2) hv'
  have hva : v.a = 0 := congrArg (fun p ↦ p.2.1) hv'
  have hvb : v.b = 0 := congrArg (fun p ↦ p.2.2) hv'
  ext
  · rfl
  · rfl
  · simp [hu1, hu2, hv1, hv2]
  · simp [hu1, hu2, hv1, hv2]
  · change 2 * (u.t₁ * v.z - v.t₁ * u.z) +
      (if hm : 0 < m - 1 then u.a ⟨0, hm⟩ * v.b ⟨0, hm⟩ - u.b ⟨0, hm⟩ * v.a ⟨0, hm⟩ else 0) = 0
    simp only [hu1, hv1, hua, hub, hva, hvb, Pi.zero_apply, zero_mul, sub_zero, mul_zero,
      zero_add]
    split_ifs <;> rfl

/-- Exact coadjoint orbit dimension on `MD4OddFamily 2` ($\mathcal{G}_5$): `0` when `F` vanishes
on `A 0`, `B 0`, and `Z`, and `4` otherwise. -/
theorem coadjointOrbitDim_md4OddFamily_two (F : Module.Dual ℝ (MD4OddFamily 2)) :
    coadjointOrbitDim (MD4OddFamily 2) F =
      if F (MD4OddFamily.A 2 0) = 0 ∧ F (MD4OddFamily.B 2 0) = 0 ∧
          F (MD4OddFamily.Z 2) = 0 then 0 else 4 := by
  let p₁ := F (MD4OddFamily.A 2 0)
  let p₂ := F (MD4OddFamily.B 2 0)
  let pz := F (MD4OddFamily.Z 2)
  split_ifs with hF
  · have htop : (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F).toSubmodule = ⊤ := by
      rw [← Module.Dual.ker_kirillovForm, eq_top_iff]; intro u _; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_
      have hbr : ⁅u, v⁆ = ⁅u, v⁆.a 0 • MD4OddFamily.A 2 0 +
          ⁅u, v⁆.b 0 • MD4OddFamily.B 2 0 + ⁅u, v⁆.z • MD4OddFamily.Z 2 := by
        ext k
        · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
        · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
        · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
        · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
        · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
      rw [Module.Dual.kirillovForm_apply, hbr, map_add, map_add, map_smul, map_smul, map_smul,
        hF.1, hF.2.1, hF.2.2]
      simp
    rw [coadjointOrbitDim_def, htop]
    exact Module.finrank_zero_of_subsingleton
  · by_cases hpz : pz = 0
    · have hne : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
        by_contra! hall; exact hF ⟨hall.1, hall.2, hpz⟩
      have hsq : p₁ ^ 2 + p₂ ^ 2 ≠ 0 := fun h0 ↦ by
        rcases hne with h1 | h2
        · apply h1; nlinarith [sq_nonneg p₁, sq_nonneg p₂]
        · apply h2; nlinarith [sq_nonneg p₁, sq_nonneg p₂]
      let K : Submodule ℝ (MD4OddFamily 2) := Submodule.span ℝ {MD4OddFamily.Z 2}
      have hK_eq : (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F).toSubmodule = K := by
        rw [← Module.Dual.ker_kirillovForm]; apply le_antisymm
        · intro u hu; rw [LinearMap.mem_ker] at hu
          have hA : F ⁅u, MD4OddFamily.A 2 0⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.A 2 0)
          have hB : F ⁅u, MD4OddFamily.B 2 0⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.B 2 0)
          have hX₁ : F ⁅u, MD4OddFamily.X₁ 2⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.X₁ 2)
          have hX₂ : F ⁅u, MD4OddFamily.X₂ 2⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.X₂ 2)
          have eA : ⁅u, MD4OddFamily.A 2 0⁆ = u.t₁ • MD4OddFamily.A 2 0 +
              u.t₂ • MD4OddFamily.B 2 0 + (-u.b 0) • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
          have eB : ⁅u, MD4OddFamily.B 2 0⁆ = (-u.t₂) • MD4OddFamily.A 2 0 +
              u.t₁ • MD4OddFamily.B 2 0 + u.a 0 • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
          have eX₁ : ⁅u, MD4OddFamily.X₁ 2⁆ = (-u.a 0) • MD4OddFamily.A 2 0 +
              (-u.b 0) • MD4OddFamily.B 2 0 + (-2 * u.z) • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B,
                MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B,
                MD4OddFamily.Z]
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
          have eX₂ : ⁅u, MD4OddFamily.X₂ 2⁆ = u.b 0 • MD4OddFamily.A 2 0 +
              (-u.a 0) • MD4OddFamily.B 2 0 := by
            ext k
            · simp [MD4OddFamily.X₂, MD4OddFamily.A, MD4OddFamily.B]
            · simp [MD4OddFamily.X₂, MD4OddFamily.A, MD4OddFamily.B]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₂, MD4OddFamily.A, MD4OddFamily.B]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₂, MD4OddFamily.A, MD4OddFamily.B]
            · simp [MD4OddFamily.X₂, MD4OddFamily.A, MD4OddFamily.B]
          rw [eA, map_add, map_add, map_smul, map_smul, map_smul] at hA
          change u.t₁ * p₁ + u.t₂ * p₂ + (-u.b 0) * pz = 0 at hA
          rw [hpz, mul_zero, add_zero] at hA
          rw [eB, map_add, map_add, map_smul, map_smul, map_smul] at hB
          change (-u.t₂) * p₁ + u.t₁ * p₂ + u.a 0 * pz = 0 at hB
          rw [hpz, mul_zero, add_zero] at hB
          rw [eX₁, map_add, map_add, map_smul, map_smul, map_smul] at hX₁
          change (-u.a 0) * p₁ + (-u.b 0) * p₂ + (-2 * u.z) * pz = 0 at hX₁
          rw [hpz, mul_zero, add_zero] at hX₁
          rw [eX₂, map_add, map_smul, map_smul] at hX₂
          change u.b 0 * p₁ + (-u.a 0) * p₂ = 0 at hX₂
          have ht1 : u.t₁ = 0 :=
            (mul_eq_zero.mp (by linear_combination p₁ * hA + p₂ * hB)).resolve_right hsq
          have ht2 : u.t₂ = 0 :=
            (mul_eq_zero.mp (by linear_combination p₂ * hA - p₁ * hB)).resolve_right hsq
          have ha0 : u.a 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination (-p₁) * hX₁ - p₂ * hX₂)).resolve_right hsq
          have hb0 : u.b 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination (-p₂) * hX₁ + p₁ * hX₂)).resolve_right hsq
          refine Submodule.mem_span_singleton.mpr ⟨u.z, ?_⟩
          ext k
          · simp [MD4OddFamily.Z, ht1]
          · simp [MD4OddFamily.Z, ht2]
          · rw [Fin.eq_zero k]; simp [MD4OddFamily.Z, ha0]
          · rw [Fin.eq_zero k]; simp [MD4OddFamily.Z, hb0]
          · simp [MD4OddFamily.Z]
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
          refine LinearMap.ext fun v ↦ ?_
          have eZ : ⁅MD4OddFamily.Z 2, v⁆ = (-2 * v.t₁) • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.Z]
            · simp [MD4OddFamily.Z]
            · simp [MD4OddFamily.Z]
            · simp [MD4OddFamily.Z]
            · simp [MD4OddFamily.Z]
          rw [Module.Dual.kirillovForm_apply, eZ, map_smul, smul_eq_mul]
          change (-2 * v.t₁) * pz = 0
          rw [hpz, mul_zero]
      have hZ_ne : MD4OddFamily.Z 2 ≠ 0 := fun h ↦ by
        simpa [MD4OddFamily.Z] using congrArg MD4OddFamily.z h
      have hfrK : Module.finrank ℝ K = 1 := finrank_span_singleton hZ_ne
      have hfr_ann : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F) = 1 := by
        change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F).toSubmodule = 1
        rw [hK_eq, hfrK]
      rw [coadjointOrbitDim_eq_finrank_sub, hfr_ann, finrank_md4OddFamily (by decide)]
    · let u₀ : MD4OddFamily 2 := ⟨0, pz, fun _ ↦ p₁, fun _ ↦ p₂, -(p₁ ^ 2 + p₂ ^ 2) / (2 * pz)⟩
      have hu₀_ne : u₀ ≠ 0 := fun h ↦ hpz (by simpa [u₀] using congrArg MD4OddFamily.t₂ h)
      let K : Submodule ℝ (MD4OddFamily 2) := Submodule.span ℝ {u₀}
      have hK_eq : (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F).toSubmodule = K := by
        rw [← Module.Dual.ker_kirillovForm]; apply le_antisymm
        · intro u hu; rw [LinearMap.mem_ker] at hu
          have hZ : F ⁅u, MD4OddFamily.Z 2⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.Z 2)
          have hA : F ⁅u, MD4OddFamily.A 2 0⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.A 2 0)
          have hB : F ⁅u, MD4OddFamily.B 2 0⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.B 2 0)
          have hX₁ : F ⁅u, MD4OddFamily.X₁ 2⁆ = 0 := by
            simpa using LinearMap.congr_fun hu (MD4OddFamily.X₁ 2)
          have eZ : ⁅u, MD4OddFamily.Z 2⁆ = (2 * u.t₁) • MD4OddFamily.Z 2 := by
            ext k <;> [simp [MD4OddFamily.Z]; simp [MD4OddFamily.Z]; simp [MD4OddFamily.Z];
              simp [MD4OddFamily.Z]; simp [MD4OddFamily.Z]]
          rw [eZ, map_smul, smul_eq_mul] at hZ
          have ht1 : u.t₁ = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_right hpz)).resolve_left (by norm_num)
          have eA : ⁅u, MD4OddFamily.A 2 0⁆ = u.t₂ • MD4OddFamily.B 2 0 +
              (-u.b 0) • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
          have eB : ⁅u, MD4OddFamily.B 2 0⁆ = (-u.t₂) • MD4OddFamily.A 2 0 +
              u.a 0 • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
            · simp [MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z, ht1]
          have eX₁ : ⁅u, MD4OddFamily.X₁ 2⁆ = (-u.a 0) • MD4OddFamily.A 2 0 +
              (-u.b 0) • MD4OddFamily.B 2 0 + (-2 * u.z) • MD4OddFamily.Z 2 := by
            ext k
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B,
                MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B,
                MD4OddFamily.Z]
            · simp [MD4OddFamily.X₁, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
          rw [eA, map_add, map_smul, map_smul] at hA
          rw [eB, map_add, map_smul, map_smul] at hB
          rw [eX₁, map_add, map_add, map_smul, map_smul, map_smul] at hX₁
          change u.t₂ * p₂ + (-u.b 0) * pz = 0 at hA
          change (-u.t₂) * p₁ + u.a 0 * pz = 0 at hB
          change (-u.a 0) * p₁ + (-u.b 0) * p₂ + (-2 * u.z) * pz = 0 at hX₁
          let s := u.t₂ / pz
          refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
          have ha0_eq : u.a 0 * pz = u.t₂ * p₁ := by linear_combination hB
          have hb0_eq : u.b 0 * pz = u.t₂ * p₂ := by linear_combination -hA
          ext k
          · simp [u₀, ht1]
          · simp only [u₀, MD4OddFamily.smul_t₂, smul_eq_mul, s]; field_simp [hpz]
          · rw [Fin.eq_zero k]; simp only [u₀, MD4OddFamily.smul_a, Pi.smul_apply, smul_eq_mul, s]
            field_simp [hpz]; rw [mul_comm pz (u.a 0), ha0_eq]
          · rw [Fin.eq_zero k]; simp only [u₀, MD4OddFamily.smul_b, Pi.smul_apply, smul_eq_mul, s]
            field_simp [hpz]; rw [mul_comm pz (u.b 0), hb0_eq]
          · simp only [u₀, MD4OddFamily.smul_z, smul_eq_mul, s]
            field_simp [hpz]
            have h1 : pz * (u.a 0 * p₁ + u.b 0 * p₂) = u.t₂ * (p₁ ^ 2 + p₂ ^ 2) := by
              linear_combination p₁ * ha0_eq + p₂ * hb0_eq
            linear_combination pz * hX₁ + h1
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
          refine LinearMap.ext fun v ↦ ?_
          have hbr : ⁅u₀, v⁆ =
              (-v.t₁ * p₁ - pz * v.b 0 + v.t₂ * p₂) • MD4OddFamily.A 2 0 +
              (-v.t₁ * p₂ + pz * v.a 0 - v.t₂ * p₁) • MD4OddFamily.B 2 0 +
              (2 * (-v.t₁ * (-(p₁ ^ 2 + p₂ ^ 2) / (2 * pz))) +
                (p₁ * v.b 0 - p₂ * v.a 0)) • MD4OddFamily.Z 2 := by
            ext k
            · simp [u₀, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · simp [u₀, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
            · rw [Fin.eq_zero k]; simp [u₀, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]; ring
            · rw [Fin.eq_zero k]; simp [u₀, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]; ring
            · simp [u₀, MD4OddFamily.A, MD4OddFamily.B, MD4OddFamily.Z]
          rw [Module.Dual.kirillovForm_apply, hbr, map_add, map_add, map_smul, map_smul, map_smul]
          change (-v.t₁ * p₁ - pz * v.b 0 + v.t₂ * p₂) * p₁ +
            (-v.t₁ * p₂ + pz * v.a 0 - v.t₂ * p₁) * p₂ +
            (2 * (-v.t₁ * (-(p₁ ^ 2 + p₂ ^ 2) / (2 * pz))) +
              (p₁ * v.b 0 - p₂ * v.a 0)) * pz = 0
          field_simp [hpz]; ring
      have hfrK : Module.finrank ℝ K = 1 := finrank_span_singleton hu₀_ne
      have hfr_ann : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F) = 1 := by
        change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily 2) F).toSubmodule = 1
        rw [hK_eq, hfrK]
      rw [coadjointOrbitDim_eq_finrank_sub, hfr_ann, finrank_md4OddFamily (by decide)]

/-- For `m = 2`, `MD4OddFamily 2` ($\mathcal{G}_5$) is an indecomposable $\mathrm{MD}^4 5$-algebra
(`IsMD2knAlgebra 2 5 (MD4OddFamily 2)`). -/
theorem isMD2knAlgebra_md4OddFamily_two :
    IsMD2knAlgebra 2 5 (MD4OddFamily 2) ∧ IsIndecomposable (MD4OddFamily 2) := by
  have hmax : maxCoadjointOrbitDim (MD4OddFamily 2) = 4 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := MD4OddFamily 2)
      rw [← hF, coadjointOrbitDim_md4OddFamily_two]; split_ifs <;> omega
    · let F₀ : Module.Dual ℝ (MD4OddFamily 2) := ⟨⟨fun u ↦ u.z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have h4 : coadjointOrbitDim (MD4OddFamily 2) F₀ = 4 := by
        rw [coadjointOrbitDim_md4OddFamily_two]
        have hF : F₀ (MD4OddFamily.Z 2) = 1 := by simp [F₀, MD4OddFamily.Z]
        split_ifs with h
        · exfalso; linarith [h.2.2, hF]
        · rfl
      exact h4 ▸ coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
  have hMD : IsMDAlgebra (MD4OddFamily 2) := by
    rw [isMDAlgebra_def]; refine ⟨inferInstance, inferInstance, fun F ↦ ?_⟩
    rw [coadjointOrbitDim_md4OddFamily_two, hmax]; split_ifs <;> simp
  have hcent : LieAlgebra.center ℝ (MD4OddFamily 2) = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
    have h1 := hu (MD4OddFamily.X₁ 2)
    have hA := hu (MD4OddFamily.A 2 0)
    have hta : u.a = 0 := by
      ext i; rw [Fin.eq_zero i]
      simpa [MD4OddFamily.X₁] using congrArg (fun w : MD4OddFamily 2 ↦ w.a 0) h1
    have htb : u.b = 0 := by
      ext i; rw [Fin.eq_zero i]
      simpa [MD4OddFamily.X₁] using congrArg (fun w : MD4OddFamily 2 ↦ w.b 0) h1
    have htz : u.z = 0 := by
      have hz := congrArg MD4OddFamily.z h1
      simp only [MD4OddFamily.lie_z, MD4OddFamily.X₁, mul_zero, sub_zero, MD4OddFamily.zero_z,
        hta, htb, Pi.zero_apply] at hz
      have hhz : 2 * u.z = 0 := by simpa using hz
      linarith
    have ht1 : u.t₁ = 0 := by
      have h := congrArg (fun w : MD4OddFamily 2 ↦ w.a 0) hA
      simpa [MD4OddFamily.A, Pi.single_apply, htb] using h
    have ht2 : u.t₂ = 0 := by
      have h := congrArg (fun w : MD4OddFamily 2 ↦ w.b 0) hA
      simpa [MD4OddFamily.A, Pi.single_apply, hta] using h
    ext k
    · exact ht1
    · exact ht2
    · rw [Fin.eq_zero k]; exact congrArg (fun f ↦ f 0) hta
    · rw [Fin.eq_zero k]; exact congrArg (fun f ↦ f 0) htb
    · exact htz
  have hnt : Nontrivial (MD4OddFamily 2) :=
    ⟨⟨MD4OddFamily.X₁ 2, 0, fun h ↦ by
      simpa [MD4OddFamily.X₁] using congrArg MD4OddFamily.t₁ h⟩⟩
  refine ⟨?_, isIndecomposable_of_center_eq_bot_of_mdFour hMD hmax hcent⟩
  rw [isMD2knAlgebra_def, isMDnAlgebra_def]
  exact ⟨⟨hMD, finrank_md4OddFamily (by decide)⟩, by decide, by decide, hmax⟩

/-- Every `MD4OddFamily m` (`2 ≤ m`) is indecomposable. -/
theorem isIndecomposable_md4OddFamily {m : ℕ} (hm : 2 ≤ m) :
    IsIndecomposable (MD4OddFamily m) := by
  have hm1 : 0 < m - 1 := by omega
  let i0 : Fin (m - 1) := ⟨0, hm1⟩
  have hnt : Nontrivial (MD4OddFamily m) :=
    ⟨⟨MD4OddFamily.X₁ m, 0, fun h ↦ by
      simpa [MD4OddFamily.X₁] using congrArg MD4OddFamily.t₁ h⟩⟩
  rw [isIndecomposable_def]; refine ⟨hnt, ?_⟩
  rw [isDecomposable_iff_exists_prod_lieEquiv]
  rintro ⟨L₁, L₂, iLR₁, iLA₁, iLR₂, iLA₂, hnt₁, hnt₂, ⟨e⟩⟩
  let _ := iLR₁; let _ := iLA₁; let _ := iLR₂; let _ := iLA₂
  have hcent : LieAlgebra.center ℝ (MD4OddFamily m) = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
    have h1 := hu (MD4OddFamily.X₁ m)
    have hA := hu (MD4OddFamily.A m i0)
    have hta : u.a = 0 := by
      ext i; simpa [MD4OddFamily.X₁] using congrArg (fun w : MD4OddFamily m ↦ w.a i) h1
    have htb : u.b = 0 := by
      ext i; simpa [MD4OddFamily.X₁] using congrArg (fun w : MD4OddFamily m ↦ w.b i) h1
    have htz : u.z = 0 := by
      have hz := congrArg MD4OddFamily.z h1
      simp only [MD4OddFamily.lie_z, MD4OddFamily.X₁, mul_zero, sub_zero, MD4OddFamily.zero_z,
        hta, htb, Pi.zero_apply] at hz
      have hhz : 2 * u.z = 0 := by simpa using hz
      linarith
    have ht1 : u.t₁ = 0 := by
      have h := congrArg (fun w : MD4OddFamily m ↦ w.a i0) hA
      simpa [MD4OddFamily.A, Pi.single_apply, htb] using h
    have ht2 : u.t₂ = 0 := by
      have h := congrArg (fun w : MD4OddFamily m ↦ w.b i0) hA
      simpa [MD4OddFamily.A, Pi.single_apply, hta] using h
    ext <;> simp [hta, htb, htz, ht1, ht2]
  have hd_zero_t : ∀ w : MD4OddFamily m, w ∈ LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 →
      w.t₁ = 0 ∧ w.t₂ = 0 := by
    intro w hw
    have hw' : w ∈ (LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 :
        Submodule ℝ (MD4OddFamily m)) := hw
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
    exact Submodule.span_induction (p := fun z _ ↦ z.t₁ = 0 ∧ z.t₂ = 0)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw'
  have kill_derived : ∀ {x d : MD4OddFamily m}, x.t₁ ≠ 0 →
      d ∈ LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 → ⁅x, d⁆ = 0 → d = 0 := by
    intro x d hxt1 hd hbr
    obtain ⟨hdt1, hdt2⟩ := hd_zero_t d hd
    have ha : d.a = 0 := by
      ext i
      have h1 := congrArg (fun w : MD4OddFamily m ↦ w.a i) hbr
      have h2 := congrArg (fun w : MD4OddFamily m ↦ w.b i) hbr
      simp only [MD4OddFamily.lie_a, MD4OddFamily.lie_b, hdt1, hdt2,
        MD4OddFamily.zero_a, MD4OddFamily.zero_b, Pi.zero_apply] at h1 h2
      have hsq : x.t₁ ^ 2 + x.t₂ ^ 2 ≠ 0 := fun h0 ↦
        hxt1 (by nlinarith [sq_nonneg x.t₁, sq_nonneg x.t₂])
      exact (mul_eq_zero.mp (by linear_combination x.t₁ * h1 + x.t₂ * h2)).resolve_right hsq
    have hb : d.b = 0 := by
      ext i
      have h1 := congrArg (fun w : MD4OddFamily m ↦ w.a i) hbr
      have h2 := congrArg (fun w : MD4OddFamily m ↦ w.b i) hbr
      simp only [MD4OddFamily.lie_a, MD4OddFamily.lie_b, hdt1, hdt2,
        MD4OddFamily.zero_a, MD4OddFamily.zero_b, Pi.zero_apply] at h1 h2
      have hsq : x.t₁ ^ 2 + x.t₂ ^ 2 ≠ 0 := fun h0 ↦
        hxt1 (by nlinarith [sq_nonneg x.t₁, sq_nonneg x.t₂])
      exact (mul_eq_zero.mp (by linear_combination (-x.t₂) * h1 + x.t₁ * h2)).resolve_right hsq
    have hz : d.z = 0 := by
      have h3 := congrArg MD4OddFamily.z hbr
      simp only [MD4OddFamily.lie_z, hdt1, ha, hb, Pi.zero_apply, MD4OddFamily.zero_z] at h3
      have h3' : 2 * (x.t₁ * d.z) = 0 := by simpa using h3
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left (by norm_num))).resolve_left hxt1
    ext <;> simp [hdt1, hdt2, ha, hb, hz]
  let x₁ : MD4OddFamily m := e.symm ((e (MD4OddFamily.X₁ m)).1, 0)
  let x₂ : MD4OddFamily m := e.symm (0, (e (MD4OddFamily.X₁ m)).2)
  have hsum : x₁ + x₂ = MD4OddFamily.X₁ m := by
    apply e.injective; rw [map_add]
    ext <;> simp [x₁, x₂]
  have ht1_or : x₁.t₁ ≠ 0 ∨ x₂.t₁ ≠ 0 := by
    by_contra! h0
    have h1 := congrArg MD4OddFamily.t₁ hsum
    simp only [MD4OddFamily.add_t₁, h0.1, h0.2, add_zero, MD4OddFamily.X₁] at h1
    norm_num at h1
  have hnc₁ : ∃ a b : L₁, ⁅a, b⁆ ≠ 0 := by
    by_contra! hall
    obtain ⟨x, hx⟩ := exists_ne (0 : L₁)
    have hx_cent : e.symm (x, 0) ∈ LieAlgebra.center ℝ (MD4OddFamily m) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro z
      calc ⁅z, e.symm (x, 0)⁆
          = ⁅e.symm (e z), e.symm (x, 0)⁆ := by rw [e.symm_apply_apply]
        _ = e.symm ⁅e z, (x, 0)⁆ := (e.symm.map_lie (e z) (x, 0)).symm
        _ = e.symm (0 : L₁ × L₂) := by
          congr 1; exact Prod.ext (hall (e z).1 x) (lie_zero _)
        _ = 0 := map_zero e.symm
    rw [hcent, LieSubmodule.mem_bot] at hx_cent
    have h0' : (x, (0 : L₂)) = 0 := e.symm.injective (hx_cent.trans (map_zero e.symm).symm)
    exact hx (congrArg Prod.fst h0')
  have hnc₂ : ∃ a b : L₂, ⁅a, b⁆ ≠ 0 := by
    by_contra! hall
    obtain ⟨y, hy⟩ := exists_ne (0 : L₂)
    have hy_cent : e.symm (0, y) ∈ LieAlgebra.center ℝ (MD4OddFamily m) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro z
      calc ⁅z, e.symm (0, y)⁆
          = ⁅e.symm (e z), e.symm (0, y)⁆ := by rw [e.symm_apply_apply]
        _ = e.symm ⁅e z, (0, y)⁆ := (e.symm.map_lie (e z) (0, y)).symm
        _ = e.symm (0 : L₁ × L₂) := by
          congr 1; exact Prod.ext (lie_zero _) (hall (e z).2 y)
        _ = 0 := map_zero e.symm
    rw [hcent, LieSubmodule.mem_bot] at hy_cent
    have h0' : ((0 : L₁), y) = 0 := e.symm.injective (hy_cent.trans (map_zero e.symm).symm)
    exact hy (congrArg Prod.snd h0')
  rcases ht1_or with hx1 | hx2
  · obtain ⟨a, b, hab⟩ := hnc₂
    let d : MD4OddFamily m := e.symm (0, ⁅a, b⁆)
    have hd_mem : d ∈ LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 := by
      have : d = ⁅e.symm (0, a), e.symm (0, b)⁆ := by
        dsimp [d]; rw [← e.symm.map_lie]; congr 1
        exact Prod.ext (lie_zero (0 : L₁)).symm rfl
      rw [this, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie trivial trivial
    have hd_comm : ⁅x₁, d⁆ = 0 := by
      change ⁅e.symm ((e (MD4OddFamily.X₁ m)).1, 0), e.symm (0, ⁅a, b⁆)⁆ = 0
      rw [← e.symm.map_lie]
      have h0 : ⁅((e (MD4OddFamily.X₁ m)).1, (0 : L₂)), ((0 : L₁), ⁅a, b⁆)⁆ = 0 :=
        Prod.ext (lie_zero _) (zero_lie _)
      rw [h0, map_zero]
    have hd0 := kill_derived hx1 hd_mem hd_comm
    have h0' : ((0 : L₁), ⁅a, b⁆) = 0 := e.symm.injective (hd0.trans (map_zero e.symm).symm)
    exact hab (congrArg Prod.snd h0')
  · obtain ⟨a, b, hab⟩ := hnc₁
    let d : MD4OddFamily m := e.symm (⁅a, b⁆, 0)
    have hd_mem : d ∈ LieAlgebra.derivedSeries ℝ (MD4OddFamily m) 1 := by
      have : d = ⁅e.symm (a, 0), e.symm (b, 0)⁆ := by
        dsimp [d]; rw [← e.symm.map_lie]; congr 1
        exact Prod.ext rfl (lie_zero (0 : L₂)).symm
      rw [this, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie trivial trivial
    have hd_comm : ⁅x₂, d⁆ = 0 := by
      change ⁅e.symm (0, (e (MD4OddFamily.X₁ m)).2), e.symm (⁅a, b⁆, 0)⁆ = 0
      rw [← e.symm.map_lie]
      have h0 : ⁅((0 : L₁), (e (MD4OddFamily.X₁ m)).2), (⁅a, b⁆, (0 : L₂))⁆ = 0 :=
        Prod.ext (zero_lie _) (lie_zero _)
      rw [h0, map_zero]
    have hd0 := kill_derived hx2 hd_mem hd_comm
    have h0' : (⁅a, b⁆, (0 : L₂)) = 0 := e.symm.injective (hd0.trans (map_zero e.symm).symm)
    exact hab (congrArg Prod.fst h0')

/-- Counterexample for `m ≥ 3`: for every `3 ≤ m`, `MD4OddFamily m` ($\mathcal{G}_{2m+1}$) has a
coadjoint orbit of dimension `6` (taking `F(u) = u.a 1 + u.z`, i.e., `F(X_5) = 1, F(X_{2m+1}) = 1`),
so `MD4OddFamily m` is neither an $\mathrm{MD}$-algebra nor an $\mathrm{MD}^4(2m + 1)$-algebra. -/
theorem coadjointOrbitDim_md4OddFamily_eq_six_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ F : Module.Dual ℝ (MD4OddFamily m),
      coadjointOrbitDim (MD4OddFamily m) F = 6 ∧
      ¬ IsMD2knAlgebra 2 (2 * m + 1) (MD4OddFamily m) := by
  have hm1 : 0 < m - 1 := by omega
  have hm2 : 1 < m - 1 := by omega
  let i0 : Fin (m - 1) := ⟨0, hm1⟩
  let i1 : Fin (m - 1) := ⟨1, hm2⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let F : Module.Dual ℝ (MD4OddFamily m) :=
    ⟨⟨fun u ↦ u.a i1 + u.z, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
  have hker_eq : (TauCeti.lieAnnihilator ℝ (MD4OddFamily m) F).toSubmodule =
      LinearMap.ker
        ({ toFun := fun u ↦ ((u.t₁, u.t₂, u.a i0), (u.b i0, u.b i1, 2 * u.z + u.a i1))
           map_add' := fun _ _ ↦ by ext <;> simp; ring
           map_smul' := fun _ _ ↦ by ext <;> simp; ring } :
          MD4OddFamily m →ₗ[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := by
    rw [← Module.Dual.ker_kirillovForm]
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
    · intro hu
      have hZ := LinearMap.congr_fun hu (MD4OddFamily.Z m)
      have hA0 := LinearMap.congr_fun hu (MD4OddFamily.A m i0)
      have hB0 := LinearMap.congr_fun hu (MD4OddFamily.B m i0)
      have hB1 := LinearMap.congr_fun hu (MD4OddFamily.B m i1)
      have hX1 := LinearMap.congr_fun hu (MD4OddFamily.X₁ m)
      have hX2 := LinearMap.congr_fun hu (MD4OddFamily.X₂ m)
      have ht1 : u.t₁ = 0 := by simpa [F, MD4OddFamily.Z] using hZ
      have hb0 : u.b i0 = 0 := by
        simpa [F, MD4OddFamily.A, i0, hm1, hi01.symm, Pi.single_apply, ht1] using hA0
      have ha0 : u.a i0 = 0 := by
        simpa [F, MD4OddFamily.B, i0, hm1, hi01.symm, Pi.single_apply, ht1] using hB0
      have ht2 : u.t₂ = 0 := by
        simpa [F, MD4OddFamily.B, i1, hi01, Pi.single_apply, ht1] using hB1
      have hb1 : u.b i1 = 0 := by simpa [F, MD4OddFamily.X₂, i1] using hX2
      have hz : 2 * u.z + u.a i1 = 0 := by
        have h' : -u.a i1 + -(2 * u.z) = 0 := by simpa [F, MD4OddFamily.X₁, i1] using hX1
        linarith
      ext <;> simp [ht1, ht2, ha0, hb0, hb1, hz]
    · intro hu; refine LinearMap.ext fun v ↦ ?_
      have ht1 : u.t₁ = 0 := congrArg (fun p ↦ p.1.1) hu
      have ht2 : u.t₂ = 0 := congrArg (fun p ↦ p.1.2.1) hu
      have ha0 : u.a i0 = 0 := congrArg (fun p ↦ p.1.2.2) hu
      have hb0 : u.b i0 = 0 := congrArg (fun p ↦ p.2.1) hu
      have hb1 : u.b i1 = 0 := congrArg (fun p ↦ p.2.2.1) hu
      have hz : 2 * u.z + u.a i1 = 0 := congrArg (fun p ↦ p.2.2.2) hu
      rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply]
      change ⁅u, v⁆.a i1 + ⁅u, v⁆.z = 0
      simp only [MD4OddFamily.lie_a, MD4OddFamily.lie_z, ht1, ht2, hb1, zero_mul,
        zero_sub, hm1, ↓reduceDIte]
      rw [ha0, hb0]; linear_combination -v.t₁ * hz
  let ψ : MD4OddFamily m →ₗ[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    { toFun := fun u ↦ ((u.t₁, u.t₂, u.a i0), (u.b i0, u.b i1, 2 * u.z + u.a i1))
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨⟨t1, t2, a0⟩, ⟨b0, b1, w⟩⟩
    refine ⟨⟨t1, t2, fun i ↦ if i = i0 then a0 else 0,
      fun i ↦ if i = i0 then b0 else if i = i1 then b1 else 0, w / 2⟩, ?_⟩
    ext <;> simp [ψ, hi01.symm]; ring
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self] at hrk
  have hker_le : Module.finrank ℝ (LinearMap.ker ψ) ≤ 2 * m + 1 := by
    have := Submodule.finrank_le (LinearMap.ker ψ)
    rwa [finrank_md4OddFamily (by omega)] at this
  have hker_eq_sub : Module.finrank ℝ (LinearMap.ker ψ) = 2 * m + 1 - 6 := by
    have h6 : 6 ≤ 2 * m + 1 := by omega
    rw [Nat.sub_eq_of_eq_add]
    have hfr_d : Module.finrank ℝ (MD4OddFamily m) = 2 * m + 1 := finrank_md4OddFamily (by omega)
    omega
  have horb6 : coadjointOrbitDim (MD4OddFamily m) F = 6 := by
    have hfr_ann : Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily m) F) =
        Module.finrank ℝ (LinearMap.ker ψ) := by
      change Module.finrank ℝ (TauCeti.lieAnnihilator ℝ (MD4OddFamily m) F).toSubmodule = _
      rw [hker_eq]
    rw [coadjointOrbitDim_eq_finrank_sub, hfr_ann, finrank_md4OddFamily (by omega), hker_eq_sub]
    omega
  refine ⟨F, horb6, fun h ↦ ?_⟩
  rcases (isMD2knAlgebra_def 2 (2 * m + 1) (MD4OddFamily m)).mp h with ⟨hMDn, _, _, hmax⟩
  rcases (isMDnAlgebra_def (2 * m + 1) (MD4OddFamily m)).mp hMDn with ⟨hMD, _⟩
  rcases ((isMDAlgebra_def _).mp hMD).2.2 F with h0 | hm4 <;> omega

end Papers.arxiv_1504_04431

