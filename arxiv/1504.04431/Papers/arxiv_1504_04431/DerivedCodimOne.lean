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
public import Papers.arxiv_1504_04431.ProportionalSimilarity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of $\mathrm{MD}(*, * - 1)$-Algebras with Codimension-One Derived Ideal

This module formalizes under standard Lean axioms the structural characterization and matrix
classification up to isomorphism of real solvable $\mathrm{MD}$-algebras whose first derived ideal
$\mathfrak{g}^1 = [\mathfrak{g}, \mathfrak{g}]$ has codimension one:

1. **General indecomposability**: every finite-dimensional solvable real Lie algebra `L` with
   `Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L` is indecomposable
   (`isIndecomposable_of_finrank_derivedSeries_one_add_one_eq`).
2. **Orbit dichotomy and $\mathfrak{g}^1 / \mathfrak{g}^2$ action**: coadjoint orbits on any
   codimension-one abelian-derived or $\mathrm{MD}(*, * - 1)$-algebra have dimension `0` or `2`
   (`coadjointOrbitDim_mem_zero_two_of_codim_one_abelian`,
   `maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one`), and $\mathrm{ad}_{X_n}$ induces a
   linear automorphism on $\mathfrak{g}^1 / \mathfrak{g}^2$ (`adDerivedQuotientEquiv`,
   `isUnit_adSubmatrix_of_adaptedBasis`).
3. **Commutativity criterion**: commutativity of $\mathfrak{g}^1$ yields an indecomposable
   $\mathrm{MD}(n, n - 1)$-algebra for `3 ≤ n` (`mdnmAlgebra_of_codim_one_isLieAbelian`), and
   conversely holds for every $\mathrm{MD}(n, n - 1)$-algebra with `4 < n`
   (`isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt`,
   `isMDnmAlgebra_codim_one_iff_isLieAbelian_of_four_lt`), with sharpness at `n = 4` witnessed by
   `DiamondAlgebra 1` (`exists_md43_not_isLieAbelian_derivedSeries_one`).
4. **Matrix models `CodimOneAbelianMD A` and proportional similarity**: invertible $d \times d$
   real matrices classify codimension-one abelian-derived algebras up to `IsPropSimilar`
   (`exists_codimOneAbelianMD_lieEquiv`, `nonempty_codimOneAbelianMD_lieEquiv_iff_isPropSimilar`).

## Main declarations

* `Papers.arxiv_1504_04431.isIndecomposable_of_finrank_derivedSeries_one_add_one_eq`,
  `Papers.arxiv_1504_04431.coadjointOrbitDim_mem_zero_two_of_codim_one_abelian`,
  `Papers.arxiv_1504_04431.adDerivedQuotientEquiv`,
  `Papers.arxiv_1504_04431.isUnit_adSubmatrix_of_adaptedBasis`.
* `Papers.arxiv_1504_04431.mdnmAlgebra_of_codim_one_isLieAbelian`,
  `Papers.arxiv_1504_04431.isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_codim_one_iff_isLieAbelian_of_four_lt`,
  `Papers.arxiv_1504_04431.exists_md43_not_isLieAbelian_derivedSeries_one`.
* `Papers.arxiv_1504_04431.CodimOneAbelianMD`,
  `Papers.arxiv_1504_04431.derivedSeries_one_codimOneAbelianMD`,
  `Papers.arxiv_1504_04431.toMatrix_ad_codimOneAbelianMD_eq`,
  `Papers.arxiv_1504_04431.isMDnmAlgebra_codimOneAbelianMD`,
  `Papers.arxiv_1504_04431.codimOneAbelianMD_bracket_unique`,
  `Papers.arxiv_1504_04431.exists_codimOneAbelianMD_lieEquiv`,
  `Papers.arxiv_1504_04431.nonempty_codimOneAbelianMD_lieEquiv_iff_isPropSimilar`.

## Source correspondence

* `main.tex` §4.1 (Theorem 4.3, Remark 4.4) and §4.3 (Lemmas 4.13--4.15, proof of Theorem 4.3):
  Parts 1--3.
* `main.tex` §4.1 (Theorem 4.5, Remark 4.6) and §4.4 (proof of Theorem 4.5): Part 4.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1504_04431

/-! ### Part 1: Indecomposability for Codimension-One Derived Ideals -/

section Indecomposability
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem derivedSeries_one_lt_top_of_isSolvable {M : Type*} [LieRing M] [LieAlgebra ℝ M]
    [Nontrivial M] [LieAlgebra.IsSolvable M] : LieAlgebra.derivedSeries ℝ M 1 < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hall (k : ℕ) : LieAlgebra.derivedSeries ℝ M k = ⊤ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def, ih]; exact htop
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := M)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hx_mem : x ∈ (⊤ : LieIdeal ℝ M) := trivial
  rw [(hall k).symm.trans hk, LieSubmodule.mem_bot] at hx_mem; exact hx hx_mem

private theorem finrank_derivedSeries_one_add_one_le {M : Type*} [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ M] [Nontrivial M] [LieAlgebra.IsSolvable M] :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ M 1) + 1 ≤ Module.finrank ℝ M := by
  have hne : (LieAlgebra.derivedSeries ℝ M 1).toSubmodule ≠ ⊤ := fun htop ↦
    (derivedSeries_one_lt_top_of_isSolvable (M := M)).ne
      ((LieSubmodule.toSubmodule_inj _ _).mp htop)
  have hlt : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ M 1).toSubmodule < Module.finrank ℝ M :=
    lt_of_le_of_ne (Submodule.finrank_le _) fun heq ↦ hne (Submodule.eq_top_of_finrank_eq heq)
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ M 1).toSubmodule + 1 ≤ Module.finrank ℝ M
  omega

/-- Every finite-dimensional solvable real Lie algebra whose first derived ideal has codimension
one is indecomposable. -/
theorem isIndecomposable_of_finrank_derivedSeries_one_add_one_eq [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L) :
    IsIndecomposable L := by
  rw [isIndecomposable_def]
  refine ⟨Module.nontrivial_of_finrank_pos (R := ℝ) (by omega), ?_⟩
  rw [isDecomposable_def]; rintro ⟨A, B, hA, hB, hcompl⟩
  have hntA : Nontrivial A :=
    Submodule.nontrivial_iff_ne_bot.mpr ((LieSubmodule.toSubmodule_eq_bot A).not.mpr hA)
  have hntB : Nontrivial B :=
    Submodule.nontrivial_iff_ne_bot.mpr ((LieSubmodule.toSubmodule_eq_bot B).not.mpr hB)
  let e : (A × B) ≃ₗ⁅ℝ⁆ L := lieEquivProdOfIsCompl hcompl
  have hdimL : Module.finrank ℝ L = Module.finrank ℝ A + Module.finrank ℝ B := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_prod]
  have hdimD := (finrank_derivedSeries_congr e 1).symm
  have hmapA := LieIdeal.derivedSeries_map_eq (R := ℝ) 1 (LieHom.fst_surjective (R := ℝ) (L₁ := A)
    (L₂ := B))
  have hmapB := LieIdeal.derivedSeries_map_eq (R := ℝ) 1 (LieHom.snd_surjective (R := ℝ) (L₁ := A)
    (L₂ := B))
  let incl : LieAlgebra.derivedSeries ℝ (A × B) 1 →ₗ[ℝ]
      LieAlgebra.derivedSeries ℝ A 1 × LieAlgebra.derivedSeries ℝ B 1 :=
    { toFun := fun u ↦ (⟨u.1.1, hmapA ▸ LieIdeal.mem_map (f := LieHom.fst ℝ A B) u.2⟩,
        ⟨u.1.2, hmapB ▸ LieIdeal.mem_map (f := LieHom.snd ℝ A B) u.2⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := fun u v huv ↦ Subtype.ext <| Prod.ext
    (congrArg (fun p ↦ (p.1 : A)) huv) (congrArg (fun p ↦ (p.2 : B)) huv)
  have hle_prod : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (A × B) 1) ≤
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ A 1) +
        Module.finrank ℝ (LieAlgebra.derivedSeries ℝ B 1) := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj
  have hleA := finrank_derivedSeries_one_add_one_le (M := A)
  have hleB := finrank_derivedSeries_one_add_one_le (M := B)
  omega

/-- Every $\mathrm{MD}(*, * - 1)$-algebra is indecomposable. -/
theorem IsMDStarCodimOne.isIndecomposable (h : IsMDStarCodimOne L) : IsIndecomposable L := by
  rw [isMDStarCodimOne_def, isMDAlgebra_def] at h
  let _ := h.1.1; let _ := h.1.2.1
  exact isIndecomposable_of_finrank_derivedSeries_one_add_one_eq h.2.2

/-- Every $\mathrm{MD}(n, n - 1)$-algebra is indecomposable. -/
theorem IsMDnmAlgebra.isIndecomposable_of_codim_one {n : ℕ} (h : IsMDnmAlgebra n (n - 1) L) :
    IsIndecomposable L :=
  (isMDStarCodimOne_iff_exists_isMDnmAlgebra.mpr ⟨n, h⟩).isIndecomposable

end Indecomposability

/-! ### Part 2: Orbit Dichotomy and Quotient Action on $\mathfrak{g}^1 / \mathfrak{g}^2$ -/

section OrbitDimAndQuotientAutomorphism
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem lie_eq_zero_of_isLieAbelian {M : Type*} [LieRing M] [LieAlgebra ℝ M]
    {I : LieIdeal ℝ M} (hab : IsLieAbelian I) {u v : M} (hu : u ∈ I) (hv : v ∈ I) :
    ⁅u, v⁆ = 0 := by
  let _ := hab; exact congrArg Subtype.val (trivial_lie_zero I I ⟨u, hu⟩ ⟨v, hv⟩)

private theorem finrank_map_subtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) (P : Submodule ℝ S) :
    Module.finrank ℝ (P.map S.subtype) = Module.finrank ℝ P := by
  let e : P ≃ₗ[ℝ] P.map S.subtype :=
    { toFun := fun x ↦ ⟨(x.1 : V), Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦
        ⟨⟨y.1, by obtain ⟨z, _, h⟩ := Submodule.mem_map.mp y.2; exact h ▸ z.2⟩, by
          obtain ⟨z, hzP, h⟩ := Submodule.mem_map.mp y.2
          have hzv : (z : V) = y.1 := h
          exact (Subtype.ext hzv : z = ⟨y.1, hzv ▸ z.2⟩) ▸ hzP⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.symm

private theorem submodule_eq_of_le_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {D S : Submodule ℝ V} (hle : D ≤ S)
    (hfr : Module.finrank ℝ D = Module.finrank ℝ S) : D = S := by
  let D' : Submodule ℝ S := D.comap S.subtype
  have hmap : D'.map S.subtype = D := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, D']
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨⟨y, hle hy⟩, hy, rfl⟩⟩
  have htop' : D' = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← finrank_map_subtype S D', hmap, hfr])
  refine le_antisymm hle fun y hy ↦ ?_
  have hy' : (⟨y, hy⟩ : S) ∈ D' := by rw [htop']; trivial
  exact hy'

private theorem sup_span_singleton_eq_top_of_codim_one [FiniteDimensional ℝ L]
    {D : Submodule ℝ L} (hcodim : Module.finrank ℝ D + 1 = Module.finrank ℝ L)
    {x : L} (hx : x ∉ D) : D ⊔ Submodule.span ℝ {x} = ⊤ := by
  let S : Submodule ℝ L := D ⊔ Submodule.span ℝ {x}
  have hne : D ≠ S := fun heq ↦ hx (heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hlt : Module.finrank ℝ D < Module.finrank ℝ S :=
    lt_of_le_of_ne (Submodule.finrank_mono le_sup_left) fun hfr ↦
      hne (submodule_eq_of_le_of_finrank_eq le_sup_left hfr)
  have hle_L : Module.finrank ℝ S ≤ Module.finrank ℝ L := Submodule.finrank_le S
  have hfrS : Module.finrank ℝ S = Module.finrank ℝ L := by omega
  exact Submodule.eq_top_of_finrank_eq hfrS

private theorem coadjointOrbitDim_mem_zero_two_of_isotropic_codim_one [FiniteDimensional ℝ L]
    {D : Submodule ℝ L} (hcodim : Module.finrank ℝ D + 1 = Module.finrank ℝ L)
    (F : Module.Dual ℝ L) (hiso : ∀ u ∈ D, ∀ v ∈ D, F ⁅u, v⁆ = 0) :
    coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 := by
  have hD_ne_top : D ≠ ⊤ := fun htop ↦ by have h := hcodim; rw [htop, finrank_top] at h; omega
  have hex : ∃ x : L, x ∉ D := by
    by_contra! hall; exact hD_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x, hx⟩ := hex
  have hsup := sup_span_singleton_eq_top_of_codim_one hcodim hx
  let φ : D →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ F ⁅(u : L), x⁆
      map_add' := fun _ _ ↦ by simp [add_lie], map_smul' := fun _ _ ↦ by simp [smul_lie] }
  have hker_le : (LinearMap.ker φ).map D.subtype ≤
      (TauCeti.lieAnnihilator ℝ L F).toSubmodule := by
    rw [← F.ker_kirillovForm]; rintro w ⟨u, hu, rfl⟩; rw [LinearMap.mem_ker]; ext z
    rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, Submodule.coe_subtype]
    have hz_top : z ∈ (⊤ : Submodule ℝ L) := trivial
    rw [← hsup, Submodule.mem_sup] at hz_top; rcases hz_top with ⟨v, hv, s, hs, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
    have hux : F ⁅(u : L), x⁆ = 0 := LinearMap.mem_ker.mp hu
    rw [lie_add, lie_smul, map_add, map_smul, hiso u.1 u.2 v hv, hux, smul_zero, add_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrng : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hmono : Module.finrank ℝ (LinearMap.ker φ) ≤
      Module.finrank ℝ (TauCeti.lieAnnihilator ℝ L F) := by
    rw [← finrank_map_subtype D (LinearMap.ker φ)]; exact Submodule.finrank_mono hker_le
  have horb : coadjointOrbitDim L F ≤ 2 := by rw [coadjointOrbitDim_eq_finrank_sub]; omega
  obtain ⟨r, hr⟩ := even_coadjointOrbitDim F; omega

/-- On a finite-dimensional real Lie algebra of dimension `n ≥ 2` whose first derived ideal
$\mathfrak{g}^1 = [\mathfrak{g}, \mathfrak{g}]$ is abelian and has dimension `n - 1`, every
coadjoint orbit has dimension `0` or `2`, and the maximal coadjoint orbit dimension equals `2`. -/
theorem coadjointOrbitDim_mem_zero_two_of_codim_one_abelian [FiniteDimensional ℝ L] {n : ℕ}
    (hn : 2 ≤ n) (hdim : Module.finrank ℝ L = n)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = n)
    (hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    (∀ F : Module.Dual ℝ L, coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2) ∧
      maxCoadjointOrbitDim L = 2 := by
  have hcodim' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule + 1 =
      Module.finrank ℝ L := by
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L; omega
  have horb : ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 :=
    fun F ↦ coadjointOrbitDim_mem_zero_two_of_isotropic_codim_one hcodim' F fun _ hu _ hv ↦ by
      rw [lie_eq_zero_of_isLieAbelian hab hu hv, map_zero]
  refine ⟨horb, ?_⟩
  obtain ⟨F₀, hF₀⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := L)
  rcases horb F₀ with h0 | h2
  · exfalso
    let _ : IsLieAbelian L :=
      (maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian (L := L)).mp (hF₀.symm.trans h0)
    have hbot : LieAlgebra.derivedSeries ℝ L 1 = ⊥ := by
      rw [eq_bot_iff]; intro w hw
      have hw' : w ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := hw
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hw'
      refine Submodule.span_induction (fun _ hz ↦ ?_) (zero_mem _)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hw'
      rcases hz with ⟨a, b, rfl⟩; rw [trivial_lie_zero]; exact zero_mem _
    rw [hbot] at hcodim
    have hbot0 : Module.finrank ℝ (⊥ : LieIdeal ℝ L) = 0 := Module.finrank_zero_of_subsingleton
    omega
  · exact hF₀.symm.trans h2

/-- Every $\mathrm{MD}$-algebra with nontrivial codimension-one derived ideal has maximal coadjoint
orbit dimension `2`, so every coadjoint orbit has dimension `0` or `2`. -/
theorem maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one (hMD : IsMDAlgebra L)
    (hpos : 0 < Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L) :
    maxCoadjointOrbitDim L = 2 ∧
      ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 := by
  have hMD' := (isMDAlgebra_def L).mp hMD
  let _ := hMD'.1; let _ := hMD'.2.1
  set D₁ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set D₂ : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hD₁_ne_bot : D₁ ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank ℝ (⊥ : LieIdeal ℝ L) = 0 := Module.finrank_zero_of_subsingleton
    rw [hbot] at hpos; omega
  have hlt : D₂ < D₁ := by
    refine lt_of_le_of_ne (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1) fun heq ↦ hD₁_ne_bot ?_
    have hall (k : ℕ) : LieAlgebra.derivedSeries ℝ L (k + 1) = D₁ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ih]; exact heq
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L)
    exact (hall k).symm.trans
      (eq_bot_iff.mpr ((LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_succ k)).trans hk.le))
  obtain ⟨u, hu₁, hu₂⟩ := IsConcreteLE.exists_of_lt hlt
  let q := D₂.toSubmodule.mkQ u
  have hq_ne : q ≠ 0 := fun h0 ↦ hu₂ ((Submodule.Quotient.mk_eq_zero D₂.toSubmodule).mp h0)
  let bQ := Module.Basis.ofVectorSpace ℝ (L ⧸ D₂.toSubmodule)
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp (show bQ.repr q ≠ 0 from
    fun h0 ↦ hq_ne (bQ.repr.injective (by simp [h0])))
  let F₀ : Module.Dual ℝ L := (bQ.coord i₀).comp D₂.toSubmodule.mkQ
  have hiso : ∀ a ∈ D₁.toSubmodule, ∀ b ∈ D₁.toSubmodule, F₀ ⁅a, b⁆ = 0 := fun a ha b hb ↦ by
    have hmem : ⁅a, b⁆ ∈ D₂ := by
      change ⁅a, b⁆ ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]; exact LieSubmodule.lie_mem_lie ha hb
    change bQ.coord i₀ (Submodule.Quotient.mk ⁅a, b⁆) = 0
    rw [(Submodule.Quotient.mk_eq_zero D₂.toSubmodule).mpr hmem, map_zero]
  have hF₀u : F₀ u ≠ 0 := by
    change (bQ.coord i₀) q ≠ 0
    rwa [Module.Basis.coord_apply]
  have hF₀_max := coadjointOrbitDim_eq_max_of_apply_ne_zero hMD hu₁ hF₀u
  have hF₀_ne0 : coadjointOrbitDim L F₀ ≠ 0 := fun h0 ↦
    hF₀u ((coadjointOrbitDim_eq_zero_iff F₀).mp h0 u hu₁)
  have hmax : maxCoadjointOrbitDim L = 2 := hF₀_max.symm.trans
    ((coadjointOrbitDim_mem_zero_two_of_isotropic_codim_one hcodim F₀ hiso).resolve_left hF₀_ne0)
  exact ⟨hmax, fun F ↦ hmax ▸ hMD'.2.2 F⟩

/-- Every $\mathrm{MD}(*, * - 1)$-algebra has maximal coadjoint orbit dimension `2`. -/
theorem IsMDStarCodimOne.maxCoadjointOrbitDim_eq_two (h : IsMDStarCodimOne L) :
    maxCoadjointOrbitDim L = 2 := by
  rcases (isMDStarCodimOne_def L).mp h with ⟨h1, h2, h3⟩
  exact (maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one h1 h2 h3).1

/-- Every coadjoint orbit of an $\mathrm{MD}(*, * - 1)$-algebra has dimension `0` or `2`. -/
theorem IsMDStarCodimOne.coadjointOrbitDim_mem_zero_two (h : IsMDStarCodimOne L)
    (F : Module.Dual ℝ L) : coadjointOrbitDim L F = 0 ∨ coadjointOrbitDim L F = 2 := by
  rcases (isMDStarCodimOne_def L).mp h with ⟨h1, h2, h3⟩
  exact (maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one h1 h2 h3).2 F

private def adDerivedOneLinearMap (x : L) :
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule →ₗ[ℝ]
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule where
  toFun u := ⟨⁅x, (u : L)⁆, (LieAlgebra.derivedSeries ℝ L 1).lie_mem u.2⟩
  map_add' u v := Subtype.ext (lie_add x u.1 v.1)
  map_smul' c u := Subtype.ext (lie_smul c x u.1)

private theorem derivedOne_le_derivedTwo_sup_ad [FiniteDimensional ℝ L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L)
    {x : L} (hx : x ∉ LieAlgebra.derivedSeries ℝ L 1) :
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule ⊔
        ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule).map (LieAlgebra.ad ℝ L x) := by
  set D₁ : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  set D₂ : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule
  have hsup := sup_span_singleton_eq_top_of_codim_one hcodim hx
  change (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ D₂ ⊔ D₁.map (LieAlgebra.ad ℝ L x)
  rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨a, b, rfl⟩
  have ha : a ∈ D₁ ⊔ Submodule.span ℝ {x} := hsup.symm ▸ trivial
  have hb : b ∈ D₁ ⊔ Submodule.span ℝ {x} := hsup.symm ▸ trivial
  rcases Submodule.mem_sup.mp ha with ⟨u, hu, sa, hsa, rfl⟩
  rcases Submodule.mem_sup.mp hb with ⟨v, hv, sb, hsb, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsa with ⟨r, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsb with ⟨s, rfl⟩
  rw [add_lie, lie_add, lie_add]; refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · refine Submodule.mem_sup_left ?_
    change ⁅u, v⁆ ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]; exact LieSubmodule.lie_mem_lie hu hv
  · rw [lie_smul, ← lie_skew u x, smul_neg]
    exact neg_mem (Submodule.smul_mem _ s (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)))
  · rw [smul_lie]; exact Submodule.smul_mem _ r
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
  · rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _

private theorem bijective_of_surjective_endo {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] V} (hsurj : Function.Surjective f) :
    Function.Bijective f := by
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have hker0 : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hsub : Subsingleton (LinearMap.ker f) := Module.finrank_zero_iff.mp hker0
  exact ⟨LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0), hsurj⟩

/-- For any `x ∉ derivedSeries ℝ L 1` of a finite-dimensional real Lie algebra `L` with
codimension-one derived ideal, `u ↦ ⁅x, u⁆` induces a linear automorphism of
$\mathfrak{g}^1 / \mathfrak{g}^2$. -/
noncomputable def adDerivedQuotientEquiv [FiniteDimensional ℝ L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L)
    {x : L} (hx : x ∉ LieAlgebra.derivedSeries ℝ L 1) :
    ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule ⧸
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
        (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype) ≃ₗ[ℝ]
    ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule ⧸
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
        (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype) :=
  let D₂' := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype
  LinearEquiv.ofBijective
    (Submodule.mapQ D₂' D₂' (adDerivedOneLinearMap x) fun _ hu ↦
      (LieAlgebra.derivedSeries ℝ L 2).lie_mem hu)
    (bijective_of_surjective_endo fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective D₂' q
      rcases Submodule.mem_sup.mp (derivedOne_le_derivedTwo_sup_ad hcodim hx u.2) with
        ⟨z, hz, _, hy, hzy⟩
      rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
      change Submodule.Quotient.mk (adDerivedOneLinearMap x ⟨w, hw⟩) = Submodule.Quotient.mk u
      rw [Submodule.Quotient.eq]
      change ⁅x, w⁆ - (u : L) ∈ (LieAlgebra.derivedSeries ℝ L 2).toSubmodule
      have hzy' : z + ⁅x, w⁆ = (u : L) := hzy
      rw [show ⁅x, w⁆ - (u : L) = -z by rw [← hzy']; abel]; exact neg_mem hz)

/-- Evaluation of `adDerivedQuotientEquiv` on `u ∈ derivedSeries ℝ L 1`. -/
@[simp, grind =]
theorem adDerivedQuotientEquiv_mk [FiniteDimensional ℝ L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L)
    {x : L} (hx : x ∉ LieAlgebra.derivedSeries ℝ L 1)
    (u : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule) :
    adDerivedQuotientEquiv hcodim hx (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨⁅x, (u : L)⁆, (LieAlgebra.derivedSeries ℝ L 1).lie_mem u.2⟩ := by rfl

/-- When `derivedSeries ℝ L 1` is abelian and has codimension one in `L`, the adjoint action of any
`x ∉ derivedSeries ℝ L 1` restricts to a linear automorphism of `derivedSeries ℝ L 1`. -/
noncomputable def adDerivedOneEquiv [FiniteDimensional ℝ L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L)
    (hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1))
    {x : L} (hx : x ∉ LieAlgebra.derivedSeries ℝ L 1) :
    LieAlgebra.derivedSeries ℝ L 1 ≃ₗ[ℝ] LieAlgebra.derivedSeries ℝ L 1 :=
  LinearEquiv.ofBijective (adDerivedOneLinearMap x) (bijective_of_surjective_endo fun u ↦ by
    have hD₂ : LieAlgebra.derivedSeries ℝ L 2 = ⊥ :=
      (LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mp hab
    have hu_mem := derivedOne_le_derivedTwo_sup_ad hcodim hx u.2
    rw [hD₂, LieSubmodule.bot_toSubmodule, bot_sup_eq] at hu_mem
    rcases Submodule.mem_map.mp hu_mem with ⟨w, hw, hxw⟩
    exact ⟨⟨w, hw⟩, Subtype.ext hxw⟩)

/-- Evaluation of `adDerivedOneEquiv` on an element `u : LieAlgebra.derivedSeries ℝ L 1`. -/
@[simp, grind =]
theorem adDerivedOneEquiv_apply [FiniteDimensional ℝ L]
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L)
    (hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1))
    {x : L} (hx : x ∉ LieAlgebra.derivedSeries ℝ L 1)
    (u : LieAlgebra.derivedSeries ℝ L 1) :
    (adDerivedOneEquiv hcodim hab hx u : L) = ⁅x, (u : L)⁆ := by rfl

/-- Existence of a basis `b : Module.Basis (Fin n) ℝ L` adapted to
$\mathfrak{g}^2 \le \mathfrak{g}^1 \le \mathfrak{g}$ when $\dim \mathfrak{g} = n$,
$\dim \mathfrak{g}^1 = n - 1$, and $\dim \mathfrak{g}^2 = k$. -/
theorem exists_adaptedBasis_derivedSeries_codim_one [FiniteDimensional ℝ L] {n k : ℕ}
    (hdim : Module.finrank ℝ L = n)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = n)
    (hk : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = k) :
    ∃ b : Module.Basis (Fin n) ℝ L,
      (∀ i : Fin n, (i : ℕ) < k → b i ∈ LieAlgebra.derivedSeries ℝ L 2) ∧
      (∀ i : Fin n, (i : ℕ) < n - 1 → b i ∈ LieAlgebra.derivedSeries ℝ L 1) := by
  set D₁ : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  set D₂ : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule
  have hle₂₁ : D₂ ≤ D₁ := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  have hkl : k ≤ n - 1 := by
    have hm := Submodule.finrank_mono hle₂₁
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) ≤
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) at hm; omega
  let D₂' : Submodule ℝ D₁ := D₂.comap D₁.subtype
  have hmap_D₂' : D₂'.map D₁.subtype = D₂ := by
    ext z; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, D₂']
    exact ⟨fun ⟨u, hu, huz⟩ ↦ huz ▸ hu, fun hz ↦ ⟨⟨z, hle₂₁ hz⟩, hz, rfl⟩⟩
  have hfr_D₂' : Module.finrank ℝ D₂' = k := by
    rw [← finrank_map_subtype D₁ D₂', hmap_D₂']; exact hk
  let m : ℕ := n - 1 - k
  have hfr_Q : Module.finrank ℝ (D₁ ⧸ D₂') = m := by
    have hq := Submodule.finrank_quotient_add_finrank D₂'
    change Module.finrank ℝ (D₁ ⧸ D₂') + Module.finrank ℝ D₂' =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) at hq; omega
  let b₂ : Module.Basis (Fin k) ℝ D₂ := Module.finBasisOfFinrankEq ℝ D₂ hk
  let bQ : Module.Basis (Fin m) ℝ (D₁ ⧸ D₂') := Module.finBasisOfFinrankEq ℝ (D₁ ⧸ D₂') hfr_Q
  let y : Fin m → D₁ := fun q ↦ Classical.choose (Submodule.Quotient.mk_surjective D₂' (bQ q))
  have hy_mk (q : Fin m) : D₂'.mkQ (y q) = bQ q :=
    Classical.choose_spec (Submodule.Quotient.mk_surjective D₂' (bQ q))
  have hD₁_ne_top : D₁ ≠ ⊤ := fun htop ↦ by
    have h := hcodim; change Module.finrank ℝ D₁ + 1 = n at h; rw [htop, finrank_top, hdim] at h
    omega
  have hex : ∃ x : L, x ∉ D₁ := by
    by_contra! hall; exact hD₁_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x_n, hx_n⟩ := hex
  let w : (Fin k ⊕ Fin m) ⊕ Fin 1 → L :=
    Sum.elim (Sum.elim (fun l ↦ (b₂ l : L)) (fun q ↦ (y q : L))) (fun _ ↦ x_n)
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one] at hc
    simp only [w, Sum.elim_inl, Sum.elim_inr] at hc
    have hsum₁_mem : (∑ l : Fin k, c (Sum.inl (Sum.inl l)) • (b₂ l : L)) ∈ D₁ :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hle₂₁ (b₂ l).2)
    have hsum₂_mem : (∑ q : Fin m, c (Sum.inl (Sum.inr q)) • (y q : L)) ∈ D₁ :=
      Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (y q).2
    have hc_last : c (Sum.inr 0) = 0 := by
      by_contra hne; apply hx_n
      have hmem : c (Sum.inr 0) • x_n ∈ D₁ := by
        rw [eq_neg_of_add_eq_zero_right hc]; exact neg_mem (add_mem hsum₁_mem hsum₂_mem)
      simpa [smul_smul, inv_mul_cancel₀ hne] using Submodule.smul_mem D₁ (c (Sum.inr 0))⁻¹ hmem
    rw [hc_last, zero_smul, add_zero] at hc
    have hc_D₁ : (∑ l : Fin k, c (Sum.inl (Sum.inl l)) • (⟨(b₂ l : L), hle₂₁ (b₂ l).2⟩ : D₁)) +
        (∑ q : Fin m, c (Sum.inl (Sum.inr q)) • y q) = 0 := Subtype.ext (by simpa using hc)
    have hmk₁ : D₂'.mkQ
        (∑ l : Fin k, c (Sum.inl (Sum.inl l)) • (⟨(b₂ l : L), hle₂₁ (b₂ l).2⟩ : D₁)) = 0 :=
      (Submodule.Quotient.mk_eq_zero D₂').mpr
        (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (b₂ l).2)
    have hmkQ := congrArg D₂'.mkQ hc_D₁
    rw [map_add, map_zero, hmk₁, zero_add, map_sum] at hmkQ
    simp only [map_smul, hy_mk] at hmkQ
    have hc_mid (q : Fin m) : c (Sum.inl (Sum.inr q)) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent
        (fun r ↦ c (Sum.inl (Sum.inr r))) hmkQ q
    have hc_low_D₂ : ∑ l : Fin k, c (Sum.inl (Sum.inl l)) • b₂ l = 0 :=
      Subtype.ext (by simpa [hc_mid] using hc)
    rintro ((l | q) | i)
    · exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hc_low_D₂ l
    · exact hc_mid q
    · fin_cases i; exact hc_last
  have hcard : Fintype.card ((Fin k ⊕ Fin m) ⊕ Fin 1) = Module.finrank ℝ L := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      hdim]; omega
  let bw : Module.Basis ((Fin k ⊕ Fin m) ⊕ Fin 1) ℝ L :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  let eIdx : ((Fin k ⊕ Fin m) ⊕ Fin 1) ≃ Fin n :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
      (finCongr (by omega))
  refine ⟨bw.reindex eIdx, eIdx.surjective.forall.mpr ?_, eIdx.surjective.forall.mpr ?_⟩
  · rintro ((l | q) | i) hi
    · simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, bw,
        coe_basisOfLinearIndependentOfCardEqFinrank, w, Sum.elim_inl]; exact (b₂ l).2
    · exfalso; simp [eIdx] at hi
    · exfalso; fin_cases i; simp [eIdx] at hi
  · rintro ((l | q) | i) hi
    · simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, bw,
        coe_basisOfLinearIndependentOfCardEqFinrank, w, Sum.elim_inl]; exact hle₂₁ (b₂ l).2
    · simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, bw,
        coe_basisOfLinearIndependentOfCardEqFinrank, w, Sum.elim_inl, Sum.elim_inr]; exact (y q).2
    · exfalso; fin_cases i; simp [eIdx] at hi; omega

/-- The `(n - 1 - k) × (n - 1 - k)` structure-constant submatrix `A` of `b ↦ ⁅b, b (n - 1)⁆`
modulo the first `k` basis vectors of `b : Module.Basis (Fin n) ℝ L` (`0 < n`). -/
noncomputable def adSubmatrix {n : ℕ} (k : ℕ) (hn : 0 < n)
    (b : Module.Basis (Fin n) ℝ L) : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ :=
  Matrix.of fun p q ↦
    b.repr ⁅b ⟨k + q.1, by have := q.2; omega⟩, b ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⁆
      ⟨k + p.1, by have := p.2; omega⟩

/-- Definitional unfolding of `adSubmatrix`. -/
theorem adSubmatrix_def {n : ℕ} (k : ℕ) (hn : 0 < n) (b : Module.Basis (Fin n) ℝ L) :
    adSubmatrix k hn b = Matrix.of fun p q ↦
      b.repr ⁅b ⟨k + q.1, by have := q.2; omega⟩, b ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⁆
        ⟨k + p.1, by have := p.2; omega⟩ := by rfl

/-- Entry evaluation of `adSubmatrix`. -/
@[simp, grind =]
theorem adSubmatrix_apply {n : ℕ} (k : ℕ) (hn : 0 < n) (b : Module.Basis (Fin n) ℝ L)
    (p q : Fin (n - 1 - k)) :
    adSubmatrix k hn b p q =
      b.repr ⁅b ⟨k + q.1, by have := q.2; omega⟩, b ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⁆
        ⟨k + p.1, by have := p.2; omega⟩ := by rfl

private theorem isUnit_matrix_of_mulVec_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hinj : ∀ v : Fin m → ℝ, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  let b := Pi.basisFun ℝ (Fin m)
  have hker : LinearMap.ker A.mulVecLin = ⊥ := eq_bot_iff.mpr fun v hv ↦ hinj v hv
  have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, finrank_bot, add_zero] at hrk
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective A.mulVecLin
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrk)⟩
  have hA : LinearMap.toMatrix b b e.toLinearMap = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change (A *ᵥ b j) i = A i j
    simp [b, Pi.basisFun_apply]
  rw [← hA]
  exact ⟨⟨LinearMap.toMatrix b b e.toLinearMap, LinearMap.toMatrix b b e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix_comp, e.comp_symm, LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_comp, e.symm_comp, LinearMap.toMatrix_id]⟩, rfl⟩

private theorem adaptedBasis_mem_iff [FiniteDimensional ℝ L] {n s : ℕ}
    {S : Submodule ℝ L} (hs : Module.finrank ℝ S = s) (hsn : s ≤ n)
    (b : Module.Basis (Fin n) ℝ L) (hbS : ∀ i : Fin n, (i : ℕ) < s → b i ∈ S) (u : L) :
    u ∈ S ↔ ∀ i : Fin n, s ≤ (i : ℕ) → b.repr u i = 0 := by
  let emb : Fin s ↪ Fin n := ⟨fun l ↦ ⟨l.1, by omega⟩, fun l₁ l₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hli : LinearIndependent ℝ (b ∘ emb) := b.linearIndependent.comp emb emb.injective
  let T : Submodule ℝ L := Submodule.span ℝ (Set.range (b ∘ emb))
  have hTS : T ≤ S := by rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact hbS (emb l) l.2
  have hfrT : Module.finrank ℝ T = s := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [← submodule_eq_of_le_of_finrank_eq hTS (hfrT.trans hs.symm)]
  refine ⟨fun hu i _ ↦ ?_, fun hzero ↦ ?_⟩
  · refine Submodule.span_induction (p := fun w _ ↦ b.repr w i = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hu
    rintro _ ⟨l, rfl⟩
    have hne : emb l ≠ i := fun heq ↦ by
      have h1 : l.1 = i.1 := congrArg Fin.val heq; have h2 := l.2; omega
    simp [b.repr_self, hne]
  · rw [← b.sum_repr u]; refine Submodule.sum_mem T fun i _ ↦ ?_
    by_cases his : (i : ℕ) < s
    · exact Submodule.smul_mem T _ (Submodule.subset_span ⟨⟨i.1, his⟩, rfl⟩)
    · rw [hzero i (by omega), zero_smul]; exact zero_mem T

/-- In any basis `b : Module.Basis (Fin n) ℝ L` adapted to $\mathfrak{g}^2 \le \mathfrak{g}^1 \le L$
with $\dim L = n$, $\dim \mathfrak{g}^1 = n - 1$, and $\dim \mathfrak{g}^2 = k$, the
$(n - 1 - k) \times (n - 1 - k)$ structure-constant matrix `adSubmatrix k hn b` is invertible. -/
theorem isUnit_adSubmatrix_of_adaptedBasis [FiniteDimensional ℝ L] {n k : ℕ}
    (hn : 0 < n) (hdim : Module.finrank ℝ L = n)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = n)
    (hfr₂ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = k)
    (b : Module.Basis (Fin n) ℝ L)
    (hb₂ : ∀ i : Fin n, (i : ℕ) < k → b i ∈ LieAlgebra.derivedSeries ℝ L 2)
    (hb₁ : ∀ i : Fin n, (i : ℕ) < n - 1 → b i ∈ LieAlgebra.derivedSeries ℝ L 1) :
    IsUnit (adSubmatrix k hn b) := by
  have hk : k ≤ n - 1 := by
    have hm := Submodule.finrank_mono (LieAlgebra.derivedSeriesOfIdeal_succ_le (R := ℝ) (L := L)
      ⊤ 1)
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) ≤
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) at hm; omega
  have hmem₁ := fun u ↦ adaptedBasis_mem_iff (S := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule)
    (by change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = n - 1; omega) (by omega) b hb₁ u
  have hmem₂ := fun u ↦ adaptedBasis_mem_iff (S := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule)
    hfr₂ (by omega) b hb₂ u
  let x_n : L := b ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hx_n : x_n ∉ LieAlgebra.derivedSeries ℝ L 1 := fun hmem ↦ by
    have h0 := (hmem₁ x_n).mp hmem ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ le_rfl
    simp [x_n] at h0
  have hcodim' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L := by
    omega
  refine isUnit_matrix_of_mulVec_eq_zero _ fun v hv ↦ ?_
  let u : L := ∑ q : Fin (n - 1 - k), v q • b ⟨k + q.1, by have := q.2; omega⟩
  have hu₁ : u ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
      (hb₁ ⟨k + q.1, by have := q.2; omega⟩ (by dsimp; have := q.2; omega))
  have hbr_mem₂ : ⁅x_n, u⁆ ∈ LieAlgebra.derivedSeries ℝ L 2 := by
    rw [← lie_skew x_n u]; refine neg_mem ((hmem₂ ⁅u, x_n⁆).mpr fun i hi ↦ ?_)
    by_cases hin : (i : ℕ) < n - 1
    · let p : Fin (n - 1 - k) := ⟨i.1 - k, by omega⟩
      have hip : i = ⟨k + p.1, by have := p.2; omega⟩ := by ext; dsimp [p]; omega
      rw [hip, ← b.coord_apply]
      simp only [u, sum_lie, smul_lie, map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
      have heq : (∑ x : Fin (n - 1 - k),
          v x * b.repr ⁅b ⟨k + x.1, by have := x.2; omega⟩, x_n⁆
            ⟨k + p.1, by have := p.2; omega⟩) = (adSubmatrix k hn b *ᵥ v) p := by
        simp only [Matrix.mulVec, dotProduct, adSubmatrix_apply, x_n]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact heq.trans (congrFun hv p)
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
        ext; have := i.2; dsimp; omega
      rw [hi_eq]
      have hbr₁ : ⁅u, x_n⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
        rw [← lie_skew u x_n]; exact neg_mem ((LieAlgebra.derivedSeries ℝ L 1).lie_mem hu₁)
      exact (hmem₁ ⁅u, x_n⁆).mp hbr₁ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ le_rfl
  let D₂' := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype
  have hq0 : adDerivedQuotientEquiv hcodim' hx_n (Submodule.Quotient.mk (p := D₂') ⟨u, hu₁⟩) = 0 :=
    by rw [adDerivedQuotientEquiv_mk, Submodule.Quotient.mk_eq_zero]; exact hbr_mem₂
  have hu₂ : u ∈ LieAlgebra.derivedSeries ℝ L 2 := (Submodule.Quotient.mk_eq_zero D₂').mp <|
    (adDerivedQuotientEquiv hcodim' hx_n).injective (hq0.trans (map_zero _).symm)
  ext q
  have hcoord0 := (hmem₂ u).mp hu₂ ⟨k + q.1, by have := q.2; omega⟩ (by simp)
  have hcoord_eq : b.repr u ⟨k + q.1, by have := q.2; omega⟩ = v q := by
    rw [← b.coord_apply]
    simp only [u, map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      have hne : (⟨k + r.1, by have := r.2; omega⟩ : Fin n) ≠
          ⟨k + q.1, by have := q.2; omega⟩ := fun h ↦
        hrq (Fin.ext (by have := Fin.mk.inj h; omega))
      simp [hne]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  exact hcoord_eq.symm.trans hcoord0

end OrbitDimAndQuotientAutomorphism

/-! ### Part 3: Necessary and Sufficient Conditions for $\mathrm{MD}(n, n - 1)$-Algebras -/

section Theorem43
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- If `L` is an `n`-dimensional real solvable Lie algebra (`3 ≤ n`) whose `(n - 1)`-dimensional
first derived ideal is commutative, then `L` is an indecomposable $\mathrm{MD}(n, n - 1)$-algebra.
-/
theorem mdnmAlgebra_of_codim_one_isLieAbelian [FiniteDimensional ℝ L] [LieAlgebra.IsSolvable L]
    {n : ℕ} (hn : 3 ≤ n) (hdim : Module.finrank ℝ L = n)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = n - 1)
    (hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    IsMDnmAlgebra n (n - 1) L ∧ IsIndecomposable L := by
  obtain ⟨horb, hmax⟩ :=
    coadjointOrbitDim_mem_zero_two_of_codim_one_abelian (by omega) hdim (by omega) hab
  have hMD := (isMDAlgebra_def L).mpr ⟨inferInstance, inferInstance, fun F ↦ hmax.symm ▸ horb F⟩
  exact ⟨(isMDnmAlgebra_def n (n - 1) L).mpr ⟨(isMDnAlgebra_def n L).mpr ⟨hMD, hdim⟩,
    by omega, by omega, hcodim⟩,
    isIndecomposable_of_finrank_derivedSeries_one_add_one_eq (by omega)⟩

private theorem pfaffian_eq_zero_of_coadjointOrbitDim_le_two [FiniteDimensional ℝ L]
    {F : Module.Dual ℝ L} (horb : coadjointOrbitDim L F ≤ 2) (x₀ x₁ x₂ x₃ : L) :
    F ⁅x₀, x₁⁆ * F ⁅x₂, x₃⁆ - F ⁅x₀, x₂⁆ * F ⁅x₁, x₃⁆ + F ⁅x₀, x₃⁆ * F ⁅x₁, x₂⁆ = 0 := by
  let v : Fin 4 → L := ![x₀, x₁, x₂, x₃]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b ↦ F ⁅v a, v b⁆
  have hskew : Mᵀ = -M := by
    ext a b; simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rw [← lie_skew (v b) (v a), map_neg]
  have hdet0 : M.det = 0 := by
    by_contra hne
    have hbound := LieAlgebra.card_add_functionalIndex_le_of_isUnit_gram_det F v
      (isUnit_iff_ne_zero.mpr hne)
    rw [Fintype.card_fin] at hbound
    have horb_eq := coadjointOrbitDim_eq_finrank_sub_functionalIndex (L := L) F; omega
  simpa only [M, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using
    (det_skewSymmetric_fin_four_eq_zero_iff M hskew).mp hdet0

private theorem lie_mem_of_basis_lt {n : ℕ} (hn : 0 < n) (b : Module.Basis (Fin n) ℝ L)
    (S : Submodule ℝ L) (hmem : ∀ i j : Fin n, (i : ℕ) < n - 1 → (j : ℕ) < n - 1 → ⁅b i, b j⁆ ∈ S)
    {u v : L} (hu : b.repr u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0)
    (hv : b.repr v ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0) : ⁅u, v⁆ ∈ S := by
  rw [← b.sum_repr u, ← b.sum_repr v, sum_lie]; refine Submodule.sum_mem S fun i _ ↦ ?_
  rw [lie_sum]; refine Submodule.sum_mem S fun j _ ↦ ?_; rw [smul_lie, lie_smul]
  by_cases hin : (i : ℕ) < n - 1
  · by_cases hjn : (j : ℕ) < n - 1
    · exact Submodule.smul_mem S _ (Submodule.smul_mem S _ (hmem i j hin hjn))
    · rw [show j = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ by ext; have := j.2; dsimp; omega,
        hv, zero_smul, smul_zero]; exact zero_mem S
  · rw [show i = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ by ext; have := i.2; dsimp; omega,
      hu, zero_smul]; exact zero_mem S

/-- For `4 < n`, every $\mathrm{MD}(n, n - 1)$-algebra has commutative first derived ideal
$\mathfrak{g}^1 = [\mathfrak{g}, \mathfrak{g}]$. -/
theorem isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt {n : ℕ} (hn : 4 < n)
    (hMDnm : IsMDnmAlgebra n (n - 1) L) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) := by
  rcases (isMDnmAlgebra_def n (n - 1) L).mp hMDnm with ⟨hMDn, _, _, hfr₁⟩
  rcases (isMDnAlgebra_def n L).mp hMDn with ⟨hMD, hdim⟩
  have hMD' := (isMDAlgebra_def L).mp hMD
  let _ := hMD'.1; let _ := hMD'.2.1
  by_contra hnotab
  have hD₂_ne : LieAlgebra.derivedSeries ℝ L 2 ≠ ⊥ := fun hbot ↦
    hnotab ((LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mpr hbot)
  set k : ℕ := Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) with hk_def
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = 0 := by omega
    have hsub : Subsingleton (LieAlgebra.derivedSeries ℝ L 2) := Module.finrank_zero_iff.mp hk0'
    exact hD₂_ne (eq_bot_iff.mpr fun u hu ↦
      congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : LieAlgebra.derivedSeries ℝ L 2) 0))
  have hk_le_sub_three : k + 2 ≤ n - 1 := by
    by_contra hgt; exact hD₂_ne (derivedSeries_two_eq_bot_of_codim_le_one (L := L) (by omega))
  set m : ℕ := n - 1 - k
  have hm_ge_two : 2 ≤ m := by omega
  have hkm : k + m = n - 1 := by omega
  have hn_pos : 0 < n := by omega
  obtain ⟨b, hb₂, hb₁⟩ := exists_adaptedBasis_derivedSeries_codim_one hdim (by omega) hk_def.symm
  have hmem₁ := fun u ↦ adaptedBasis_mem_iff (S := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule)
    hfr₁ (by omega) b hb₁ u
  have hmem₂ := fun u ↦ adaptedBasis_mem_iff (S := (LieAlgebra.derivedSeries ℝ L 2).toSubmodule)
    hk_def.symm (by omega) b hb₂ u
  obtain ⟨U, hU⟩ := isUnit_adSubmatrix_of_adaptedBasis hn_pos hdim (by omega) hk_def.symm b hb₂ hb₁
  let x_n : L := b ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  let b_low (l : Fin k) : L := b ⟨l.1, by have := l.2; omega⟩
  let b_mid (q : Fin m) : L := b ⟨k + q.1, by have := q.2; omega⟩
  have hb_low (l : Fin k) : b_low l ∈ LieAlgebra.derivedSeries ℝ L 2 := hb₂ _ l.2
  have hb_mid (q : Fin m) : b_mid q ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    hb₁ _ (by dsimp; have := q.2; omega)
  have horb_all (F : Module.Dual ℝ L) : coadjointOrbitDim L F ≤ 2 := by
    rcases (maxCoadjointOrbitDim_eq_two_of_isMDAlgebra_of_codim_one hMD (by omega) (by omega)).2 F
      with h0 | h2 <;> omega
  have hex_F (l₀ : Fin k) (w : Fin m → ℝ) :
      ∃ F : Module.Dual ℝ L,
        (∀ z ∈ LieAlgebra.derivedSeries ℝ L 2, F z = b.repr z ⟨l₀.1, by have := l₀.2; omega⟩) ∧
        (∀ q : Fin m, F ⁅b_mid q, x_n⁆ = w q) := by
    let c_low : Fin m → ℝ := fun q ↦ b.repr ⁅b_mid q, x_n⁆ ⟨l₀.1, by have := l₀.2; omega⟩
    let f_mid : Fin m → ℝ := U.invᵀ *ᵥ (w - c_low)
    have hf_mid : (adSubmatrix k hn_pos b)ᵀ *ᵥ f_mid = w - c_low := by
      dsimp only [f_mid]; rw [← hU, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, U.inv_val,
        Matrix.transpose_one, Matrix.one_mulVec]
    let F : Module.Dual ℝ L := b.coord ⟨l₀.1, by have := l₀.2; omega⟩ +
      ∑ p : Fin m, f_mid p • b.coord ⟨k + p.1, by have := p.2; omega⟩
    refine ⟨F, fun z hz ↦ ?_, fun q ↦ ?_⟩
    · simp only [F, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.coord_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun p _ ↦ by
        rw [(hmem₂ z).mp hz ⟨k + p.1, by have := p.2; omega⟩ (by simp), mul_zero], add_zero]
    · simp only [F, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.coord_apply, smul_eq_mul]
      have h1 : (∑ p : Fin m, f_mid p * b.repr ⁅b_mid q, x_n⁆ ⟨k + p.1, by have := p.2; omega⟩) =
          ((adSubmatrix k hn_pos b)ᵀ *ᵥ f_mid) q := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adSubmatrix_apply, b_mid, x_n]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h1, hf_mid, Pi.sub_apply]; dsimp only [c_low]; ring
  have hab₂ := isLieAbelian_derivedSeries_two_of_isMDAlgebra hMD
  have hlie_D₂_D₂ (l₁ l₂ : Fin k) : ⁅b_low l₁, b_low l₂⁆ = 0 :=
    lie_eq_zero_of_isLieAbelian hab₂ (hb_low l₁) (hb_low l₂)
  have h_eq_zero_of_D₂ {z : L} (hz : z ∈ LieAlgebra.derivedSeries ℝ L 2)
      (hcoord : ∀ l₀ : Fin k, b.repr z ⟨l₀.1, by have := l₀.2; omega⟩ = 0) : z = 0 := by
    apply b.repr.injective; ext i; simp only [map_zero, Finsupp.zero_apply]
    exact if hik : (i : ℕ) < k then hcoord ⟨i.1, hik⟩ else (hmem₂ z).mp hz i (by omega)
  have hlie_D₁_D₁_mem₂ {u v : L} (hu : u ∈ LieAlgebra.derivedSeries ℝ L 1)
      (hv : v ∈ LieAlgebra.derivedSeries ℝ L 1) : ⁅u, v⁆ ∈ LieAlgebra.derivedSeries ℝ L 2 := by
    change ⁅u, v⁆ ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]; exact LieSubmodule.lie_mem_lie hu hv
  have h_comm_D₂_mid (l : Fin k) (r : Fin m) : ⁅b_low l, b_mid r⁆ = 0 := by
    let s : Fin m := if r.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hsr : s ≠ r := by
      intro h; have hval := congrArg Fin.val h
      by_cases hr0 : r.1 = 0
      · simp [s, hr0] at hval
      · simp [s, hr0] at hval; omega
    have hmem_l (y : L) : ⁅b_low l, y⁆ ∈ LieAlgebra.derivedSeries ℝ L 2 := by
      rw [← lie_skew]; exact neg_mem ((LieAlgebra.derivedSeries ℝ L 2).lie_mem (hb_low l))
    have hmem_rs := hlie_D₁_D₁_mem₂ (hb_mid r) (hb_mid s)
    refine h_eq_zero_of_D₂ (hmem_l (b_mid r)) fun l₀ ↦ ?_
    obtain ⟨F₀, hF₀₂, hF₀w⟩ := hex_F l₀ 0
    obtain ⟨F₁, hF₁₂, hF₁w⟩ := hex_F l₀ (Pi.single s 1)
    have hpf₀ :=
      pfaffian_eq_zero_of_coadjointOrbitDim_le_two (horb_all F₀) (b_low l) (b_mid r) (b_mid s) x_n
    have hpf₁ :=
      pfaffian_eq_zero_of_coadjointOrbitDim_le_two (horb_all F₁) (b_low l) (b_mid r) (b_mid s) x_n
    rw [hF₀w r, hF₀w s, hF₀₂ _ (hmem_l x_n), hF₀₂ _ hmem_rs] at hpf₀
    rw [hF₁w r, hF₁w s, hF₁₂ _ (hmem_l (b_mid r)), hF₁₂ _ (hmem_l (b_mid s)),
      hF₁₂ _ (hmem_l x_n), hF₁₂ _ hmem_rs] at hpf₁
    simp only [Pi.zero_apply, mul_zero, sub_zero, zero_add, Pi.single_eq_same,
      Pi.single_eq_of_ne hsr.symm, mul_one] at hpf₀ hpf₁; linarith
  have h_comm_lt_k {i j : Fin n} (hin : (i : ℕ) < n - 1) (hjn : (j : ℕ) < n - 1)
      (h : (i : ℕ) < k ∨ (j : ℕ) < k) : ⁅b i, b j⁆ = 0 := by
    rcases h with hik | hjk
    · by_cases hjk : (j : ℕ) < k
      · exact hlie_D₂_D₂ ⟨i.1, hik⟩ ⟨j.1, hjk⟩
      · rw [show b j = b_mid ⟨j.1 - k, by omega⟩ from congrArg b (by ext; dsimp; omega)]
        exact h_comm_D₂_mid ⟨i.1, hik⟩ ⟨j.1 - k, by omega⟩
    · by_cases hik : (i : ℕ) < k
      · exact hlie_D₂_D₂ ⟨i.1, hik⟩ ⟨j.1, hjk⟩
      · rw [← lie_skew (b i) (b j),
          show b i = b_mid ⟨i.1 - k, by omega⟩ from congrArg b (by ext; dsimp; omega)]
        change -⁅b_low ⟨j.1, hjk⟩, _⁆ = 0; rw [h_comm_D₂_mid, neg_zero]
  by_cases hm2 : m = 2
  · let z₀ : L := ⁅b_mid ⟨0, by omega⟩, b_mid ⟨1, by omega⟩⁆
    have hD₂_le : (LieAlgebra.derivedSeries ℝ L 2).toSubmodule ≤ Submodule.span ℝ {z₀} := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      refine lie_mem_of_basis_lt hn_pos b _ (fun i j hin hjn ↦ ?_)
        ((hmem₁ u).mp hu ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ le_rfl)
        ((hmem₁ v).mp hv ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ le_rfl)
      by_cases hlt : (i : ℕ) < k ∨ (j : ℕ) < k
      · rw [h_comm_lt_k hin hjn hlt]; exact zero_mem _
      · push Not at hlt
        rcases (by omega : i.1 = k ∨ i.1 = k + 1) with hi_k | hi_k1 <;>
          rcases (by omega : j.1 = k ∨ j.1 = k + 1) with hj_k | hj_k1
        · rw [Fin.ext (hi_k.trans hj_k.symm), lie_self]; exact zero_mem _
        · rw [show b i = b_mid ⟨0, by omega⟩ from congrArg b (by ext; dsimp; omega),
            show b j = b_mid ⟨1, by omega⟩ from congrArg b (by ext; dsimp; omega)]
          exact Submodule.subset_span rfl
        · rw [show b i = b_mid ⟨1, by omega⟩ from congrArg b (by ext; dsimp; omega),
            show b j = b_mid ⟨0, by omega⟩ from congrArg b (by ext; dsimp; omega),
            ← lie_skew (b_mid ⟨1, by omega⟩) (b_mid ⟨0, by omega⟩)]
          exact neg_mem (Submodule.subset_span rfl)
        · rw [Fin.ext (hi_k1.trans hj_k1.symm), lie_self]; exact zero_mem _
    have hspan_le : Module.finrank ℝ (Submodule.span ℝ {z₀}) ≤ 1 := by
      by_cases hz₀ : z₀ = 0
      · rw [hz₀, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hz₀]
    have hk_le_one : k ≤ 1 := (Submodule.finrank_mono hD₂_le).trans hspan_le; omega
  · have hm_ge_three : 3 ≤ m := by omega
    have h_comm_mid_mid (r s : Fin m) : ⁅b_mid r, b_mid s⁆ = 0 := by
      by_cases hrs : r = s
      · subst hrs; exact lie_self _
      · have hrs_val : r.1 ≠ s.1 := fun hv ↦ hrs (Fin.ext hv)
        let t : Fin m :=
          if r.1 ≠ 0 ∧ s.1 ≠ 0 then ⟨0, by omega⟩
          else if r.1 ≠ 1 ∧ s.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
        have htr : t ≠ r := by
          by_cases h0 : r.1 ≠ 0 ∧ s.1 ≠ 0 <;> by_cases h1 : r.1 ≠ 1 ∧ s.1 ≠ 1 <;>
            { intro h; have := congrArg Fin.val h; simp [t, h0, h1] at this; omega }
        have hts : t ≠ s := by
          by_cases h0 : r.1 ≠ 0 ∧ s.1 ≠ 0 <;> by_cases h1 : r.1 ≠ 1 ∧ s.1 ≠ 1 <;>
            { intro h; have := congrArg Fin.val h; simp [t, h0, h1] at this; omega }
        have hmem_rs := hlie_D₁_D₁_mem₂ (hb_mid r) (hb_mid s)
        refine h_eq_zero_of_D₂ hmem_rs fun l₀ ↦ ?_
        obtain ⟨F, hF₂, hFw⟩ := hex_F l₀ (Pi.single t 1)
        have hpf := pfaffian_eq_zero_of_coadjointOrbitDim_le_two (horb_all F)
          (b_mid r) (b_mid s) (b_mid t) x_n
        rw [hFw r, hFw s, hFw t, hF₂ _ hmem_rs] at hpf
        simpa only [Pi.single_eq_same, Pi.single_eq_of_ne htr.symm, Pi.single_eq_of_ne hts.symm,
          mul_one, mul_zero, zero_mul, sub_zero, add_zero] using hpf
    refine hnotab ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    change ⁅u, v⁆ = 0; rw [← Submodule.mem_bot (R := ℝ)]
    refine lie_mem_of_basis_lt hn_pos b ⊥ (fun i j hin hjn ↦ ?_)
      ((hmem₁ u).mp hu ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ le_rfl)
      ((hmem₁ v).mp hv ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ le_rfl)
    rw [Submodule.mem_bot]
    by_cases hlt : (i : ℕ) < k ∨ (j : ℕ) < k
    · exact h_comm_lt_k hin hjn hlt
    · push Not at hlt
      rw [show b i = b_mid ⟨i.1 - k, by omega⟩ from congrArg b (by ext; dsimp; omega),
        show b j = b_mid ⟨j.1 - k, by omega⟩ from congrArg b (by ext; dsimp; omega)]
      exact h_comm_mid_mid ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩

/-- Sharp commutativity equivalence for codimension-one derived ideals in dimension `4 < n`:
an `n`-dimensional solvable real Lie algebra with `(n - 1)`-dimensional first derived ideal is an
$\mathrm{MD}(n, n - 1)$-algebra if and only if its first derived ideal is commutative. -/
theorem isMDnmAlgebra_codim_one_iff_isLieAbelian_of_four_lt [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L] {n : ℕ} (hn : 4 < n) (hdim : Module.finrank ℝ L = n)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = n - 1) :
    IsMDnmAlgebra n (n - 1) L ↔ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) :=
  ⟨isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt hn,
    fun hab ↦ (mdnmAlgebra_of_codim_one_isLieAbelian (by omega) hdim hcodim hab).1⟩

/-- The four-dimensional real Diamond Lie algebra `DiamondAlgebra 1` is an
$\mathrm{MD}(4, 3)$-algebra. -/
theorem isMDnmAlgebra_diamondAlgebra_one_codim : IsMDnmAlgebra 4 3 (DiamondAlgebra 1) := by
  have horb_pair (F : Module.Dual ℝ (DiamondAlgebra 1)) :
      coadjointOrbitDim (DiamondAlgebra 1) F = 0 ∨
        coadjointOrbitDim (DiamondAlgebra 1) F = 2 := by
    rw [coadjointOrbitDim_def, finrank_quotient_lieAnnihilator_diamondAlgebra_one]
    split_ifs <;> simp
  have hmax : maxCoadjointOrbitDim (DiamondAlgebra 1) = 2 := by
    apply le_antisymm
    · obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := DiamondAlgebra 1)
      rcases horb_pair F with h0 | h2 <;> omega
    · obtain ⟨F₀, hF₀⟩ := exists_dual_rank_two_diamondAlgebra_one
      have hle := coadjointOrbitDim_le_maxCoadjointOrbitDim F₀
      rw [coadjointOrbitDim_def, hF₀] at hle; exact hle
  have hMD :=
    (isMDAlgebra_def _).mpr ⟨inferInstance, inferInstance, fun F ↦ hmax.symm ▸ horb_pair F⟩
  rw [isMDnmAlgebra_def, isMDnAlgebra_def]
  exact ⟨⟨hMD, finrank_diamondAlgebra 1⟩, by omega, by omega,
    finrank_derivedSeries_one_diamondAlgebra Nat.zero_lt_one⟩

/-- The first derived ideal of `DiamondAlgebra 1` is non-abelian. -/
theorem not_isLieAbelian_derivedSeries_one_diamondAlgebra_one :
    ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ (DiamondAlgebra 1) 1) := fun hab ↦ by
  have hZ := lie_eq_zero_of_isLieAbelian hab
    ((mem_derivedSeries_one_diamondAlgebra_iff Nat.zero_lt_one (DiamondAlgebra.X 1 0)).mpr rfl)
    ((mem_derivedSeries_one_diamondAlgebra_iff Nat.zero_lt_one (DiamondAlgebra.Y 1 0)).mpr rfl)
  simp only [DiamondAlgebra.lie_X_Y, ↓reduceIte] at hZ
  exact DiamondAlgebra.Z_ne_zero 1 hZ

/-- Sharpness of `4 < n`: at `n = 4` there exists an $\mathrm{MD}(4, 3)$-algebra whose first
derived ideal is non-abelian (witnessed by `DiamondAlgebra 1`). -/
theorem exists_md43_not_isLieAbelian_derivedSeries_one :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L),
      IsMDnmAlgebra 4 3 L ∧ ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) :=
  ⟨DiamondAlgebra 1, inferInstance, inferInstance,
    isMDnmAlgebra_diamondAlgebra_one_codim, not_isLieAbelian_derivedSeries_one_diamondAlgebra_one⟩

end Theorem43

/-! ### Part 4: Semidirect Matrix Models `CodimOneAbelianMD` and Classification -/

/-- The `(d + 1)`-dimensional real solvable Lie algebra on `(Fin d → ℝ) × ℝ` defined by a
`d × d` real matrix `A`, with bracket `[X_{d+1}, X_j]_A = ∑ i, A i j • X_i` and abelian
codimension-one subspace `{u | u.snd = 0}`. -/
@[ext]
structure CodimOneAbelianMD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) where
  /-- Coordinates along `X₁, …, X_d`. -/
  fst : Fin d → ℝ
  /-- Coordinate along `X_{d+1}`. -/
  snd : ℝ

namespace CodimOneAbelianMD
section ModuleAndLie
variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

instance : Zero (CodimOneAbelianMD A) := ⟨⟨0, 0⟩⟩
instance : Add (CodimOneAbelianMD A) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg (CodimOneAbelianMD A) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
instance : Sub (CodimOneAbelianMD A) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (CodimOneAbelianMD A) :=
  ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩
@[simp, grind =] theorem zero_fst : (0 : CodimOneAbelianMD A).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : CodimOneAbelianMD A).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (u v : CodimOneAbelianMD A) : (u + v).fst = u.fst + v.fst := by
  rfl
@[simp, grind =] theorem add_snd (u v : CodimOneAbelianMD A) : (u + v).snd = u.snd + v.snd := by
  rfl
@[simp, grind =] theorem neg_fst (u : CodimOneAbelianMD A) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd (u : CodimOneAbelianMD A) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst (u v : CodimOneAbelianMD A) : (u - v).fst = u.fst - v.fst := by
  rfl
@[simp, grind =] theorem sub_snd (u v : CodimOneAbelianMD A) : (u - v).snd = u.snd - v.snd := by
  rfl
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S ℝ] (c : S) (u : CodimOneAbelianMD A) :
    (c • u).fst = c • u.fst := by rfl
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S ℝ] (c : S) (u : CodimOneAbelianMD A) :
    (c • u).snd = c • u.snd := by rfl

instance instAddCommGroup : AddCommGroup (CodimOneAbelianMD A) :=
  Function.Injective.addCommGroup (fun u : CodimOneAbelianMD A ↦ (u.fst, u.snd))
    (fun u v h ↦ by cases u; cases v; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem sum_fst {ι : Type*} (s : Finset ι) (f : ι → CodimOneAbelianMD A) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical induction s using Finset.induction <;> simp [*]
@[simp] theorem sum_snd {ι : Type*} (s : Finset ι) (f : ι → CodimOneAbelianMD A) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical induction s using Finset.induction <;> simp [*]

instance instModule : Module ℝ (CodimOneAbelianMD A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instBracket : Bracket (CodimOneAbelianMD A) (CodimOneAbelianMD A) where
  bracket u v := ⟨u.snd • (A *ᵥ v.fst) - v.snd • (A *ᵥ u.fst), 0⟩
@[simp, grind =] theorem lie_fst (u v : CodimOneAbelianMD A) :
    ⁅u, v⁆.fst = u.snd • (A *ᵥ v.fst) - v.snd • (A *ᵥ u.fst) := by rfl
@[simp, grind =] theorem lie_snd (u v : CodimOneAbelianMD A) : ⁅u, v⁆.snd = 0 := by rfl

instance instLieRing : LieRing (CodimOneAbelianMD A) where
  add_lie _ _ _ := by
    ext i <;> [skip; simp]
    simp only [lie_fst, add_fst, add_snd, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  lie_add _ _ _ := by
    ext i <;> [skip; simp]
    simp only [lie_fst, add_fst, add_snd, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by
    ext i <;> [skip; simp]
    simp only [lie_fst, lie_snd, add_fst, Matrix.mulVec_sub, Matrix.mulVec_smul, zero_smul,
      zero_sub, sub_zero, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]; ring

instance instLieAlgebra : LieAlgebra ℝ (CodimOneAbelianMD A) where
  lie_smul _ _ _ := by
    ext i <;> [skip; simp]
    simp only [lie_fst, smul_fst, smul_snd, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring

end ModuleAndLie

section GeneratorsAndBasis
variable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)

/-- Basis vector `X_j` (`j : Fin d`) of `{u | u.snd = 0}`. -/
def X (j : Fin d) : CodimOneAbelianMD A := ⟨Pi.single j 1, 0⟩
/-- Acting basis vector `X_{d+1} = ⟨0, 1⟩` of `CodimOneAbelianMD A`. -/
def T : CodimOneAbelianMD A := ⟨0, 1⟩
theorem X_def (j : Fin d) : X A j = ⟨Pi.single j 1, 0⟩ := by rfl
theorem T_def : T A = ⟨0, 1⟩ := by rfl

@[simp, grind =] theorem lie_X_X (i j : Fin d) : ⁅X A i, X A j⁆ = 0 := by ext <;> simp [X_def]
theorem lie_T_T : ⁅T A, T A⁆ = 0 := lie_self _
@[simp, grind =] theorem lie_T_X (j : Fin d) :
    ⁅T A, X A j⁆ = ∑ i : Fin d, A i j • X A i := by
  ext k <;> simp [T_def, X_def, Pi.single_apply]
@[simp, grind =] theorem lie_X_T (j : Fin d) :
    ⁅X A j, T A⁆ = -∑ i : Fin d, A i j • X A i := by rw [← lie_skew (X A j) (T A), lie_T_X]

/-- Coordinate linear equivalence `CodimOneAbelianMD A ≃ₗ[ℝ] (Fin d ⊕ Unit → ℝ)`. -/
def equivFun : CodimOneAbelianMD A ≃ₗ[ℝ] (Fin d ⊕ Unit → ℝ) where
  toFun u := Sum.elim u.fst (fun _ ↦ u.snd)
  invFun f := ⟨fun i ↦ f (Sum.inl i), f (Sum.inr ())⟩
  left_inv _ := rfl
  right_inv f := by ext p; rcases p with i | ⟨⟩ <;> rfl
  map_add' _ _ := by ext p; rcases p with i | ⟨⟩ <;> rfl
  map_smul' _ _ := by ext p; rcases p with i | ⟨⟩ <;> rfl

@[simp] theorem equivFun_symm_apply (f : Fin d ⊕ Unit → ℝ) :
    (equivFun A).symm f = ⟨fun i ↦ f (Sum.inl i), f (Sum.inr ())⟩ := by rfl

/-- Standard `ℝ`-basis `(X₁, …, X_d, T)` of `CodimOneAbelianMD A` indexed by `Fin d ⊕ Unit`. -/
noncomputable def basis : Module.Basis (Fin d ⊕ Unit) ℝ (CodimOneAbelianMD A) :=
  Module.Basis.ofEquivFun (equivFun A)

@[simp, grind =] theorem basis_inl (j : Fin d) : basis A (Sum.inl j) = X A j := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext k <;> simp [X_def, Pi.single_apply, eq_comm]
@[simp, grind =] theorem basis_inr (t : Unit) : basis A (Sum.inr t) = T A := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext k <;> simp [T_def]

instance instFiniteDimensional : FiniteDimensional ℝ (CodimOneAbelianMD A) :=
  Module.Finite.equiv (equivFun A).symm

/-- Adjoint endomorphism `u ↦ ⁅T A, u⁆` on `LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1`. -/
def adLast :
    LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1 →ₗ[ℝ]
      LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1 where
  toFun u := ⟨⁅T A, u.1⁆, (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1).lie_mem u.2⟩
  map_add' u v := Subtype.ext (lie_add (T A) u.1 v.1)
  map_smul' c u := Subtype.ext (lie_smul c (T A) u.1)

@[simp, grind =] theorem adLast_apply (u : LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) :
    (adLast A u : CodimOneAbelianMD A) = ⁅T A, u.1⁆ := by rfl

end GeneratorsAndBasis
end CodimOneAbelianMD

section Theorem45
variable {d : ℕ}

/-- `CodimOneAbelianMD A` has real dimension `d + 1`. -/
@[simp] theorem finrank_codimOneAbelianMD (A : Matrix (Fin d) (Fin d) ℝ) :
    Module.finrank ℝ (CodimOneAbelianMD A) = d + 1 := by
  rw [Module.finrank_eq_card_basis (CodimOneAbelianMD.basis A), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]

private theorem snd_eq_zero_of_mem_derivedSeries_one {A : Matrix (Fin d) (Fin d) ℝ}
    {u : CodimOneAbelianMD A}
    (hu : u ∈ LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) : u.snd = 0 := by
  have hu' : u ∈ (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1 :
      Submodule ℝ (CodimOneAbelianMD A)) := hu
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hu'
  exact Submodule.span_induction (p := fun w _ ↦ w.snd = 0)
    (by rintro _ ⟨_, _, rfl⟩; rfl) rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun _ _ _ ha ↦ by simp [ha]) hu'

/-- The first derived ideal of `CodimOneAbelianMD A` is commutative for every matrix `A`. -/
instance instIsLieAbelianDerivedSeriesOneCodimOneAbelianMD (A : Matrix (Fin d) (Fin d) ℝ) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) :=
  ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ Subtype.ext <| by
    ext <;> simp [snd_eq_zero_of_mem_derivedSeries_one hu,
      snd_eq_zero_of_mem_derivedSeries_one hv]⟩

/-- The second derived ideal of `CodimOneAbelianMD A` vanishes for every matrix `A`. -/
theorem derivedSeries_two_codimOneAbelianMD (A : Matrix (Fin d) (Fin d) ℝ) :
    LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 2 = ⊥ :=
  (LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mp inferInstance

/-- `CodimOneAbelianMD A` is solvable for every matrix `A`. -/
instance instIsSolvableCodimOneAbelianMD (A : Matrix (Fin d) (Fin d) ℝ) :
    LieAlgebra.IsSolvable (CodimOneAbelianMD A) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_two_codimOneAbelianMD A)

/-- When `A` is invertible, `u ∈ derivedSeries ℝ (CodimOneAbelianMD A) 1` iff `u.snd = 0`. -/
theorem mem_derivedSeries_one_codimOneAbelianMD_iff {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (u : CodimOneAbelianMD A) :
    u ∈ LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1 ↔ u.snd = 0 := by
  refine ⟨snd_eq_zero_of_mem_derivedSeries_one, fun hsnd ↦ ?_⟩
  obtain ⟨U, rfl⟩ := hA
  have hbr : ⁅CodimOneAbelianMD.T U.val, ⟨U.inv *ᵥ u.fst, 0⟩⁆ = u := by
    ext k <;> [skip; simp [hsnd]]
    simp only [CodimOneAbelianMD.T_def, CodimOneAbelianMD.lie_fst, Matrix.mulVec_zero,
      zero_smul, sub_zero, one_smul, Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
  rw [← hbr, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- When `A` is invertible, the underlying submodule of `derivedSeries ℝ (CodimOneAbelianMD A) 1`
equals `{u | u.snd = 0}` (`Submodule.span ℝ (Set.range (CodimOneAbelianMD.X A))`). -/
theorem derivedSeries_one_codimOneAbelianMD {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1).toSubmodule =
      Submodule.span ℝ (Set.range (CodimOneAbelianMD.X A)) := by
  ext u; rw [LieSubmodule.mem_toSubmodule, mem_derivedSeries_one_codimOneAbelianMD_iff hA]
  refine ⟨fun hsnd ↦ ?_, fun hmem ↦ Submodule.span_induction (p := fun w _ ↦ w.snd = 0)
    (by rintro _ ⟨_, rfl⟩; rfl) rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun _ _ _ ha ↦ by simp [ha]) hmem⟩
  have hu_eq : u = ∑ j : Fin d, u.fst j • CodimOneAbelianMD.X A j := by
    ext k <;> simp [CodimOneAbelianMD.X_def, Pi.single_apply, hsnd]
  rw [hu_eq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Standard `ℝ`-basis `(X₁, …, X_d)` of `derivedSeries ℝ (CodimOneAbelianMD A) 1` for
invertible `A`. -/
noncomputable def CodimOneAbelianMD.derivedBasis {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    Module.Basis (Fin d) ℝ (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ u.1.fst
      invFun := fun v ↦ ⟨⟨v, 0⟩, (mem_derivedSeries_one_codimOneAbelianMD_iff hA _).mpr rfl⟩
      left_inv := fun u ↦ Subtype.ext <| by
        ext <;> simp [(mem_derivedSeries_one_codimOneAbelianMD_iff hA u.1).mp u.2]
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem CodimOneAbelianMD.coe_derivedBasis_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (j : Fin d) :
    ((CodimOneAbelianMD.derivedBasis hA j : LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) :
      CodimOneAbelianMD A) = CodimOneAbelianMD.X A j := by
  rw [CodimOneAbelianMD.derivedBasis, Module.Basis.coe_ofEquivFun]
  change ⟨Pi.single j 1, 0⟩ = CodimOneAbelianMD.X A j; rw [CodimOneAbelianMD.X_def]

/-- When `A` is invertible, `derivedSeries ℝ (CodimOneAbelianMD A) 1` has real dimension `d`. -/
@[simp] theorem finrank_derivedSeries_one_codimOneAbelianMD {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) = d := by
  rw [Module.finrank_eq_card_basis (CodimOneAbelianMD.derivedBasis hA), Fintype.card_fin]

/-- When `A` is invertible, the matrix of `ad (CodimOneAbelianMD.T A)` restricted to
`derivedSeries ℝ (CodimOneAbelianMD A) 1` in `(X₁, …, X_d)` is `A`. -/
@[simp] theorem toMatrix_ad_codimOneAbelianMD_eq {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    LinearMap.toMatrix (CodimOneAbelianMD.derivedBasis hA) (CodimOneAbelianMD.derivedBasis hA)
      (CodimOneAbelianMD.adLast A) = A := by
  ext i j; rw [LinearMap.toMatrix_apply]
  have hrepr (u : LieAlgebra.derivedSeries ℝ (CodimOneAbelianMD A) 1) :
      (CodimOneAbelianMD.derivedBasis hA).repr u i = u.1.fst i := by
    rw [CodimOneAbelianMD.derivedBasis, Module.Basis.ofEquivFun_repr_apply]; rfl
  rw [hrepr, CodimOneAbelianMD.adLast_apply, CodimOneAbelianMD.coe_derivedBasis_apply,
    CodimOneAbelianMD.T_def, CodimOneAbelianMD.X_def]; simp

/-- For `2 ≤ d` and any invertible `d × d` real matrix `A`, `CodimOneAbelianMD A` is an
indecomposable $\mathrm{MD}(d + 1, d)$-algebra. -/
theorem isMDnmAlgebra_codimOneAbelianMD (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) :
    IsMDnmAlgebra (d + 1) d (CodimOneAbelianMD A) ∧ IsIndecomposable (CodimOneAbelianMD A) :=
  mdnmAlgebra_of_codim_one_isLieAbelian (n := d + 1) (by omega)
    (finrank_codimOneAbelianMD A) (finrank_derivedSeries_one_codimOneAbelianMD hA) inferInstance

/-- Uniqueness of the Lie bracket on `(Fin d → ℝ) × ℝ`: any alternating `ℝ`-bilinear bracket `B`
on `(Fin d → ℝ) × ℝ` for which `{u | u.2 = 0}` is commutative and `B (0, 1) (Pi.single j 1, 0) =
(A *ᵥ Pi.single j 1, 0)` for all `j : Fin d` coincides with `(u, v) ↦ (u.2 • (A *ᵥ v.1) -
v.2 • (A *ᵥ u.1), 0)`. -/
theorem codimOneAbelianMD_bracket_unique (A : Matrix (Fin d) (Fin d) ℝ)
    (B : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ))
    (halt : ∀ w : (Fin d → ℝ) × ℝ, B w w = 0)
    (hab : ∀ x y : Fin d → ℝ, B (x, 0) (y, 0) = 0)
    (had : ∀ j : Fin d, B (0, 1) (Pi.single j 1, 0) = (A *ᵥ Pi.single j 1, 0))
    (u v : (Fin d → ℝ) × ℝ) :
    B u v = (u.2 • (A *ᵥ v.1) - v.2 • (A *ᵥ u.1), 0) := by
  have hskew (p q : (Fin d → ℝ) × ℝ) : B p q = -B q p := by
    have h0 := halt (p + q)
    rw [LinearMap.map_add₂, map_add, map_add, halt p, halt q, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have had_vec (x : Fin d → ℝ) : B (0, 1) (x, 0) = (A *ᵥ x, 0) := by
    have hx : (x, (0 : ℝ)) = ∑ j : Fin d, x j • (Pi.single j 1, (0 : ℝ)) := by
      ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [hx, map_sum]; simp only [map_smul, had]
    ext k <;> [skip; simp [Prod.snd_sum]]
    simp only [Prod.smul_mk, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  conv_lhs => rw [show u = (u.1, 0) + u.2 • ((0 : Fin d → ℝ), (1 : ℝ)) by ext <;> simp,
    show v = (v.1, 0) + v.2 • ((0 : Fin d → ℝ), (1 : ℝ)) by ext <;> simp]
  rw [LinearMap.map_add₂, map_add, map_add, LinearMap.map_smul₂, LinearMap.map_smul₂, map_smul,
    map_smul, smul_smul, hab u.1 v.1, halt (0, 1), hskew (u.1, 0) (0, 1), had_vec u.1, had_vec v.1]
  ext k <;> simp [sub_eq_add_neg, add_comm]

/-- Abstract recognition of codimension-one abelian-derived Lie algebras: every
`(d + 1)`-dimensional real Lie algebra `L` whose derived ideal has dimension `d` and is
commutative is Lie-isomorphic to `CodimOneAbelianMD A` for an invertible `d × d` real matrix `A`.
-/
theorem exists_codimOneAbelianMD_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = d + 1)
    (hcodim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = d)
    (hab : IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A) := by
  have hcodim' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + 1 = Module.finrank ℝ L := by
    omega
  have hne_top : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≠ ⊤ := fun htop ↦ by
    have h := hcodim'
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule + 1 =
      Module.finrank ℝ L at h
    rw [htop, finrank_top] at h; omega
  have hex : ∃ x : L, x ∉ LieAlgebra.derivedSeries ℝ L 1 := by
    by_contra! hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x_last, hx_last⟩ := hex
  let b₁ : Module.Basis (Fin d) ℝ (LieAlgebra.derivedSeries ℝ L 1) :=
    Module.finBasisOfFinrankEq ℝ _ hcodim
  let adEquiv := adDerivedOneEquiv hcodim' hab hx_last
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b₁ b₁ adEquiv.toLinearMap
  have hA : IsUnit A :=
    ⟨⟨A, LinearMap.toMatrix b₁ b₁ adEquiv.symm.toLinearMap,
      by rw [← LinearMap.toMatrix_comp, adEquiv.comp_symm, LinearMap.toMatrix_id],
      by rw [← LinearMap.toMatrix_comp, adEquiv.symm_comp, LinearMap.toMatrix_id]⟩, rfl⟩
  have had_basis (j : Fin d) : ⁅x_last, (b₁ j : L)⁆ = ∑ i : Fin d, A i j • (b₁ i : L) := by
    have hsub := congrArg (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype
      (b₁.sum_repr (adEquiv (b₁ j))).symm
    rw [map_sum] at hsub; dsimp only [adEquiv] at hsub
    simpa only [Submodule.coe_subtype, map_smul, adDerivedOneEquiv_apply, A,
      LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using hsub
  let φ : CodimOneAbelianMD A →ₗ[ℝ] L :=
    { toFun := fun u ↦ (∑ j : Fin d, u.fst j • (b₁ j : L)) + u.snd • x_last
      map_add' := fun _ _ ↦ by simp only [CodimOneAbelianMD.add_fst, CodimOneAbelianMD.add_snd,
        Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by simp only [CodimOneAbelianMD.smul_fst, CodimOneAbelianMD.smul_snd,
        Pi.smul_apply, smul_add, smul_smul, Finset.smul_sum, RingHom.id_apply, smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hsnd0 : u.snd = 0 := by
      by_contra hne; apply hx_last
      have hmem : u.snd • x_last ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule := by
        rw [eq_neg_of_add_eq_zero_right hu]
        exact neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b₁ j).2)
      simpa [smul_smul, inv_mul_cancel₀ hne] using
        Submodule.smul_mem (LieAlgebra.derivedSeries ℝ L 1).toSubmodule u.snd⁻¹ hmem
    have hsum0 : ∑ j : Fin d, u.fst j • b₁ j = 0 := Subtype.ext (by simpa [φ, hsnd0] using hu)
    ext k <;> simp [funext (Fintype.linearIndependent_iff.mp b₁.linearIndependent u.fst hsum0),
      hsnd0]
  have hsurj : Function.Surjective φ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, finrank_codimOneAbelianMD,
      ← hdim] at hrk
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrk)
  have hlie_b₁ (i j : Fin d) : ⁅(b₁ i : L), (b₁ j : L)⁆ = 0 :=
    lie_eq_zero_of_isLieAbelian hab (b₁ i).2 (b₁ j).2
  have had_vec (x : Fin d → ℝ) :
      ⁅x_last, ∑ j : Fin d, x j • (b₁ j : L)⁆ = ∑ i : Fin d, (A *ᵥ x) i • (b₁ i : L) := by
    rw [lie_sum]; simp only [lie_smul, had_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
  let eLie : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ L :=
    { LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
      map_lie' := fun {u v} ↦ by
        change φ ⁅u, v⁆ = ⁅φ u, φ v⁆; dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        have h11 : ⁅∑ i : Fin d, u.fst i • (b₁ i : L), ∑ j : Fin d, v.fst j • (b₁ j : L)⁆ = 0 := by
          rw [sum_lie]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [lie_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [smul_lie, lie_smul, hlie_b₁, smul_zero, smul_zero]
        rw [add_lie, lie_add, lie_add, h11, zero_add, smul_lie, lie_smul, smul_lie, lie_smul,
          lie_self, smul_zero, smul_zero, add_zero, ← lie_skew _ x_last, had_vec u.fst,
          had_vec v.fst, smul_neg]
        simp only [CodimOneAbelianMD.lie_fst, CodimOneAbelianMD.lie_snd, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, zero_smul, add_zero, sub_smul, Finset.sum_sub_distrib,
          Finset.smul_sum, mul_smul]; abel }
  exact ⟨A, hA, ⟨eLie.symm⟩⟩

/-- Every $\mathrm{MD}(n, n - 1)$-algebra of dimension `4 < n` is Lie-isomorphic to
`CodimOneAbelianMD A` for some invertible `(n - 1) × (n - 1)` real matrix `A`. -/
theorem exists_codimOneAbelianMD_lieEquiv_of_isMDnmAlgebra_of_four_lt {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] {n : ℕ} (hn : 4 < n) (hMDnm : IsMDnmAlgebra n (n - 1) L) :
    ∃ A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ,
      IsUnit A ∧ Nonempty (L ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A) := by
  have hab := isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt hn hMDnm
  rcases (isMDnmAlgebra_def n (n - 1) L).mp hMDnm with ⟨hMDn, _, _, hfr₁⟩
  rcases (isMDnAlgebra_def n L).mp hMDn with ⟨hMD, hdim⟩
  let _ : FiniteDimensional ℝ L := ((isMDAlgebra_def L).mp hMD).1
  exact exists_codimOneAbelianMD_lieEquiv (d := n - 1) (by omega) hfr₁ hab

/-- Explicit Lie algebra isomorphism `CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B` constructed
from a proportional similarity `IsPropSimilar A B`. -/
noncomputable def codimOneAbelianMDLieEquivOfIsPropSimilar {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : IsPropSimilar A B) : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B := by
  let c : ℝ := Classical.choose h
  have hc_spec := Classical.choose_spec h
  have hc : c ≠ 0 := hc_spec.1
  let C : Matrix (Fin d) (Fin d) ℝ := Classical.choose hc_spec.2
  have hC_spec := Classical.choose_spec hc_spec.2
  let U : (Matrix (Fin d) (Fin d) ℝ)ˣ := Classical.choose hC_spec.1
  have hU : (U : Matrix (Fin d) (Fin d) ℝ) = C := Classical.choose_spec hC_spec.1
  have hCinv : C⁻¹ = U.inv := by rw [← hU]; exact Matrix.inv_eq_right_inv U.val_inv
  have hrel : U.inv * A = c⁻¹ • (B * U.inv) := by
    have h1 : c • A = C * B * C⁻¹ := hC_spec.2
    rw [hCinv, ← hU] at h1
    calc U.inv * A = c⁻¹ • (U.inv * (c • A)) := by simp [inv_smul_smul₀ hc]
      _ = c⁻¹ • (U.inv * (U.val * B * U.inv)) := by rw [h1]
      _ = c⁻¹ • (B * U.inv) := by simp [← Matrix.mul_assoc]
  exact
    { toFun := fun u ↦ ⟨U.inv *ᵥ u.fst, c⁻¹ * u.snd⟩
      invFun := fun w ↦ ⟨U.val *ᵥ w.fst, c * w.snd⟩
      left_inv := fun _ ↦ by ext k <;> [simp [Matrix.mulVec_mulVec]; simp [mul_inv_cancel_left₀ hc]]
      right_inv := fun _ ↦ by
        ext k <;> [simp [Matrix.mulVec_mulVec]; simp [inv_mul_cancel_left₀ hc]]
      map_add' := fun _ _ ↦ by ext k <;> [simp [Matrix.mulVec_add]; simp [mul_add]]
      map_smul' := fun _ _ ↦ by ext k <;> [simp [Matrix.mulVec_smul]; simp [mul_left_comm]]
      map_lie' := fun {u v} ↦ by
        ext k <;> [skip; simp]
        have hmul (x : Fin d → ℝ) : U.inv *ᵥ (A *ᵥ x) = c⁻¹ • (B *ᵥ (U.inv *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec, hrel, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
        simp only [CodimOneAbelianMD.lie_fst, Matrix.mulVec_sub, Matrix.mulVec_smul, hmul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }

private def fstHomMatrix {A B : Matrix (Fin d) (Fin d) ℝ}
    (g : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (g (CodimOneAbelianMD.X A j)).fst i

private theorem fst_apply_zero_eq_mulVec {A B : Matrix (Fin d) (Fin d) ℝ}
    (g : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B) (x : Fin d → ℝ) :
    (g ⟨x, 0⟩).fst = fstHomMatrix g *ᵥ x := by
  have hx : (⟨x, 0⟩ : CodimOneAbelianMD A) = ∑ j : Fin d, x j • CodimOneAbelianMD.X A j := by
    ext k <;> simp [CodimOneAbelianMD.X_def, Pi.single_apply]
  rw [hx, map_sum]; ext i
  simp only [CodimOneAbelianMD.sum_fst, Finset.sum_apply, map_smul, CodimOneAbelianMD.smul_fst,
    Pi.smul_apply, smul_eq_mul, fstHomMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem snd_apply_zero_eq_zero {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (g : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B)
    (x : Fin d → ℝ) : (g ⟨x, 0⟩).snd = 0 :=
  (mem_derivedSeries_one_codimOneAbelianMD_iff hB _).mp <|
    (LieIdeal.derivedSeries_map_eq 1 g.surjective) ▸
      LieIdeal.mem_map (f := g.toLieHom)
        ((mem_derivedSeries_one_codimOneAbelianMD_iff hA _).mpr rfl)

/-- For invertible `d × d` real matrices `A` and `B`, the Lie algebras `CodimOneAbelianMD A` and
`CodimOneAbelianMD B` are isomorphic if and only if `A` and `B` are proportionally similar. -/
theorem nonempty_codimOneAbelianMD_lieEquiv_iff_isPropSimilar {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) :
    Nonempty (CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ CodimOneAbelianMD B) ↔ IsPropSimilar A B := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ ⟨codimOneAbelianMDLieEquivOfIsPropSimilar h⟩⟩
  let C : Matrix (Fin d) (Fin d) ℝ := fstHomMatrix f
  let D : Matrix (Fin d) (Fin d) ℝ := fstHomMatrix f.symm
  have hmul_id {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : IsUnit M₁) (h₂ : IsUnit M₂)
      (g : CodimOneAbelianMD M₁ ≃ₗ⁅ℝ⁆ CodimOneAbelianMD M₂) :
      fstHomMatrix g * fstHomMatrix g.symm = 1 := by
    ext i j
    have heq : g (g.symm ⟨Pi.single j 1, 0⟩) = ⟨Pi.single j 1, 0⟩ := g.apply_symm_apply _
    have h1 : g.symm ⟨Pi.single j 1, 0⟩ = ⟨fstHomMatrix g.symm *ᵥ Pi.single j 1, 0⟩ := by
      ext k <;> simp [fst_apply_zero_eq_mulVec, snd_apply_zero_eq_zero h₂ h₁]
    rw [h1] at heq
    have h2 := congrFun (congrArg CodimOneAbelianMD.fst heq) i
    rw [fst_apply_zero_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h2
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h2
  have hCD : C * D = 1 := hmul_id hA hB f
  have hDC : D * C = 1 := hmul_id hB hA f.symm
  let c : ℝ := (f (CodimOneAbelianMD.T A)).snd
  have hc : c ≠ 0 := fun hc0 ↦ by
    let w := f.symm (CodimOneAbelianMD.T B)
    have hw_eq : w = ⟨w.fst, 0⟩ + w.snd • CodimOneAbelianMD.T A := by
      ext k <;> simp [CodimOneAbelianMD.T_def]
    have hfw := congrArg CodimOneAbelianMD.snd (f.apply_symm_apply (CodimOneAbelianMD.T B))
    have hfw_lhs : (f w).snd = 0 := by
      rw [hw_eq, map_add, map_smul]; simp [snd_apply_zero_eq_zero hA hB f, c, hc0]
    rw [hfw_lhs, CodimOneAbelianMD.T_def] at hfw; exact one_ne_zero hfw.symm
  have hCA : C * A = c • (B * C) := by
    ext i j
    have hbr := congrFun (congrArg CodimOneAbelianMD.fst
      (f.map_lie (CodimOneAbelianMD.T A) (CodimOneAbelianMD.X A j))) i
    have hlhs : ⁅CodimOneAbelianMD.T A, CodimOneAbelianMD.X A j⁆ = ⟨A *ᵥ Pi.single j 1, 0⟩ := by
      ext k <;> simp [CodimOneAbelianMD.T_def, CodimOneAbelianMD.X_def]
    have hrhs_X : f (CodimOneAbelianMD.X A j) = ⟨C *ᵥ Pi.single j 1, 0⟩ := by
      ext k <;> simp [CodimOneAbelianMD.X_def, fst_apply_zero_eq_mulVec,
        snd_apply_zero_eq_zero hA hB f, C]
    rw [hlhs, fst_apply_zero_eq_mulVec, hrhs_X] at hbr
    simp only [CodimOneAbelianMD.lie_fst, zero_smul, sub_zero, Pi.smul_apply, smul_eq_mul] at hbr
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one] at hbr
    simpa only [C, c, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul] using hbr
  refine ⟨c⁻¹, inv_ne_zero hc, D, ⟨⟨D, C, hDC, hCD⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hDC]
  calc c⁻¹ • A = c⁻¹ • ((D * C) * A) := by rw [hDC, Matrix.one_mul]
    _ = c⁻¹ • (D * (C * A)) := by rw [Matrix.mul_assoc]
    _ = c⁻¹ • (D * (c • (B * C))) := by rw [hCA]
    _ = D * B * C := by simp [inv_smul_smul₀ hc, Matrix.mul_assoc]

end Theorem45

end Papers.arxiv_1504_04431
