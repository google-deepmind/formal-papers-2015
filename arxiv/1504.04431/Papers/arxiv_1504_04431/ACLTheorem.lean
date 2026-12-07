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

public import Papers.arxiv_1504_04431.ACLClassification
public import Papers.arxiv_1504_04431.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1504_04431.DerivedCodimOne
import Papers.arxiv_1504_04431.LowDimCodimOne
import Papers.arxiv_1504_04431.ProportionalSimilarity

/-!
# Full Forward Proof of the Arnal--Cahen--Ludwig Classification Theorem

This module completes under standard Lean axioms the full forward direction and bidirectional
characterization of the Arnal--Cahen--Ludwig classification of real solvable Lie algebras (and
smooth real Lie groups) whose coadjoint orbits all have dimension at most `2`:

1. **Central-factor reduction**: any non-abelian finite-dimensional solvable real Lie algebra `L`
   splits as a Lie direct product `H × AbelianLie k` where `H` is non-abelian, solvable, preserves
   the orbit-dimension bound `≤ 2`, and satisfies $\mathrm{center}(H) \le [H, H]$.
2. **Duflo--Vergne abelian subalgebra and Pfaffian dichotomy**: picking an index functional `F₁`
   with `coadjointOrbitDim H F₁ = 2`, the Duflo--Vergne theorem gives a codimension-`2` abelian
   subalgebra `A₁ = lieAnnihilator ℝ H F₁`. Vanishing of the `4 × 4` Pfaffian on `(X₁, X₂, a, b)`
   splits the classification into:
   * a codimension-`1` abelian subalgebra (yielding either a codimension-`1` abelian ideal
     `CodimOneAbelianMD A` or the `2`-dimensional non-abelian algebra `AffineLine ℝ`);
   * a non-collinear bracket pair `(⁅X₁, a₀⁆, ⁅X₂, a₀⁆)` on `A₁`, forcing `finrank H¹ = 3` and
     `finrank K₀ ∈ {1, 2, 3}`, which yields an `MD(4, 3)`-algebra (`finrank K₀ = 1`),
     `ACLFiveStepTwo` (`finrank K₀ = 2`), or `ACLSixSo3Semidirect` (`finrank K₀ = 3`).
3. **Lie group corollary**: lifts the classification directly to the tangent Lie algebra
   `GroupLieAlgebra I G` of any smooth finite-dimensional real Lie group `G` with solvable
   nontrivial Lie algebra.

## Main declarations

* `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two`
* `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_iff`
* `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_groupLieAlgebra_of_coadjointOrbitDim_le_two`
* `Papers.arxiv_1504_04431.inACLOrbitDimTwoList_groupLieAlgebra_iff`

## Source correspondence

* `main.tex` §3.3 Proposition 3.5 (`prop3.5`), together with the converse bound proved in
  `Papers.arxiv_1504_04431.ACLClassification`.
-/

public section

open scoped ContDiff Manifold Matrix
open TauCeti.LieAlgebra (AffineLine)

namespace Papers.arxiv_1504_04431

/-! ### Part 1: List Closure, Codimension-One Abelian Ideals, and Model Recognizers -/

private theorem submodule_eq_of_le_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {D S : Submodule ℝ V} (hle : D ≤ S)
    (hfr : Module.finrank ℝ D = Module.finrank ℝ S) : D = S := by
  let D' : Submodule ℝ S := D.comap S.subtype
  have hmap : D'.map S.subtype = D := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, D']
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨⟨y, hle hy⟩, hy, rfl⟩⟩
  have htop' : D' = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [(Submodule.equivMapOfInjective S.subtype Subtype.val_injective D').finrank_eq, hmap, hfr]
  exact le_antisymm hle fun y hy ↦ by
    have hm : (⟨y, hy⟩ : S) ∈ D' := by rw [htop']; trivial
    exact hm

private def prodLieEquivCongr {L₁ L₂ M₁ M₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [LieRing M₁] [LieAlgebra ℝ M₁]
    [LieRing M₂] [LieAlgebra ℝ M₂] (e₁ : L₁ ≃ₗ⁅ℝ⁆ M₁) (e₂ : L₂ ≃ₗ⁅ℝ⁆ M₂) :
    (L₁ × L₂) ≃ₗ⁅ℝ⁆ (M₁ × M₂) :=
  { LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv with
    map_lie' := fun {u v} ↦ Prod.ext (e₁.map_lie u.1 v.1) (e₂.map_lie u.2 v.2) }

private def prodAssocLieEquiv (L₁ L₂ L₃ : Type*) [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [LieRing L₃] [LieAlgebra ℝ L₃] :
    ((L₁ × L₂) × L₃) ≃ₗ⁅ℝ⁆ (L₁ × (L₂ × L₃)) :=
  { LinearEquiv.prodAssoc ℝ L₁ L₂ L₃ with map_lie' := fun {_ _} ↦ rfl }

private noncomputable def abelianLieProdEquiv (k₁ k₂ : ℕ) :
    (AbelianLie k₁ × AbelianLie k₂) ≃ₗ⁅ℝ⁆ AbelianLie (k₁ + k₂) :=
  have : IsLieAbelian (AbelianLie k₁ × AbelianLie k₂) := ⟨fun _ _ ↦ Prod.ext rfl rfl⟩
  abelianLieEquivOfIsLieAbelian (by rw [Module.finrank_prod, finrank_abelianLie,
    finrank_abelianLie])

private theorem inACLOrbitDimTwoList_of_lieEquiv {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') (h : InACLOrbitDimTwoList L') :
    InACLOrbitDimTwoList L := by
  rcases h with ⟨d, k, A, ⟨e'⟩⟩ | ⟨k, ⟨e'⟩⟩ | ⟨k, ⟨e'⟩⟩ | ⟨k, ⟨e'⟩⟩ | ⟨k, ⟨e'⟩⟩
  · exact Or.inl ⟨d, k, A, ⟨e.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨k, ⟨e.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, ⟨e.trans e'⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, ⟨e.trans e'⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ⟨e.trans e'⟩⟩)))

private theorem inACLOrbitDimTwoList_prod_abelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : InACLOrbitDimTwoList L) (k : ℕ) : InACLOrbitDimTwoList (L × AbelianLie k) := by
  have step : ∀ {M : Type} [LieRing M] [LieAlgebra ℝ M] {k₁ : ℕ},
      (L ≃ₗ⁅ℝ⁆ M × AbelianLie k₁) →
      Nonempty ((L × AbelianLie k) ≃ₗ⁅ℝ⁆ M × AbelianLie (k₁ + k)) := fun {M} _ _ {k₁} e ↦
    ⟨(prodLieEquivCongr e (LieEquiv.refl (R := ℝ))).trans
      ((prodAssocLieEquiv M (AbelianLie k₁) (AbelianLie k)).trans
        (prodLieEquivCongr (LieEquiv.refl (R := ℝ)) (abelianLieProdEquiv k₁ k)))⟩
  rcases h with ⟨d, k₁, A, ⟨e⟩⟩ | ⟨k₁, ⟨e⟩⟩ | ⟨k₁, ⟨e⟩⟩ | ⟨k₁, ⟨e⟩⟩ | ⟨k₁, ⟨e⟩⟩
  · exact Or.inl ⟨d, k₁ + k, A, step e⟩
  · exact Or.inr (Or.inl ⟨k₁ + k, step e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k₁ + k, step e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k₁ + k, step e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁ + k, step e⟩)))

private theorem inACLOrbitDimTwoList_of_codimOneAbelianMD {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (e : H ≃ₗ⁅ℝ⁆ CodimOneAbelianMD A) : InACLOrbitDimTwoList H :=
  Or.inl ⟨d, 0, A,
    ⟨e.trans (lieEquivOfSubsingletonRight (CodimOneAbelianMD A) (AbelianLie 0)).symm⟩⟩

private theorem inACLOrbitDimTwoList_of_aclFiveStepTwo {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (e : H ≃ₗ⁅ℝ⁆ ACLFiveStepTwo) : InACLOrbitDimTwoList H :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨0,
    ⟨e.trans (lieEquivOfSubsingletonRight ACLFiveStepTwo (AbelianLie 0)).symm⟩⟩)))

private theorem inACLOrbitDimTwoList_of_aclSixSo3Semidirect {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] (e : H ≃ₗ⁅ℝ⁆ ACLSixSo3Semidirect) : InACLOrbitDimTwoList H :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨0,
    ⟨e.trans (lieEquivOfSubsingletonRight ACLSixSo3Semidirect (AbelianLie 0)).symm⟩⟩)))

private theorem inACLOrbitDimTwoList_of_abelian_ideal {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    [FiniteDimensional ℝ H] (I : LieIdeal ℝ H) (hab : IsLieAbelian I)
    (hcodim : Module.finrank ℝ I + 1 = Module.finrank ℝ H) : InACLOrbitDimTwoList H := by
  let d : ℕ := Module.finrank ℝ I
  have hdim : Module.finrank ℝ H = d + 1 := hcodim.symm
  have hne_top : I.toSubmodule ≠ ⊤ := fun htop ↦ by
    have h := hcodim; change Module.finrank ℝ I.toSubmodule + 1 = Module.finrank ℝ H at h
    rw [htop, finrank_top] at h; omega
  obtain ⟨T, hT⟩ : ∃ T : H, T ∉ I := by
    by_contra! hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let bI : Module.Basis (Fin d) ℝ I := Module.finBasisOfFinrankEq ℝ I rfl
  let adT : I →ₗ[ℝ] I :=
    { toFun := fun u ↦ ⟨⁅T, (u : H)⁆, I.lie_mem u.2⟩
      map_add' := fun u v ↦ Subtype.ext (lie_add T u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (lie_smul c T u.1) }
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix bI bI adT
  have had_basis (j : Fin d) : ⁅T, (bI j : H)⁆ = ∑ i : Fin d, A i j • (bI i : H) := by
    have hsub := congrArg I.toSubmodule.subtype (bI.sum_repr (adT (bI j))).symm
    rw [map_sum] at hsub
    simpa only [Submodule.coe_subtype, map_smul, A, LinearMap.toMatrix_apply, adT,
      LinearMap.coe_mk, AddHom.coe_mk] using hsub
  let φ : CodimOneAbelianMD A →ₗ[ℝ] H :=
    { toFun := fun u ↦ (∑ j : Fin d, u.fst j • (bI j : H)) + u.snd • T
      map_add' := fun _ _ ↦ by
        simp only [CodimOneAbelianMD.add_fst, CodimOneAbelianMD.add_snd, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by
        simp only [CodimOneAbelianMD.smul_fst, CodimOneAbelianMD.smul_snd, Pi.smul_apply,
          smul_add, smul_smul, Finset.smul_sum, RingHom.id_apply, smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hsnd0 : u.snd = 0 := by
      by_contra hne; apply hT
      have hmem : u.snd • T ∈ I.toSubmodule := by
        rw [eq_neg_of_add_eq_zero_right hu]
        exact neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bI j).2)
      simpa [smul_smul, inv_mul_cancel₀ hne] using Submodule.smul_mem I.toSubmodule u.snd⁻¹ hmem
    have hsum0 : ∑ j : Fin d, u.fst j • bI j = 0 := Subtype.ext (by simpa [φ, hsnd0] using hu)
    ext k <;> simp [funext (Fintype.linearIndependent_iff.mp bI.linearIndependent u.fst hsum0),
      hsnd0]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_codimOneAbelianMD, hdim])).mp hinj
  have hlie_bI (i j : Fin d) : ⁅(bI i : H), (bI j : H)⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero I I (bI i) (bI j))
  have had_vec (x : Fin d → ℝ) :
      ⁅T, ∑ j : Fin d, x j • (bI j : H)⁆ = ∑ i : Fin d, (A *ᵥ x) i • (bI i : H) := by
    rw [lie_sum]; simp only [lie_smul, had_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
  let eLie : CodimOneAbelianMD A ≃ₗ⁅ℝ⁆ H :=
    { LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
      map_lie' := fun {u v} ↦ by
        change φ ⁅u, v⁆ = ⁅φ u, φ v⁆; dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        have h11 : ⁅∑ i : Fin d, u.fst i • (bI i : H), ∑ j : Fin d, v.fst j • (bI j : H)⁆ = 0 := by
          rw [sum_lie]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [lie_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [smul_lie, lie_smul, hlie_bI, smul_zero, smul_zero]
        rw [add_lie, lie_add, lie_add, h11, zero_add, smul_lie, lie_smul, smul_lie, lie_smul,
          lie_self, smul_zero, smul_zero, add_zero, ← lie_skew _ T, had_vec u.fst, had_vec v.fst,
          smul_neg]
        simp only [CodimOneAbelianMD.lie_fst, CodimOneAbelianMD.lie_snd, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, zero_smul, add_zero, sub_smul, Finset.sum_sub_distrib,
          Finset.smul_sum, mul_smul]; abel }
  exact inACLOrbitDimTwoList_of_codimOneAbelianMD eLie.symm

private noncomputable def aclFiveStepTwoEquivOfGenerators {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] [FiniteDimensional ℝ H] (hdim : Module.finrank ℝ H = 5)
    (e₁ e₂ e₃ f₁ f₂ : H) (hli : LinearIndependent ℝ ![e₁, e₂, e₃, f₁, f₂])
    (h12 : ⁅e₁, e₂⁆ = e₃) (h13 : ⁅e₁, e₃⁆ = f₁) (h23 : ⁅e₂, e₃⁆ = f₂)
    (hf₁ : ∀ x : H, ⁅x, f₁⁆ = 0) (hf₂ : ∀ x : H, ⁅x, f₂⁆ = 0) :
    H ≃ₗ⁅ℝ⁆ ACLFiveStepTwo := by
  let φ : ACLFiveStepTwo →ₗ[ℝ] H :=
    { toFun := fun u ↦ u.x₁ • e₁ + u.x₂ • e₂ + u.x₃ • e₃ + u.y₁ • f₁ + u.y₂ • f₂
      map_add' := fun _ _ ↦ by
        simp only [ACLFiveStepTwo.add_x₁, ACLFiveStepTwo.add_x₂, ACLFiveStepTwo.add_x₃,
          ACLFiveStepTwo.add_y₁, ACLFiveStepTwo.add_y₂, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [ACLFiveStepTwo.smul_x₁, ACLFiveStepTwo.smul_x₂, ACLFiveStepTwo.smul_x₃,
          ACLFiveStepTwo.smul_y₁, ACLFiveStepTwo.smul_y₂, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hc := Fintype.linearIndependent_iff.mp hli ![u.x₁, u.x₂, u.x₃, u.y₁, u.y₂]
      (by simpa [φ, Fin.sum_univ_five, add_assoc] using hu)
    ext <;> [exact hc 0; exact hc 1; exact hc 2; exact hc 3; exact hc 4]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_aclFiveStepTwo, hdim])).mp hinj
  have h21 : ⁅e₂, e₁⁆ = -e₃ := by rw [← lie_skew e₂ e₁, h12]
  have h31 : ⁅e₃, e₁⁆ = -f₁ := by rw [← lie_skew e₃ e₁, h13]
  have h32 : ⁅e₃, e₂⁆ = -f₂ := by rw [← lie_skew e₃ e₂, h23]
  have hf₁l (x : H) : ⁅f₁, x⁆ = 0 := by rw [← lie_skew, hf₁, neg_zero]
  have hf₂l (x : H) : ⁅f₂, x⁆ = 0 := by rw [← lie_skew, hf₂, neg_zero]
  exact ({ LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
    map_lie' := fun {u v} ↦ by
      change φ ⁅u, v⁆ = ⁅φ u, φ v⁆
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ACLFiveStepTwo.lie_x₁, ACLFiveStepTwo.lie_x₂,
        ACLFiveStepTwo.lie_x₃, ACLFiveStepTwo.lie_y₁, ACLFiveStepTwo.lie_y₂, zero_smul, zero_add]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h21, h13, h31, h23, h32,
        hf₁, hf₂, hf₁l, hf₂l, smul_zero]; module } : ACLFiveStepTwo ≃ₗ⁅ℝ⁆ H).symm

private noncomputable def aclSixSo3SemidirectEquivOfGenerators {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] [FiniteDimensional ℝ H] (hdim : Module.finrank ℝ H = 6)
    (e₁ e₂ e₃ f₁ f₂ f₃ : H) (hli : LinearIndependent ℝ ![e₁, e₂, e₃, f₁, f₂, f₃])
    (h12 : ⁅e₁, e₂⁆ = f₃) (h23 : ⁅e₂, e₃⁆ = f₁) (h31 : ⁅e₃, e₁⁆ = f₂)
    (hf₁ : ∀ x : H, ⁅x, f₁⁆ = 0) (hf₂ : ∀ x : H, ⁅x, f₂⁆ = 0)
    (hf₃ : ∀ x : H, ⁅x, f₃⁆ = 0) : H ≃ₗ⁅ℝ⁆ ACLSixSo3Semidirect := by
  let φ : ACLSixSo3Semidirect →ₗ[ℝ] H :=
    { toFun := fun u ↦ u.x₁ • e₁ + u.x₂ • e₂ + u.x₃ • e₃ + u.y₁ • f₁ + u.y₂ • f₂ + u.y₃ • f₃
      map_add' := fun _ _ ↦ by
        simp only [ACLSixSo3Semidirect.add_x₁, ACLSixSo3Semidirect.add_x₂,
          ACLSixSo3Semidirect.add_x₃, ACLSixSo3Semidirect.add_y₁, ACLSixSo3Semidirect.add_y₂,
          ACLSixSo3Semidirect.add_y₃, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [ACLSixSo3Semidirect.smul_x₁, ACLSixSo3Semidirect.smul_x₂,
          ACLSixSo3Semidirect.smul_x₃, ACLSixSo3Semidirect.smul_y₁, ACLSixSo3Semidirect.smul_y₂,
          ACLSixSo3Semidirect.smul_y₃, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hc := Fintype.linearIndependent_iff.mp hli ![u.x₁, u.x₂, u.x₃, u.y₁, u.y₂, u.y₃]
      (by simpa [φ, Fin.sum_univ_six, add_assoc] using hu)
    ext <;> [exact hc 0; exact hc 1; exact hc 2; exact hc 3; exact hc 4; exact hc 5]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_aclSixSo3Semidirect, hdim])).mp hinj
  have h21 : ⁅e₂, e₁⁆ = -f₃ := by rw [← lie_skew e₂ e₁, h12]
  have h32 : ⁅e₃, e₂⁆ = -f₁ := by rw [← lie_skew e₃ e₂, h23]
  have h13 : ⁅e₁, e₃⁆ = -f₂ := by rw [← lie_skew e₁ e₃, h31]
  have hf₁l (x : H) : ⁅f₁, x⁆ = 0 := by rw [← lie_skew, hf₁, neg_zero]
  have hf₂l (x : H) : ⁅f₂, x⁆ = 0 := by rw [← lie_skew, hf₂, neg_zero]
  have hf₃l (x : H) : ⁅f₃, x⁆ = 0 := by rw [← lie_skew, hf₃, neg_zero]
  exact ({ LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with
    map_lie' := fun {u v} ↦ by
      change φ ⁅u, v⁆ = ⁅φ u, φ v⁆
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ACLSixSo3Semidirect.lie_x₁,
        ACLSixSo3Semidirect.lie_x₂, ACLSixSo3Semidirect.lie_x₃, ACLSixSo3Semidirect.lie_y₁,
        ACLSixSo3Semidirect.lie_y₂, ACLSixSo3Semidirect.lie_y₃, zero_smul, zero_add]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h21, h23, h32, h31, h13,
        hf₁, hf₂, hf₃, hf₁l, hf₂l, hf₃l, smul_zero]; module } : ACLSixSo3Semidirect ≃ₗ⁅ℝ⁆ H).symm

/-! ### Part 2: Pfaffian, Dual Elimination, and Codimension-One Abelian Subalgebras -/

private theorem pfaffian_eq_zero_of_coadjointOrbitDim_le_two {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] [FiniteDimensional ℝ H] {F : Module.Dual ℝ H}
    (horb : coadjointOrbitDim H F ≤ 2) (x₀ x₁ x₂ x₃ : H) :
    F ⁅x₀, x₁⁆ * F ⁅x₂, x₃⁆ - F ⁅x₀, x₂⁆ * F ⁅x₁, x₃⁆ + F ⁅x₀, x₃⁆ * F ⁅x₁, x₂⁆ = 0 := by
  let v : Fin 4 → H := ![x₀, x₁, x₂, x₃]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b ↦ F ⁅v a, v b⁆
  have hskew : Mᵀ = -M := by
    ext a b; simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rw [← lie_skew (v b) (v a), map_neg]
  have hdet0 : M.det = 0 := by
    by_contra hne
    have hbound := LieAlgebra.card_add_functionalIndex_le_of_isUnit_gram_det F v
      (isUnit_iff_ne_zero.mpr hne)
    rw [Fintype.card_fin] at hbound
    have horb_eq := coadjointOrbitDim_eq_finrank_sub_functionalIndex (L := H) F; omega
  simpa only [M, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using
    (det_skewSymmetric_fin_four_eq_zero_iff M hskew).mp hdet0

private theorem exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u : V} (hu : u ≠ 0) : ∃ F : Module.Dual ℝ V, F u = 1 := by
  let b := Module.Basis.ofVectorSpace ℝ V
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (show b.repr u ≠ 0 from fun h0 ↦
    hu (b.repr.injective (by simp [h0])))
  exact ⟨(b.repr u i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

private theorem eq_zero_of_dual_mul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u w : V} (hu : u ≠ 0) (h : ∀ F : Module.Dual ℝ V, F u * F w = 0) : w = 0 := by
  by_contra hw
  obtain ⟨F₀, hF₀⟩ := exists_dual_apply_eq_one hu
  obtain ⟨F₁, hF₁⟩ := exists_dual_apply_eq_one hw
  have h0w : F₀ w = 0 := by simpa [hF₀] using h F₀
  have h1u : F₁ u = 0 := by simpa [hF₁] using h F₁
  have hsum := h (F₀ + F₁); simp [hF₀, hF₁, h0w, h1u] at hsum

private theorem exists_dual_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v : V} (hli : LinearIndependent ℝ ![u, v]) :
    ∃ φ₁ φ₂ : Module.Dual ℝ V, φ₁ u = 1 ∧ φ₁ v = 0 ∧ φ₂ u = 0 ∧ φ₂ v = 1 := by
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range ![u, v])
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl S
  have hliS : LinearIndependent ℝ (fun i : Fin 2 ↦ (⟨![u, v] i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      S)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp hli c (congrArg Subtype.val hc)
  have hspanS : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin 2 ↦
      (⟨![u, v] i, Submodule.subset_span ⟨i, rfl⟩⟩ : S)) := by
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction (p := fun y (hy : y ∈ S) ↦ (⟨y, hy⟩ : S) ∈ _) ?_
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  let bS : Module.Basis (Fin 2) ℝ S := Module.Basis.mk hliS hspanS
  have hb0 : (bS 0 : V) = u := by simp [bS]
  have hb1 : (bS 1 : V) = v := by simp [bS]
  let e := Submodule.prodEquivOfIsCompl S U hU
  let projS : V →ₗ[ℝ] S := (LinearMap.fst ℝ S U).comp e.symm.toLinearMap
  have hproj (x : S) : projS x.1 = x := by
    have hs : e.symm x.1 = (x, 0) := e.symm_apply_eq.mpr (by simp [e])
    simp [projS, hs]
  refine ⟨(bS.coord 0).comp projS, (bS.coord 1).comp projS, ?_, ?_, ?_, ?_⟩
  · rw [← hb0]; change (bS.coord 0) (projS (bS 0).1) = 1; rw [hproj]; simp
  · rw [← hb1]; change (bS.coord 0) (projS (bS 1).1) = 0; rw [hproj]; simp
  · rw [← hb0]; change (bS.coord 1) (projS (bS 0).1) = 0; rw [hproj]; simp
  · rw [← hb1]; change (bS.coord 1) (projS (bS 1).1) = 1; rw [hproj]; simp

private theorem eq_smul_of_dual_det_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v p q : V} (φ₁ φ₂ : Module.Dual ℝ V)
    (h1u : φ₁ u = 1) (h1v : φ₁ v = 0) (h2u : φ₂ u = 0) (h2v : φ₂ v = 1)
    (hdet : ∀ F : Module.Dual ℝ V, F u * F q = F p * F v) :
    p = φ₁ p • u ∧ q = φ₁ p • v := by
  have h1q : φ₁ q = 0 := by simpa [h1u, h1v] using hdet φ₁
  have h2p : φ₂ p = 0 := by simpa [h2u, h2v] using (hdet φ₂).symm
  have h2q : φ₂ q = φ₁ p := by
    have h := hdet (φ₁ + φ₂)
    simp only [LinearMap.add_apply, h1u, h1v, h2u, h2v, h1q, h2p, add_zero, zero_add,
      one_mul, mul_one] at h; exact h
  have hkill : ∀ F : Module.Dual ℝ V, F u = 0 → F v = 0 → F p = 0 ∧ F q = 0 := fun F hFu hFv ↦ by
    have h1 := hdet (φ₁ + F)
    simp only [LinearMap.add_apply, h1u, h1v, h1q, hFu, hFv, add_zero, zero_add, one_mul,
      mul_zero] at h1
    have h2 := hdet (φ₂ + F)
    simp only [LinearMap.add_apply, h2u, h2v, h2p, hFu, hFv, add_zero, zero_add, zero_mul,
      mul_one] at h2
    exact ⟨h2.symm, h1⟩
  have hvanish : ∀ w : V, (∀ F : Module.Dual ℝ V, F w = 0) → w = 0 := fun w hw ↦ by
    by_contra hne; obtain ⟨F, hF⟩ := exists_dual_apply_eq_one hne; linarith [hw F]
  refine ⟨sub_eq_zero.mp (hvanish _ fun F ↦ ?_), sub_eq_zero.mp (hvanish _ fun F ↦ ?_)⟩
  · let F₀ : Module.Dual ℝ V := F - F u • φ₁ - F v • φ₂
    have hF₀p : F₀ p = 0 := (hkill F₀ (by simp [F₀, h1u, h2u]) (by simp [F₀, h1v, h2v])).1
    have hdec : F p = F₀ p + F u * φ₁ p + F v * φ₂ p := by simp [F₀]; ring
    rw [map_sub, map_smul, hdec, hF₀p, h2p, smul_eq_mul]; ring
  · let F₀ : Module.Dual ℝ V := F - F u • φ₁ - F v • φ₂
    have hF₀q : F₀ q = 0 := (hkill F₀ (by simp [F₀, h1u, h2u]) (by simp [F₀, h1v, h2v])).2
    have hdec : F q = F₀ q + F u * φ₁ q + F v * φ₂ q := by simp [F₀]; ring
    rw [map_sub, map_smul, hdec, hF₀q, h1q, h2q, smul_eq_mul]; ring

private theorem inACLOrbitDimTwoList_of_codimOne_abelian_subalgebra {H : Type*} [LieRing H]
    [LieAlgebra ℝ H] [FiniteDimensional ℝ H] (hnotab : ¬ IsLieAbelian H)
    (hcent : (LieAlgebra.center ℝ H).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule)
    (B : Submodule ℝ H) (hB_ab : ∀ u ∈ B, ∀ v ∈ B, ⁅u, v⁆ = 0)
    (hB_codim : Module.finrank ℝ B + 1 = Module.finrank ℝ H) :
    InACLOrbitDimTwoList H := by
  have hB_ne_top : B ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hB_codim; omega
  obtain ⟨T, hT⟩ : ∃ T : H, T ∉ B := by
    by_contra! hall; exact hB_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hT_ne : T ≠ 0 := fun h0 ↦ hT (h0.symm ▸ B.zero_mem)
  have hTB : IsCompl (Submodule.span ℝ {T}) B := by
    have hdisj : Disjoint (Submodule.span ℝ {T}) B := Submodule.disjoint_def.mpr fun x hxT hxB ↦ by
      rcases Submodule.mem_span_singleton.mp hxT with ⟨r, rfl⟩
      by_cases hr : r = 0
      · simp [hr]
      · exfalso; apply hT
        simpa [smul_smul, inv_mul_cancel₀ hr] using B.smul_mem r⁻¹ hxB
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {T}) B
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hT_ne] at hsum; omega
  let eT : ℝ ≃ₗ[ℝ] Submodule.span ℝ {T} := LinearEquiv.toSpanNonzeroSingleton ℝ H T hT_ne
  let eTB := Submodule.prodEquivOfIsCompl (Submodule.span ℝ {T}) B hTB
  let τ : H →ₗ[ℝ] ℝ := eT.symm.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp eTB.symm.toLinearMap)
  have hτT : τ T = 1 := by
    have hs : eTB.symm T = (eT 1, 0) := eTB.symm_apply_eq.mpr (by simp [eTB, eT])
    simp [τ, hs]
  have hτB : ∀ b ∈ B, τ b = 0 := fun b hb ↦ by
    have hs : eTB.symm b = (0, ⟨b, hb⟩) := eTB.symm_apply_eq.mpr (by simp [eTB])
    simp [τ, hs]
  have hsubB (x : H) : x - τ x • T ∈ B := by
    set p := eTB.symm x
    have hx : x = p.1.1 + p.2.1 := by simpa [eTB, p] using (eTB.apply_symm_apply x).symm
    have hp1 : τ x • T = p.1.1 := by
      simpa [eT] using congrArg Subtype.val (show eT (τ x) = p.1 by simp [τ, p])
    have heq : x - τ x • T = p.2.1 := by rw [hp1]; rw [hx]; abel
    exact heq ▸ p.2.2
  by_cases hideal : ∀ b ∈ B, τ ⁅b, T⁆ = 0
  · let BI : LieIdeal ℝ H :=
      { B with
        lie_mem := fun {x b} hb ↦ by
          have hx_eq : x = τ x • T + (x - τ x • T) := by abel
          rw [hx_eq, add_lie, smul_lie, hB_ab _ (hsubB x) b hb, add_zero]
          have hTb : ⁅T, b⁆ ∈ B := by
            have h1 := hsubB ⁅b, T⁆
            rw [hideal b hb, zero_smul, sub_zero] at h1; rw [← lie_skew]; exact B.neg_mem h1
          exact B.smul_mem (τ x) hTb }
    exact inACLOrbitDimTwoList_of_abelian_ideal BI ⟨fun u v ↦ Subtype.ext (hB_ab u.1 u.2 v.1 v.2)⟩
      hB_codim
  · push Not at hideal
    obtain ⟨b₁, hb₁, hτb₁⟩ := hideal
    let π : B →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ τ ⁅u.1, T⁆
        map_add' := fun _ _ ↦ by simp [add_lie]
        map_smul' := fun _ _ ↦ by simp [smul_lie] }
    let X : H := (τ ⁅b₁, T⁆)⁻¹ • b₁
    have hXB : X ∈ B := B.smul_mem _ hb₁
    have hτXT : τ ⁅X, T⁆ = 1 := by simp [X, smul_lie, inv_mul_cancel₀ hτb₁]
    let Y : H := T - ⁅X, T⁆
    have hYB : Y ∈ B := by
      have h1 := hsubB ⁅X, T⁆; rw [hτXT, one_smul] at h1
      simpa [Y, neg_sub] using B.neg_mem h1
    have hXT_eq : ⁅X, T⁆ = T - Y := by simp [Y]
    let B₀ : Submodule ℝ H := (LinearMap.ker π).map B.subtype
    have hB₀_le_B : B₀ ≤ B := fun _ hw ↦ by
      rcases Submodule.mem_map.mp hw with ⟨u, _, rfl⟩; exact u.2
    have hB₀_comm_T : ∀ b ∈ B₀, ⁅T, b⁆ = 0 := fun b hb ↦ by
      rcases Submodule.mem_map.mp hb with ⟨u, hu, rfl⟩
      have hTuB : ⁅T, u.1⁆ ∈ B := by
        have h1 := hsubB ⁅u.1, T⁆
        rw [show τ ⁅u.1, T⁆ = 0 from LinearMap.mem_ker.mp hu, zero_smul, sub_zero] at h1
        rw [← lie_skew]; exact B.neg_mem h1
      have hjac := leibniz_lie X T u.1
      rw [hB_ab X hXB ⁅T, u.1⁆ hTuB, hB_ab X hXB u.1 u.2, lie_zero, add_zero, hXT_eq, sub_lie,
        hB_ab Y hYB u.1 u.2, sub_zero] at hjac
      exact hjac.symm
    have hB₀_cent : B₀ ≤ (LieAlgebra.center ℝ H).toSubmodule := fun b hb ↦ by
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]; intro x
      have hx_eq : x = τ x • T + (x - τ x • T) := by abel
      rw [hx_eq, add_lie, smul_lie, hB₀_comm_T b hb, hB_ab _ (hsubB x) b (hB₀_le_B hb),
        smul_zero, add_zero]
    have hD₁_le : (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ≤ Submodule.span ℝ {T - Y} := by
      change (LieAlgebra.derivedSeries ℝ H 1 : Submodule ℝ H) ≤ Submodule.span ℝ {T - Y}
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
      have splitH (z : H) : ∃ a c : ℝ, ∃ b₀ ∈ B₀, z = a • T + c • X + b₀ := by
        let w : H := z - τ z • T
        let c : ℝ := τ ⁅w, T⁆
        let b₀ : H := w - c • X
        have hb₀B : b₀ ∈ B := B.sub_mem (hsubB z) (B.smul_mem c hXB)
        refine ⟨τ z, c, b₀, Submodule.mem_map.mpr ⟨⟨b₀, hb₀B⟩, ?_, rfl⟩, by dsimp [b₀, w]; abel⟩
        rw [LinearMap.mem_ker]; change τ ⁅w - c • X, T⁆ = 0
        rw [sub_lie, smul_lie, map_sub, map_smul, hτXT, smul_eq_mul, mul_one, sub_self]
      obtain ⟨a₁, c₁, b₁₀, hb₁₀, rfl⟩ := splitH x
      obtain ⟨a₂, c₂, b₂₀, hb₂₀, rfl⟩ := splitH y
      have hTX : ⁅T, X⁆ = -(T - Y) := by rw [← lie_skew, hXT_eq]
      have h_b₁₀ (z : H) : ⁅b₁₀, z⁆ = 0 := by
        rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ..).mp (hB₀_cent hb₁₀) z, neg_zero]
      have h_b₂₀ (z : H) : ⁅z, b₂₀⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule ..).mp (hB₀_cent hb₂₀) z
      have hbr : ⁅a₁ • T + c₁ • X + b₁₀, a₂ • T + c₂ • X + b₂₀⁆ =
          (c₁ * a₂ - a₁ * c₂) • (T - Y) := by
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hXT_eq, hTX, h_b₁₀, h_b₂₀,
          smul_zero]; module
      rw [hbr]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hB₀_bot : B₀ = ⊥ := eq_bot_iff.mpr fun b hb ↦ by
      rcases Submodule.mem_span_singleton.mp (hD₁_le (hcent (hB₀_cent hb))) with ⟨r, rfl⟩
      have hτ0 : τ (r • (T - Y)) = 0 := hτB _ (hB₀_le_B hb)
      rw [map_smul, map_sub, hτT, hτB Y hYB, sub_zero, smul_eq_mul, mul_one] at hτ0
      simp [hτ0]
    have hker_bot : LinearMap.ker π = ⊥ := eq_bot_iff.mpr fun u hu ↦ by
      have hm : (u : H) ∈ B₀ := Submodule.mem_map_of_mem hu
      rw [hB₀_bot, Submodule.mem_bot] at hm; exact Subtype.ext hm
    have hπ_surj : Function.Surjective π := fun r ↦
      ⟨r • ⟨X, hXB⟩, by change τ ⁅r • X, T⁆ = r; rw [smul_lie, map_smul, hτXT]; simp⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Module.finrank_self, hker_bot,
      finrank_bot, add_zero] at hrk
    obtain ⟨e⟩ := nonempty_lieEquiv_affineLine_of_finrank_eq_two (by omega) hnotab
    exact inACLOrbitDimTwoList_of_lieEquiv e affR_in_acl_class_one.1

/-! ### Part 3: Non-Collinear Branch and Stem Classification -/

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

private theorem linearIndependent_fin_three_of_span_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : Submodule ℝ H} (hS : Module.finrank ℝ S = 3)
    {p q r : H} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hspan : S ≤ Submodule.span ℝ {p, q, r}) : LinearIndependent ℝ ![p, q, r] := by
  let v : Fin 3 → S := ![⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩]
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
    have hx : (x : H) ∈ Submodule.span ℝ {p, q, r} := hspan x.2
    rw [Submodule.mem_span_insert] at hx; rcases hx with ⟨a, w, hw, hxw⟩
    rw [Submodule.mem_span_pair] at hw; rcases hw with ⟨b, c, rfl⟩
    have hx_eq : x = a • v 0 + b • v 1 + c • v 2 := Subtype.ext (by simpa [v, add_assoc] using hxw)
    rw [hx_eq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let b := basisOfTopLeSpanOfCardEqFinrank v htop (by rw [Fintype.card_fin, hS])
  rw [Fintype.linearIndependent_iff]; intro c hc
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c
    (Subtype.ext <| by simpa [b, v, Fin.sum_univ_three] using hc)

private theorem inACLOrbitDimTwoList_branchTwo_dimFive {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    [FiniteDimensional ℝ H] (hdim : Module.finrank ℝ H = 5)
    (K₀ : Submodule ℝ H) (hK₀_fr : Module.finrank ℝ K₀ = 2)
    (hK₀_cent : ∀ z ∈ K₀, ∀ x : H, ⁅x, z⁆ = 0)
    (hK₀_le : K₀ ≤ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule)
    (hD₁_fr : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) = 3)
    (X₁ X₂ a₀ : H) (hli_X : LinearIndependent ℝ ![X₁, X₂, a₀])
    (hcompl : IsCompl (Submodule.span ℝ {X₁, X₂, a₀}) K₀)
    (hli_uv : LinearIndependent ℝ ![⁅X₁, a₀⁆, ⁅X₂, a₀⁆])
    (hli_D₁ : LinearIndependent ℝ ![⁅X₁, X₂⁆, ⁅X₁, a₀⁆, ⁅X₂, a₀⁆]) :
    Nonempty (H ≃ₗ⁅ℝ⁆ ACLFiveStepTwo) := by
  set D₁ : Submodule ℝ H := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  have hK₀_ne_D₁ : K₀ ≠ D₁ := fun heq ↦ by
    have hfr := congrArg (fun S : Submodule ℝ H ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ K₀ = Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) at hfr; omega
  obtain ⟨w, hwD₁, hwK₀⟩ : ∃ w ∈ D₁, w ∉ K₀ := by
    by_contra! hall; exact hK₀_ne_D₁ (le_antisymm hK₀_le fun x hx ↦ hall x hx)
  have hw_ne : w ≠ 0 := fun h0 ↦ hwK₀ (h0.symm ▸ K₀.zero_mem)
  have hD₁_eq_wK₀ : Submodule.span ℝ {w} ⊔ K₀ = D₁ := by
    have hle : Submodule.span ℝ {w} ⊔ K₀ ≤ D₁ :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwD₁)) hK₀_le
    have hdisj : Disjoint (Submodule.span ℝ {w}) K₀ := Submodule.disjoint_def.mpr fun x hxw hxK ↦ by
      rcases Submodule.mem_span_singleton.mp hxw with ⟨r, rfl⟩
      by_cases hr : r = 0
      · simp [hr]
      · exfalso; apply hwK₀; simpa [smul_smul, inv_mul_cancel₀ hr] using K₀.smul_mem r⁻¹ hxK
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {w}) K₀
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw_ne, hK₀_fr] at hsum
    exact submodule_eq_of_le_of_finrank_eq hle (by
      change Module.finrank ℝ ↥(Submodule.span ℝ {w} ⊔ K₀) =
        Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1); omega)
  have hD₁_split : ∀ x ∈ D₁, ∃ c : ℝ, ∃ z ∈ K₀, x = c • w + z := fun x hx ↦ by
    rw [← hD₁_eq_wK₀, Submodule.mem_sup] at hx
    rcases hx with ⟨p, hp, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hp with ⟨c, rfl⟩
    exact ⟨c, z, hz, rfl⟩
  have hK₀_centl (z : H) (hz : z ∈ K₀) (x : H) : ⁅z, x⁆ = 0 := by
    rw [← lie_skew, hK₀_cent z hz x, neg_zero]
  have hD₁_ab : ∀ x ∈ D₁, ∀ y ∈ D₁, ⁅x, y⁆ = 0 := fun x hx y hy ↦ by
    obtain ⟨c₁, z₁, hz₁, rfl⟩ := hD₁_split x hx
    obtain ⟨c₂, z₂, hz₂, rfl⟩ := hD₁_split y hy
    simp [add_lie, lie_add, smul_lie, lie_smul, hK₀_cent _ hz₂, hK₀_centl _ hz₁]
  have hsplitH (x : H) : ∃ r₁ r₂ r₃ : ℝ, ∃ z ∈ K₀, x = r₁ • X₁ + r₂ • X₂ + r₃ • a₀ + z := by
    have hx : x ∈ Submodule.span ℝ {X₁, X₂, a₀} ⊔ K₀ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨p, hp, z, hz, rfl⟩
    rw [Submodule.mem_span_insert] at hp; rcases hp with ⟨r₁, q, hq, rfl⟩
    rw [Submodule.mem_span_pair] at hq; rcases hq with ⟨r₂, r₃, rfl⟩
    exact ⟨r₁, r₂, r₃, z, hz, by abel⟩
  have huniqueH {r₁ r₂ r₃ : ℝ} (hm : r₁ • X₁ + r₂ • X₂ + r₃ • a₀ ∈ K₀) :
      r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by
    have hsp : r₁ • X₁ + r₂ • X₂ + r₃ • a₀ ∈ Submodule.span ℝ {X₁, X₂, a₀} :=
      add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have h0 : r₁ • X₁ + r₂ • X₂ + r₃ • a₀ = 0 := hcompl.disjoint.le_bot ⟨hsp, hm⟩
    have hc := Fintype.linearIndependent_iff.mp hli_X ![r₁, r₂, r₃]
      (by simpa [Fin.sum_univ_three, add_assoc] using h0)
    exact ⟨hc 0, hc 1, hc 2⟩
  obtain ⟨α₁, α₂, β, z_w, hz_w, hw_eq⟩ := hsplitH w
  by_cases hα : α₁ = 0 ∧ α₂ = 0
  · have hβ : β ≠ 0 := fun h0 ↦ hwK₀ <| by rw [hw_eq, hα.1, hα.2, h0]; simp [hz_w]
    set a₀' : H := β⁻¹ • w
    have ha₀'_mem : a₀' ∈ D₁ := D₁.smul_mem _ hwD₁
    have ha₀'_eq : a₀' = a₀ + β⁻¹ • z_w := by
      rw [show a₀' = β⁻¹ • w from rfl, hw_eq, hα.1, hα.2]
      simp [smul_add, smul_smul, inv_mul_cancel₀ hβ]
    have ha₀'_u : ⁅X₁, a₀'⁆ = ⁅X₁, a₀⁆ := by
      rw [ha₀'_eq, lie_add, lie_smul, hK₀_cent _ hz_w, smul_zero, add_zero]
    have ha₀'_v : ⁅X₂, a₀'⁆ = ⁅X₂, a₀⁆ := by
      rw [ha₀'_eq, lie_add, lie_smul, hK₀_cent _ hz_w, smul_zero, add_zero]
    have hu_mem : ⁅X₁, a₀⁆ ∈ D₁ := LieSubmodule.lie_mem_lie trivial trivial
    have hv_mem : ⁅X₂, a₀⁆ ∈ D₁ := LieSubmodule.lie_mem_lie trivial trivial
    have h12_mem : ⁅X₁, X₂⁆ ∈ D₁ := LieSubmodule.lie_mem_lie trivial trivial
    obtain ⟨γ₁, k₁, hk₁, hu_eq⟩ := hD₁_split ⁅X₁, a₀⁆ hu_mem
    obtain ⟨γ₂, k₂, hk₂, hv_eq⟩ := hD₁_split ⁅X₂, a₀⁆ hv_mem
    have hjac := leibniz_lie X₁ X₂ a₀'
    rw [hD₁_ab ⁅X₁, X₂⁆ h12_mem a₀' ha₀'_mem, zero_add, ha₀'_u, ha₀'_v] at hjac
    have hw_a₀' : w = β • a₀' := by
      rw [show a₀' = β⁻¹ • w from rfl, smul_smul, mul_inv_cancel₀ hβ, one_smul]
    have hX₁v : ⁅X₁, ⁅X₂, a₀⁆⁆ = (γ₂ * β) • ⁅X₁, a₀⁆ := by
      rw [hv_eq, lie_add, lie_smul, hK₀_cent _ hk₂, add_zero, hw_a₀', lie_smul, ha₀'_u, smul_smul]
    have hX₂u : ⁅X₂, ⁅X₁, a₀⁆⁆ = (γ₁ * β) • ⁅X₂, a₀⁆ := by
      rw [hu_eq, lie_add, lie_smul, hK₀_cent _ hk₁, add_zero, hw_a₀', lie_smul, ha₀'_v, smul_smul]
    rw [hX₁v, hX₂u] at hjac
    obtain ⟨hγ₂β, hγ₁β⟩ := (LinearIndependent.pair_iff.mp hli_uv) (γ₂ * β) (-(γ₁ * β))
      (by rw [hjac]; module)
    have hγ₁ : γ₁ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hγ₁β)).resolve_right hβ
    have hγ₂ : γ₂ = 0 := (mul_eq_zero.mp hγ₂β).resolve_right hβ
    have huK₀ : ⁅X₁, a₀⁆ ∈ K₀ := by rw [hu_eq, hγ₁, zero_smul, zero_add]; exact hk₁
    have hvK₀ : ⁅X₂, a₀⁆ ∈ K₀ := by rw [hv_eq, hγ₂, zero_smul, zero_add]; exact hk₂
    have hK₀_span : Submodule.span ℝ {⁅X₁, a₀⁆, ⁅X₂, a₀⁆} = K₀ :=
      submodule_eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
        (by rw [show ({⁅X₁, a₀⁆, ⁅X₂, a₀⁆} : Set H) = Set.range ![⁅X₁, a₀⁆, ⁅X₂, a₀⁆] by
              ext z; simp [or_comm], finrank_span_eq_card hli_uv, Fintype.card_fin, hK₀_fr])
    obtain ⟨c₀, z₁₂, hz₁₂, h12_eq⟩ := hD₁_split ⁅X₁, X₂⁆ h12_mem
    rw [← hK₀_span, Submodule.mem_span_pair] at hz₁₂
    obtain ⟨d₁, d₂, rfl⟩ := hz₁₂
    let c : ℝ := c₀ * β
    have hc : c ≠ 0 := fun hc0 ↦ by
      have hc₀ : c₀ = 0 := (mul_eq_zero.mp hc0).resolve_right hβ
      have hsum : (1 : ℝ) • ⁅X₁, X₂⁆ + (-d₁) • ⁅X₁, a₀⁆ + (-d₂) • ⁅X₂, a₀⁆ = 0 := by
        rw [h12_eq, hc₀, zero_smul, zero_add]; module
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli_D₁ ![1, -d₁, -d₂]
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum) 0)
    have h12_a₀' : ⁅X₁, X₂⁆ = c • a₀' + d₁ • ⁅X₁, a₀⁆ + d₂ • ⁅X₂, a₀⁆ := by
      rw [h12_eq, hw_a₀']; dsimp only [c]; rw [smul_smul, add_assoc]
    let e₁ : H := X₁ + d₂ • a₀'; let e₂ : H := X₂ - d₁ • a₀'; let e₃ : H := c • a₀'
    let f₁ : H := c • ⁅X₁, a₀⁆; let f₂ : H := c • ⁅X₂, a₀⁆
    have ha₀'_self : ⁅a₀', a₀'⁆ = 0 := lie_self a₀'
    have he12 : ⁅e₁, e₂⁆ = e₃ := by
      change ⁅X₁ + d₂ • a₀', X₂ - d₁ • a₀'⁆ = c • a₀'
      rw [add_lie, lie_sub, lie_sub, smul_lie d₂ a₀' X₂, lie_smul d₁ X₁ a₀',
        smul_lie d₂ a₀' (d₁ • a₀'), lie_smul d₁ a₀' a₀', ha₀'_self, smul_zero, smul_zero, sub_zero,
        ← lie_skew a₀' X₂, ha₀'_u, ha₀'_v, h12_a₀']; module
    have he13 : ⁅e₁, e₃⁆ = f₁ := by
      change ⁅X₁ + d₂ • a₀', c • a₀'⁆ = c • ⁅X₁, a₀⁆
      rw [add_lie, lie_smul c X₁ a₀', smul_lie d₂ a₀' (c • a₀'), lie_smul c a₀' a₀', ha₀'_self,
        smul_zero, smul_zero, add_zero, ha₀'_u]
    have he23 : ⁅e₂, e₃⁆ = f₂ := by
      change ⁅X₂ - d₁ • a₀', c • a₀'⁆ = c • ⁅X₂, a₀⁆
      rw [sub_lie, lie_smul c X₂ a₀', smul_lie d₁ a₀' (c • a₀'), lie_smul c a₀' a₀', ha₀'_self,
        smul_zero, smul_zero, sub_zero, ha₀'_v]
    have hli5 : LinearIndependent ℝ ![e₁, e₂, e₃, f₁, f₂] := by
      rw [Fintype.linearIndependent_iff]; intro r hr
      rw [Fin.sum_univ_five] at hr
      change r 0 • e₁ + r 1 • e₂ + r 2 • e₃ + r 3 • f₁ + r 4 • f₂ = 0 at hr
      have hK_mem : r 0 • X₁ + r 1 • X₂ + (r 0 * d₂ - r 1 * d₁ + r 2 * c) • a₀ ∈ K₀ := by
        have h1 : (r 0 • X₁ + r 1 • X₂ + (r 0 * d₂ - r 1 * d₁ + r 2 * c) • a₀) +
            (((r 0 * d₂ - r 1 * d₁ + r 2 * c) * β⁻¹) • z_w + (r 3 * c) • ⁅X₁, a₀⁆ +
              (r 4 * c) • ⁅X₂, a₀⁆) = 0 := by
          rw [← hr]; dsimp only [e₁, e₂, e₃, f₁, f₂]; rw [ha₀'_eq]; module
        rw [eq_neg_of_add_eq_zero_left h1]
        exact K₀.neg_mem (K₀.add_mem (K₀.add_mem (K₀.smul_mem _ hz_w) (K₀.smul_mem _ huK₀))
          (K₀.smul_mem _ hvK₀))
      obtain ⟨hr0, hr1, hr2'⟩ := huniqueH hK_mem
      have hr2 : r 2 = 0 := by
        rw [hr0, hr1] at hr2'; simp only [zero_mul, sub_zero, zero_add] at hr2'
        exact (mul_eq_zero.mp hr2').resolve_right hc
      rw [hr0, hr1, hr2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hr
      obtain ⟨hr3', hr4'⟩ := (LinearIndependent.pair_iff.mp hli_uv) (r 3 * c) (r 4 * c)
        (by rw [← hr]; dsimp only [f₁, f₂]; module)
      have hr3 : r 3 = 0 := (mul_eq_zero.mp hr3').resolve_right hc
      have hr4 : r 4 = 0 := (mul_eq_zero.mp hr4').resolve_right hc
      intro i; fin_cases i <;> assumption
    exact ⟨aclFiveStepTwoEquivOfGenerators hdim e₁ e₂ e₃ f₁ f₂ hli5 he12 he13 he23
      (hK₀_cent f₁ (K₀.smul_mem c huK₀)) (hK₀_cent f₂ (K₀.smul_mem c hvK₀))⟩
  · push Not at hα
    let T : H := if α₁ ≠ 0 then X₂ else X₁
    have hsplit_T (x : H) : ∃ r₁ r₂ r₃ : ℝ, ∃ z ∈ K₀, x = r₁ • T + r₂ • w + r₃ • a₀ + z := by
      obtain ⟨c₁, c₂, c₃, z, hz, rfl⟩ := hsplitH x
      by_cases h1 : α₁ ≠ 0
      · have hT : T = X₂ := by dsimp [T]; split_ifs <;> rfl
        refine ⟨c₂ - c₁ * α₁⁻¹ * α₂, c₁ * α₁⁻¹, c₃ - c₁ * α₁⁻¹ * β,
          z - (c₁ * α₁⁻¹) • z_w, K₀.sub_mem hz (K₀.smul_mem _ hz_w), ?_⟩
        rw [hT, hw_eq]
        have hc1 : c₁ * α₁⁻¹ * α₁ = c₁ := by rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
        have hstep : (c₂ - c₁ * α₁⁻¹ * α₂) • X₂ + (c₁ * α₁⁻¹) •
            (α₁ • X₁ + α₂ • X₂ + β • a₀ + z_w) + (c₃ - c₁ * α₁⁻¹ * β) • a₀ +
            (z - (c₁ * α₁⁻¹) • z_w) = (c₁ * α₁⁻¹ * α₁) • X₁ + c₂ • X₂ + c₃ • a₀ + z := by module
        rw [hstep, hc1]
      · push Not at h1; have h2 : α₂ ≠ 0 := hα h1
        have hT : T = X₁ := by dsimp [T]; split_ifs; rfl
        refine ⟨c₁, c₂ * α₂⁻¹, c₃ - c₂ * α₂⁻¹ * β,
          z - (c₂ * α₂⁻¹) • z_w, K₀.sub_mem hz (K₀.smul_mem _ hz_w), ?_⟩
        rw [hT, hw_eq, h1, zero_smul, zero_add]
        have hc2 : c₂ * α₂⁻¹ * α₂ = c₂ := by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
        have hstep : c₁ • X₁ + (c₂ * α₂⁻¹) • (α₂ • X₂ + β • a₀ + z_w) +
            (c₃ - c₂ * α₂⁻¹ * β) • a₀ + (z - (c₂ * α₂⁻¹) • z_w) =
            c₁ • X₁ + (c₂ * α₂⁻¹ * α₂) • X₂ + c₃ • a₀ + z := by module
        rw [hstep, hc2]
    have hunique_T {r₁ r₂ r₃ : ℝ} (hm : r₁ • T + r₂ • w + r₃ • a₀ ∈ K₀) :
        r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by
      by_cases h1 : α₁ ≠ 0
      · have hT : T = X₂ := by dsimp [T]; split_ifs <;> rfl
        rw [hT] at hm
        have hm' : (r₂ * α₁) • X₁ + (r₁ + r₂ * α₂) • X₂ + (r₂ * β + r₃) • a₀ ∈ K₀ := by
          have heq : (r₂ * α₁) • X₁ + (r₁ + r₂ * α₂) • X₂ + (r₂ * β + r₃) • a₀ =
              (r₁ • X₂ + r₂ • w + r₃ • a₀) - r₂ • z_w := by rw [hw_eq]; module
          rw [heq]; exact K₀.sub_mem hm (K₀.smul_mem r₂ hz_w)
        obtain ⟨ha, hb, hc⟩ := huniqueH hm'
        have hr2 : r₂ = 0 := (mul_eq_zero.mp ha).resolve_right h1
        rw [hr2, zero_mul, add_zero] at hb; rw [hr2, zero_mul, zero_add] at hc
        exact ⟨hb, hr2, hc⟩
      · push Not at h1; have h2 : α₂ ≠ 0 := hα h1
        have hT : T = X₁ := by dsimp [T]; split_ifs; rfl
        rw [hT] at hm
        have hm' : r₁ • X₁ + (r₂ * α₂) • X₂ + (r₂ * β + r₃) • a₀ ∈ K₀ := by
          have heq : r₁ • X₁ + (r₂ * α₂) • X₂ + (r₂ * β + r₃) • a₀ =
              (r₁ • X₁ + r₂ • w + r₃ • a₀) - r₂ • z_w := by rw [hw_eq, h1]; module
          rw [heq]; exact K₀.sub_mem hm (K₀.smul_mem r₂ hz_w)
        obtain ⟨ha, hb, hc⟩ := huniqueH hm'
        have hr2 : r₂ = 0 := (mul_eq_zero.mp hb).resolve_right h2
        rw [hr2, zero_mul, zero_add] at hc; exact ⟨ha, hr2, hc⟩
    have hD₁_le_T : D₁ ≤ Submodule.span ℝ {⁅T, w⁆, ⁅w, a₀⁆, ⁅T, a₀⁆} := by
      change (LieAlgebra.derivedSeries ℝ H 1 : Submodule ℝ H) ≤ _
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
      obtain ⟨a₁, b₁, c₁, z₁, hz₁, rfl⟩ := hsplit_T x
      obtain ⟨a₂, b₂, c₂, z₂, hz₂, rfl⟩ := hsplit_T y
      have hbr : ⁅a₁ • T + b₁ • w + c₁ • a₀ + z₁, a₂ • T + b₂ • w + c₂ • a₀ + z₂⁆ =
          (a₁ * b₂ - b₁ * a₂) • ⁅T, w⁆ + (b₁ * c₂ - c₁ * b₂) • ⁅w, a₀⁆ +
            (a₁ * c₂ - c₁ * a₂) • ⁅T, a₀⁆ := by
        have hwT : ⁅w, T⁆ = -⁅T, w⁆ := by rw [← lie_skew]
        have haT : ⁅a₀, T⁆ = -⁅T, a₀⁆ := by rw [← lie_skew]
        have haw : ⁅a₀, w⁆ = -⁅w, a₀⁆ := by rw [← lie_skew]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hwT, haT, haw,
          hK₀_cent _ hz₂, hK₀_centl _ hz₁, smul_zero]; module
      rw [hbr]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hli_T : LinearIndependent ℝ ![⁅T, w⁆, ⁅w, a₀⁆, ⁅T, a₀⁆] :=
      linearIndependent_fin_three_of_span_eq hD₁_fr (LieSubmodule.lie_mem_lie trivial trivial)
        (LieSubmodule.lie_mem_lie trivial trivial) (LieSubmodule.lie_mem_lie trivial trivial)
        hD₁_le_T
    obtain ⟨γ, z₁, hz₁, hwa₀⟩ := hD₁_split ⁅w, a₀⁆ (LieSubmodule.lie_mem_lie trivial trivial)
    obtain ⟨δ, z₂, hz₂, hTa₀⟩ := hD₁_split ⁅T, a₀⁆ (LieSubmodule.lie_mem_lie trivial trivial)
    obtain ⟨η, z₃, hz₃, hTw⟩ := hD₁_split ⁅T, w⁆ (LieSubmodule.lie_mem_lie trivial trivial)
    have hjac := leibniz_lie T w a₀
    rw [show ⁅T, ⁅w, a₀⁆⁆ = γ • ⁅T, w⁆ by rw [hwa₀, lie_add, lie_smul, hK₀_cent _ hz₁, add_zero],
      show ⁅⁅T, w⁆, a₀⁆ = η • ⁅w, a₀⁆ by rw [hTw, add_lie, smul_lie, hK₀_centl _ hz₃, add_zero],
      show ⁅w, ⁅T, a₀⁆⁆ = 0 by
        rw [hTa₀, lie_add, lie_smul, lie_self, smul_zero, hK₀_cent _ hz₂, add_zero],
      add_zero] at hjac
    have hc := Fintype.linearIndependent_iff.mp hli_T ![γ, -η, 0]
      (by simpa [Fin.sum_univ_three, add_assoc] using (show γ • ⁅T, w⁆ + (-η) • ⁅w, a₀⁆ +
        (0 : ℝ) • ⁅T, a₀⁆ = 0 by rw [hjac]; module))
    have hγ : γ = 0 := hc 0; have hη : η = 0 := neg_eq_zero.mp (hc 1)
    rw [hγ, zero_smul, zero_add] at hwa₀; rw [hη, zero_smul, zero_add] at hTw
    have hδ : δ ≠ 0 := fun hδ0 ↦ by
      rw [hδ0, zero_smul, zero_add] at hTa₀
      have hmono := Submodule.finrank_mono (hD₁_le_T.trans (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl | rfl) <;> [exact hTw ▸ hz₃; exact hwa₀ ▸ hz₁; exact hTa₀ ▸ hz₂])))
      change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) ≤ Module.finrank ℝ K₀ at hmono; omega
    let e₁ : H := T; let e₂ : H := a₀; let e₃ : H := ⁅T, a₀⁆
    let f₁ : H := δ • z₃; let f₂ : H := (-δ) • z₁
    have he13 : ⁅e₁, e₃⁆ = f₁ := by
      dsimp only [e₁, e₃, f₁]; rw [hTa₀, lie_add, lie_smul, hTw, hK₀_cent _ hz₂, add_zero]
    have he23 : ⁅e₂, e₃⁆ = f₂ := by
      dsimp only [e₂, e₃, f₂]
      rw [hTa₀, lie_add, lie_smul, ← lie_skew a₀ w, hwa₀, hK₀_cent _ hz₂, add_zero, smul_neg,
        neg_smul]
    have hli5 : LinearIndependent ℝ ![e₁, e₂, e₃, f₁, f₂] := by
      rw [Fintype.linearIndependent_iff]; intro r hr
      rw [Fin.sum_univ_five] at hr
      change r 0 • T + r 1 • a₀ + r 2 • ⁅T, a₀⁆ + r 3 • (δ • z₃) + r 4 • ((-δ) • z₁) = 0 at hr
      have hK_mem : r 0 • T + (r 2 * δ) • w + r 1 • a₀ ∈ K₀ := by
        have hsum : (r 0 • T + (r 2 * δ) • w + r 1 • a₀) +
            (r 2 • z₂ + (r 3 * δ) • z₃ + (r 4 * (-δ)) • z₁) = 0 := by rw [← hr, hTa₀]; module
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact K₀.neg_mem (K₀.add_mem (K₀.add_mem (K₀.smul_mem _ hz₂) (K₀.smul_mem _ hz₃))
          (K₀.smul_mem _ hz₁))
      obtain ⟨hr0, hr2δ, hr1⟩ := hunique_T hK_mem
      have hr2 : r 2 = 0 := (mul_eq_zero.mp hr2δ).resolve_right hδ
      rw [hr0, hr1, hr2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hr
      have hc' := Fintype.linearIndependent_iff.mp hli_T ![r 3 * δ, r 4 * (-δ), 0]
        (by simpa [Fin.sum_univ_three, add_assoc] using (show (r 3 * δ) • ⁅T, w⁆ +
          (r 4 * (-δ)) • ⁅w, a₀⁆ + (0 : ℝ) • ⁅T, a₀⁆ = 0 by
            rw [hTw, hwa₀, zero_smul, add_zero, ← hr]; module))
      have hr3 : r 3 = 0 := (mul_eq_zero.mp (hc' 0)).resolve_right hδ
      have hr4 : r 4 = 0 := (mul_eq_zero.mp (hc' 1)).resolve_right (neg_ne_zero.mpr hδ)
      intro i; fin_cases i <;> assumption
    exact ⟨aclFiveStepTwoEquivOfGenerators hdim e₁ e₂ e₃ f₁ f₂ hli5 rfl he13 he23
      (hK₀_cent f₁ (K₀.smul_mem _ hz₃)) (hK₀_cent f₂ (K₀.smul_mem _ hz₁))⟩

private theorem inACLOrbitDimTwoList_stem {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    [FiniteDimensional ℝ H] [LieAlgebra.IsSolvable H] (hnotab : ¬ IsLieAbelian H)
    (horb : ∀ F : Module.Dual ℝ H, coadjointOrbitDim H F ≤ 2)
    (hcent : (LieAlgebra.center ℝ H).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule) :
    InACLOrbitDimTwoList H := by
  have hmax : maxCoadjointOrbitDim H = 2 := by
    have hne0 : maxCoadjointOrbitDim H ≠ 0 := fun h0 ↦
      hnotab ((maxCoadjointOrbitDim_eq_zero_iff_isLieAbelian (L := H)).mp h0)
    obtain ⟨F, hF⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := H)
    have hle : maxCoadjointOrbitDim H ≤ 2 := hF ▸ horb F
    obtain ⟨r, hr⟩ := even_maxCoadjointOrbitDim (L := H); omega
  have hMD : IsMDAlgebra H := (isMDAlgebra_def H).mpr ⟨inferInstance, inferInstance, fun F ↦ by
    rw [hmax]; obtain ⟨r, hr⟩ := even_coadjointOrbitDim F; have := horb F; omega⟩
  obtain ⟨F₁, hF₁_max⟩ := exists_coadjointOrbitDim_eq_maxCoadjointOrbitDim (L := H)
  have hF₁_two : coadjointOrbitDim H F₁ = 2 := hF₁_max.trans hmax
  let A₁ : LieSubalgebra ℝ H := TauCeti.lieAnnihilator ℝ H F₁
  have habA₁ : IsLieAbelian A₁ := isLieAbelian_lieAnnihilator_of_coadjointOrbitDim_eq_max hF₁_max
  have hA₁_ab : ∀ a ∈ A₁, ∀ b ∈ A₁, ⁅a, b⁆ = 0 := fun a ha b hb ↦
    congrArg Subtype.val (trivial_lie_zero A₁ A₁ ⟨a, ha⟩ ⟨b, hb⟩)
  have hA₁_codim : Module.finrank ℝ A₁.toSubmodule + 2 = Module.finrank ℝ H := by
    have hq := Submodule.finrank_quotient_add_finrank A₁.toSubmodule
    rw [← coadjointOrbitDim_def F₁] at hq; omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl A₁.toSubmodule
  have hW_fr : Module.finrank ℝ W = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW; omega
  let bW : Module.Basis (Fin 2) ℝ W := Module.finBasisOfFinrankEq ℝ W hW_fr
  let X₁ : H := (bW 0 : H); let X₂ : H := (bW 1 : H)
  have hW_split (x : H) : ∃ r₁ r₂ : ℝ, ∃ a ∈ A₁, x = r₁ • X₁ + r₂ • X₂ + a := by
    have hx : x ∈ A₁.toSubmodule ⊔ W := by rw [hW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, w, hw, rfl⟩
    have hw_eq := (bW.sum_repr ⟨w, hw⟩).symm; rw [Fin.sum_univ_two] at hw_eq
    exact ⟨bW.repr ⟨w, hw⟩ 0, bW.repr ⟨w, hw⟩ 1, a, ha, by
      have hval := congrArg Subtype.val hw_eq
      rw [add_comm]; simpa [X₁, X₂] using congrArg (· + a) hval⟩
  have hW_unique {r₁ r₂ : ℝ} (hm : r₁ • X₁ + r₂ • X₂ ∈ A₁) : r₁ = 0 ∧ r₂ = 0 := by
    have hmW : r₁ • X₁ + r₂ • X₂ ∈ W :=
      W.add_mem (W.smul_mem r₁ (bW 0).2) (W.smul_mem r₂ (bW 1).2)
    have h0 : r₁ • bW 0 + r₂ • bW 1 = 0 := Subtype.ext (hW.disjoint.le_bot ⟨hm, hmW⟩)
    have hc := Fintype.linearIndependent_iff.mp bW.linearIndependent ![r₁, r₂]
      (by simpa [Fin.sum_univ_two] using h0)
    exact ⟨hc 0, hc 1⟩
  have hpf (F : Module.Dual ℝ H) {a b : H} (ha : a ∈ A₁) (hb : b ∈ A₁) :
      F ⁅X₁, a⁆ * F ⁅X₂, b⁆ = F ⁅X₁, b⁆ * F ⁅X₂, a⁆ := by
    have h := pfaffian_eq_zero_of_coadjointOrbitDim_le_two (horb F) X₁ X₂ a b
    rw [hA₁_ab a ha b hb, map_zero, mul_zero, zero_sub] at h; linarith
  by_cases hbranch : ∀ a ∈ A₁, ¬ LinearIndependent ℝ ![⁅X₁, a⁆, ⁅X₂, a⁆]
  · have hex_X' : ∃ X' : H, X' ∉ A₁ ∧ ∀ b ∈ A₁, ⁅X', b⁆ = 0 := by
      by_cases hX₁0 : ∀ a ∈ A₁, ⁅X₁, a⁆ = 0
      · exact ⟨X₁, fun hm ↦ one_ne_zero (hW_unique (r₁ := 1) (r₂ := 0) (by simpa using hm)).1, hX₁0⟩
      · push Not at hX₁0; obtain ⟨a₀, ha₀, hu₀⟩ := hX₁0
        have hdep := hbranch a₀ ha₀; rw [LinearIndependent.pair_iff] at hdep; push Not at hdep
        obtain ⟨r, s, hrs, hne⟩ := hdep
        have hs : s ≠ 0 := fun hs0 ↦ by
          rw [hs0, zero_smul, add_zero] at hrs
          exact hne ((smul_eq_zero.mp hrs).resolve_right hu₀) hs0
        let c : ℝ := -(s⁻¹ * r)
        have hX₂a₀ : ⁅X₂, a₀⁆ = c • ⁅X₁, a₀⁆ := by
          have h1 : s • ⁅X₂, a₀⁆ = (-r) • ⁅X₁, a₀⁆ := by
            rw [eq_neg_of_add_eq_zero_right hrs, neg_smul]
          simpa [c, smul_smul, inv_mul_cancel₀ hs] using congrArg (s⁻¹ • ·) h1
        refine ⟨X₂ - c • X₁, fun hm ↦ one_ne_zero (hW_unique (r₁ := -c) (r₂ := 1)
            (by simpa [sub_eq_add_neg, add_comm] using hm)).2, fun b hb ↦ ?_⟩
        refine eq_zero_of_dual_mul_eq_zero hu₀ fun F ↦ ?_
        rw [sub_lie, smul_lie, map_sub, map_smul, smul_eq_mul, mul_sub]
        have h1 := hpf F ha₀ hb; rw [hX₂a₀, map_smul, smul_eq_mul] at h1; linarith
    obtain ⟨X', hX'not, hX'comm⟩ := hex_X'
    have hX'_ne : X' ≠ 0 := fun h0 ↦ hX'not (h0.symm ▸ A₁.zero_mem)
    let B : Submodule ℝ H := Submodule.span ℝ {X'} ⊔ A₁.toSubmodule
    have hB_ab : ∀ u ∈ B, ∀ v ∈ B, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
      rcases Submodule.mem_sup.mp hu with ⟨p₁, hp₁, a, ha, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨p₂, hp₂, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp hp₁ with ⟨r₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hp₂ with ⟨r₂, rfl⟩
      have haX' : ⁅a, X'⁆ = 0 := by rw [← lie_skew, hX'comm a ha, neg_zero]
      simp [add_lie, lie_add, smul_lie, lie_smul, hX'comm _ hb, haX', hA₁_ab a ha b hb]
    have hdisj : Disjoint (Submodule.span ℝ {X'}) A₁.toSubmodule :=
      Submodule.disjoint_def.mpr fun x hxX hxA ↦ by
        rcases Submodule.mem_span_singleton.mp hxX with ⟨r, rfl⟩
        by_cases hr : r = 0
        · simp [hr]
        · exfalso; apply hX'not
          simpa [smul_smul, inv_mul_cancel₀ hr] using A₁.smul_mem r⁻¹ hxA
    have hB_codim : Module.finrank ℝ B + 1 = Module.finrank ℝ H := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {X'}) A₁.toSubmodule
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hX'_ne] at hsum
      change Module.finrank ℝ ↥(Submodule.span ℝ {X'} ⊔ A₁.toSubmodule) + 1 = Module.finrank ℝ H
      omega
    exact inACLOrbitDimTwoList_of_codimOne_abelian_subalgebra hnotab hcent B hB_ab hB_codim
  · push Not at hbranch; obtain ⟨a₀, ha₀, hli_uv⟩ := hbranch
    let u₀ : H := ⁅X₁, a₀⁆; let v₀ : H := ⁅X₂, a₀⁆
    obtain ⟨φ₁, φ₂, h1u, h1v, h2u, h2v⟩ := exists_dual_pair hli_uv
    let ℓ : A₁.toSubmodule →ₗ[ℝ] ℝ :=
      { toFun := fun b ↦ φ₁ ⁅X₁, (b : H)⁆
        map_add' := fun _ _ ↦ by simp [lie_add]
        map_smul' := fun _ _ ↦ by simp [lie_smul] }
    have hℓ_a₀ : ℓ ⟨a₀, ha₀⟩ = 1 := h1u
    have hℓ_br (b : A₁.toSubmodule) : ⁅X₁, (b : H)⁆ = ℓ b • u₀ ∧ ⁅X₂, (b : H)⁆ = ℓ b • v₀ :=
      eq_smul_of_dual_det_eq_zero φ₁ φ₂ h1u h1v h2u h2v fun F ↦ hpf F ha₀ b.2
    let K₀ : Submodule ℝ H := (LinearMap.ker ℓ).map A₁.toSubmodule.subtype
    have hK₀_le_A₁ : K₀ ≤ A₁.toSubmodule := fun _ hz ↦ by
      rcases Submodule.mem_map.mp hz with ⟨b, _, rfl⟩; exact b.2
    have hK₀_fr_add : Module.finrank ℝ K₀ + 3 = Module.finrank ℝ H := by
      have hsurj : Function.Surjective ℓ := fun r ↦
        ⟨r • ⟨a₀, ha₀⟩, by rw [map_smul, hℓ_a₀]; simp⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrk
      have hmap : Module.finrank ℝ K₀ = Module.finrank ℝ (LinearMap.ker ℓ) :=
        (Submodule.equivMapOfInjective A₁.toSubmodule.subtype
          Subtype.val_injective _).finrank_eq.symm
      omega
    have hK₀_cent : ∀ z ∈ K₀, ∀ x : H, ⁅x, z⁆ = 0 := fun z hz x ↦ by
      rcases Submodule.mem_map.mp hz with ⟨b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := hℓ_br b
      rw [show ℓ b = 0 from LinearMap.mem_ker.mp hb, zero_smul] at h1 h2
      obtain ⟨r₁, r₂, a, ha, rfl⟩ := hW_split x
      simp only [Submodule.coe_subtype, add_lie, smul_lie, h1, h2, hA₁_ab a ha b.1 b.2,
        smul_zero, add_zero]
    have hK₀_centl (z : H) (hz : z ∈ K₀) (x : H) : ⁅z, x⁆ = 0 := by
      rw [← lie_skew, hK₀_cent z hz x, neg_zero]
    have hK₀_le_D₁ : K₀ ≤ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule := fun z hz ↦
      hcent ((LieModule.mem_maxTrivSubmodule ..).mpr (hK₀_cent z hz))
    have hsplitH (x : H) : ∃ r₁ r₂ r₃ : ℝ, ∃ z ∈ K₀, x = r₁ • X₁ + r₂ • X₂ + r₃ • a₀ + z := by
      obtain ⟨r₁, r₂, a, ha, rfl⟩ := hW_split x
      let r₃ : ℝ := ℓ ⟨a, ha⟩; let z : H := a - r₃ • a₀
      have hzA : z ∈ A₁.toSubmodule := A₁.sub_mem ha (A₁.smul_mem r₃ ha₀)
      refine ⟨r₁, r₂, r₃, z, Submodule.mem_map.mpr ⟨⟨z, hzA⟩, ?_, rfl⟩, by dsimp [z]; abel⟩
      rw [LinearMap.mem_ker]
      rw [show (⟨z, hzA⟩ : A₁.toSubmodule) = ⟨a, ha⟩ - r₃ • ⟨a₀, ha₀⟩ from Subtype.ext rfl,
        map_sub, map_smul, hℓ_a₀, smul_eq_mul, mul_one, sub_self]
    have huniqueH {r₁ r₂ r₃ : ℝ} (hm : r₁ • X₁ + r₂ • X₂ + r₃ • a₀ ∈ K₀) :
        r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by
      obtain ⟨hr1, hr2⟩ := hW_unique (by
        simpa [add_sub_cancel_right] using A₁.sub_mem (hK₀_le_A₁ hm) (A₁.smul_mem r₃ ha₀))
      rw [hr1, hr2, zero_smul, zero_smul, zero_add, zero_add] at hm
      rcases Submodule.mem_map.mp hm with ⟨b, hb, hbval⟩
      have hℓ0 : ℓ b = 0 := LinearMap.mem_ker.mp hb
      rw [show b = r₃ • ⟨a₀, ha₀⟩ from Subtype.ext hbval, map_smul, hℓ_a₀, smul_eq_mul,
        mul_one] at hℓ0
      exact ⟨hr1, hr2, hℓ0⟩
    have hli_X : LinearIndependent ℝ ![X₁, X₂, a₀] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • X₁ + c 1 • X₂ + c 2 • a₀ = 0 at hc
      obtain ⟨h0, h1, h2⟩ := huniqueH (hc.symm ▸ K₀.zero_mem)
      intro i; fin_cases i <;> assumption
    have hcompl_X : IsCompl (Submodule.span ℝ {X₁, X₂, a₀}) K₀ := by
      refine ⟨Submodule.disjoint_def.mpr fun x hxS hxK ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr
        fun x _ ↦ ?_)⟩
      · rw [Submodule.mem_span_insert] at hxS; rcases hxS with ⟨r₁, q, hq, rfl⟩
        rw [Submodule.mem_span_pair] at hq; rcases hq with ⟨r₂, r₃, rfl⟩
        obtain ⟨h1, h2, h3⟩ := huniqueH (by simpa [add_assoc] using hxK); simp [h1, h2, h3]
      · obtain ⟨r₁, r₂, r₃, z, hz, rfl⟩ := hsplitH x
        exact Submodule.add_mem_sup (add_mem (add_mem (Submodule.smul_mem _ _
          (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
          (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _
          (Submodule.subset_span (by simp)))) hz
    have hD₁_eq : (LieAlgebra.derivedSeries ℝ H 1).toSubmodule =
        Submodule.span ℝ {⁅X₁, X₂⁆, u₀, v₀} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl | rfl) <;> exact LieSubmodule.lie_mem_lie trivial trivial))
      change (LieAlgebra.derivedSeries ℝ H 1 : Submodule ℝ H) ≤ _
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
      obtain ⟨a₁, b₁, c₁, z₁, hz₁, rfl⟩ := hsplitH x
      obtain ⟨a₂, b₂, c₂, z₂, hz₂, rfl⟩ := hsplitH y
      have hbr : ⁅a₁ • X₁ + b₁ • X₂ + c₁ • a₀ + z₁, a₂ • X₁ + b₂ • X₂ + c₂ • a₀ + z₂⁆ =
          (a₁ * b₂ - b₁ * a₂) • ⁅X₁, X₂⁆ + (a₁ * c₂ - c₁ * a₂) • u₀ +
            (b₁ * c₂ - c₁ * b₂) • v₀ := by
        have h21 : ⁅X₂, X₁⁆ = -⁅X₁, X₂⁆ := by rw [← lie_skew]
        have ha1 : ⁅a₀, X₁⁆ = -u₀ := by rw [← lie_skew]
        have ha2 : ⁅a₀, X₂⁆ = -v₀ := by rw [← lie_skew]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h21, ha1, ha2,
          show ⁅X₁, a₀⁆ = u₀ from rfl, show ⁅X₂, a₀⁆ = v₀ from rfl,
          hK₀_cent _ hz₂, hK₀_centl _ hz₁, smul_zero]; module
      rw [hbr]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hF₁_ann (y : H) : F₁ ⁅y, a₀⁆ = 0 := by
      have ha₀' : a₀ ∈ LinearMap.ker F₁.kirillovForm := by rw [F₁.ker_kirillovForm]; exact ha₀
      have h0 : F₁ ⁅a₀, y⁆ = 0 := by
        simpa [Module.Dual.kirillovForm_apply] using
          LinearMap.congr_fun (LinearMap.mem_ker.mp ha₀') y
      rw [← lie_skew, map_neg, h0, neg_zero]
    have hF₁u₀ : F₁ u₀ = 0 := hF₁_ann X₁; have hF₁v₀ : F₁ v₀ = 0 := hF₁_ann X₂
    have hF₁_12 : F₁ ⁅X₁, X₂⁆ ≠ 0 := fun h0 ↦ by
      have hzero : coadjointOrbitDim H F₁ = 0 :=
        (coadjointOrbitDim_eq_zero_iff F₁).mpr fun w hw ↦ by
          have hw' : w ∈ Submodule.span ℝ {⁅X₁, X₂⁆, u₀, v₀} := hD₁_eq ▸ hw
          rw [Submodule.mem_span_insert] at hw'; rcases hw' with ⟨a, q, hq, rfl⟩
          rw [Submodule.mem_span_pair] at hq; rcases hq with ⟨b, c, rfl⟩; simp [h0, hF₁u₀, hF₁v₀]
      omega
    have hli_D₁ : LinearIndependent ℝ ![⁅X₁, X₂⁆, u₀, v₀] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • ⁅X₁, X₂⁆ + c 1 • u₀ + c 2 • v₀ = 0 at hc
      have hc0 : c 0 = 0 := by
        have hF := congrArg F₁ hc
        simp only [map_add, map_smul, map_zero, hF₁u₀, hF₁v₀, smul_eq_mul, mul_zero,
          add_zero] at hF
        exact (mul_eq_zero.mp hF).resolve_right hF₁_12
      rw [hc0, zero_smul, zero_add] at hc
      obtain ⟨hc1, hc2⟩ := (LinearIndependent.pair_iff.mp hli_uv) (c 1) (c 2) hc
      intro i; fin_cases i <;> assumption
    have hD₁_fr : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) = 3 := by
      change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 3
      rw [hD₁_eq, show ({⁅X₁, X₂⁆, u₀, v₀} : Set H) = Set.range ![⁅X₁, X₂⁆, u₀, v₀] by
          ext z; simp; tauto,
        finrank_span_eq_card hli_D₁, Fintype.card_fin]
    have hK₀_le3 : Module.finrank ℝ K₀ ≤ 3 := by
      have h := Submodule.finrank_mono hK₀_le_D₁
      change Module.finrank ℝ K₀ ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) at h; omega
    have hntH : Nontrivial H := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hK₀_pos : 0 < Module.finrank ℝ K₀ := by
      by_contra h0
      have htop : (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1) = Module.finrank ℝ H; omega)
      exact (derivedSeries_one_lt_top_of_isSolvable (M := H)).ne
        ((LieSubmodule.toSubmodule_inj _ _).mp htop)
    have hcases : Module.finrank ℝ K₀ = 1 ∨ Module.finrank ℝ K₀ = 2 ∨ Module.finrank ℝ K₀ = 3 := by
      omega
    rcases hcases with hK1 | hK2 | hK3
    · exact inACLOrbitDimTwoList_of_isMDnmAlgebra_four_three <| by
        rw [isMDnmAlgebra_def, isMDnAlgebra_def]
        exact ⟨⟨hMD, by omega⟩, by omega, by omega, hD₁_fr⟩
    · obtain ⟨e⟩ := inACLOrbitDimTwoList_branchTwo_dimFive (by omega) K₀ hK2 hK₀_cent hK₀_le_D₁
        hD₁_fr X₁ X₂ a₀ hli_X hcompl_X hli_uv hli_D₁
      exact inACLOrbitDimTwoList_of_aclFiveStepTwo e
    · have hK₀_eq_D₁ : K₀ = (LieAlgebra.derivedSeries ℝ H 1).toSubmodule :=
        submodule_eq_of_le_of_finrank_eq hK₀_le_D₁ (by
          change Module.finrank ℝ K₀ = Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1); omega)
      have hf₁_K : v₀ ∈ K₀ := hK₀_eq_D₁.symm ▸ LieSubmodule.lie_mem_lie trivial trivial
      have hf₂_K : -u₀ ∈ K₀ :=
        K₀.neg_mem (hK₀_eq_D₁.symm ▸ LieSubmodule.lie_mem_lie trivial trivial)
      have hf₃_K : ⁅X₁, X₂⁆ ∈ K₀ := hK₀_eq_D₁.symm ▸ LieSubmodule.lie_mem_lie trivial trivial
      have hli6 : LinearIndependent ℝ ![X₁, X₂, a₀, v₀, -u₀, ⁅X₁, X₂⁆] := by
        rw [Fintype.linearIndependent_iff]; intro r hr
        rw [Fin.sum_univ_six] at hr
        change r 0 • X₁ + r 1 • X₂ + r 2 • a₀ + r 3 • v₀ + r 4 • (-u₀) + r 5 • ⁅X₁, X₂⁆ = 0 at hr
        have hK_mem : r 0 • X₁ + r 1 • X₂ + r 2 • a₀ ∈ K₀ := by
          have hsum : (r 0 • X₁ + r 1 • X₂ + r 2 • a₀) +
              (r 3 • v₀ + r 4 • (-u₀) + r 5 • ⁅X₁, X₂⁆) = 0 := by rw [← hr]; module
          rw [eq_neg_of_add_eq_zero_left hsum]
          exact K₀.neg_mem (K₀.add_mem (K₀.add_mem (K₀.smul_mem _ hf₁_K) (K₀.smul_mem _ hf₂_K))
            (K₀.smul_mem _ hf₃_K))
        obtain ⟨hr0, hr1, hr2⟩ := huniqueH hK_mem
        rw [hr0, hr1, hr2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hr
        have hc := Fintype.linearIndependent_iff.mp hli_D₁ ![r 5, -r 4, r 3]
          (by simpa [Fin.sum_univ_three, add_assoc] using (show r 5 • ⁅X₁, X₂⁆ + (-r 4) • u₀ +
            r 3 • v₀ = 0 by rw [← hr]; module))
        have hr5 : r 5 = 0 := hc 0
        have hr4 : r 4 = 0 := neg_eq_zero.mp (hc 1)
        have hr3 : r 3 = 0 := hc 2
        intro i; fin_cases i <;> assumption
      exact inACLOrbitDimTwoList_of_aclSixSo3Semidirect
        (aclSixSo3SemidirectEquivOfGenerators (by omega) X₁ X₂ a₀ v₀ (-u₀) ⁅X₁, X₂⁆ hli6 rfl rfl
          (by rw [← lie_skew]) (hK₀_cent v₀ hf₁_K) (hK₀_cent (-u₀) hf₂_K)
          (hK₀_cent ⁅X₁, X₂⁆ hf₃_K))

/-! ### Part 4: Central-Factor Reduction and Main Classification Theorems -/

private theorem inACLOrbitDimTwoList_of_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] [IsLieAbelian L] : InACLOrbitDimTwoList L := by
  have hpos : 0 < Module.finrank ℝ L := Module.finrank_pos
  let d : ℕ := Module.finrank ℝ L - 1
  have hdim : Module.finrank ℝ L = d + 1 := by omega
  let A0 : Matrix (Fin d) (Fin d) ℝ := 0
  have hab0 : IsLieAbelian (CodimOneAbelianMD A0) := ⟨fun _ _ ↦ by ext <;> simp [A0]⟩
  let eLin : L ≃ₗ[ℝ] CodimOneAbelianMD A0 :=
    (Module.finBasisOfFinrankEq ℝ L hdim).equiv
      (Module.finBasisOfFinrankEq ℝ (CodimOneAbelianMD A0) (finrank_codimOneAbelianMD A0))
      (Equiv.refl (Fin (d + 1)))
  exact inACLOrbitDimTwoList_of_codimOneAbelianMD
    { eLin with
      map_lie' := fun {x y} ↦ by
        change eLin ⁅x, y⁆ = ⁅eLin x, eLin y⁆
        rw [trivial_lie_zero L L x y, map_zero, trivial_lie_zero (CodimOneAbelianMD A0) _] }

/-- Every nontrivial finite-dimensional solvable real Lie algebra whose coadjoint orbits all have
dimension at most `2` belongs to `InACLOrbitDimTwoList` up to a direct central factor. -/
theorem inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L] [Nontrivial L]
    (horb : ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F ≤ 2) :
    InACLOrbitDimTwoList L := by
  by_cases hab : IsLieAbelian L
  · exact inACLOrbitDimTwoList_of_isLieAbelian
  · set C : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
    set D : Submodule ℝ L := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
    let CD : Submodule ℝ C := D.comap C.subtype
    obtain ⟨Z₀', hZ₀'⟩ := Submodule.exists_isCompl CD
    let Z₀ : Submodule ℝ L := Z₀'.map C.subtype
    have hZ₀_le_C : Z₀ ≤ C := fun _ hx ↦ by
      rcases Submodule.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
    have hdisj_DZ : Disjoint D Z₀ := Submodule.disjoint_def.mpr fun _ hxD hxZ ↦ by
      rcases Submodule.mem_map.mp hxZ with ⟨u, huZ, rfl⟩
      exact congrArg Subtype.val (hZ₀'.disjoint.le_bot ⟨hxD, huZ⟩)
    have hC_le : C ≤ D ⊔ Z₀ := fun x hxC ↦ by
      have htop : (⟨x, hxC⟩ : C) ∈ CD ⊔ Z₀' := by rw [hZ₀'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨u, huCD, v, hvZ, huv⟩
      have hx_eq : x = u.1 + v.1 := (congrArg Subtype.val huv).symm
      rw [hx_eq]; exact Submodule.add_mem_sup huCD (Submodule.mem_map_of_mem hvZ)
    let QZ : Submodule ℝ (L ⧸ D) := Z₀.map D.mkQ
    obtain ⟨QH, hQH⟩ := Submodule.exists_isCompl QZ
    let H_sub : Submodule ℝ L := QH.comap D.mkQ
    have hD_le_H : D ≤ H_sub := fun x hxD ↦ by
      change Submodule.Quotient.mk x ∈ QH
      rw [(Submodule.Quotient.mk_eq_zero D).mpr hxD]; exact QH.zero_mem
    have hcompl : IsCompl H_sub Z₀ := by
      refine ⟨Submodule.disjoint_def.mpr fun x hxH hxZ ↦ ?_,
        codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
      · have hq0 : D.mkQ x = 0 := hQH.disjoint.le_bot ⟨Submodule.mem_map_of_mem hxZ, hxH⟩
        exact hdisj_DZ.le_bot ⟨(Submodule.Quotient.mk_eq_zero D).mp hq0, hxZ⟩
      · have hq : D.mkQ x ∈ QZ ⊔ QH := by rw [hQH.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hq with ⟨qz, hqz, qh, hqh, hqeq⟩
        obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective D qh
        rcases Submodule.mem_map.mp hqz with ⟨z, hz, rfl⟩
        have hd : x - h - z ∈ D := by
          rw [← Submodule.Quotient.mk_eq_zero D]
          change D.mkQ (x - h - z) = 0
          have hq' : D.mkQ z + D.mkQ h = D.mkQ x := hqeq
          rw [map_sub, map_sub, ← hq']; abel
        rw [show x = (h + (x - h - z)) + z by abel]
        exact Submodule.add_mem_sup (H_sub.add_mem hqh (hD_le_H hd)) hz
    let Z_id : LieIdeal ℝ L :=
      { Z₀ with
        lie_mem := fun {x z} hz ↦ by
          rw [(LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C hz) x]; exact Z₀.zero_mem }
    let H_id : LieIdeal ℝ L :=
      { H_sub with
        lie_mem := fun {_ _} _ ↦ hD_le_H (LieSubmodule.lie_mem_lie trivial trivial) }
    let e : (H_id × Z_id) ≃ₗ⁅ℝ⁆ L := lieEquivProdOfIsCompl hcompl
    have habZ : IsLieAbelian Z_id :=
      ⟨fun z₁ z₂ ↦ Subtype.ext ((LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C z₂.2) z₁.1)⟩
    have hsolvP : LieAlgebra.IsSolvable (H_id × Z_id) :=
      (LieAlgebra.solvable_iff_equiv_solvable e).mpr inferInstance
    have hsolvH : LieAlgebra.IsSolvable H_id :=
      Function.Surjective.lieAlgebra_isSolvable (f := LieHom.fst ℝ H_id Z_id) LieHom.fst_surjective
    have hnotabH : ¬ IsLieAbelian H_id := fun habH ↦ hab <| ⟨fun x y ↦ by
      have habP : IsLieAbelian (H_id × Z_id) :=
        ⟨fun u v ↦ Prod.ext (trivial_lie_zero H_id H_id u.1 v.1)
          (trivial_lie_zero Z_id Z_id u.2 v.2)⟩
      calc ⁅x, y⁆ = e ⁅e.symm x, e.symm y⁆ := by
            rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
        _ = 0 := by rw [trivial_lie_zero (H_id × Z_id) _, map_zero]⟩
    have horbH (F : Module.Dual ℝ H_id) : coadjointOrbitDim H_id F ≤ 2 := by
      let G : Module.Dual ℝ L := (F.coprod (0 : Module.Dual ℝ Z_id)).comp (e.symm : L →ₗ[ℝ] _)
      have h1 : coadjointOrbitDim L G = coadjointOrbitDim (H_id × Z_id) (F.coprod 0) :=
        coadjointOrbitDim_comp_lieEquiv e.symm (F.coprod 0)
      rw [coadjointOrbitDim_coprod_of_isLieAbelian] at h1
      exact h1 ▸ horb G
    have hcentH : (LieAlgebra.center ℝ H_id).toSubmodule ≤
        (LieAlgebra.derivedSeries ℝ H_id 1).toSubmodule := by
      intro h hh
      have hhC : h.1 ∈ C := (LieModule.mem_maxTrivSubmodule ..).mpr fun y ↦ by
        have hy : y ∈ H_sub ⊔ Z₀ := by rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨h', hh', z, hz, rfl⟩
        have h1 : ⁅h', h.1⁆ = 0 :=
          congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ..).mp hh ⟨h', hh'⟩)
        have h2 : ⁅z, h.1⁆ = 0 := by
          rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C hz) h.1, neg_zero]
        rw [add_lie, h1, h2, add_zero]
      rcases Submodule.mem_sup.mp (hC_le hhC) with ⟨d, hd, z, hz, hdz⟩
      have hz0 : z = 0 := hcompl.disjoint.le_bot ⟨by
        rw [show z = h.1 - d by rw [← hdz]; abel]; exact H_sub.sub_mem h.2 (hD_le_H hd), hz⟩
      have hhD : h.1 ∈ LieAlgebra.derivedSeries ℝ L 1 := by
        rw [← hdz, hz0, add_zero]; exact hd
      let eSub := Submodule.prodEquivOfIsCompl H_sub Z₀ hcompl
      let pLin : L →ₗ[ℝ] H_id := (LinearMap.fst ℝ H_sub Z₀).comp eSub.symm.toLinearMap
      have hp_val (u : H_id) : pLin u.1 = u := by
        have hs : eSub.symm u.1 = (u, 0) := eSub.symm_apply_eq.mpr (by simp [eSub])
        simp [pLin, hs]
      let πH : L →ₗ⁅ℝ⁆ H_id :=
        { pLin with
          map_lie' := fun {x y} ↦ by
            set px := eSub.symm x; set py := eSub.symm y
            have hx : x = px.1.1 + px.2.1 := by
              simpa [eSub, px] using (eSub.apply_symm_apply x).symm
            have hy : y = py.1.1 + py.2.1 := by
              simpa [eSub, py] using (eSub.apply_symm_apply y).symm
            have hbr : ⁅x, y⁆ =
                (⁅(⟨px.1.1, px.1.2⟩ : H_id), (⟨py.1.1, py.1.2⟩ : H_id)⁆ : H_id).1 := by
              rw [hx, hy, add_lie, lie_add, lie_add,
                (LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C py.2.2) px.1.1,
                (LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C py.2.2) px.2.1,
                show ⁅px.2.1, py.1.1⁆ = 0 by
                  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ..).mp (hZ₀_le_C px.2.2),
                    neg_zero], add_zero, add_zero, add_zero]; rfl
            change pLin ⁅x, y⁆ = ⁅pLin x, pLin y⁆
            rw [hbr, hp_val]; rfl }
      have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) 1 (fun u ↦ ⟨u.1, hp_val u⟩ :
        Function.Surjective πH)
      have hmem : πH h.1 ∈ (LieAlgebra.derivedSeries ℝ L 1).map πH := LieIdeal.mem_map hhD
      have hπh : πH h.1 = h := hp_val h
      rw [hmap, hπh] at hmem; exact hmem
    have hH_acl : InACLOrbitDimTwoList H_id := inACLOrbitDimTwoList_stem hnotabH horbH hcentH
    let eZ : Z_id ≃ₗ⁅ℝ⁆ AbelianLie (Module.finrank ℝ Z_id) := abelianLieEquivOfIsLieAbelian rfl
    let eL : L ≃ₗ⁅ℝ⁆ H_id × AbelianLie (Module.finrank ℝ Z_id) :=
      e.symm.trans (prodLieEquivCongr (LieEquiv.refl (R := ℝ)) eZ)
    exact inACLOrbitDimTwoList_of_lieEquiv eL (inACLOrbitDimTwoList_prod_abelian hH_acl _)

/-- Bidirectional Arnal--Cahen--Ludwig characterization for nontrivial finite-dimensional solvable
real Lie algebras: membership in `InACLOrbitDimTwoList` is equivalent to every coadjoint orbit
having dimension at most `2`. -/
theorem inACLOrbitDimTwoList_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSolvable L] [Nontrivial L] :
    InACLOrbitDimTwoList L ↔ ∀ F : Module.Dual ℝ L, coadjointOrbitDim L F ≤ 2 := by
  refine ⟨fun h F ↦ ?_, inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two⟩
  rcases (coadjointOrbitDim_le_two_of_inACLOrbitDimTwoList h).2.2 F with h0 | h2 <;> omega

section LieGroup
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- For any finite-dimensional smooth real Lie group `G` whose tangent Lie algebra is solvable and
nontrivial, if every coadjoint orbit has dimension at most `2`, then `GroupLieAlgebra I G` belongs
to `InACLOrbitDimTwoList`. -/
theorem inACLOrbitDimTwoList_groupLieAlgebra_of_coadjointOrbitDim_le_two
    [LieAlgebra.IsSolvable (GroupLieAlgebra I G)] [Nontrivial (GroupLieAlgebra I G)]
    (horb : ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
      coadjointOrbitDim (GroupLieAlgebra I G) F ≤ 2) :
    InACLOrbitDimTwoList (GroupLieAlgebra I G) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two horb

/-- Bidirectional Arnal--Cahen--Ludwig characterization on the tangent Lie algebra
`GroupLieAlgebra I G` of a finite-dimensional smooth real Lie group `G`. -/
theorem inACLOrbitDimTwoList_groupLieAlgebra_iff
    [LieAlgebra.IsSolvable (GroupLieAlgebra I G)] [Nontrivial (GroupLieAlgebra I G)] :
    InACLOrbitDimTwoList (GroupLieAlgebra I G) ↔
      ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
        coadjointOrbitDim (GroupLieAlgebra I G) F ≤ 2 := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact inACLOrbitDimTwoList_iff

end LieGroup

end Papers.arxiv_1504_04431
