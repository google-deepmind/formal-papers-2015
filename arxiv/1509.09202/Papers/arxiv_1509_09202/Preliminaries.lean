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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_1509_09202.Defs
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Amenable.Sequence
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Group.Foelner.Int

/-!
# Preliminaries on Amenable Groups, Quasi-Tilings, Mean Ergodicity, and Residual Finiteness

Formalization of Sections 2.1 and 2.2 of Xiankun Ren (`arXiv:1509.09202v2`): Følner-sequence
characterizations of countable discrete amenability, Ornstein–Weiss $\varepsilon$-quasi-tiling, the
$L^1(\mu)$ Mean Ergodic Theorem, and left Følner sequences of right-coset fundamental domains.

## Main declarations

- `Papers.arxiv_1509_09202.hasFoelnerSets_iff_exists_isLeftFolnerSeq`,
  `Papers.arxiv_1509_09202.amenable_iff_exists_isLeftFolnerSeq`
- `Papers.arxiv_1509_09202.exists_epsQuasiTiles_of_monotone_isLeftFolnerSeq`,
  `Papers.arxiv_1509_09202.exists_epsQuasiTiles_of_isLeftFolnerSeq`,
  `Papers.arxiv_1509_09202.not_pairwise_disjoint_cores_of_literal_nondisjoint_quasiTile`
- `Papers.arxiv_1509_09202.mean_ergodic_L1_of_isFiniteMeasure`,
  `Papers.arxiv_1509_09202.mean_ergodic_L1_of_ergodicSMul`,
  `Papers.arxiv_1509_09202.not_exists_invariant_L1_limit_int_count`,
  `Papers.arxiv_1509_09202.not_tendsto_L1_integral_zmod_two_count`
- `Papers.arxiv_1509_09202.exists_tendstoTrivialNormalSeq`,
  `Papers.arxiv_1509_09202.residuallyFinite_of_tendstoTrivialNormalSeq`,
  `Papers.arxiv_1509_09202.exists_folnerSeq_isRightCosetFundamentalDomain_of_hasFoelnerSets`,
  `Papers.arxiv_1509_09202.exists_folnerSeq_isRightCosetFundamentalDomain`,
  `Papers.arxiv_1509_09202.exists_tendstoTrivialNormalSeq_and_folnerSeq`

## Source correspondence

Section 2.1 (Proposition 2.1, Proposition 2.2, Lemma 2.3) and Section 2.2 (Proposition 2.4).

## Formalization notes

- Condition (2) of $\varepsilon$-quasi-tiling is normalized to pairwise disjointness
  (`not_pairwise_disjoint_cores_of_literal_nondisjoint_quasiTile`).
- In Lemma 2.3, `[IsFiniteMeasure μ]` and `[IsProbabilityMeasure μ]` are justified by
  `not_exists_invariant_L1_limit_int_count` and `not_tendsto_L1_integral_zmod_two_count`.
- See `README.md` (`## Formalization Notes`) for full details.
-/

@[expose] public section

namespace Papers.arxiv_1509_09202

open Filter Finset Function MeasureTheory
open scoped ENNReal NNReal Pointwise symmDiff Topology InnerProductSpace

/-! ### 1. Amenability and left Følner sequences -/

section AmenableFolner

/-- A countable group satisfies `TauCeti.HasFoelnerSets` iff it admits a `IsLeftFolnerSeq`. -/
theorem hasFoelnerSets_iff_exists_isLeftFolnerSeq {G : Type*} [Group G] [Countable G] :
    TauCeti.HasFoelnerSets G ↔ ∃ F : ℕ → Finset G, IsLeftFolnerSeq F := by
  classical
  rw [TauCeti.hasFoelnerSets_iff_exists_seq]
  refine exists_congr fun F ↦ ?_
  rw [isLeftFolnerSeq_iff_pointwise]
  refine and_congr_right' (forall_congr' fun g ↦ Filter.tendsto_congr fun n ↦ ?_)
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

/-- A countable discrete topological group is amenable iff it admits a `IsLeftFolnerSeq`. -/
theorem amenable_iff_exists_isLeftFolnerSeq {G : Type*} [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    TauCeti.Amenable G ↔ ∃ F : ℕ → Finset G, IsLeftFolnerSeq F :=
  TauCeti.amenable_iff_hasFoelnerSets.trans hasFoelnerSets_iff_exists_isLeftFolnerSeq

end AmenableFolner

/-! ### 2. Ornstein–Weiss quasi-tiling -/

section QuasiTiling

private lemma card_mul_singleton {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (c : G) :
    #(S * {c}) = #S := by
  rw [show S * {c} = S.map ⟨fun s ↦ s * c, mul_left_injective c⟩ by ext x; simp [Finset.mem_mul],
    Finset.card_map]

private lemma card_smul_symmDiff_eq_two_mul {G : Type*} [Group G] [DecidableEq G]
    (g : G) (F : Finset G) : #((g • F) ∆ F) = 2 * #((g • F) \ F) := by
  have hc : #(g • F) = #F := Finset.card_smul_finset g F
  have h1 := Finset.card_sdiff_add_card_inter (g • F) F
  have h2 : #(F \ (g • F)) + #((g • F) ∩ F) = #F := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have h3 : #((g • F) ∆ F) = #((g • F) \ F) + #(F \ (g • F)) :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

private lemma mul_eq_biUnion_singleton {G : Type*} [Group G] [DecidableEq G] (S C : Finset G) :
    S * C = C.biUnion (fun c ↦ S * {c}) := by
  ext x; simp only [Finset.mem_mul, Finset.mem_biUnion, Finset.mem_singleton]
  exact ⟨fun ⟨s, hs, c, hc, hsc⟩ ↦ ⟨c, hc, s, hs, c, rfl, hsc⟩,
    fun ⟨c, hc, s, hs, _, rfl, hsc⟩ ↦ ⟨s, hs, c, hc, hsc⟩⟩

private lemma isLeftFolnerSeq_shift_one_mem {G : Type*} [Group G] [DecidableEq G]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) (s₀ : ℕ → G) (hs₀ : ∀ m, s₀ m ∈ F m) :
    IsLeftFolnerSeq (fun m ↦ F m * {(s₀ m)⁻¹}) ∧ ∀ m, 1 ∈ F m * {(s₀ m)⁻¹} := by
  have h1 : ∀ m, 1 ∈ F m * {(s₀ m)⁻¹} := fun m ↦ by
    simpa using Finset.mul_mem_mul (hs₀ m) (Finset.mem_singleton_self (s₀ m)⁻¹)
  refine ⟨isLeftFolnerSeq_iff_pointwise.mpr ⟨fun m ↦ ⟨1, h1 m⟩, fun g ↦ ?_⟩, h1⟩
  refine ((isLeftFolnerSeq_iff_pointwise.mp hF).2 g).congr fun m ↦ ?_
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset,
    ← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset,
    card_mul_singleton (F m) (s₀ m)⁻¹]
  have hf1 : F m * {(s₀ m)⁻¹} = (F m).image (· * (s₀ m)⁻¹) := by
    ext y; simp only [Finset.mem_mul, Finset.mem_singleton, Finset.mem_image]
    exact ⟨fun ⟨a, ha, _, rfl, hy⟩ ↦ ⟨a, ha, hy⟩, fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, _, rfl, hy⟩⟩
  have hf2 : g • (F m * {(s₀ m)⁻¹}) = (g • F m).image (· * (s₀ m)⁻¹) := by
    ext y; simp only [hf1, Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨g * a, ⟨a, ha, rfl⟩, by rw [← hy]; group⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a * (s₀ m)⁻¹, ⟨a, ha, rfl⟩, by rw [← hy]; group⟩⟩
  rw [hf2, hf1, ← Finset.image_symmDiff _ _ (mul_left_injective (s₀ m)⁻¹),
    Finset.card_image_of_injective _ (mul_left_injective (s₀ m)⁻¹)]

private lemma exists_greedy_single_scale {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (h1S : 1 ∈ S) {ε : ℝ} (hε1 : ε < 1) (R : Finset G) :
    ∃ (C : Finset G) (B : G → Finset G),
      (∀ c ∈ C, S * {c} ⊆ R) ∧ (∀ c ∈ C, B c ⊆ S * {c}) ∧
      (∀ c ∈ C, (1 - ε) * #S < #(B c)) ∧ (C : Set G).PairwiseDisjoint B ∧
      C.biUnion B = S * C ∧ ∀ x ∈ R, S * {x} ⊆ R → ε * #S ≤ (#((S * {x}) ∩ (S * C)) : ℝ) := by
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1S⟩)
  suffices ∀ (fuel : ℕ) (C₀ : Finset G) (B₀ : G → Finset G),
      #R - #(S * C₀) ≤ fuel → (∀ c ∈ C₀, S * {c} ⊆ R) → (∀ c ∈ C₀, B₀ c ⊆ S * {c}) →
      (∀ c ∈ C₀, (1 - ε) * #S < #(B₀ c)) → (C₀ : Set G).PairwiseDisjoint B₀ →
      C₀.biUnion B₀ = S * C₀ →
      ∃ (C : Finset G) (B : G → Finset G),
        (∀ c ∈ C, S * {c} ⊆ R) ∧ (∀ c ∈ C, B c ⊆ S * {c}) ∧
        (∀ c ∈ C, (1 - ε) * #S < #(B c)) ∧ (C : Set G).PairwiseDisjoint B ∧
        C.biUnion B = S * C ∧ ∀ x ∈ R, S * {x} ⊆ R → ε * #S ≤ (#((S * {x}) ∩ (S * C)) : ℝ) from
    this #R ∅ (fun _ ↦ ∅) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro C₀ B₀ hfuel hCR hBS hBcard hBdisj hUeq
    by_cases htest : ∃ x ∈ R, S * {x} ⊆ R ∧ (#((S * {x}) ∩ (S * C₀)) : ℝ) < ε * #S
    · obtain ⟨c₀, _, hc₀R, hc₀lt⟩ := htest
      let D₀ : Finset G := (S * {c₀}) \ (S * C₀)
      have hsp : (#D₀ : ℝ) + #((S * {c₀}) ∩ (S * C₀)) = #S := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter _ _).trans (card_mul_singleton S c₀)
      have hD₀_pos : 0 < #D₀ := by exact_mod_cast (by nlinarith : (0 : ℝ) < #D₀)
      have hU_sub : S * C₀ ⊆ R := by rw [mul_eq_biUnion_singleton]; exact biUnion_subset.mpr hCR
      have hle : #(S * C₀) + #D₀ ≤ #R := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        exact Finset.card_le_card (Finset.union_subset hU_sub (Finset.sdiff_subset.trans hc₀R))
      omega
    · push Not at htest; exact ⟨C₀, B₀, hCR, hBS, hBcard, hBdisj, hUeq, htest⟩
  | succ fuel ih =>
    intro C₀ B₀ hfuel hCR hBS hBcard hBdisj hUeq
    by_cases htest : ∃ x ∈ R, S * {x} ⊆ R ∧ (#((S * {x}) ∩ (S * C₀)) : ℝ) < ε * #S
    · obtain ⟨c₀, _, hc₀R, hc₀lt⟩ := htest
      have hc₀_notMem : c₀ ∉ C₀ := fun hc₀C ↦ by
        rw [Finset.inter_eq_left.mpr (Finset.mul_subset_mul_left
          (Finset.singleton_subset_iff.mpr hc₀C)), card_mul_singleton] at hc₀lt; nlinarith
      let D₀ : Finset G := (S * {c₀}) \ (S * C₀)
      have hsp : (#D₀ : ℝ) + #((S * {c₀}) ∩ (S * C₀)) = #S := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter _ _).trans (card_mul_singleton S c₀)
      have hD₀_pos : 0 < #D₀ := by exact_mod_cast (by nlinarith : (0 : ℝ) < #D₀)
      let C₁ : Finset G := insert c₀ C₀
      let B₁ : G → Finset G := Function.update B₀ c₀ D₀
      have hmul_C₁ : S * C₁ = (S * C₀) ∪ D₀ := by
        rw [mul_eq_biUnion_singleton S C₁, Finset.biUnion_insert, Finset.union_comm,
          ← mul_eq_biUnion_singleton, Finset.union_sdiff_self_eq_union]
      have hU_sub : S * C₀ ⊆ R := by rw [mul_eq_biUnion_singleton]; exact biUnion_subset.mpr hCR
      have hcard_C₁ : #(S * C₁) = #(S * C₀) + #D₀ := by
        rw [hmul_C₁, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
      have hle_R : #(S * C₁) ≤ #R := Finset.card_le_card <| by
        rw [hmul_C₁]; exact Finset.union_subset hU_sub (Finset.sdiff_subset.trans hc₀R)
      refine ih C₁ B₁ (by omega)
        (fun c hc ↦ (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ hc₀R) (hCR c))
        (fun c hc ↦ (Finset.mem_insert.mp hc).elim
          (fun h ↦ by
            subst h; rw [show B₁ c = D₀ from Function.update_self c D₀ B₀]; exact sdiff_subset)
          (fun hcC ↦ by
            rw [show B₁ c = B₀ c from Function.update_of_ne (fun h : c = c₀ ↦ hc₀_notMem (h ▸ hcC))
              D₀ B₀]; exact hBS c hcC))
        (fun c hc ↦ (Finset.mem_insert.mp hc).elim
          (fun h ↦ by subst h; rw [show B₁ c = D₀ from Function.update_self c D₀ B₀]; linarith)
          (fun hcC ↦ by
            rw [show B₁ c = B₀ c from Function.update_of_ne (fun h : c = c₀ ↦ hc₀_notMem (h ▸ hcC))
              D₀ B₀]; exact hBcard c hcC)) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ hne; change Disjoint (B₁ c₁) (B₁ c₂)
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁C <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | hc₂C
        · exact absurd rfl hne
        · dsimp only [B₁]; rw [Function.update_self, Function.update_of_ne hne.symm]
          exact disjoint_sdiff_self_right.symm.mono_right
            ((Finset.subset_biUnion_of_mem B₀ hc₂C).trans hUeq.le)
        · dsimp only [B₁]; rw [Function.update_of_ne hne, Function.update_self]
          exact disjoint_sdiff_self_right.mono_left
            ((Finset.subset_biUnion_of_mem B₀ hc₁C).trans hUeq.le)
        · dsimp only [B₁]
          rw [Function.update_of_ne (fun h : c₁ = c₀ ↦ hc₀_notMem (h ▸ hc₁C)),
            Function.update_of_ne (fun h : c₂ = c₀ ↦ hc₀_notMem (h ▸ hc₂C))]
          exact hBdisj hc₁C hc₂C hne
      · rw [Finset.biUnion_insert, show B₁ c₀ = D₀ from Function.update_self c₀ D₀ B₀,
          show C₀.biUnion B₁ = S * C₀ from hUeq ▸ Finset.biUnion_congr rfl fun c hc ↦
            Function.update_of_ne (fun h : c = c₀ ↦ hc₀_notMem (h ▸ hc)) D₀ B₀,
          hmul_C₁, Finset.union_comm]
    · push Not at htest; exact ⟨C₀, B₀, hCR, hBS, hBcard, hBdisj, hUeq, htest⟩

private lemma card_sdiff_le_of_single_scale {G : Type*} [Group G] [DecidableEq G]
    {S R C : Finset G} (h1S : 1 ∈ S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hCR : ∀ c ∈ C, S * {c} ⊆ R)
    (hmax : ∀ x ∈ R, S * {x} ⊆ R → ε * #S ≤ (#((S * {x}) ∩ (S * C)) : ℝ)) :
    (#(R \ (S * C)) : ℝ) ≤ (1 - ε) * #R + #(R.filter fun x ↦ ¬ S * {x} ⊆ R) := by
  classical
  let R_int : Finset G := R.filter fun x ↦ S * {x} ⊆ R
  let R_bdy : Finset G := R.filter fun x ↦ ¬ S * {x} ⊆ R
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1S⟩)
  have hsum_low : ε * #S * (#R_int : ℝ) ≤ ∑ x ∈ R_int, (#((S * {x}) ∩ (S * C)) : ℝ) := by
    calc ε * #S * (#R_int : ℝ)
        = ∑ _ ∈ R_int, (ε * #S) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ R_int, (#((S * {x}) ∩ (S * C)) : ℝ) := Finset.sum_le_sum fun x hx ↦ by
          dsimp only [R_int] at hx; rw [Finset.mem_filter] at hx; exact hmax x hx.1 hx.2
  have hsum_up : ∑ x ∈ R_int, #((S * {x}) ∩ (S * C)) ≤ #(S * C) * #S := by
    have hci : ∀ x : G, #((S * {x}) ∩ (S * C)) = ∑ u ∈ S * C, if u ∈ S * {x} then 1 else 0 :=
      fun x ↦ by
        rw [show (S * {x}) ∩ (S * C) = (S * C).filter (· ∈ S * {x}) from
          Finset.ext fun _ ↦ by rw [Finset.mem_inter, Finset.mem_filter]; exact and_comm,
          Finset.card_filter]
    calc ∑ x ∈ R_int, #((S * {x}) ∩ (S * C))
        = ∑ u ∈ S * C, ∑ x ∈ R_int, if u ∈ S * {x} then 1 else 0 :=
          (Finset.sum_congr rfl fun x _ ↦ hci x).trans Finset.sum_comm
      _ = ∑ u ∈ S * C, #(R_int.filter fun x ↦ u ∈ S * {x}) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _u ∈ S * C, #S := Finset.sum_le_sum fun u _ ↦
          (Finset.card_le_card (t := S.image fun s ↦ s⁻¹ * u) fun x hx ↦ by
            rw [Finset.mem_filter] at hx
            obtain ⟨s, hs, z, hz, hsz⟩ := Finset.mem_mul.mp hx.2
            rw [Finset.mem_singleton.mp hz] at hsz
            exact Finset.mem_image.mpr ⟨s, hs, hsz ▸ inv_mul_cancel_left s x⟩).trans
            Finset.card_image_le
      _ = #(S * C) * #S := by rw [Finset.sum_const, smul_eq_mul]
  have hU_low : ε * (#R_int : ℝ) ≤ #(S * C) := by
    have hsumR : ∑ x ∈ R_int, (#((S * {x}) ∩ (S * C)) : ℝ) ≤ (#(S * C) : ℝ) * #S := by
      exact_mod_cast hsum_up
    nlinarith
  have hU_sub_R : S * C ⊆ R := by rw [mul_eq_biUnion_singleton]; exact Finset.biUnion_subset.mpr hCR
  have hRU : (#(R \ (S * C)) : ℝ) + #(S * C) = #R := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU_sub_R
  have hR_split : (#R_int : ℝ) + #R_bdy = #R := by
    exact_mod_cast R.card_filter_add_card_filter_not (fun x ↦ S * {x} ⊆ R)
  have hbdy_nn : (0 : ℝ) ≤ #R_bdy := Nat.cast_nonneg _
  rw [show R.filter (fun x ↦ ¬ S * {x} ⊆ R) = R_bdy by ext x; simp [R_bdy]]; nlinarith

private lemma exists_multiscale_quasiTiles_of_one_mem {G : Type*} [Group G] [DecidableEq G]
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hη : 0 ≤ η) :
    ∀ (k : ℕ) (S : Fin k → Finset G) (A : Finset G),
      (∀ i, 1 ∈ S i) →
      (∀ i : Fin k, (#(A.filter fun x ↦ ¬ S i * {x} ⊆ A) : ℝ) ≤ (η / 2) * #A) →
      (∀ j i : Fin k, j < i → (#(((S j)⁻¹ * S i) \ S i) : ℝ) ≤ (η / 4) * #(S i)) →
      ∃ (C : Fin k → Finset G) (B : Fin k → G → Finset G),
        (∀ i, S i * C i ⊆ A) ∧ (∀ i, ∀ c ∈ C i, B i c ⊆ S i * {c}) ∧
        (∀ i, ∀ c ∈ C i, (1 - ε) * #(S i) < #(B i c)) ∧
        (∀ i, (C i : Set G).PairwiseDisjoint (B i)) ∧
        (∀ i, (C i).biUnion (B i) = S i * C i) ∧
        Pairwise (fun i j ↦ Disjoint (S i * C i) (S j * C j)) ∧
        (#(A \ Finset.univ.biUnion (fun i ↦ S i * C i)) : ℝ) ≤
          (1 - ε) ^ k * #A + k * η * #A := by
  intro k
  induction k with
  | zero =>
    intro S A _ _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    intro S A h1S hA_bdy hS_nest
    obtain ⟨C', B', hC'_A, hB'_sub, hB'_card, hB'_disj, hU'_eq, hpair', hrem'⟩ :=
      ih (fun i ↦ S i.succ) A (fun i ↦ h1S i.succ) (fun i ↦ hA_bdy i.succ)
        (fun j i hji ↦ hS_nest j.succ i.succ (Fin.succ_lt_succ_iff.mpr hji))
    let W' : Finset G := Finset.univ.biUnion fun i : Fin k ↦ S i.succ * C' i
    let R₀ : Finset G := A \ W'
    obtain ⟨C₀, B₀, hC₀_R, hB₀_sub, hB₀_card, hB₀_disj, hU₀_eq, hmax₀⟩ :=
      exists_greedy_single_scale (h1S 0) (by linarith [hε1] : ε < 1) R₀
    have hsum_CS : ∑ i : Fin k, (#(C' i) : ℝ) * #(S i.succ) ≤ 2 * #A := by
      have hper : ∀ i : Fin k,
          (1 / 2 : ℝ) * ((#(C' i) : ℝ) * #(S i.succ)) ≤ #(S i.succ * C' i) := fun i ↦ by
        have hbi_eq : (#(S i.succ * C' i) : ℝ) = ∑ c ∈ C' i, (#(B' i c) : ℝ) := by
          rw [← hU'_eq i, Finset.card_biUnion (hB'_disj i), Nat.cast_sum]
        have hlow : ∑ c ∈ C' i, (1 - ε) * (#(S i.succ) : ℝ) ≤ ∑ c ∈ C' i, (#(B' i c) : ℝ) :=
          Finset.sum_le_sum fun c hc ↦ (hB'_card i c hc).le
        rw [Finset.sum_const, nsmul_eq_mul] at hlow
        nlinarith [hε1, show (0 : ℝ) ≤ (#(C' i) : ℝ) * #(S i.succ) by positivity]
      have hW'_card : (#W' : ℝ) = ∑ i : Fin k, (#(S i.succ * C' i) : ℝ) := by
        exact_mod_cast (Finset.card_biUnion fun _ _ _ _ hij ↦ hpair' hij)
      have hW'_le_A : (#W' : ℝ) ≤ #A := by
        exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hC'_A i)
      have hsum_half : (1 / 2 : ℝ) * ∑ i : Fin k, (#(C' i) : ℝ) * #(S i.succ) ≤ #W' := by
        rw [Finset.mul_sum, hW'_card]; exact Finset.sum_le_sum fun i _ ↦ hper i
      linarith
    have hbdy_W' : (#(((S 0)⁻¹ * W') \ W') : ℝ) ≤ (η / 2) * #A := by
      have hsub : ((S 0)⁻¹ * W') \ W' ⊆
          Finset.univ.biUnion fun i : Fin k ↦ (C' i).biUnion fun c ↦
            (((S 0)⁻¹ * S i.succ) \ S i.succ) * {c} := fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_mul] at hx; obtain ⟨⟨u, hu, y, hy, rfl⟩, hxnot⟩ := hx
        obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨s, hs, c, hc, rfl⟩ := Finset.mem_mul.mp hyi
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩⟩
        rw [← mul_assoc]
        exact Finset.mul_mem_mul (Finset.mem_sdiff.mpr ⟨Finset.mul_mem_mul hu hs, fun hmem ↦
          hxnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            mul_assoc u s c ▸ Finset.mul_mem_mul hmem hc⟩)⟩) (Finset.mem_singleton_self c)
      have hnat := ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      calc (#(((S 0)⁻¹ * W') \ W') : ℝ)
          ≤ ∑ i : Fin k, ∑ c ∈ C' i, (#((((S 0)⁻¹ * S i.succ) \ S i.succ) * {c}) : ℝ) := by
              exact_mod_cast hnat
        _ = ∑ i : Fin k, (#(C' i) : ℝ) * #(((S 0)⁻¹ * S i.succ) \ S i.succ) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                simp_rw [card_mul_singleton, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, (#(C' i) : ℝ) * ((η / 4) * #(S i.succ)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (hS_nest 0 i.succ (Fin.succ_pos i)) (Nat.cast_nonneg _)
        _ = (η / 4) * ∑ i : Fin k, (#(C' i) : ℝ) * #(S i.succ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (η / 2) * #A := by
              linarith [mul_le_mul_of_nonneg_left hsum_CS (by positivity : 0 ≤ η / 4)]
    have hbdy_R₀ : (#(R₀.filter fun x ↦ ¬ S 0 * {x} ⊆ R₀) : ℝ) ≤ η * #A := by
      have hsub : (R₀.filter fun x ↦ ¬ S 0 * {x} ⊆ R₀) ⊆
          (A.filter fun x ↦ ¬ S 0 * {x} ⊆ A) ∪ (((S 0)⁻¹ * W') \ W') := fun x hx ↦ by
        rw [Finset.mem_filter] at hx; obtain ⟨hxR₀, hxnot⟩ := hx
        obtain ⟨hxA, hxnotW⟩ := Finset.mem_sdiff.mp hxR₀
        by_cases hxSA : S 0 * {x} ⊆ A
        · apply Finset.mem_union_right
          have hex : ∃ y ∈ S 0 * {x}, y ∈ W' := by
            by_contra hall; push Not at hall
            exact hxnot fun y hy ↦ Finset.mem_sdiff.mpr ⟨hxSA hy, hall y hy⟩
          obtain ⟨y, hyS, hyW⟩ := hex; obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_mul.mp hyS
          rw [Finset.mem_singleton.mp hz] at hyW
          exact Finset.mem_sdiff.mpr
            ⟨by simpa [inv_mul_cancel_left] using Finset.mul_mem_mul (Finset.inv_mem_inv hs) hyW,
              hxnotW⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxSA⟩)
      have hreal : (#(R₀.filter fun x ↦ ¬ S 0 * {x} ⊆ R₀) : ℝ) ≤
          #(A.filter fun x ↦ ¬ S 0 * {x} ⊆ A) + #(((S 0)⁻¹ * W') \ W') := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith [hA_bdy 0]
    have hstep := card_sdiff_le_of_single_scale (h1S 0) hε0 (by linarith [hε1]) hC₀_R hmax₀
    have hC₀_sub_R₀ : S 0 * C₀ ⊆ R₀ := by
      rw [mul_eq_biUnion_singleton]; exact biUnion_subset.mpr hC₀_R
    let C_all : Fin (k + 1) → Finset G := Fin.cons C₀ C'
    refine ⟨C_all, Fin.cons B₀ B', Fin.cases (hC₀_sub_R₀.trans Finset.sdiff_subset) hC'_A,
      Fin.cases hB₀_sub hB'_sub, Fin.cases hB₀_card hB'_card, Fin.cases hB₀_disj hB'_disj,
      Fin.cases hU₀_eq hU'_eq, ?_, ?_⟩
    · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ ?_) fun i ↦
        Fin.cases (fun _ ↦ ?_) fun j hij ↦ ?_
      · simp only [C_all, Fin.cons_zero, Fin.cons_succ]
        exact disjoint_sdiff_self_left.mono hC₀_sub_R₀
          (Finset.subset_biUnion_of_mem (fun i : Fin k ↦ S i.succ * C' i) (Finset.mem_univ j))
      · simp only [C_all, Fin.cons_zero, Fin.cons_succ]
        exact (disjoint_sdiff_self_left.mono hC₀_sub_R₀
          (Finset.subset_biUnion_of_mem (fun i : Fin k ↦ S i.succ * C' i) (Finset.mem_univ i))).symm
      · simp only [C_all, Fin.cons_succ]; exact hpair' fun h ↦ hij (congrArg Fin.succ h)
    · rw [show (Finset.univ.biUnion fun i : Fin (k + 1) ↦ S i * C_all i) = (S 0 * C₀) ∪ W' by
          ext x; simp [C_all, W', Fin.exists_fin_succ],
        show A \ ((S 0 * C₀) ∪ W') = R₀ \ (S 0 * C₀) by
          ext x; simp only [R₀, Finset.mem_sdiff, Finset.mem_union]; tauto]
      have h1 := hstep.trans (add_le_add
        (mul_le_mul_of_nonneg_left hrem' (by linarith [hε1] : 0 ≤ 1 - ε)) hbdy_R₀)
      rw [pow_succ']; push_cast
      nlinarith [show 0 ≤ (k : ℝ) * η * #A by positivity]

private theorem epsQuasiTiles_of_one_mem_shapes {G : Type*} [Group G]
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hpow : (1 - ε) ^ k ≤ ε / 2) {S : Fin k → Finset G} (h1S : ∀ i, 1 ∈ S i)
    {A : Finset G} (hAne : A.Nonempty)
    (hA_bdy : ∀ i : Fin k,
      (Set.ncard {x ∈ (A : Set G) | ¬ ((S i : Set G) * {x}) ⊆ (A : Set G)} : ℝ) ≤
        (ε / (4 * k)) * #A)
    (hS_nest : ∀ j i : Fin k, j < i →
      (Set.ncard (((S j : Set G)⁻¹ * (S i : Set G)) \ (S i : Set G)) : ℝ) ≤
        (ε / (8 * k)) * #(S i)) :
    EpsQuasiTiles ε S A := by
  classical
  let η : ℝ := ε / (2 * k)
  have hA_bdy' : ∀ i : Fin k, (#(A.filter fun x ↦ ¬ S i * {x} ⊆ A) : ℝ) ≤ (η / 2) * #A := fun i ↦ by
    rw [← Set.ncard_coe_finset, show ((A.filter fun x ↦ ¬ S i * {x} ⊆ A : Finset G) : Set G) =
      {x ∈ (A : Set G) | ¬ ((S i : Set G) * {x}) ⊆ (A : Set G)} by
        ext x; simp [← Finset.coe_singleton, ← Finset.coe_mul]]
    exact (hA_bdy i).trans_eq (by dsimp [η]; ring)
  have hS_nest' : ∀ j i : Fin k, j < i →
      (#(((S j)⁻¹ * S i) \ S i) : ℝ) ≤ (η / 4) * #(S i) := fun j i hji ↦ by
    rw [← Set.ncard_coe_finset, show ((((S j)⁻¹ * S i) \ S i : Finset G) : Set G) =
      (((S j : Set G)⁻¹ * (S i : Set G)) \ (S i : Set G)) by
        simp [Finset.coe_sdiff, Finset.coe_mul, Finset.coe_inv]]
    exact (hS_nest j i hji).trans_eq (by dsimp [η]; ring)
  obtain ⟨C, B, hCA, hBsub, hBcard, hBdisj, _, hpair, hrem⟩ :=
    exists_multiscale_quasiTiles_of_one_mem hε0 hε1 (by positivity) k S A h1S hA_bdy' hS_nest'
  rw [epsQuasiTiles_iff]
  refine ⟨C, fun i ↦ by simpa [Finset.coe_mul] using Finset.coe_subset.mpr (hCA i),
    fun i ↦ ⟨fun c ↦ B i c.1, fun c₁ c₂ hne ↦ hBdisj i c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hne),
      fun c ↦ by simpa [Finset.coe_mul] using Finset.coe_subset.mpr (hBsub i c.1 c.2),
      fun c ↦ hBcard i c.1 c.2⟩,
    fun i j hij ↦ by
      dsimp only; rw [← Finset.coe_mul, ← Finset.coe_mul, Finset.disjoint_coe]; exact hpair hij,
    ?_⟩
  let W : Finset G := Finset.univ.biUnion fun i ↦ S i * C i
  have hW_sub_A : W ⊆ A := Finset.biUnion_subset.mpr fun i _ ↦ hCA i
  rw [show ((A : Set G) ∩ ⋃ i, ((S i : Set G) * (C i : Set G))) = (W : Set G) by
    rw [show (⋃ i, ((S i : Set G) * (C i : Set G))) = (W : Set G) by
      ext x; simp [W, ← Finset.coe_mul],
      Set.inter_eq_right.mpr (Finset.coe_subset.mpr hW_sub_A)], Set.ncard_coe_finset]
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hAne.card_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hrem_ε : (#(A \ W) : ℝ) ≤ ε * #A :=
    hrem.trans ((add_le_add (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) le_rfl).trans_eq
      (by dsimp [η]; field_simp [hk_ne]; ring))
  have hsplit : (#(A \ W) : ℝ) + #W = #A := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hW_sub_A
  rw [le_div_iff₀ hA_pos]; linarith

private lemma exists_folner_indices {G : Type*} [Group G]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) (S₀ : Finset G) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ k : ℕ, ∃ n : Fin k → ℕ, StrictMono n ∧ (∀ i : Fin k, N < n i) ∧
      (∀ i : Fin k,
        (Set.ncard (((S₀ : Set G) * (F (n i) : Set G)) \ (F (n i) : Set G)) : ℝ) ≤
          δ * #(F (n i))) ∧
      ∀ j i : Fin k, j < i →
        (Set.ncard (((F (n j) : Set G)⁻¹ * (F (n i) : Set G)) \ (F (n i) : Set G)) : ℝ) ≤
          δ * #(F (n i)) := by
  classical
  obtain ⟨hF_ne, hF_lim⟩ := isLeftFolnerSeq_iff.mp hF
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨n₀, hn₀_mono, hn₀_gt, hn₀_S₀, hn₀_bdy⟩ := ih
    let K : Finset G := insert 1 S₀ ∪ Finset.univ.biUnion fun j : Fin k ↦ (F (n₀ j))⁻¹
    have hKne : K.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_insert_self 1 S₀)⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hF_lim K hKne).eventually (gt_mem_nhds hδ))
    let m_last : ℕ := max M (max N (Finset.univ.sup n₀) + 1)
    have hsub_K : ∀ L : Finset G, L ⊆ K →
        (Set.ncard (((L : Set G) * (F m_last : Set G)) \ (F m_last : Set G)) : ℝ) ≤
          δ * #(F m_last) := fun L hLK ↦ by
      have hsub : (((L : Set G) * (F m_last : Set G)) \ (F m_last : Set G)) ⊆
          symmDiff (F m_last : Set G) ((K : Set G) * (F m_last : Set G)) := fun x ⟨hxm, hxn⟩ ↦ by
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hxm
        exact Set.mem_symmDiff.mpr (Or.inr ⟨Set.mul_mem_mul (Finset.coe_subset.mpr hLK hu) hv, hxn⟩)
      have hncard := Set.ncard_le_ncard hsub
        ((F m_last).finite_toSet.symmDiff (K.finite_toSet.mul (F m_last).finite_toSet))
      have hpos : (0 : ℝ) < #(F m_last) := Nat.cast_pos.mpr (hF_ne m_last).card_pos
      exact le_trans (by exact_mod_cast hncard)
        ((div_lt_iff₀ hpos).mp (hM m_last (le_max_left _ _))).le
    refine ⟨Fin.snoc n₀ m_last, fun a b hab ↦ ?_,
      fun i ↦ Fin.lastCases (by
        rw [Fin.snoc_last]; exact lt_of_le_of_lt (le_max_left N _)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
        (fun j ↦ by simpa using hn₀_gt j) i,
      fun i ↦ Fin.lastCases (by
        rw [Fin.snoc_last]; exact hsub_K S₀ ((Finset.subset_insert 1 S₀).trans subset_union_left))
        (fun j ↦ by simpa using hn₀_S₀ j) i,
      fun j i hji ↦ Fin.lastCases (fun hj_lt ↦ ?_) (fun i' hji' ↦ ?_) i hji⟩
    · refine Fin.lastCases (fun ha_lt ↦ ?_) (fun b' hab' ↦ ?_) b hab
      · let a' : Fin k := ⟨a.1, ha_lt⟩
        rw [show a = a'.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ a')).trans (le_max_right N _))
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      · rw [show a = (⟨a.1, lt_trans hab' b'.2⟩ : Fin k).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hn₀_mono hab'
    · let j' : Fin k := ⟨j.1, hj_lt⟩
      rw [show j = j'.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.coe_inv]
      exact hsub_K (F (n₀ j'))⁻¹
        ((Finset.subset_biUnion_of_mem (fun t : Fin k ↦ (F (n₀ t))⁻¹) (Finset.mem_univ j')).trans
          Finset.subset_union_right)
    · rw [show j = (⟨j.1, lt_trans hji' i'.2⟩ : Fin k).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hn₀_bdy ⟨j.1, lt_trans hji' i'.2⟩ i' hji'

private lemma eventually_small_shape_boundary {G : Type*} [Group G]
    {F' : ℕ → Finset G} (hF' : IsLeftFolnerSeq F') {k : ℕ} (S : Fin k → Finset G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ i : Fin k,
      (Set.ncard {x ∈ (F' m : Set G) | ¬ ((S i : Set G) * {x}) ⊆ (F' m : Set G)} : ℝ) ≤
        δ * #(F' m) := by
  classical
  obtain ⟨hF'_ne, hF'_pt⟩ := isLeftFolnerSeq_iff_pointwise.mp hF'
  let M_set : Finset G := Finset.univ.biUnion fun i : Fin k ↦ (S i)⁻¹
  filter_upwards [(eventually_all_finset M_set).mpr fun g _ ↦
    (hF'_pt g).eventually (gt_mem_nhds (div_pos hδ (by positivity : (0 : ℝ) < #M_set + 1)))]
    with m hm i
  let A := F' m
  let B_bad : Finset G := A.filter fun x ↦ ¬ S i * {x} ⊆ A
  have hsub : B_bad ⊆ M_set.biUnion fun g ↦ (g • A) ∆ A := fun x hx ↦ by
    rw [Finset.mem_filter] at hx; obtain ⟨hxA, hxnot⟩ := hx
    have hex : ∃ s ∈ S i, s * x ∉ A := by
      by_contra hall; push Not at hall
      exact hxnot fun y hy ↦ by
        obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_mul.mp hy
        rw [Finset.mem_singleton.mp hz]; exact hall s hs
    obtain ⟨s, hs, hsx⟩ := hex
    refine Finset.mem_biUnion.mpr
      ⟨s⁻¹, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.inv_mem_inv hs⟩, ?_⟩
    refine Finset.mem_symmDiff.mpr (Or.inr ⟨hxA, fun hsmul ↦ ?_⟩)
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_smul_finset.mp hsmul
    rw [smul_eq_mul] at ha_eq
    exact hsx ((by rw [← ha_eq, mul_inv_cancel_left] : s * x = a) ▸ ha)
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (hF'_ne m).card_pos
  rw [← show (B_bad : Set G) = {x ∈ (A : Set G) | ¬ ((S i : Set G) * {x}) ⊆ (A : Set G)} by
    ext x; simp [B_bad, ← Finset.coe_singleton, ← Finset.coe_mul], Set.ncard_coe_finset]
  calc (#B_bad : ℝ)
      ≤ ∑ g ∈ M_set, (#((g • A) ∆ A) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ M_set, (δ / (#M_set + 1)) * #A := Finset.sum_le_sum fun g hg ↦ by
          have h := (div_lt_iff₀ hA_pos).mp (hm g hg)
          rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset] at h
          exact h.le
    _ = ((#M_set : ℝ) / (#M_set + 1)) * (δ * #A) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ δ * #A := by
          simpa using mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity : (0 : ℝ) < #M_set + 1)).mpr (by linarith)) (by positivity)

/-- **Ornstein–Weiss Quasi-Tiling (monotone shapes)**: along a monotone left Følner sequence `F`
with `1 ∈ F 0` and any left Følner sequence `F'`, finitely many shapes `F (n i)` with `N < n i`
`ε`-quasi-tile `F' m` for all sufficiently large `m`. -/
theorem exists_epsQuasiTiles_of_monotone_isLeftFolnerSeq {G : Type*} [Group G]
    {F F' : ℕ → Finset G} (h1 : 1 ∈ F 0) (hmono : Monotone F)
    (hF : IsLeftFolnerSeq F) (hF' : IsLeftFolnerSeq F')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (N : ℕ) :
    ∃ (k : ℕ) (n : Fin k → ℕ),
      0 < k ∧ StrictMono n ∧ (∀ i : Fin k, N < n i) ∧
        ∀ᶠ m in atTop, EpsQuasiTiles ε (fun i ↦ F (n i)) (F' m) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hε1] : 0 ≤ 1 - ε)
      (by linarith [hε0] : 1 - ε < 1)).eventually (gt_mem_nhds (half_pos hε0)))
  let k : ℕ := max k₀ 1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨n, hn_mono, hn_gt, _, hn_nest⟩ :=
    exists_folner_indices hF ∅ (by positivity : 0 < ε / (8 * k)) N k
  refine ⟨k, n, hk_pos, hn_mono, hn_gt, ?_⟩
  filter_upwards [eventually_small_shape_boundary hF' (fun i ↦ F (n i))
    (by positivity : 0 < ε / (4 * k))] with m hm
  exact epsQuasiTiles_of_one_mem_shapes hk_pos hε0 hε1 (hk₀ k (le_max_left _ _)).le
    (fun i ↦ hmono (Nat.zero_le (n i)) h1) ((isLeftFolnerSeq_iff.mp hF').1 m) hm hn_nest

/-- **Ornstein–Weiss Quasi-Tiling**: for arbitrary left Følner sequences `F` and `F'`, finitely
many shapes `F (n i)` with `N < n i` `ε`-quasi-tile `F' m` eventually. -/
theorem exists_epsQuasiTiles_of_isLeftFolnerSeq {G : Type*} [Group G]
    {F F' : ℕ → Finset G} (hF : IsLeftFolnerSeq F) (hF' : IsLeftFolnerSeq F')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (N : ℕ) :
    ∃ (k : ℕ) (n : Fin k → ℕ),
      0 < k ∧ StrictMono n ∧ (∀ i : Fin k, N < n i) ∧
        ∀ᶠ m in atTop, EpsQuasiTiles ε (fun i ↦ F (n i)) (F' m) := by
  classical
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hε1] : 0 ≤ 1 - ε)
      (by linarith [hε0] : 1 - ε < 1)).eventually (gt_mem_nhds (half_pos hε0)))
  let k : ℕ := max k₀ 1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  choose s₀ hs₀ using (isLeftFolnerSeq_iff.mp hF).1
  let F_shift : ℕ → Finset G := fun m ↦ F m * {(s₀ m)⁻¹}
  obtain ⟨hF_shift, h1_F_shift⟩ := isLeftFolnerSeq_shift_one_mem hF s₀ hs₀
  obtain ⟨n, hn_mono, hn_gt, _, hn_nest⟩ :=
    exists_folner_indices hF_shift ∅ (by positivity : 0 < ε / (8 * k)) N k
  refine ⟨k, n, hk_pos, hn_mono, hn_gt, ?_⟩
  filter_upwards [eventually_small_shape_boundary hF' (fun i ↦ F_shift (n i))
    (by positivity : 0 < ε / (4 * k))] with m hm
  have hqt := epsQuasiTiles_of_one_mem_shapes hk_pos hε0 hε1 (hk₀ k (le_max_left _ _)).le
    (fun i ↦ h1_F_shift (n i)) ((isLeftFolnerSeq_iff.mp hF').1 m) hm hn_nest
  obtain ⟨C', hC'_A, hB', hpair', hcov'⟩ := epsQuasiTiles_iff.mp hqt
  rw [epsQuasiTiles_iff]
  let C : Fin k → Finset G := fun i ↦ {(s₀ (n i))⁻¹} * C' i
  have hmul_eq : ∀ i : Fin k,
      (F (n i) : Set G) * (C i : Set G) = (F_shift (n i) : Set G) * (C' i : Set G) := fun i ↦ by
    ext x; simp only [C, F_shift, Finset.coe_mul, Finset.coe_singleton, Set.mem_mul,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, _, ⟨_, rfl, c, hc, rfl⟩, hx⟩ ↦
        ⟨a * (s₀ (n i))⁻¹, ⟨a, ha, _, rfl, rfl⟩, c, hc, by rw [← hx]; group⟩,
      fun ⟨_, ⟨a, ha, _, rfl, rfl⟩, c, hc, hx⟩ ↦
        ⟨a, ha, (s₀ (n i))⁻¹ * c, ⟨_, rfl, c, hc, rfl⟩, by rw [← hx]; group⟩⟩
  refine ⟨C, fun i ↦ hmul_eq i ▸ hC'_A i, fun i ↦ ?_,
    fun i j hij ↦ by dsimp only; rw [hmul_eq i, hmul_eq j]; exact hpair' hij,
    by simp_rw [hmul_eq]; exact hcov'⟩
  obtain ⟨B'_i, hB'_disj, hB'_sub, hB'_card⟩ := hB' i
  let e_i : C i ≃ C' i :=
    { toFun := fun c ↦ ⟨s₀ (n i) * c.1, by
        obtain ⟨w, hw, c', hc', hwc⟩ := Finset.mem_mul.mp c.2
        rw [Finset.mem_singleton.mp hw] at hwc; rwa [← hwc, mul_inv_cancel_left]⟩
      invFun := fun c' ↦ ⟨(s₀ (n i))⁻¹ * c'.1,
        Finset.mul_mem_mul (Finset.mem_singleton_self _) c'.2⟩
      left_inv := fun c ↦ Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun c' ↦ Subtype.ext (mul_inv_cancel_left _ _) }
  refine ⟨fun c ↦ B'_i (e_i c), fun _ _ hne ↦ hB'_disj (e_i.injective.ne hne),
    fun c ↦ (hB'_sub (e_i c)).trans_eq ?_, fun c ↦ ?_⟩
  · ext x; simp only [e_i, Finset.coe_mul, Finset.coe_singleton, Set.mem_mul,
      Set.mem_singleton_iff, Equiv.coe_fn_mk]
    exact ⟨fun ⟨_, ⟨a, ha, _, rfl, rfl⟩, _, rfl, hx⟩ ↦ ⟨a, ha, c.1, rfl, by rw [← hx]; group⟩,
      fun ⟨a, ha, _, rfl, hx⟩ ↦
        ⟨a * (s₀ (n i))⁻¹, ⟨a, ha, _, rfl, rfl⟩, s₀ (n i) * c.1, rfl, by rw [← hx]; group⟩⟩
  · rw [(card_mul_singleton (F (n i)) (s₀ (n i))⁻¹).symm]; exact hB'_card (e_i c)

/-- **Counterexample under the unedited condition $A_i C_i \cap A_j C_j \neq \emptyset$**: on
`Multiplicative ℤ` with `shapes _ = A = {1, ofAdd 1}`, `C _ = {1}`, and `ε = 1 / 8`, all unedited
conditions hold, yet `A` contains no two disjoint subsets of size exceeding `(1 - ε) * 2`. -/
theorem not_pairwise_disjoint_cores_of_literal_nondisjoint_quasiTile :
    let shapes : Fin 2 → Finset (Multiplicative ℤ) := fun _ ↦ {1, Multiplicative.ofAdd 1}
    let A : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd 1}
    let C : Fin 2 → Finset (Multiplicative ℤ) := fun _ ↦ {1}
    let ε : ℝ := 1 / 8
    (∀ i, ((shapes i : Set (Multiplicative ℤ)) * (C i : Set (Multiplicative ℤ))) ⊆
        (A : Set (Multiplicative ℤ))) ∧
      (∀ i, ∃ B : C i → Finset (Multiplicative ℤ),
        (∀ c : C i, (B c : Set (Multiplicative ℤ)) ⊆
          (shapes i : Set (Multiplicative ℤ)) * {(c.1 : Multiplicative ℤ)}) ∧
        ∀ c : C i, (1 - ε) * #(shapes i) < #(B c)) ∧
      (∀ i j : Fin 2, i ≠ j →
        (((shapes i : Set (Multiplicative ℤ)) * (C i : Set (Multiplicative ℤ))) ∩
          ((shapes j : Set (Multiplicative ℤ)) * (C j : Set (Multiplicative ℤ)))).Nonempty) ∧
      ((1 - ε) ≤ (Set.ncard ((A : Set (Multiplicative ℤ)) ∩
        ⋃ i, ((shapes i : Set (Multiplicative ℤ)) * (C i : Set (Multiplicative ℤ)))) : ℝ) / #A) ∧
      ¬ ∃ T₀ T₁ : Finset (Multiplicative ℤ),
        Disjoint T₀ T₁ ∧ T₀ ⊆ A ∧ T₁ ⊆ A ∧ (1 - ε) * 2 < #T₀ ∧ (1 - ε) * 2 < #T₁ := by
  intro shapes A C ε
  have hcardA : #A = 2 := Finset.card_pair fun h ↦ by
    have h0 : (0 : ℤ) = 1 := Multiplicative.toAdd.injective h; omega
  have hmul_A : ∀ i : Fin 2, (shapes i : Set (Multiplicative ℤ)) * (C i : Set (Multiplicative ℤ)) =
      (A : Set (Multiplicative ℤ)) := fun _ ↦ by simp [shapes, C, A]
  refine ⟨fun i ↦ (hmul_A i).le, fun i ↦ ⟨fun _ ↦ A,
    fun c ↦ by simp [Finset.mem_singleton.mp c.2, shapes, A], fun _ ↦ by
      change (1 - (1 / 8 : ℝ)) * #(shapes i) < #A; rw [show #(shapes i) = 2 from hcardA]; norm_num⟩,
    fun i _ _ ↦ by
      rw [hmul_A i, Set.inter_self]; exact ⟨1, by simp [A]⟩, by
      simp_rw [hmul_A]; rw [Set.iUnion_const, Set.inter_self, Set.ncard_coe_finset, hcardA]
      norm_num [ε], ?_⟩
  rintro ⟨T₀, T₁, hdisj, hT₀, hT₁, h0, h1⟩
  change (1 - (1 / 8 : ℝ)) * 2 < #T₀ at h0; change (1 - (1 / 8 : ℝ)) * 2 < #T₁ at h1
  have hge : ∀ T : Finset (Multiplicative ℤ), (1 - (1 / 8 : ℝ)) * 2 < #T → 2 ≤ #T := fun T hT ↦ by
    by_contra hlt; linarith [show (#T : ℝ) ≤ 1 by exact_mod_cast (by omega : #T ≤ 1)]
  have hunion_le := Finset.card_le_card (Finset.union_subset hT₀ hT₁)
  rw [Finset.card_union_of_disjoint hdisj, hcardA] at hunion_le
  have := hge T₀ h0; have := hge T₁ h1; omega

end QuasiTiling

/-! ### 3. Mean Ergodic Theorem -/

section MeanErgodic

section Helpers

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

private noncomputable def koopmanLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)

private lemma koopmanLp_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (v : Lp ℝ p μ) :
    (koopmanLp p μ g v : X → ℝ) =ᵐ[μ] fun x ↦ (v : X → ℝ) (g • x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g μ)

private lemma koopmanLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g₁ g₂ : G) (v : Lp ℝ p μ) :
    koopmanLp p μ g₁ (koopmanLp p μ g₂ v) = koopmanLp p μ (g₂ * g₁) v :=
  Lp.ext <| (koopmanLp_coeFn p μ g₁ (koopmanLp p μ g₂ v)).trans <|
    ((measurePreserving_smul g₁ μ).quasiMeasurePreserving.ae_eq_comp
      (koopmanLp_coeFn p μ g₂ v)).trans <|
    EventuallyEq.trans (Eventually.of_forall fun x ↦ congrArg (v : X → ℝ) (mul_smul g₂ g₁ x).symm)
      (koopmanLp_coeFn p μ (g₂ * g₁) v).symm

private lemma koopmanLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (v : Lp ℝ p μ) : koopmanLp p μ (1 : G) v = v :=
  Lp.ext ((koopmanLp_coeFn p μ (1 : G) v).trans (ae_of_all _ fun x ↦ by simp))

private noncomputable def folnerAvgLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (S : Finset G) : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ where
  toFun v := (#S : ℝ)⁻¹ • ∑ g ∈ S, koopmanLp p μ g v
  map_add' _ _ := by simp [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' _ _ := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]; exact smul_comm _ _ _

private lemma norm_folnerAvgLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (S : Finset G) (v : Lp ℝ p μ) :
    ‖folnerAvgLp p μ S v‖ ≤ ‖v‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [folnerAvgLp]
  · have hpos : (0 : ℝ) < #S := Nat.cast_pos.mpr hSne.card_pos
    calc ‖folnerAvgLp p μ S v‖
        = |(#S : ℝ)⁻¹| * ‖∑ g ∈ S, koopmanLp p μ g v‖ := by simp [folnerAvgLp, norm_smul]
      _ ≤ (#S : ℝ)⁻¹ * ∑ g ∈ S, ‖koopmanLp p μ g v‖ := by
          rw [abs_of_pos (inv_pos.mpr hpos)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le S _) (inv_nonneg.mpr hpos.le)
      _ = ‖v‖ := by
          simp_rw [(koopmanLp p μ _).norm_map]
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma folnerAvgLp_L2_tendsto {μ : Measure X} [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) (u : Lp ℝ 2 μ) :
    ∃ v₀ : Lp ℝ 2 μ, (∀ g : G, koopmanLp 2 μ g v₀ = v₀) ∧
      Tendsto (fun n ↦ folnerAvgLp 2 μ (F n) u) atTop (𝓝 v₀) := by
  classical
  obtain ⟨hF_ne, hF_pt⟩ := isLeftFolnerSeq_iff_pointwise.mp hF
  let gen : Set (Lp ℝ 2 μ) := {w | ∃ (h : G) (ψ : Lp ℝ 2 μ), w = ψ - koopmanLp 2 μ h ψ}
  let S_sub : ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
    ⟨(Submodule.span ℝ gen).topologicalClosure, isClosed_closure⟩
  have hgen_zero : ∀ w ∈ gen, Tendsto (fun n ↦ folnerAvgLp 2 μ (F n) w) atTop (𝓝 0) := by
    rintro _ ⟨h, ψ, rfl⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using (hF_pt h).mul_const ‖ψ‖)
    let A := F n; let B := h • A
    have hsum_diff : ∑ g ∈ A, koopmanLp 2 μ g (ψ - koopmanLp 2 μ h ψ) =
        (∑ g ∈ A \ B, koopmanLp 2 μ g ψ) - (∑ g ∈ B \ A, koopmanLp 2 μ g ψ) := by
      have hsplitA := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := A) Finset.inter_subset_left
        (f := fun g ↦ koopmanLp 2 μ g ψ)
      have hsplitB := Finset.sum_sdiff (s₁ := B ∩ A) (s₂ := B) Finset.inter_subset_left
        (f := fun g ↦ koopmanLp 2 μ g ψ)
      rw [Finset.sdiff_inter_self_left] at hsplitA
      rw [Finset.sdiff_inter_self_left, Finset.inter_comm B A] at hsplitB
      simp_rw [map_sub, koopmanLp_comp, Finset.sum_sub_distrib]
      rw [show ∑ g ∈ A, koopmanLp 2 μ (h * g) ψ = ∑ k ∈ B, koopmanLp 2 μ k ψ by
        rw [show B = A.map ⟨fun g ↦ h * g, mul_right_injective h⟩ by
          ext k; simp [B, Finset.mem_smul_finset], Finset.sum_map]; rfl,
        ← hsplitA, ← hsplitB]; abel_nf
    have hpos : (0 : ℝ) < #A := Nat.cast_pos.mpr (hF_ne n).card_pos
    have hbd : ∀ T : Finset G, ‖∑ g ∈ T, koopmanLp 2 μ g ψ‖ ≤ #T * ‖ψ‖ := fun T ↦
      (norm_sum_le _ _).trans_eq <| by
        simp_rw [(koopmanLp 2 μ _).norm_map]; rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (#(B ∆ A) : ℝ) = #(B \ A) + #(A \ B) := by
      exact_mod_cast (Finset.card_union_of_disjoint disjoint_sdiff_sdiff :
        #(B ∆ A) = #(B \ A) + #(A \ B))
    have hnorm_sum : ‖(∑ g ∈ A \ B, koopmanLp 2 μ g ψ) - (∑ g ∈ B \ A, koopmanLp 2 μ g ψ)‖ ≤
        (#(B ∆ A) : ℝ) * ‖ψ‖ :=
      (norm_sub_le _ _).trans ((add_le_add (hbd (A \ B)) (hbd (B \ A))).trans_eq
        (by rw [hcardR]; ring))
    change ‖(#A : ℝ)⁻¹ • ∑ g ∈ A, koopmanLp 2 μ g (ψ - koopmanLp 2 μ h ψ)‖ ≤ _
    rw [hsum_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      ← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
    exact (mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hpos.le)).trans_eq (by ring)
  have hspan_zero : ∀ w ∈ Submodule.span ℝ gen,
      Tendsto (fun n ↦ folnerAvgLp 2 μ (F n) w) atTop (𝓝 0) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx => exact hgen_zero x hx
    | zero => simp
    | add _ _ _ _ ihx ihy => simpa [map_add] using ihx.add ihy
    | smul c _ _ ihx => simpa [map_smul] using ihx.const_smul c
  have hclos_zero : ∀ w ∈ (S_sub : Submodule ℝ (Lp ℝ 2 μ)),
      Tendsto (fun n ↦ folnerAvgLp 2 μ (F n) w) atTop (𝓝 0) := fun w hw ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨w₀, hw₀_span, hdist⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (half_pos hε)
    filter_upwards [(Metric.tendsto_nhds.mp (hspan_zero w₀ hw₀_span)) (ε / 2) (half_pos hε)]
      with n hn
    rw [dist_zero_right] at hn ⊢; rw [dist_eq_norm] at hdist
    have hle := ((norm_add_le (folnerAvgLp 2 μ (F n) (w - w₀)) (folnerAvgLp 2 μ (F n) w₀)).trans
      (add_le_add (norm_folnerAvgLp_le 2 μ (F n) _) le_rfl))
    rw [← map_add, sub_add_cancel] at hle; linarith
  let w₂ : Lp ℝ 2 μ := (S_sub : Submodule ℝ (Lp ℝ 2 μ)).starProjection u
  let v₀ : Lp ℝ 2 μ := u - w₂
  have hv₀_orth : v₀ ∈ (S_sub : Submodule ℝ (Lp ℝ 2 μ))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hv₀_inv : ∀ g : G, koopmanLp 2 μ g v₀ = v₀ := fun g ↦ by
    let ψ : Lp ℝ 2 μ := koopmanLp 2 μ g v₀ - v₀
    have hcob : koopmanLp 2 μ g⁻¹ ψ - ψ ∈ (S_sub : Submodule ℝ (Lp ℝ 2 μ)) := by
      simpa only [neg_sub] using S_sub.neg_mem
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g⁻¹, ψ, rfl⟩))
    have hadj : ⟪koopmanLp 2 μ g v₀, ψ⟫_ℝ = ⟪v₀, koopmanLp 2 μ g⁻¹ ψ⟫_ℝ := by
      rw [← (koopmanLp 2 μ g).inner_map_map v₀ (koopmanLp 2 μ g⁻¹ ψ), koopmanLp_comp,
        inv_mul_cancel, koopmanLp_one]
    have hzero : ⟪ψ, ψ⟫_ℝ = 0 := by
      rw [show ⟪ψ, ψ⟫_ℝ = ⟪koopmanLp 2 μ g v₀, ψ⟫_ℝ - ⟪v₀, ψ⟫_ℝ from inner_sub_left _ _ _,
        hadj, ← inner_sub_right, real_inner_comm]
      exact hv₀_orth _ hcob
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  refine ⟨v₀, hv₀_inv, ?_⟩
  have hconv := tendsto_const_nhds (x := v₀).add
    (hclos_zero w₂ (Submodule.starProjection_apply_mem (S_sub : Submodule ℝ (Lp ℝ 2 μ)) u))
  rw [add_zero] at hconv
  refine hconv.congr fun n ↦ ?_
  have hpos : (#(F n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hF_ne n).card_pos.ne'
  have hv₀_avg : folnerAvgLp 2 μ (F n) v₀ = v₀ := by
    change (#(F n) : ℝ)⁻¹ • ∑ g ∈ F n, koopmanLp 2 μ g v₀ = v₀
    simp_rw [hv₀_inv, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hpos, one_smul]
  rw [← hv₀_avg, ← map_add, sub_add_cancel]

private noncomputable def toL1OfL2 {μ : Measure X} [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun u := ((Lp.memLp u).integrable one_le_two).toL1 u
  map_add' a b := Lp.ext <| by
    filter_upwards [((Lp.memLp (a + b)).integrable one_le_two).coeFn_toL1, Lp.coeFn_add a b,
      Lp.coeFn_add (((Lp.memLp a).integrable one_le_two).toL1 a)
        (((Lp.memLp b).integrable one_le_two).toL1 b),
      ((Lp.memLp a).integrable one_le_two).coeFn_toL1,
      ((Lp.memLp b).integrable one_le_two).coeFn_toL1] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
  map_smul' c a := Lp.ext <| by
    filter_upwards [((Lp.memLp (c • a)).integrable one_le_two).coeFn_toL1, Lp.coeFn_smul c a,
      Lp.coeFn_smul c (((Lp.memLp a).integrable one_le_two).toL1 a),
      ((Lp.memLp a).integrable one_le_two).coeFn_toL1] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]

private lemma norm_toL1OfL2_sub_le {μ : Measure X} [IsFiniteMeasure μ] (u v : Lp ℝ 2 μ) :
    ‖toL1OfL2 u - toL1OfL2 v‖ ≤ (μ.real Set.univ) ^ (1 / 2 : ℝ) * ‖u - v‖ := by
  rw [← map_sub]; let z : Lp ℝ 2 μ := u - v
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable z)
  have htop_r := ENNReal.mul_ne_top (Lp.memLp z).eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (y := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
      (by norm_num) (measure_ne_top μ Set.univ))
  change ‖((Lp.memLp z).integrable one_le_two).toL1 z‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.memLp z).integrable one_le_two).coeFn_toL1]
  refine (ENNReal.toReal_mono htop_r hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_def z,
    show (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow]; dsimp only [z]; simp [Measure.real, mul_comm]

private lemma koopmanLp_toL1OfL2 {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
    (g : G) (u : Lp ℝ 2 μ) :
    koopmanLp 1 μ g (toL1OfL2 u) = toL1OfL2 (koopmanLp 2 μ g u) :=
  Lp.ext <| (koopmanLp_coeFn 1 μ g (toL1OfL2 u)).trans <|
    ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp
      ((Lp.memLp u).integrable one_le_two).coeFn_toL1).trans <|
    (koopmanLp_coeFn 2 μ g u).symm.trans
      ((Lp.memLp (koopmanLp 2 μ g u)).integrable one_le_two).coeFn_toL1.symm

private lemma folnerAvgLp_toL1OfL2 {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
    (S : Finset G) (u : Lp ℝ 2 μ) :
    folnerAvgLp 1 μ S (toL1OfL2 u) = toL1OfL2 (folnerAvgLp 2 μ S u) := by
  change (#S : ℝ)⁻¹ • ∑ g ∈ S, koopmanLp 1 μ g (toL1OfL2 u) =
    toL1OfL2 ((#S : ℝ)⁻¹ • ∑ g ∈ S, koopmanLp 2 μ g u)
  rw [map_smul, map_sum]; simp_rw [koopmanLp_toL1OfL2]

private lemma folnerAvgLp_coeFn_toL1 {μ : Measure X} [SMulInvariantMeasure G X μ]
    (S : Finset G) {f : X → ℝ} (hf : Integrable f μ) :
    (folnerAvgLp 1 μ S (hf.toL1 f) : X → ℝ) =ᵐ[μ] fun x ↦ (#S : ℝ)⁻¹ * ∑ g ∈ S, f (g • x) := by
  classical
  have hsum : ∀ T : Finset G, ((∑ g ∈ T, koopmanLp 1 μ g (hf.toL1 f) : Lp ℝ 1 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∑ g ∈ T, f (g • x) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 1 μ] with _ hx; simpa using hx
    | insert g T hg ih =>
      filter_upwards [Lp.coeFn_add (koopmanLp 1 μ g (hf.toL1 f))
          (∑ h ∈ T, koopmanLp 1 μ h (hf.toL1 f)), koopmanLp_coeFn 1 μ g (hf.toL1 f),
        (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1, ih]
        with x hx1 hx2 hx3 hx4
      dsimp only [Function.comp_apply] at hx3
      rw [Finset.sum_insert hg, Finset.sum_insert hg, hx1, Pi.add_apply, hx2, hx3, hx4]
  change (((#S : ℝ)⁻¹ • ∑ g ∈ S, koopmanLp 1 μ g (hf.toL1 f) : Lp ℝ 1 μ) : X → ℝ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul (#S : ℝ)⁻¹ (∑ g ∈ S, koopmanLp 1 μ g (hf.toL1 f)), hsum S]
    with x hx1 hx2; rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

end Helpers

/-- **$L^1$ Mean Ergodic Theorem**: for a measurable measure-preserving action of a countable group
`G` on a finite measure space `(X, μ)`, a left Følner sequence `F`, and `f ∈ L¹(μ)`, the Følner
averages converge in `L¹(μ)` to a strictly `G`-invariant `f_bar ∈ L¹(μ)` with
`∫ x, f x ∂μ = ∫ x, f_bar x ∂μ`. -/
theorem mean_ergodic_L1_of_isFiniteMeasure {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ f_bar : X → ℝ, Integrable f_bar μ ∧ (∀ (g : G) (x : X), f_bar (g • x) = f_bar x) ∧
      Tendsto (fun n ↦ eLpNorm
        (fun x ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x) 1 μ) atTop (𝓝 0) ∧
      ∫ x, f x ∂μ = ∫ x, f_bar x ∂μ := by
  let v : Lp ℝ 1 μ := hf.toL1 f
  have happrox : ∀ δ > 0, ∃ u : Lp ℝ 2 μ, ‖v - toL1OfL2 u‖ < δ := fun δ hδ ↦ by
    obtain ⟨y, hy_dist, s, hs⟩ := Metric.dense_iff.mp
      (Lp.simpleFunc.dense (by norm_num) : Dense (Lp.simpleFunc ℝ 1 μ : Set (Lp ℝ 1 μ))) v δ hδ
    let u : Lp ℝ 2 μ := (s.memLp_of_isFiniteMeasure 2 μ).toLp s
    have hy_eq : y = toL1OfL2 u := Lp.ext <| hs ▸
      (AEEqFun.coeFn_mk s s.aestronglyMeasurable).trans
        ((s.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp.symm.trans
          ((Lp.memLp u).integrable one_le_two).coeFn_toL1.symm)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hy_eq] at hy_dist; exact ⟨u, hy_dist⟩
  have hL2_L1 : ∀ u : Lp ℝ 2 μ, ∃ w₀ : Lp ℝ 1 μ,
      (∀ g : G, koopmanLp 1 μ g w₀ = w₀) ∧
      Tendsto (fun n ↦ folnerAvgLp 1 μ (F n) (toL1OfL2 u)) atTop (𝓝 w₀) := fun u ↦ by
    obtain ⟨v₀, hv₀_inv, hv₀_tend⟩ := folnerAvgLp_L2_tendsto hF u
    refine ⟨toL1OfL2 v₀, fun g ↦ by rw [koopmanLp_toL1OfL2, hv₀_inv], ?_⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    let c : ℝ := max ((μ.real Set.univ) ^ (1 / 2 : ℝ)) 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [(Metric.tendsto_nhds.mp hv₀_tend) (ε / c) (div_pos hε hc_pos)] with n hn
    rw [folnerAvgLp_toL1OfL2, dist_eq_norm]; rw [dist_eq_norm] at hn
    exact ((norm_toL1OfL2_sub_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hn hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))
  have hcauchy : CauchySeq (fun n ↦ folnerAvgLp 1 μ (F n) v) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨u, hu⟩ := happrox (ε / 3) (by positivity)
    obtain ⟨w₀, _, hw₀_tend⟩ := hL2_L1 u
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw₀_tend.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hmn : ‖folnerAvgLp 1 μ (F m) (toL1OfL2 u) - folnerAvgLp 1 μ (F n) (toL1OfL2 u)‖ <
        ε / 3 := by simpa [dist_eq_norm] using hN m hm n hn
    have hm_le := (norm_folnerAvgLp_le 1 μ (F m) (v - toL1OfL2 u)).trans_lt hu
    have hn_le := (norm_folnerAvgLp_le 1 μ (F n) (toL1OfL2 u - v)).trans_lt (by rwa [norm_sub_rev])
    have htri := (norm_add_le
      (folnerAvgLp 1 μ (F m) (v - toL1OfL2 u) +
        (folnerAvgLp 1 μ (F m) (toL1OfL2 u) - folnerAvgLp 1 μ (F n) (toL1OfL2 u)))
      (folnerAvgLp 1 μ (F n) (toL1OfL2 u - v))).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [show folnerAvgLp 1 μ (F m) (v - toL1OfL2 u) +
        (folnerAvgLp 1 μ (F m) (toL1OfL2 u) - folnerAvgLp 1 μ (F n) (toL1OfL2 u)) +
        folnerAvgLp 1 μ (F n) (toL1OfL2 u - v) = folnerAvgLp 1 μ (F m) v - folnerAvgLp 1 μ (F n) v
      by simp only [map_sub]; abel_nf] at htri
    linarith
  obtain ⟨v_bar, hv_bar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_bar_inv : ∀ g : G, koopmanLp 1 μ g v_bar = v_bar := fun g ↦ by
    apply eq_of_forall_dist_le; intro ε hε
    obtain ⟨u, hu⟩ := happrox (ε / 2) (half_pos hε)
    obtain ⟨w₀, hw₀_inv, hw₀_tend⟩ := hL2_L1 u
    have hvw₀ : ‖v_bar - w₀‖ ≤ ‖v - toL1OfL2 u‖ :=
      le_of_tendsto (hv_bar_tend.sub hw₀_tend).norm <| Eventually.of_forall fun n ↦ by
        rw [← map_sub]; exact norm_folnerAvgLp_le 1 μ (F n) _
    rw [dist_eq_norm, show koopmanLp 1 μ g v_bar - v_bar =
      koopmanLp 1 μ g (v_bar - w₀) + (w₀ - v_bar) by rw [map_sub, hw₀_inv g]; abel_nf]
    have hle := norm_add_le (koopmanLp 1 μ g (v_bar - w₀)) (w₀ - v_bar)
    rw [(koopmanLp 1 μ g).norm_map, norm_sub_rev w₀ v_bar] at hle; linarith [hu.le]
  let f₀ : X → ℝ := (Lp.aestronglyMeasurable v_bar).mk v_bar
  have hf₀_ae : (v_bar : X → ℝ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable v_bar).ae_eq_mk
  have hf₀_inv_ae : ∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[μ] f₀ := fun g ↦ by
    have hc := (koopmanLp_coeFn 1 μ g v_bar).symm; rw [hv_bar_inv g] at hc
    exact ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm).trans
      (hc.trans hf₀_ae)
  let E : Set X := ⋂ (g : G) (h : G), {x : X | f₀ ((g * h) • x) = f₀ (h • x)}
  have hE_smul : ∀ (k : G) (x : X), k • x ∈ E ↔ x ∈ E := fun k x ↦ by
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hkx g h ↦ by simpa [mul_smul, mul_assoc] using hkx g (h * k⁻¹),
      fun hx g h ↦ by simpa [mul_smul, mul_assoc] using hx g (h * k)⟩
  have hE_ae : ∀ᵐ x ∂μ, x ∈ E := by
    simp only [E, Set.mem_iInter]; rw [ae_all_iff]; intro g; rw [ae_all_iff]; intro h
    filter_upwards [(measurePreserving_smul h μ).quasiMeasurePreserving.ae_eq_comp
      (hf₀_inv_ae g)] with x hx; simpa [mul_smul] using hx
  let f_bar : X → ℝ := E.indicator f₀
  have hf_bar_ae : (v_bar : X → ℝ) =ᵐ[μ] f_bar := by
    filter_upwards [hf₀_ae, hE_ae] with x hx1 hx2
    dsimp only [f_bar]; rw [hx1, Set.indicator_of_mem hx2]
  have hf_bar_int : Integrable f_bar μ := ((Lp.memLp v_bar).integrable le_rfl).congr hf_bar_ae
  have hf_bar_inv : ∀ (g : G) (x : X), f_bar (g • x) = f_bar x := fun g x ↦ by
    by_cases hx : x ∈ E
    · simp only [f_bar, Set.indicator_of_mem hx, Set.indicator_of_mem ((hE_smul g x).mpr hx)]
      simpa using Set.mem_iInter.mp (Set.mem_iInter.mp hx g) (1 : G)
    · simp [f_bar, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hE_smul g x).mp hx)]
  have htend_eLp : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x) 1 μ) atTop (𝓝 0) := by
    have hofReal := ENNReal.tendsto_ofReal
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hv_bar_tend))
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun n ↦ ?_
    let w := folnerAvgLp 1 μ (F n) v - v_bar
    have hw_ae : (w : X → ℝ) =ᵐ[μ]
        fun x ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x := by
      filter_upwards [Lp.coeFn_sub (folnerAvgLp 1 μ (F n) v) v_bar,
        folnerAvgLp_coeFn_toL1 (F n) hf, hf_bar_ae] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [← eLpNorm_congr_ae hw_ae, Lp.norm_def w,
      ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_ne_top]
  have hint_eq : ∫ x, f x ∂μ = ∫ x, f_bar x ∂μ := by
    have hF_ne := (isLeftFolnerSeq_iff.mp hF).1
    have hint_g : ∀ g : G, L1.integralCLM (koopmanLp 1 μ g v) = ∫ x, f x ∂μ := fun g ↦ by
      have hmp := measurePreserving_smul g μ
      have hcomp : (fun x ↦ (v : X → ℝ) (g • x)) =ᵐ[μ] fun x ↦ f (g • x) :=
        (hmp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1).mono fun _ hx ↦ hx
      rw [← L1.integral_eq, L1.integral_eq_integral,
        integral_congr_ae ((koopmanLp_coeFn 1 μ g v).trans hcomp),
        ← integral_map (measurable_const_smul g).aemeasurable
          (hf.aestronglyMeasurable.mono_ac hmp.map_eq.absolutelyContinuous), hmp.map_eq]
    have hint_avg : ∀ n : ℕ, L1.integralCLM (folnerAvgLp 1 μ (F n) v) = ∫ x, f x ∂μ := fun n ↦ by
      have hpos : (#(F n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hF_ne n).card_pos.ne'
      change L1.integralCLM ((#(F n) : ℝ)⁻¹ • ∑ g ∈ F n, koopmanLp 1 μ g v) = _
      rw [map_smul, map_sum]
      simp_rw [hint_g, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hpos, one_mul]
    have htend_clm := (L1.integralCLM.continuous.tendsto v_bar).comp hv_bar_tend
    rw [Function.comp_def] at htend_clm
    simp_rw [hint_avg, ← L1.integral_eq, L1.integral_eq_integral,
      integral_congr_ae hf_bar_ae] at htend_clm
    exact tendsto_nhds_unique tendsto_const_nhds htend_clm
  exact ⟨f_bar, hf_bar_int, hf_bar_inv, htend_eLp, hint_eq⟩

/-- **Ergodic Specialization of the $L^1$ Mean Ergodic Theorem**: for an ergodic action on a
probability space `(X, μ)`, Følner averages of `f ∈ L¹(μ)` converge in `L¹(μ)` to `∫ y, f y ∂μ`. -/
theorem mean_ergodic_L1_of_ergodicSMul {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - ∫ y, f y ∂μ) 1 μ) atTop (𝓝 0) := by
  obtain ⟨f_bar, hf_bar, hinv, htend, hint⟩ := mean_ergodic_L1_of_isFiniteMeasure hF hf
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ G
    hf_bar.aemeasurable.nullMeasurable (fun g ↦ Eventually.of_forall (hinv g))
  have hc_eq : ∫ y, f y ∂μ = c := by rw [hint, integral_congr_ae hc]; simp
  refine htend.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hc] with x hx; rw [hx, Function.const_apply, hc_eq]

private lemma smulInvariantMeasure_count {G α : Type*} [Group G] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MulAction G α] :
    SMulInvariantMeasure G α Measure.count where
  measure_preimage_smul g s _ := by
    have hpre : (g • ·) ⁻¹' s = (g⁻¹ • ·) '' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨g • x, hx, inv_smul_smul g x⟩,
        fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, smul_inv_smul]; exact hy⟩
    rw [hpre, Measure.count_injective_image (MulAction.injective g⁻¹)]

private lemma isLeftFolnerSeq_Icc_multiplicative_int :
    IsLeftFolnerSeq (fun n : ℕ ↦ (Finset.Icc 0 (n : ℤ)).image Multiplicative.ofAdd) := by
  rw [isLeftFolnerSeq_iff_pointwise]
  refine ⟨fun n ↦ (Finset.nonempty_Icc.mpr (Int.natCast_nonneg n)).image _, fun g ↦ ?_⟩
  refine (Int.tendsto_card_image_add_left_Icc_symmDiff_div_card g.toAdd).congr fun n ↦ ?_
  have htr : g • ((Finset.Icc 0 (n : ℤ)).image Multiplicative.ofAdd) =
      ((Finset.Icc 0 (n : ℤ)).image (g.toAdd + ·)).image Multiplicative.ofAdd := by
    simp only [Finset.smul_finset_def, Finset.image_image, smul_eq_mul]
    exact congrArg (fun f : ℤ → Multiplicative ℤ ↦ (Finset.Icc 0 (n : ℤ)).image f)
      (funext fun x ↦ by simp only [Function.comp_apply, ofAdd_add, ofAdd_toAdd])
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset, htr,
    ← Finset.image_symmDiff _ _ Multiplicative.ofAdd.injective,
    Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,
    Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]

/-- **Counterexample on `(ℤ, Measure.count)` without `[IsFiniteMeasure μ]`**: for `Multiplicative ℤ`
acting by translation on `(ℤ, Measure.count)`, `F n = {0, …, n}`, and `f = 1_{0}`, no `G`-invariant
`f_bar ∈ L¹(Measure.count)` is the `L¹`-limit of the Følner averages of `f`. -/
theorem not_exists_invariant_L1_limit_int_count :
    let F : ℕ → Finset (Multiplicative ℤ) :=
      fun n ↦ (Finset.Icc 0 (n : ℤ)).image Multiplicative.ofAdd
    let f : ℤ → ℝ := Set.indicator ({0} : Set ℤ) 1
    MeasurableConstSMul (Multiplicative ℤ) ℤ ∧
      SMulInvariantMeasure (Multiplicative ℤ) ℤ Measure.count ∧
      IsLeftFolnerSeq F ∧
      Integrable f Measure.count ∧
      ¬ ∃ f_bar : ℤ → ℝ, Integrable f_bar Measure.count ∧
        (∀ (g : Multiplicative ℤ) (x : ℤ), f_bar (g • x) = f_bar x) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun x : ℤ ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x)
          1 Measure.count) atTop (𝓝 0) := by
  intro F f
  have hf_int : Integrable f Measure.count :=
    (integrable_indicator_iff (MeasurableSet.singleton (0 : ℤ))).mpr
      ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩
  refine ⟨⟨fun _ ↦ measurable_of_countable _⟩, smulInvariantMeasure_count,
    isLeftFolnerSeq_Icc_multiplicative_int, hf_int, ?_⟩
  rintro ⟨f_bar, hf_bar, hinv, htend⟩
  have hf_bar_zero : ∀ x : ℤ, f_bar x = 0 := by
    have hconst : ∀ x : ℤ, f_bar x = f_bar 0 := fun x ↦ by
      simpa using hinv (Multiplicative.ofAdd x) 0
    have hc0 : f_bar 0 = 0 := by
      by_contra hc
      have hfin := hf_bar.hasFiniteIntegral; rw [HasFiniteIntegral] at hfin
      simp_rw [hconst] at hfin
      rw [lintegral_const, Measure.count_apply_infinite Set.infinite_univ,
        ENNReal.mul_top (eNorm_pos.mpr hc).ne'] at hfin
      exact lt_irrefl _ hfin
    intro x; rw [hconst x, hc0]
  have heLp_one : ∀ n : ℕ, eLpNorm
      (fun x : ℤ ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x) 1 Measure.count = 1 := by
    intro n
    let S_neg : Finset ℤ := Finset.Icc (-(n : ℤ)) 0
    have hval : ∀ x : ℤ, ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - f_bar x =
        if x ∈ S_neg then ((n : ℝ) + 1)⁻¹ else 0 := fun x ↦ by
      have hcard : (#(F n) : ℝ) = (n : ℝ) + 1 := by
        dsimp only [F]; rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]; simp
      rw [hf_bar_zero x, sub_zero, hcard, Finset.sum_image fun _ _ _ _ h ↦
        Multiplicative.ofAdd.injective h]
      have hsum : (∑ k ∈ Finset.Icc 0 (n : ℤ), f (Multiplicative.ofAdd k • x)) =
          if x ∈ S_neg then 1 else 0 := by
        split_ifs with hx <;> rw [Finset.mem_Icc] at hx
        · rw [Finset.sum_eq_single (-x)]
          · change Set.indicator ({0} : Set ℤ) (1 : ℤ → ℝ) (-x + x) = 1; simp
          · intro k _ _; exact Set.indicator_of_notMem (by simp; omega) _
          · intro hk; exact absurd (Finset.mem_Icc.mpr (by omega)) hk
        · exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; exact Set.indicator_of_notMem (by simp; omega) _
      rw [hsum]; split_ifs <;> simp
    simp_rw [hval]
    rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
      lintegral_count, show (fun x : ℤ ↦ ‖(if x ∈ S_neg then ((n : ℝ) + 1)⁻¹ else 0 : ℝ)‖ₑ) =
        fun x : ℤ ↦ if x ∈ S_neg then ‖(((n : ℝ) + 1)⁻¹ : ℝ)‖ₑ else 0 by ext x; split_ifs <;> simp,
      tsum_eq_sum (s := S_neg) (L := .unconditional _) fun _ hx ↦ by simp [hx],
      Finset.sum_congr (g := fun _ ↦ ‖(((n : ℝ) + 1)⁻¹ : ℝ)‖ₑ) rfl fun _ hx ↦ by simp [hx],
      Finset.sum_const]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show #S_neg = n + 1 by simp only [S_neg, Int.card_Icc]; omega,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      show (((n : ℝ≥0∞) + 1)) = ENNReal.ofReal ((n : ℝ) + 1) by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one],
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  simp_rw [heLp_one] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- **Counterexample on `(ZMod 2, Measure.count)` without `[IsProbabilityMeasure μ]`**: for the
ergodic translation action of `Multiplicative ℤ` on `(ZMod 2, Measure.count)` (`μ univ = 2 ≠ 1`)
and `f = 1`, Følner averages equal `1` and do not converge in `L¹` to `∫ y, f y ∂Measure.count = 2`.
-/
theorem not_tendsto_L1_integral_zmod_two_count :
    let _ : MulAction (Multiplicative ℤ) (ZMod 2) :=
      MulAction.compHom (ZMod 2) (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))
    let F : ℕ → Finset (Multiplicative ℤ) :=
      fun n ↦ (Finset.Icc 0 (n : ℤ)).image Multiplicative.ofAdd
    let f : ZMod 2 → ℝ := fun _ ↦ 1
    MeasurableConstSMul (Multiplicative ℤ) (ZMod 2) ∧
      IsFiniteMeasure (Measure.count : Measure (ZMod 2)) ∧
      ErgodicSMul (Multiplicative ℤ) (ZMod 2) Measure.count ∧
      IsLeftFolnerSeq F ∧
      Integrable f Measure.count ∧
      ¬ Tendsto (fun n ↦ eLpNorm
        (fun x : ZMod 2 ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) -
          ∫ y, f y ∂(Measure.count : Measure (ZMod 2))) 1 Measure.count) atTop (𝓝 0) := by
  intro _ F f
  have herg : ErgodicSMul (Multiplicative ℤ) (ZMod 2) Measure.count := by
    refine { toSMulInvariantMeasure := smulInvariantMeasure_count
             aeconst_of_forall_preimage_smul_ae_eq := fun {s} _ hinv ↦ ?_ }
    have h1 : ∀ x : ZMod 2, ((Multiplicative.ofAdd (1 : ℤ)) • x ∈ s) ↔ x ∈ s := fun x ↦
      Measure.ae_count_iff.mp (hinv (Multiplicative.ofAdd (1 : ℤ))) x
    have hall : ∀ x : ZMod 2, x ∈ s ↔ (0 : ZMod 2) ∈ s := fun x ↦ by
      fin_cases x <;> [rfl; exact h1 0]
    rw [eventuallyEmptyOrUniv_iff]
    by_cases h0s : (0 : ZMod 2) ∈ s
    · exact Or.inl (Measure.ae_count_iff.mpr fun x ↦ (hall x).mpr h0s)
    · exact Or.inr (Measure.ae_count_iff.mpr fun x hx ↦ h0s ((hall x).mp hx))
  refine ⟨⟨fun _ ↦ measurable_of_countable _⟩, inferInstance, herg,
    isLeftFolnerSeq_Icc_multiplicative_int, Integrable.of_finite, fun htend ↦ ?_⟩
  have hint_two : ∫ y, f y ∂(Measure.count : Measure (ZMod 2)) = 2 := by simp [f, integral_const]
  have havg_one : ∀ (n : ℕ) (x : ZMod 2),
      ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) - ∫ y, f y ∂(Measure.count : Measure (ZMod 2)) =
        -1 := fun n _ ↦ by
    have hpos : (#(F n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr <| by
      dsimp only [F]; rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]; simp
    rw [hint_two]; simp only [f, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos]
    norm_num
  have heLp_two : ∀ n : ℕ, eLpNorm
      (fun x : ZMod 2 ↦ ((#(F n) : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) -
        ∫ y, f y ∂(Measure.count : Measure (ZMod 2))) 1 Measure.count = 2 := fun n ↦ by
    simp_rw [havg_one n]
    rw [eLpNorm_const (-1 : ℝ) one_ne_zero (NeZero.ne (Measure.count : Measure (ZMod 2)))]; simp
  simp_rw [heLp_two] at htend
  exact (by norm_num : (2 : ℝ≥0∞) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds htend)

end MeanErgodic

/-! ### 4. Residually finite amenable groups and Følner fundamental domains -/

section ResiduallyFiniteFolner

/-- Any group admitting a `TendstoTrivialNormalSeq` is residually finite. -/
theorem residuallyFinite_of_tendstoTrivialNormalSeq {G : Type*} [Group G]
    {N : ℕ → Subgroup G} (hN : TendstoTrivialNormalSeq N) :
    Group.ResiduallyFinite G := by
  obtain ⟨hfi, htriv⟩ := tendstoTrivialNormalSeq_iff_forall_ne_one.mp hN
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg; obtain ⟨n, hn⟩ := (htriv g hg).exists; exact ⟨N n, (hfi n).2, hn⟩

/-- Every countable residually finite group admits a `TendstoTrivialNormalSeq`. -/
theorem exists_tendstoTrivialNormalSeq {G : Type*} [Group G] [Countable G]
    [Group.ResiduallyFinite G] :
    ∃ N : ℕ → Subgroup G, TendstoTrivialNormalSeq N := by
  classical
  obtain ⟨enumG, henumG⟩ := exists_surjective_nat G
  have hstep : ∀ n : ℕ, ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∀ k ≤ n, enumG k ≠ 1 → enumG k ∉ H := fun n ↦ by
    let B' : Finset {b : G // b ≠ 1} := ((Finset.range (n + 1)).image enumG).subtype (· ≠ 1)
    choose K hK using fun x : {b : G // b ≠ 1} ↦
      Group.exists_finiteIndexNormalSubgroup_notMem x.1 x.2
    refine ⟨⨅ x ∈ B', (K x).toSubgroup, Subgroup.normal_iInf_normal fun x ↦
        Subgroup.normal_iInf_normal fun _ ↦ (K x).isNormal',
      Subgroup.finiteIndex_iInf' (fun x ↦ (K x).toSubgroup) fun x _ ↦ (K x).isFiniteIndex',
      fun k hkn hk1 hmem ↦ ?_⟩
    rw [Subgroup.mem_iInf] at hmem; have hsub := hmem ⟨enumG k, hk1⟩; rw [Subgroup.mem_iInf] at hsub
    exact hK ⟨enumG k, hk1⟩ (hsub (Finset.mem_subtype.mpr
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)))
  choose N hN_norm hN_fi hN_sep using hstep
  refine ⟨N, tendstoTrivialNormalSeq_iff_forall_ne_one.mpr ⟨fun n ↦ ⟨hN_norm n, hN_fi n⟩,
    fun g hg ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := henumG g; exact eventually_atTop.mpr ⟨m, fun n hmn ↦ hN_sep n m hmn hg⟩

private lemma exists_prepared_transversal_builder {G : Type*} [Group G]
    {F_seq : ℕ → Finset G} (hF_seq : IsLeftFolnerSeq F_seq) (h1_seq : ∀ m, 1 ∈ F_seq m)
    (S : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ U_big : Finset G, U_big.Nonempty ∧
      ∀ (H : Subgroup G), H.Normal → H.FiniteIndex →
        (H : Set G) ∩ ((U_big : Set G)⁻¹ * (U_big : Set G)) = {1} →
        ∃ Q : Finset G, IsRightCosetFundamentalDomain H Q ∧
          ∀ s ∈ S, (Set.ncard (symmDiff (s • (Q : Set G)) (Q : Set G)) : ℝ) < ε * #Q := by
  classical
  let δ : ℝ := min (ε / (16 * (#S + 1))) (1 / 8)
  have hδ0 : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ_ε : δ ≤ ε / (16 * (#S + 1)) := min_le_left _ _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - δ)
      (by linarith : 1 - δ < 1)).eventually (gt_mem_nhds (half_pos hδ0)))
  let k : ℕ := max k₀ 1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := δ / (2 * k)
  obtain ⟨idx, _, _, hidx_S, hidx_nest⟩ :=
    exists_folner_indices hF_seq (S ∪ S⁻¹) (lt_min hδ0 (by positivity : 0 < η / 4)) 0 k
  let F : Fin k → Finset G := fun i ↦ F_seq (idx i)
  have h1F : ∀ i : Fin k, 1 ∈ F i := fun i ↦ h1_seq (idx i)
  have hF_S : ∀ i : Fin k, (#(((S ∪ S⁻¹) * F i) \ F i) : ℝ) ≤ min δ (η / 4) * #(F i) := fun i ↦ by
    have h := hidx_S i; rwa [← Finset.coe_mul, ← Finset.coe_sdiff, Set.ncard_coe_finset] at h
  have hF_nest : ∀ j i : Fin k, j < i →
      (#(((F j)⁻¹ * F i) \ F i) : ℝ) ≤ min δ (η / 4) * #(F i) := fun j i hji ↦ by
    have h := hidx_nest j i hji
    rwa [← Finset.coe_inv, ← Finset.coe_mul, ← Finset.coe_sdiff, Set.ncard_coe_finset] at h
  let U_big : Finset G := Finset.univ.biUnion F
  refine ⟨U_big, ⟨1, Finset.mem_biUnion.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, h1F _⟩⟩,
    fun H hH_norm hH_fi hH_disj ↦ ?_⟩
  have : H.Normal := hH_norm; have : H.FiniteIndex := hH_fi
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (G ⧸ H)
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  have hπ_inj : Set.InjOn π (U_big : Set G) := fun x hx y hy hxy ↦ inv_mul_eq_one.mp <|
    Set.mem_singleton_iff.mp <| hH_disj ▸
      ⟨QuotientGroup.eq.mp hxy, Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hy⟩
  have hF_sub_U : ∀ i : Fin k, F i ⊆ U_big := fun i ↦ subset_biUnion_of_mem F (mem_univ i)
  let E : Fin k → Finset (G ⧸ H) := fun i ↦ (F i).image π
  have hE_card : ∀ i : Fin k, #(E i) = #(F i) := fun i ↦
    Finset.card_image_of_injOn (hπ_inj.mono (Finset.coe_subset.mpr (hF_sub_U i)))
  have hE_nest : ∀ j i : Fin k, j < i →
      (#(((E j)⁻¹ * E i) \ E i) : ℝ) ≤ (η / 4) * #(E i) := fun j i hji ↦ by
    have hsub : ((E j)⁻¹ * E i) \ E i ⊆ (((F j)⁻¹ * F i) \ F i).image π := fun q hq ↦ by
      rw [Finset.mem_sdiff, Finset.mem_mul] at hq; obtain ⟨⟨u, hu, v, hv, rfl⟩, hqnot⟩ := hq
      obtain ⟨fj, hfj, hfj_eq⟩ := Finset.mem_image.mp (Finset.mem_inv'.mp hu)
      obtain ⟨fi, hfi, rfl⟩ := Finset.mem_image.mp hv
      rw [show u = π fj⁻¹ by rw [map_inv, hfj_eq, inv_inv], ← map_mul] at hqnot ⊢
      exact Finset.mem_image.mpr ⟨fj⁻¹ * fi, Finset.mem_sdiff.mpr
        ⟨Finset.mul_mem_mul (Finset.inv_mem_inv hfj) hfi,
          fun hm ↦ hqnot (Finset.mem_image_of_mem π hm)⟩, rfl⟩
    exact (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le :
      (#(((E j)⁻¹ * E i) \ E i) : ℝ) ≤ #(((F j)⁻¹ * F i) \ F i)).trans
      ((hF_nest j i hji).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Nat.cast_nonneg _)).trans_eq (by rw [hE_card])))
  obtain ⟨C, B, _, hBsub, hBcard, hBdisj, hUeq, hpairE, hremE⟩ :=
    exists_multiscale_quasiTiles_of_one_mem hδ0 (by linarith : δ < 1 / 4) (by positivity) k E
      Finset.univ (fun i ↦ map_one π ▸ Finset.mem_image_of_mem π (h1F i))
      (fun _ ↦ by
        simp only [subset_univ, not_true_eq_false, filter_false, card_empty, CharP.cast_eq_zero,
          card_univ]
        positivity) hE_nest
  let W : Finset (G ⧸ H) := Finset.univ.biUnion fun i ↦ E i * C i
  have hUW_le : (#(Finset.univ \ W) : ℝ) ≤ δ * Fintype.card (G ⧸ H) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    exact (by simpa [W] using hremE : (#(Finset.univ \ W) : ℝ) ≤ _).trans
      ((add_le_add (mul_le_mul_of_nonneg_right (hk₀ k (le_max_left _ _)).le (Nat.cast_nonneg _))
        le_rfl).trans_eq (by dsimp [η]; field_simp [hk_ne]; ring))
  choose liftQ hliftQ using fun q : G ⧸ H ↦ QuotientGroup.mk_surjective q
  have hπ_lift : ∀ q : G ⧸ H, π (liftQ q) = q := hliftQ
  let Q_piece : Fin k → G ⧸ H → Finset G := fun i c ↦ (F i * {liftQ c}).filter (π · ∈ B i c)
  have hπ_inj_piece : ∀ (i : Fin k) (c : G ⧸ H),
      Set.InjOn π ((F i * {liftQ c} : Finset G) : Set G) := fun i c x hx y hy hxy ↦ by
    obtain ⟨fx, hfx, zx, hzx, rfl⟩ := Finset.mem_mul.mp (Finset.mem_coe.mp hx)
    obtain ⟨fy, hfy, zy, hzy, rfl⟩ := Finset.mem_mul.mp (Finset.mem_coe.mp hy)
    rw [Finset.mem_singleton.mp hzx, Finset.mem_singleton.mp hzy] at hxy ⊢
    simp only [map_mul] at hxy; rw [hπ_inj (hF_sub_U i hfx) (hF_sub_U i hfy) (mul_right_cancel hxy)]
  have hQ_piece_img : ∀ (i : Fin k) (c : G ⧸ H), c ∈ C i →
      (Q_piece i c).image π = B i c := fun i c hc ↦ by
    ext q; simp only [Q_piece, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hq⟩, hq_eq⟩ ↦ hq_eq ▸ hq, fun hq ↦ ?_⟩
    obtain ⟨e, he, z, hz, rfl⟩ := Finset.mem_mul.mp (hBsub i c hc hq)
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he; rw [Finset.mem_singleton.mp hz] at hq ⊢
    exact ⟨f * liftQ c, ⟨Finset.mul_mem_mul hf (Finset.mem_singleton_self _),
      by rwa [map_mul, hπ_lift]⟩, by rw [map_mul, hπ_lift]⟩
  have hQ_piece_card : ∀ (i : Fin k) (c : G ⧸ H), c ∈ C i → #(Q_piece i c) = #(B i c) :=
    fun i c hc ↦ (hQ_piece_img i c hc ▸ Finset.card_image_of_injOn
      ((hπ_inj_piece i c).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
  let Q_scale : Fin k → Finset G := fun i ↦ (C i).biUnion (Q_piece i)
  have hQ_scale_img : ∀ i : Fin k, (Q_scale i).image π = E i * C i := fun i ↦ by
    rw [← hUeq i, Finset.biUnion_image]; exact Finset.biUnion_congr rfl (hQ_piece_img i)
  have hQ_piece_disj : ∀ i : Fin k, (C i : Set (G ⧸ H)).PairwiseDisjoint (Q_piece i) :=
    fun i _ hc₁ _ hc₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rw [Finset.mem_filter] at hx₁ hx₂
      exact Finset.disjoint_left.mp (hBdisj i hc₁ hc₂ hne) hx₁.2 hx₂.2
  have hQ_scale_disj : Pairwise (fun i j ↦ Disjoint (Q_scale i) (Q_scale j)) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Finset.disjoint_left.mp (hpairE hij)
      (hQ_scale_img i ▸ mem_image_of_mem π hx₁) (hQ_scale_img j ▸ mem_image_of_mem π hx₂)
  let Q_main : Finset G := Finset.univ.biUnion Q_scale
  let Q_rem : Finset G := (Finset.univ \ W).image liftQ
  let Q : Finset G := Q_main ∪ Q_rem
  have hQ_main_img : Q_main.image π = W := by
    rw [Finset.biUnion_image]; exact Finset.biUnion_congr rfl fun i _ ↦ hQ_scale_img i
  have hQ_rem_img : Q_rem.image π = Finset.univ \ W := by
    ext q; simp only [Q_rem, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨q', hq', rfl⟩, hq_eq⟩ ↦ by rwa [← hq_eq, hπ_lift],
      fun hq ↦ ⟨liftQ q, ⟨q, hq, rfl⟩, hπ_lift q⟩⟩
  have hQ_img_univ : Q.image π = Finset.univ := by
    rw [Finset.image_union, hQ_main_img, hQ_rem_img, union_sdiff_of_subset (subset_univ W)]
  have hdisj_mr : Disjoint Q_main Q_rem := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (mem_sdiff.mp (hQ_rem_img ▸ mem_image_of_mem π hx₂)).2 (hQ_main_img ▸ mem_image_of_mem π hx₁)
  have hQ_card : #Q = Fintype.card (G ⧸ H) := by
    have hm_card : #Q_main = #W := by
      rw [Finset.card_biUnion fun _ _ _ _ hij ↦ hQ_scale_disj hij,
        Finset.card_biUnion fun _ _ _ _ hij ↦ hpairE hij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion (hQ_piece_disj i), ← hUeq i, Finset.card_biUnion (hBdisj i)]
      exact Finset.sum_congr rfl (hQ_piece_card i)
    rw [Finset.card_union_of_disjoint hdisj_mr, hm_card,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective hπ_lift), add_comm,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W), Finset.card_univ]
  have hQ_dom : IsRightCosetFundamentalDomain H Q := by
    rw [isRightCosetFundamentalDomain_iff_bijective_quotient_mk]
    refine (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun q ↦ ?_, by rw [Fintype.card_coe, hQ_card]⟩
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (hQ_img_univ ▸ Finset.mem_univ q)
    exact ⟨⟨a, ha⟩, ha_eq⟩
  have hsum_CF_le : ∑ i : Fin k, (#(C i) : ℝ) * #(F i) ≤ 2 * #Q := by
    have hper : ∀ i : Fin k, (1 - δ) * ((#(C i) : ℝ) * #(F i)) ≤ #(Q_scale i) := fun i ↦ by
      rw [Finset.card_biUnion (hQ_piece_disj i), Nat.cast_sum, mul_comm (#(C i) : ℝ),
        ← mul_assoc, mul_comm _ (#(C i) : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun c hc ↦ by
        rw [hQ_piece_card i c hc, ← hE_card i]; exact (hBcard i c hc).le
    have hm_le : (#Q_main : ℝ) ≤ #Q := by exact_mod_cast card_le_card subset_union_left
    have hm_eq : (#Q_main : ℝ) = ∑ i : Fin k, (#(Q_scale i) : ℝ) := by
      exact_mod_cast (Finset.card_biUnion fun _ _ _ _ hij ↦ hQ_scale_disj hij)
    have h1 : (1 - δ) * ∑ i : Fin k, (#(C i) : ℝ) * #(F i) ≤ #Q_main := by
      rw [Finset.mul_sum, hm_eq]; exact Finset.sum_le_sum fun i _ ↦ hper i
    nlinarith [show 0 ≤ ∑ i : Fin k, (#(C i) : ℝ) * #(F i) from sum_nonneg fun _ _ ↦ by positivity]
  refine ⟨Q, hQ_dom, fun s hs ↦ ?_⟩
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  have hbdy_s : (#((({s} : Finset G) * Q) \ Q) : ℝ) ≤ 5 * δ * #Q := by
    have hcov_s : (({s} : Finset G) * Q) \ Q ⊆
        (({s} : Finset G) * Q_rem) ∪ Finset.univ.biUnion fun i : Fin k ↦ (C i).biUnion fun c ↦
          (((({s} : Finset G) * F i) \ F i) * {liftQ c}) ∪ ((F i * {liftQ c}) \ Q_piece i c) := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_mul] at hy; obtain ⟨⟨l, hl, a, ha, rfl⟩, hynot⟩ := hy
      rw [Finset.mem_singleton.mp hl] at hynot ⊢
      rcases Finset.mem_union.mp ha with ha_m | ha_r
      · apply Finset.mem_union_right
        obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha_m
        obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp hai
        obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_mul.mp (Finset.filter_subset _ _ hac)
        rw [Finset.mem_singleton.mp hz] at hynot ⊢
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩⟩
        rw [← mul_assoc]
        by_cases hsf : s * f ∈ F i
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mul_mem_mul hsf (Finset.mem_singleton_self _), fun hp ↦
              hynot (Finset.subset_union_left (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_biUnion.mpr ⟨c, hc, mul_assoc s f (liftQ c) ▸ hp⟩⟩))⟩)
        · exact Finset.mem_union_left _ (Finset.mul_mem_mul
            (Finset.mem_sdiff.mpr ⟨Finset.mul_mem_mul (Finset.mem_singleton_self s) hf, hsf⟩)
            (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mul_mem_mul (Finset.mem_singleton_self s) ha_r)
    have hrem_b : (#(({s} : Finset G) * Q_rem) : ℝ) ≤ δ * #Q :=
      le_trans (by exact_mod_cast Finset.card_mul_le.trans (by simp [Q_rem, Finset.card_image_le]))
        (hQ_card ▸ hUW_le)
    have hpiece_b : ∀ (i : Fin k) (c : G ⧸ H), c ∈ C i →
        (#((((({s} : Finset G) * F i) \ F i) * {liftQ c}) ∪
          ((F i * {liftQ c}) \ Q_piece i c)) : ℝ) ≤ 2 * δ * #(F i) := fun i c hc ↦ by
      have hc1 : (#(((({s} : Finset G) * F i) \ F i) * {liftQ c}) : ℝ) ≤ δ * #(F i) := by
        rw [card_mul_singleton]
        exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.mul_subset_mul_right (Finset.singleton_subset_iff.mpr (mem_union_left _ hs)))
          Subset.rfl))
          ((hF_S i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      have hc2 : (#((F i * {liftQ c}) \ Q_piece i c) : ℝ) ≤ δ * #(F i) := by
        have h := Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (π · ∈ B i c) (F i * {liftQ c}))
        rw [hQ_piece_card i c hc, card_mul_singleton] at h
        have hsp : (#((F i * {liftQ c}) \ Q_piece i c) : ℝ) + #(B i c) = #(F i) := by
          exact_mod_cast h
        linarith [show (1 - δ) * #(F i) < #(B i c) by simpa [hE_card i] using hBcard i c hc]
      have hru : (#((((({s} : Finset G) * F i) \ F i) * {liftQ c}) ∪
          ((F i * {liftQ c}) \ Q_piece i c)) : ℝ) ≤
          #(((({s} : Finset G) * F i) \ F i) * {liftQ c}) + #((F i * {liftQ c}) \ Q_piece i c) := by
        exact_mod_cast Finset.card_union_le _ _
      linarith
    have hnat_s := ((Finset.card_le_card hcov_s).trans (Finset.card_union_le _ _)).trans <|
      Nat.add_le_add le_rfl <| Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    calc (#((({s} : Finset G) * Q) \ Q) : ℝ)
        ≤ #(({s} : Finset G) * Q_rem) +
            ∑ i : Fin k, ∑ c ∈ C i, (#((((({s} : Finset G) * F i) \ F i) * {liftQ c}) ∪
              ((F i * {liftQ c}) \ Q_piece i c)) : ℝ) := by exact_mod_cast hnat_s
      _ ≤ δ * #Q + ∑ i : Fin k, ∑ _c ∈ C i, (2 * δ * (#(F i) : ℝ)) :=
          add_le_add hrem_b (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (hpiece_b i))
      _ = δ * #Q + 2 * δ * ∑ i : Fin k, (#(C i) : ℝ) * #(F i) := by
          rw [Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 5 * δ * #Q := by
          linarith [mul_le_mul_of_nonneg_left hsum_CF_le (by positivity : 0 ≤ 2 * δ)]
  have hQ_pos : (0 : ℝ) < #Q := hQ_card ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hsymm_eq : (#((s • Q) ∆ Q) : ℝ) = 2 * #((({s} : Finset G) * Q) \ Q) := by
    rw [← show s • Q = ({s} : Finset G) * Q by ext x; simp [Finset.mem_smul_finset, Finset.mem_mul]]
    exact_mod_cast card_smul_symmDiff_eq_two_mul s Q
  have hcoeff_lt : 10 * δ < ε :=
    (mul_lt_mul_of_pos_right (by linarith [show (0 : ℝ) ≤ #S from Nat.cast_nonneg _] :
      (10 : ℝ) < 16 * (#S + 1)) hδ0).trans_le ((mul_le_mul_of_nonneg_left hδ_ε
        (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))
  exact (by linarith : (#((s • Q) ∆ Q) : ℝ) ≤ (10 * δ) * #Q).trans_lt
    (mul_lt_mul_of_pos_right hcoeff_lt hQ_pos)

/-- **Følner Fundamental Domains (`HasFoelnerSets` form)**: for any countable group `G` with Følner
sets and `TendstoTrivialNormalSeq N`, there exists a left Følner sequence `Q` of right-coset
fundamental domains for `N`. -/
theorem exists_folnerSeq_isRightCosetFundamentalDomain_of_hasFoelnerSets
    {G : Type*} [Group G] [Countable G] (hF : TauCeti.HasFoelnerSets G)
    {N : ℕ → Subgroup G} (hN : TendstoTrivialNormalSeq N) :
    ∃ Q : ℕ → Finset G, IsLeftFolnerSeq Q ∧
      ∀ n : ℕ, IsRightCosetFundamentalDomain (N n) (Q n) := by
  classical
  obtain ⟨F₀, hF₀⟩ := hasFoelnerSets_iff_exists_isLeftFolnerSeq.mp hF
  choose s₀ hs₀ using (isLeftFolnerSeq_iff.mp hF₀).1
  obtain ⟨hF_seq, h1_seq⟩ := isLeftFolnerSeq_shift_one_mem hF₀ s₀ hs₀
  obtain ⟨hN_fi, hN_lim⟩ := tendstoTrivialNormalSeq_iff.mp hN
  obtain ⟨enumG, henumG⟩ := exists_surjective_nat G
  let K : ℕ → Finset G := fun m ↦ (Finset.range (m + 1)).image enumG
  choose U_big hU_ne hbuilder using fun m : ℕ ↦
    exists_prepared_transversal_builder hF_seq h1_seq (K m) (by positivity : 0 < 1 / ((m : ℝ) + 1))
  choose M₀ hM₀ using fun m : ℕ ↦ hN_lim (U_big m) (hU_ne m)
  let M : ℕ → ℕ := Nat.rec (M₀ 0) fun m prev ↦ max (prev + 1) (M₀ (m + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ m : ℕ, M₀ m ≤ M m := fun m ↦ by cases m <;> [exact le_rfl; exact le_max_right _ _]
  have hex_Q : ∀ n : ℕ, ∃ Qn : Finset G, IsRightCosetFundamentalDomain (N n) Qn ∧
      (∀ m : ℕ, M m ≤ n → ∃ l ≥ m, ∀ g ∈ K l,
        (Set.ncard (symmDiff (g • (Qn : Set G)) (Qn : Set G)) : ℝ) <
          (1 / ((l : ℝ) + 1)) * #Qn) := fun n ↦ by
    by_cases hn0 : M 0 ≤ n
    · let S_valid : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ M m ≤ n
      have h0_mem : 0 ∈ S_valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0⟩
      let lvl : ℕ := S_valid.max' ⟨0, h0_mem⟩
      have hlvl_le : M lvl ≤ n := (Finset.mem_filter.mp (S_valid.max'_mem ⟨0, h0_mem⟩)).2
      obtain ⟨Qn, hQn_dom, hQn_bdy⟩ := hbuilder lvl (N n) (hN_fi n).1 (hN_fi n).2
        (hM₀ lvl n ((hM_ge lvl).trans hlvl_le))
      refine ⟨Qn, hQn_dom, fun m hmn ↦ ⟨lvl, Finset.le_max' S_valid m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ?_, hmn⟩), hQn_bdy⟩⟩
      exact Nat.lt_succ_of_le (le_trans (hM_strict.id_le m) hmn)
    · have := (hN_fi n).1; have := (hN_fi n).2
      have : Finite (G ⧸ N n) := Subgroup.finite_quotient_of_finiteIndex
      have := Fintype.ofFinite (G ⧸ N n)
      choose lift0 hlift0 using fun q : G ⧸ N n ↦ QuotientGroup.mk_surjective q
      refine ⟨Finset.univ.image lift0,
        (isRightCosetFundamentalDomain_iff_bijective_quotient_mk (N n) _).mpr
          ((Fintype.bijective_iff_surjective_and_card _).mpr
            ⟨fun q ↦ ⟨⟨lift0 q, mem_image_of_mem lift0 (mem_univ q)⟩, hlift0 q⟩, by
              rw [Fintype.card_coe, card_image_of_injective _ (LeftInverse.injective hlift0),
                card_univ]⟩),
        fun m hmn ↦ absurd ((hM_strict.monotone (Nat.zero_le m)).trans hmn) hn0⟩
  choose Q hQ_dom hQ_bdy using hex_Q
  have hQ_ne : ∀ n : ℕ, (Q n).Nonempty := fun n ↦ by
    have := (hN_fi n).1
    obtain ⟨⟨q, hq⟩, _⟩ :=
      ((isRightCosetFundamentalDomain_iff_bijective_quotient_mk (N n) (Q n)).mp (hQ_dom n)).2 1
    exact ⟨q, hq⟩
  refine ⟨Q, isLeftFolnerSeq_iff_pointwise.mpr ⟨hQ_ne, fun g ↦ Metric.tendsto_nhds.mpr
    fun ε hε ↦ ?_⟩, hQ_dom⟩
  obtain ⟨m₁, rfl⟩ := henumG g
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (M (max m₁ m₂))] with n hn
  obtain ⟨l, hml, hl_bdy⟩ := hQ_bdy n (max m₁ m₂) hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr (hQ_ne n).card_pos)).mpr (hl_bdy (enumG m₁)
    (mem_image.mpr ⟨m₁, mem_range.mpr (by have := le_max_left m₁ m₂; omega), rfl⟩))).trans
    (hm₂ l ((le_max_right m₁ m₂).trans hml))

/-- **Følner Fundamental Domains**: for any countable discrete amenable group `G` and
`TendstoTrivialNormalSeq N`, there exists a left Følner sequence of right-coset fundamental domains
of `N`. -/
theorem exists_folnerSeq_isRightCosetFundamentalDomain {G : Type*} [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [TauCeti.Amenable G]
    {N : ℕ → Subgroup G} (hN : TendstoTrivialNormalSeq N) :
    ∃ Q : ℕ → Finset G, IsLeftFolnerSeq Q ∧
      ∀ n : ℕ, IsRightCosetFundamentalDomain (N n) (Q n) :=
  exists_folnerSeq_isRightCosetFundamentalDomain_of_hasFoelnerSets
    TauCeti.Amenable.hasFoelnerSets hN

/-- Every countable discrete residually finite amenable group admits both a
`TendstoTrivialNormalSeq N` and a left Følner sequence `Q` of right-coset fundamental domains. -/
theorem exists_tendstoTrivialNormalSeq_and_folnerSeq {G : Type*} [Group G] [Countable G]
    [Group.ResiduallyFinite G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [TauCeti.Amenable G] :
    ∃ (N : ℕ → Subgroup G) (Q : ℕ → Finset G),
      TendstoTrivialNormalSeq N ∧ IsLeftFolnerSeq Q ∧
        ∀ n : ℕ, IsRightCosetFundamentalDomain (N n) (Q n) :=
  let ⟨N, hN⟩ := exists_tendstoTrivialNormalSeq (G := G)
  let ⟨Q, hQ_fol, hQ_dom⟩ := exists_folnerSeq_isRightCosetFundamentalDomain hN
  ⟨N, Q, hN, hQ_fol, hQ_dom⟩

end ResiduallyFiniteFolner

end Papers.arxiv_1509_09202
