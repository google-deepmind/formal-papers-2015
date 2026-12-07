module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "An Improved Global
   Risk Bound in Concave Regression", arXiv:1512.04658, https://arxiv.org/abs/1512.04658. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConcaveEntropy
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_1512_04658.Defs
public import Papers.arxiv_1512_04658.NonEquispacedCone
public import Papers.arxiv_1512_04658.NonEquispacedInterp

import Papers.arxiv_1512_04658.EntropyAndChaining

/-!
# Metric Entropy of Bounded Non-Equispaced Concave Sequences (Remark 3.2)

Covering-number bounds for bounded and three-piece non-equispaced concave sequences on
quasi-uniform designs in Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave
Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), Remark 3.2):

1. `exists_log_coveringNumber_boundedNonEquispacedConcaveCone_le`: metric entropy bound
   `log N(ε, boundedNonEquispacedConcaveCone x B) ≤ C κ * n ^ (1 / 4) * √(B / ε)` transferred
   from `MeasureTheory.boundedConcaveL2` via `nonEquispacedInterp` and `normDesign`.
2. `exists_log_coveringNumber_boundedThreePieceNonEquispacedConcaveCone_le`: block-product assembly
   over contiguous `subdesign` pieces giving
   `log N(ε, boundedThreePieceNonEquispacedConcaveCone x B) ≤`
   `C κ * n ^ (1 / 4) * √(B / ε) + 2 * log (n + 2)`.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`, Remark 3.2, line 455, extending Lemmas 3.3 and 3.4
to quasi-uniform designs).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_1512_04658

private lemma coveringNumber_boundedNonEquispacedConcaveCone_two_le {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hdry : ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (MeasureTheory.boundedConcaveL2 B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (MeasureTheory.boundedConcaveL2 B)).toNat : ℝ) ≤ C₀ * √(B / ε))
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} {h_lo κ : ℝ}
    (hx : IsQuasiUniformDesign x h_lo κ) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) < ⊤,
      Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) ≤
        (C₀ * 3) * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hx.2.1
  by_cases hbig : 2 * B * √(n : ℝ) ≤ ε
  · have hcov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedNonEquispacedConcaveCone x B)
        ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) := by
      intro θ hθ
      refine ⟨0, Set.mem_singleton 0, ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := (⟨ε, hε.le⟩ : ℝ≥0))]
      refine ENNReal.ofReal_le_ofReal ?_
      change dist θ 0 ≤ ε
      have hsq : dist θ 0 ^ 2 ≤ (B * √(n : ℝ)) ^ 2 := by
        rw [dist_zero_right, PiLp.norm_sq_eq_of_L2]
        calc ∑ i : Fin n, ‖θ.ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_pos hB] using hθ.2 i)
          _ = (n : ℝ) * B ^ 2 := by simp
          _ = (B * √(n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      have hle_b : dist θ 0 ≤ B * √(n : ℝ) :=
        (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq
      linarith [show 0 ≤ B * √(n : ℝ) by positivity]
    have hsub : ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) ⊆
        boundedNonEquispacedConcaveCone x B := by
      rintro _ rfl
      exact ⟨zero_mem_nonEquispacedConcaveCone x, fun _ : Fin n ↦ by simpa using hB.le⟩
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) ≤ 1 :=
      (hcov.coveringNumber_le_encard hsub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top 1)
    refine ⟨hfin, ?_⟩
    have hto : (Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedNonEquispacedConcaveCone x B)).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast hle
    have hlog : Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) ≤ 0 := by
      rcases Nat.eq_zero_or_pos
          (Metric.coveringNumber ⟨ε, hε.le⟩
            (boundedNonEquispacedConcaveCone x B)).toNat with h0 | hpos
      · simp [h0]
      · exact Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hto)
    exact hlog.trans (by positivity)
  · push Not at hbig
    set y : Fin n → ℝ := normDesign hn x
    have hmono_x : StrictMono x := strictMono_of_isQuasiUniformDesign hx
    obtain ⟨hy0, hy1, hy_mono, hcone_eq⟩ := normDesign_props hn hmono_x
    set τ : ℝ := ε / (2 * √(6 * κ * (n : ℝ)))
    have hτ_pos : 0 < τ := by positivity
    obtain ⟨hfinL2, hlogL2⟩ := hdry B τ hB hτ_pos
    obtain ⟨G₀, _, hG₀_fin, hG₀_cov, hG₀_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hfinL2.ne
    let G := hG₀_fin.toFinset
    have hG_card : (G.card : ℕ∞) =
        Metric.coveringNumber ⟨τ, hτ_pos.le⟩ (MeasureTheory.boundedConcaveL2 B) := by
      rw [← Set.encard_coe_eq_coe_finsetCard G]
      simpa [G] using hG₀_card
    have hG_toNat : G.card =
        (Metric.coveringNumber ⟨τ, hτ_pos.le⟩ (MeasureTheory.boundedConcaveL2 B)).toNat := by
      rw [← hG_card, ENat.toNat_natCast]
    have hy_mem_cone : ∀ θ : EuclideanSpace ℝ (Fin n),
        θ ∈ boundedNonEquispacedConcaveCone x B → θ ∈ nonEquispacedConcaveCone y := fun θ hθ ↦ by
      rw [hcone_eq]; exact hθ.1
    let embed : {θ : EuclideanSpace ℝ (Fin n) // θ ∈ boundedNonEquispacedConcaveCone x B} →
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := fun w ↦
      (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
        (concaveOn_Icc_nonEquispacedInterp hn hy_mono hy0 hy1 (hy_mem_cone w.1 w.2))
        (fun t ht ↦ abs_nonEquispacedInterp_le hn hy_mono hy0 hy1 w.2.2 ht)).toLp
        (nonEquispacedInterp hn y w.1)
    have hembed_mem : ∀ w, embed w ∈ MeasureTheory.boundedConcaveL2 B := fun w ↦
      MeasureTheory.toLp_mem_boundedConcaveL2
        (concaveOn_Icc_nonEquispacedInterp hn hy_mono hy0 hy1 (hy_mem_cone w.1 w.2))
        (fun t ht ↦ abs_nonEquispacedInterp_le hn hy_mono hy0 hy1 w.2.2 ht) _
    let nearPred :
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) → Prop :=
      fun g ↦ ∃ w : {θ : EuclideanSpace ℝ (Fin n) // θ ∈ boundedNonEquispacedConcaveCone x B},
        dist (embed w) g ≤ τ
    let G_cand := G.filter nearPred
    let pick : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
        EuclideanSpace ℝ (Fin n) := fun g ↦
      if hg : nearPred g then (Classical.choose hg).1 else 0
    let G' : Finset (EuclideanSpace ℝ (Fin n)) := G_cand.image pick
    have hG'_sub : (G' : Set (EuclideanSpace ℝ (Fin n))) ⊆ boundedNonEquispacedConcaveCone x B := by
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨g, hg, rfl⟩
      have hnear : nearPred g := (Finset.mem_filter.mp hg).2
      dsimp only [pick]
      rw [dite_eq_left hnear]
      exact (Classical.choose hnear).2
    have hG'_cov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedNonEquispacedConcaveCone x B)
        (G' : Set (EuclideanSpace ℝ (Fin n))) := by
      intro θ hθ
      obtain ⟨g, hg0, hdist_g⟩ := hG₀_cov (hembed_mem ⟨θ, hθ⟩)
      have hg : g ∈ G := hG₀_fin.mem_toFinset.mpr hg0
      have hd1 : dist (embed ⟨θ, hθ⟩) g ≤ τ := by
        dsimp only [Set.mem_ofPred_eq] at hdist_g
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := ⟨τ, hτ_pos.le⟩)] at hdist_g
        exact (ENNReal.ofReal_le_ofReal_iff hτ_pos.le).mp hdist_g
      have hnear : nearPred g := ⟨⟨θ, hθ⟩, hd1⟩
      have hg_cand : g ∈ G_cand := Finset.mem_filter.mpr ⟨hg, hnear⟩
      refine ⟨pick g, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hg_cand, rfl⟩), ?_⟩
      have hpick_eq : pick g = (Classical.choose hnear).1 := dite_eq_left hnear
      have hd2 : dist (embed (Classical.choose hnear)) g ≤ τ := Classical.choose_spec hnear
      have hdist_lp : dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ≤ 2 * τ := by
        calc dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear))
            ≤ dist (embed ⟨θ, hθ⟩) g + dist g (embed (Classical.choose hnear)) :=
              dist_triangle _ _ _
          _ = dist (embed ⟨θ, hθ⟩) g + dist (embed (Classical.choose hnear)) g := by
              rw [dist_comm g]
          _ ≤ 2 * τ := by linarith
      have hnorm_sq : ‖θ - pick g‖ ^ 2 ≤ ε ^ 2 := by
        rw [hpick_eq]
        have h1 := norm_sub_sq_div_le_integral_nonEquispacedInterp_sq hn hx θ
          (Classical.choose hnear).1
        have h2 := MeasureTheory.dist_toLp_sq_eq_setIntegral
          (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
            (concaveOn_Icc_nonEquispacedInterp hn hy_mono hy0 hy1 (hy_mem_cone θ hθ))
            (fun t ht ↦ abs_nonEquispacedInterp_le hn hy_mono hy0 hy1 hθ.2 ht))
          (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
            (concaveOn_Icc_nonEquispacedInterp hn hy_mono hy0 hy1
              (hy_mem_cone _ (Classical.choose hnear).2))
            (fun t ht ↦
              abs_nonEquispacedInterp_le hn hy_mono hy0 hy1 (Classical.choose hnear).2.2 ht))
        change dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ^ 2 = _ at h2
        have h3 : dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ^ 2 ≤ (2 * τ) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hdist_lp 2
        have h4 : (2 * τ) ^ 2 = ε ^ 2 / (6 * κ * (n : ℝ)) := by
          dsimp only [τ]
          rw [show 2 * (ε / (2 * √(6 * κ * (n : ℝ)))) = ε / √(6 * κ * (n : ℝ)) by ring,
            div_pow, Real.sq_sqrt (by positivity)]
        have h5 : (1 / (6 * κ * (n : ℝ))) * ‖θ - (Classical.choose hnear).1‖ ^ 2 ≤
            ε ^ 2 / (6 * κ * (n : ℝ)) := by
          change (1 / (6 * κ * (n : ℝ))) * ‖θ - (Classical.choose hnear).1‖ ^ 2 ≤ _ at h1
          linarith
        rw [one_div_mul_eq_div] at h5
        exact (div_le_div_iff_of_pos_right (by positivity)).mp h5
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal (p := ⟨ε, hε.le⟩)]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hε.le).mp hnorm_sq)
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) ≤
        (G'.card : ℕ∞) :=
      (hG'_cov.coveringNumber_le_encard hG'_sub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top _)
    refine ⟨hfin, ?_⟩
    have hpos : 0 < Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) :=
      Metric.coveringNumber_pos_iff.mpr
        ⟨0, zero_mem_nonEquispacedConcaveCone x, fun _ : Fin n ↦ by simpa using hB.le⟩
    have hto_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_pos hpos.ne' hfin.ne
    have hG'_le_G : (G'.card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hto_le : ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) ≤ (G.card : ℝ) :=
      (by exact_mod_cast ENat.toNat_le_of_le_natCast hle :
        ((Metric.coveringNumber ⟨ε, hε.le⟩
          (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) ≤
          (G'.card : ℝ)).trans hG'_le_G
    have hsqrt_tau : √(B / τ) ≤ 3 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
      have hdiv_eq : B / τ = (2 * √6) * (√κ * (√(n : ℝ) * (B / ε))) := by
        dsimp only [τ]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        field_simp [hε.ne', (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hκ_pos).ne']
      rw [hdiv_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg κ),
        Real.sqrt_mul (Real.sqrt_nonneg (n : ℝ)),
        Real.sqrt_eq_rpow (√κ), Real.sqrt_eq_rpow κ, ← Real.rpow_mul hκ_pos.le,
        Real.sqrt_eq_rpow (√(n : ℝ)), Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
      have hconst : √(2 * √6) ≤ 3 := by
        have h6 : √(6 : ℝ) ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
      have hfac : 0 ≤ κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
      calc √(2 * √6) * (κ ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)))
          = √(2 * √6) * (κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := by ring
        _ ≤ 3 * (κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
            mul_le_mul_of_nonneg_right hconst hfac
        _ = 3 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
    calc Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (boundedNonEquispacedConcaveCone x B)).toNat : ℝ)
        ≤ Real.log (G.card : ℝ) := Real.log_le_log hto_pos hto_le
      _ ≤ C₀ * √(B / τ) := by rw [hG_toNat]; exact hlogL2
      _ ≤ C₀ * (3 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_left hsqrt_tau hC₀_pos.le
      _ = (C₀ * 3) * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring

/-- **Metric entropy of uniformly bounded non-equispaced concave sequences (Remark 3.2):**
There exists a function `C : ℝ → ℝ` with `0 < C κ` for `1 ≤ κ` such that for any quasi-uniform
design `IsQuasiUniformDesign x h_lo κ` (`0 < n`), `0 < B`, and `0 < ε`,
`log N(ε, boundedNonEquispacedConcaveCone x B) ≤ C κ * n ^ (1 / 4) * √(B / ε)`. -/
theorem exists_log_coveringNumber_boundedNonEquispacedConcaveCone_le :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧
      ∀ {n : ℕ}, 0 < n → ∀ {x : Fin n → ℝ} {h_lo κ : ℝ}, IsQuasiUniformDesign x h_lo κ →
        ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
          ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedNonEquispacedConcaveCone x B) < ⊤,
            Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
              (boundedNonEquispacedConcaveCone x B)).toNat : ℝ) ≤
              C κ * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  obtain ⟨C₀, hC₀_pos, hdry⟩ := MeasureTheory.exists_log_coveringNumber_boundedConcaveL2_le
  obtain ⟨C₁, hC₁_pos, hcone1⟩ := exists_log_coveringNumber_boundedConcaveCone_le
  refine ⟨fun κ ↦ max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ),
    fun κ hκ ↦ mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _),
    fun {n} hn {x} {h_lo κ} hx B ε hB hε ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have heq : boundedNonEquispacedConcaveCone x B = boundedConcaveCone 1 B := by
      ext θ
      simp only [boundedNonEquispacedConcaveCone_def, boundedConcaveCone_def,
        nonEquispacedConcaveCone_def, concaveCone_def, Set.mem_ofPred_eq]
      exact and_congr_left fun _ ↦
        ⟨fun _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩
    obtain ⟨hfin, hlog⟩ := hcone1 1 Nat.one_pos B ε hB hε
    rw [← heq] at hfin hlog
    have hκ_ge : (1 : ℝ) ≤ κ ^ (1 / 4 : ℝ) := Real.one_le_rpow hx.2.1 (by norm_num)
    have hfac : 0 ≤ (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
    have hC_le : C₁ ≤ max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ) := by
      calc C₁ = C₁ * 1 := by ring
        _ ≤ max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ) :=
            mul_le_mul (le_max_right _ _) hκ_ge zero_le_one (by positivity)
    refine ⟨hfin, hlog.trans ?_⟩
    simp only [Nat.cast_one]
    calc C₁ * (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
        = C₁ * ((1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := by ring
      _ ≤ (max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ)) * ((1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_right hC_le hfac
      _ = max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ) * (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
  · obtain ⟨hfin, hlog⟩ :=
      coveringNumber_boundedNonEquispacedConcaveCone_two_le hC₀_pos hdry hn2 hx hB hε
    have hκ_pos : 0 < κ := zero_lt_one.trans_le hx.2.1
    have hfac : 0 ≤ κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
    refine ⟨hfin, hlog.trans ?_⟩
    calc (C₀ * 3) * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
        = (C₀ * 3) * (κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := by ring
      _ ≤ max (C₀ * 3) C₁ * (κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
      _ = max (C₀ * 3) C₁ * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring

private def assembleThreeBlocksNE {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (u₁ : EuclideanSpace ℝ (Fin a)) (u₂ : EuclideanSpace ℝ (Fin (b - a)))
    (u₃ : EuclideanSpace ℝ (Fin (n - b))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if hi1 : i.1 < a then u₁.ofLp ⟨i.1, hi1⟩
    else if hi2 : i.1 < b then u₂.ofLp ⟨i.1 - a, by omega⟩
    else u₃.ofLp ⟨i.1 - b, by omega⟩

private lemma norm_sub_assembleThreeBlocksNE_sq {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin a))
    (u₂ : EuclideanSpace ℝ (Fin (b - a))) (u₃ : EuclideanSpace ℝ (Fin (n - b))) :
    ‖θ - assembleThreeBlocksNE a b hab hbn u₁ u₂ u₃‖ ^ 2 =
      ‖subvec 0 a (by omega) θ - u₁‖ ^ 2 +
        ‖subvec a (b - a) (by omega) θ - u₂‖ ^ 2 +
        ‖subvec b (n - b) (by omega) θ - u₃‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  let f : ℕ → ℝ := fun m ↦
    if hm : m < n then
      (θ.ofLp ⟨m, hm⟩ - (assembleThreeBlocksNE a b hab hbn u₁ u₂ u₃).ofLp ⟨m, hm⟩) ^ 2
    else 0
  have hfull : (∑ i : Fin n,
      (θ.ofLp i - (assembleThreeBlocksNE a b hab hbn u₁ u₂ u₃).ofLp i) ^ 2) =
      ∑ m ∈ Finset.Ico 0 n, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [f]; rw [dite_eq_left i.2]
  have h1 : (∑ j : Fin a, ((subvec 0 a (by omega) θ).ofLp j - u₁.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico 0 a, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocksNE]
    rw [dite_eq_left (by omega)]
    simp [subvec_ofLp]
  have h2 : (∑ j : Fin (b - a), ((subvec a (b - a) (by omega) θ).ofLp j - u₂.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico a b, f m := by
    rw [Finset.sum_Ico_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ f (a + r)) (b - a)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocksNE]
    rw [dite_eq_left (by omega)]
    have hnot1 : ¬ (a + j.1 < a) := by omega
    have hlt2 : a + j.1 < b := by omega
    simp [subvec_ofLp, dite_eq_left hlt2]
  have h3 : (∑ j : Fin (n - b), ((subvec b (n - b) (by omega) θ).ofLp j - u₃.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico b n, f m := by
    rw [Finset.sum_Ico_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ f (b + r)) (n - b)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocksNE]
    rw [dite_eq_left (by omega)]
    have hnot1 : ¬ (b + j.1 < a) := by omega
    have hnot2 : ¬ (b + j.1 < b) := by omega
    simp [subvec_ofLp, dite_eq_right hnot1]
  rw [hfull, h1, h2, h3, Finset.sum_Ico_consecutive f (Nat.zero_le a) hab,
    Finset.sum_Ico_consecutive f (Nat.zero_le b) hbn]

/-- **Metric entropy of bounded three-piece non-equispaced concave sequences (Remark 3.2):**
For `IsQuasiUniformDesign x h_lo κ` (`0 < n`), `0 < B`, and `0 < ε`,
`log N(ε, boundedThreePieceNonEquispacedConcaveCone x B) ≤ C κ * n ^ (1 / 4) * √(B / ε) +`
`2 * log (n + 2)`. -/
theorem exists_log_coveringNumber_boundedThreePieceNonEquispacedConcaveCone_le :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧
      ∀ {n : ℕ}, 0 < n → ∀ {x : Fin n → ℝ} {h_lo κ : ℝ}, IsQuasiUniformDesign x h_lo κ →
        ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
          ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩
              (boundedThreePieceNonEquispacedConcaveCone x B) < ⊤,
            Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
              (boundedThreePieceNonEquispacedConcaveCone x B)).toNat : ℝ) ≤
              C κ * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) + 2 * Real.log ((n : ℝ) + 2) := by
  classical
  obtain ⟨C₁, hC₁_pos, hconv⟩ := exists_log_coveringNumber_boundedNonEquispacedConcaveCone_le
  refine ⟨fun κ ↦ 6 * C₁ κ, fun κ hκ ↦ by linarith [hC₁_pos κ hκ],
    fun {n} hn {x} {h_lo κ} hx B ε hB hε ↦ ?_⟩
  have hC₁κ_pos : 0 < C₁ κ := hC₁_pos κ hx.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set δ : ℝ := ε / (2 * √3)
  have hδ_pos : 0 < δ := by positivity
  have hblock : ∀ (m : ℕ) (hm : m ≤ n) (y : Fin m → ℝ), IsQuasiUniformDesign y h_lo κ →
      ∃ C : Finset (EuclideanSpace ℝ (Fin m)),
        (∀ u ∈ boundedNonEquispacedConcaveCone y B, ∃ c ∈ C, ‖u - c‖ ≤ δ) ∧
        1 ≤ C.card ∧
        Real.log (C.card : ℝ) ≤ (2 * C₁ κ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
    intro m hm y hy
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨{0}, fun u _ ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩, by simp, ?_⟩
      · have hu0 : u = 0 := Subsingleton.elim u 0
        simp [hu0, hδ_pos.le]
      · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · obtain ⟨hfin_m, hlog_m⟩ := hconv hm_pos hy B δ hB hδ_pos
      obtain ⟨C₀, _, hC₀_fin, hC₀_cov, hC₀_card⟩ :=
        Metric.exists_set_encard_eq_coveringNumber hfin_m.ne
      let C := hC₀_fin.toFinset
      have hC_card : (C.card : ℕ∞) =
          Metric.coveringNumber ⟨δ, hδ_pos.le⟩ (boundedNonEquispacedConcaveCone y B) := by
        rw [← Set.encard_coe_eq_coe_finsetCard C]
        simpa [C] using hC₀_card
      have hC_toNat : C.card =
          (Metric.coveringNumber ⟨δ, hδ_pos.le⟩
            (boundedNonEquispacedConcaveCone y B)).toNat := by
        rw [← hC_card, ENat.toNat_natCast]
      have hC_pos : 0 < C.card := by
        rw [hC_toNat]
        have hpos_cov : 0 < Metric.coveringNumber ⟨δ, hδ_pos.le⟩
            (boundedNonEquispacedConcaveCone y B) :=
          Metric.coveringNumber_pos_iff.mpr
            ⟨0, zero_mem_nonEquispacedConcaveCone y, fun _ : Fin m ↦ by simpa using hB.le⟩
        exact ENat.toNat_pos hpos_cov.ne' hfin_m.ne
      refine ⟨C, fun u hu ↦ ?_, hC_pos, ?_⟩
      · obtain ⟨c, hc0, hdist⟩ := hC₀_cov hu
        refine ⟨c, hC₀_fin.mem_toFinset.mpr hc0, ?_⟩
        dsimp only [Set.mem_ofPred_eq] at hdist
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal (p := ⟨δ, hδ_pos.le⟩)] at hdist
        exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hdist
      · have hm_rpow : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) (by norm_num)
        have hsqrt_δ : √(B / δ) ≤ 2 * √(B / ε) := by
          have hdiv : B / δ = (2 * √3) * (B / ε) := by
            dsimp only [δ]; field_simp [hε.ne']
          rw [hdiv, Real.sqrt_mul (by positivity)]
          have h23 : √(2 * √3) ≤ 2 := by
            have h3 : √(3 : ℝ) ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            calc √(2 * √3) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = 2 := Real.sqrt_sq (by norm_num)
          exact mul_le_mul_of_nonneg_right h23 (Real.sqrt_nonneg _)
        rw [hC_toNat]
        have h3 : 0 ≤ √(B / δ) := by positivity
        calc Real.log ((Metric.coveringNumber ⟨δ, hδ_pos.le⟩
              (boundedNonEquispacedConcaveCone y B)).toNat : ℝ)
            ≤ C₁ κ * (m : ℝ) ^ (1 / 4 : ℝ) * √(B / δ) := hlog_m
          _ ≤ (C₁ κ * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * √(B / ε)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_rpow hC₁κ_pos.le) hsqrt_δ h3 (by positivity)
          _ = (2 * C₁ κ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
  let blockCov : ∀ (a len : ℕ), a + len ≤ n → Finset (EuclideanSpace ℝ (Fin len)) :=
    fun a len h ↦ Classical.choose (hblock len (by omega) (subdesign a len h x)
      (isQuasiUniformDesign_subdesign a len h hx))
  have blockCov_spec : ∀ (a len : ℕ) (h : a + len ≤ n),
      (∀ u ∈ boundedNonEquispacedConcaveCone (subdesign a len h x) B,
        ∃ c ∈ blockCov a len h, ‖u - c‖ ≤ δ) ∧
      1 ≤ (blockCov a len h).card ∧
      Real.log ((blockCov a len h).card : ℝ) ≤
        (2 * C₁ κ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) :=
    fun a len h ↦ Classical.choose_spec (hblock len (by omega) (subdesign a len h x)
      (isQuasiUniformDesign_subdesign a len h hx))
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 ≤ p.2)
  let pieceNet : ℕ × ℕ → Finset (EuclideanSpace ℝ (Fin n)) := fun p ↦
    if hp : p.1 ≤ p.2 ∧ p.2 ≤ n then
      ((blockCov 0 p.1 (by omega)) ×ˢ (blockCov p.1 (p.2 - p.1) (by omega)) ×ˢ
        (blockCov p.2 (n - p.2) (by omega))).image
          (fun t ↦ assembleThreeBlocksNE p.1 p.2 hp.1 hp.2 t.1 t.2.1 t.2.2)
    else ∅
  let allNet : Finset (EuclideanSpace ℝ (Fin n)) := pairs.biUnion pieceNet
  have hall_cov : Metric.IsCover (⟨ε / 2, by positivity⟩ : ℝ≥0)
      (boundedThreePieceNonEquispacedConcaveCone x B)
      (allNet : Set (EuclideanSpace ℝ (Fin n))) := by
    intro θ hθ
    rcases hθ.1 with ⟨a, b, hab, hbn, h1, h2, h3⟩
    have hb1 : subvec 0 a (by omega) θ ∈
        boundedNonEquispacedConcaveCone (subdesign 0 a (by omega) x) B := ⟨h1, fun j ↦ hθ.2 _⟩
    have hb2 : subvec a (b - a) (by omega) θ ∈
        boundedNonEquispacedConcaveCone (subdesign a (b - a) (by omega) x) B :=
      ⟨h2, fun j ↦ hθ.2 _⟩
    have hb3 : subvec b (n - b) (by omega) θ ∈
        boundedNonEquispacedConcaveCone (subdesign b (n - b) (by omega) x) B :=
      ⟨h3, fun j ↦ hθ.2 _⟩
    obtain ⟨u₁, hu₁_mem, hu₁_d⟩ := (blockCov_spec 0 a (by omega)).1 _ hb1
    obtain ⟨u₂, hu₂_mem, hu₂_d⟩ := (blockCov_spec a (b - a) (by omega)).1 _ hb2
    obtain ⟨u₃, hu₃_mem, hu₃_d⟩ := (blockCov_spec b (n - b) (by omega)).1 _ hb3
    have hp_mem : (a, b) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hab⟩
    let w := assembleThreeBlocksNE a b hab hbn u₁ u₂ u₃
    have hw_piece : w ∈ pieceNet (a, b) := by
      dsimp only [pieceNet]
      rw [dite_eq_left ⟨hab, hbn⟩]
      exact Finset.mem_image.mpr ⟨(u₁, u₂, u₃),
        Finset.mem_product.mpr ⟨hu₁_mem, Finset.mem_product.mpr ⟨hu₂_mem, hu₃_mem⟩⟩, rfl⟩
    refine ⟨w, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, hw_piece⟩), ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [edist_dist, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal (p := (⟨ε / 2, by positivity⟩ : ℝ≥0))]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖θ - w‖ ≤ ε / 2
    have hnorm_sq : ‖θ - w‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      dsimp only [w]
      rw [norm_sub_assembleThreeBlocksNE_sq]
      have hs1 : ‖subvec 0 a (by omega) θ - u₁‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₁_d 2
      have hs2 : ‖subvec a (b - a) (by omega) θ - u₂‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₂_d 2
      have hs3 : ‖subvec b (n - b) (by omega) θ - u₃‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₃_d 2
      have h3δ : 3 * δ ^ 2 = (ε / 2) ^ 2 := by
        dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  let r_half : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hr2 : 2 * r_half = ⟨ε, hε.le⟩ := by apply Subtype.ext; change (2 : ℝ) * (ε / 2) = ε; ring
  have hcov_le : Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceNonEquispacedConcaveCone x B) ≤ (allNet.card : ℕ∞) :=
    calc Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceNonEquispacedConcaveCone x B)
        = Metric.coveringNumber (2 * r_half) (boundedThreePieceNonEquispacedConcaveCone x B) := by
          rw [hr2]
      _ ≤ Metric.externalCoveringNumber r_half
            (boundedThreePieceNonEquispacedConcaveCone x B) :=
          Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ (allNet : Set (EuclideanSpace ℝ (Fin n))).encard :=
          hall_cov.externalCoveringNumber_le_encard
      _ = (allNet.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard allNet
  have hfin : Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceNonEquispacedConcaveCone x B) < ⊤ :=
    hcov_le.trans_lt (ENat.natCast_lt_top _)
  refine ⟨hfin, ?_⟩
  have hpos : 0 < Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceNonEquispacedConcaveCone x B) :=
    Metric.coveringNumber_pos_iff.mpr
      ⟨0, nonEquispacedConcaveCone_subset_threePiece x (zero_mem_nonEquispacedConcaveCone x),
        fun _ : Fin n ↦ by simpa using hB.le⟩
  have hto_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceNonEquispacedConcaveCone x B)).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_pos hpos.ne' hfin.ne
  have hto_le : ((Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceNonEquispacedConcaveCone x B)).toNat : ℝ) ≤ (allNet.card : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le
  set E : ℝ := (2 * C₁ κ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
  have hpiece_card : ∀ p ∈ pairs, (pieceNet p).card ≤ Real.exp (3 * E) := fun p hp ↦ by
    have hp_cond := (Finset.mem_filter.mp hp).2
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have ha_le : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_prod.1)
    have hb_le : p.2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_prod.2)
    have hp_ok : p.1 ≤ p.2 ∧ p.2 ≤ n := ⟨hp_cond, hb_le⟩
    dsimp only [pieceNet]
    rw [dite_eq_left hp_ok]
    have hc_nat : (((blockCov 0 p.1 (by omega)) ×ˢ
          (blockCov p.1 (p.2 - p.1) (by omega)) ×ˢ
          (blockCov p.2 (n - p.2) (by omega))).image
            (fun t ↦ assembleThreeBlocksNE p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card ≤
        (blockCov 0 p.1 (by omega)).card * (blockCov p.1 (p.2 - p.1) (by omega)).card *
          (blockCov p.2 (n - p.2) (by omega)).card := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_product, Nat.mul_assoc]
    have hc_real : ((((blockCov 0 p.1 (by omega)) ×ˢ
          (blockCov p.1 (p.2 - p.1) (by omega)) ×ˢ
          (blockCov p.2 (n - p.2) (by omega))).image
            (fun t ↦ assembleThreeBlocksNE p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card :
          ℝ) ≤
        ((blockCov 0 p.1 (by omega)).card : ℝ) *
          ((blockCov p.1 (p.2 - p.1) (by omega)).card : ℝ) *
          ((blockCov p.2 (n - p.2) (by omega)).card : ℝ) := by exact_mod_cast hc_nat
    have hl1 : ((blockCov 0 p.1 (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp
        (by exact_mod_cast (blockCov_spec 0 p.1 (by omega)).2.1)).mp
        (blockCov_spec 0 p.1 (by omega)).2.2
    have hl2 : ((blockCov p.1 (p.2 - p.1) (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp
        (by exact_mod_cast (blockCov_spec p.1 (p.2 - p.1) (by omega)).2.1)).mp
        (blockCov_spec p.1 (p.2 - p.1) (by omega)).2.2
    have hl3 : ((blockCov p.2 (n - p.2) (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp
        (by exact_mod_cast (blockCov_spec p.2 (n - p.2) (by omega)).2.1)).mp
        (blockCov_spec p.2 (n - p.2) (by omega)).2.2
    have hprod12 : ((blockCov 0 p.1 (by omega)).card : ℝ) *
        ((blockCov p.1 (p.2 - p.1) (by omega)).card : ℝ) ≤ Real.exp E * Real.exp E :=
      mul_le_mul hl1 hl2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
    calc ((((blockCov 0 p.1 (by omega)) ×ˢ (blockCov p.1 (p.2 - p.1) (by omega)) ×ˢ
          (blockCov p.2 (n - p.2) (by omega))).image
            (fun t ↦ assembleThreeBlocksNE p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card : ℝ)
        ≤ ((blockCov 0 p.1 (by omega)).card : ℝ) *
            ((blockCov p.1 (p.2 - p.1) (by omega)).card : ℝ) *
            ((blockCov p.2 (n - p.2) (by omega)).card : ℝ) := hc_real
      _ ≤ (Real.exp E * Real.exp E) * Real.exp E :=
          mul_le_mul hprod12 hl3 (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (3 * E) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hall_le : (allNet.card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * Real.exp (3 * E) := by
    have hbu : (allNet.card : ℝ) ≤ ∑ p ∈ pairs, ((pieceNet p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hpairs : (pairs.card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
      have hc : pairs.card ≤ (n + 1) * (n + 1) :=
        (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
      have hcr : (pairs.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      push_cast at hcr
      nlinarith
    calc (allNet.card : ℝ)
        ≤ ∑ p ∈ pairs, ((pieceNet p).card : ℝ) := hbu
      _ ≤ ∑ _p ∈ pairs, Real.exp (3 * E) := Finset.sum_le_sum hpiece_card
      _ = (pairs.card : ℝ) * Real.exp (3 * E) := by simp
      _ ≤ ((n : ℝ) + 2) ^ 2 * Real.exp (3 * E) :=
          mul_le_mul_of_nonneg_right hpairs (Real.exp_nonneg _)
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      boundedThreePieceNonEquispacedConcaveCone x B :=
    ⟨nonEquispacedConcaveCone_subset_threePiece x (zero_mem_nonEquispacedConcaveCone x),
      fun _ : Fin n ↦ by simpa using hB.le⟩
  calc Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedThreePieceNonEquispacedConcaveCone x B)).toNat : ℝ)
      ≤ Real.log (allNet.card : ℝ) := Real.log_le_log hto_pos hto_le
    _ ≤ Real.log (((n : ℝ) + 2) ^ 2 * Real.exp (3 * E)) :=
        Real.log_le_log (by exact_mod_cast (Finset.card_pos.mpr (by
          obtain ⟨w, hw, _⟩ := hall_cov hzero_mem; exact ⟨w, hw⟩))) hall_le
    _ = 2 * Real.log ((n : ℝ) + 2) + 3 * E := by
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
        push_cast; ring
    _ = (6 * C₁ κ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) + 2 * Real.log ((n : ℝ) + 2) := by
        dsimp only [E]; ring

end Papers.arxiv_1512_04658
