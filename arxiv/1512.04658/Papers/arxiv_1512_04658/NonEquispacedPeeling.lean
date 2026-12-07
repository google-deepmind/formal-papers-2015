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

public import PaperLib.Statistics.Nonparametric.ConvexProjection
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1512_04658.Defs
public import Papers.arxiv_1512_04658.NonEquispacedCone
public import Papers.arxiv_1512_04658.NonEquispacedInterp

import Papers.arxiv_1512_04658.TruncationPeeling

/-!
# Non-Equispaced Truncated Candidate Set and Dyadic Excursion Peeling (Remark 3.2)

Two-sided sequence truncation into three-piece non-equispaced concave cones and dyadic excursion
peeling over `modeNonEquispacedConcaveCone` in Sabyasachi Chatterjee, *"An Improved Global Risk
Bound in Concave Regression"*
([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), Remark 3.2):

1. `truncatedCandidateSetNonEquispaced`, boundedness, diameter `≤ 2 * t`, and midpoint-centering
   inclusion into `boundedThreePieceNonEquispacedConcaveCone`.
2. `gaussSupSet_modeNonEquispacedConcaveCone_le_add_truncated`: splitting the localized supremum on
   `modeNonEquispacedConcaveCone x k` into truncation residual and bounded candidate set.
3. `integral_sSup_inner_sub_truncateSeq_nonEquispaced_le_div_sixteen`: `t ^ 2 / 16` residual bound
   at `L = 256 * σ` via dyadic shell peeling.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`, Remark 3.2, line 455, extending Subsection 3.2
truncation peeling).
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

/-! ### 1. Non-equispaced truncated candidate set and localized splitting -/

/-- Truncated three-piece non-equispaced concave candidate set around `θstar`. -/
@[expose] def truncatedCandidateSetNonEquispaced {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (θstar : EuclideanSpace ℝ (Fin n)) (L t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ threePieceNonEquispacedConcaveCone x |
    (∀ i : Fin n, θstar.ofLp ⟨0, hn⟩ - L ≤ θ.ofLp i) ∧
    (∀ i : Fin n, θ.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) ∧
    ‖θ - θstar‖ ≤ t}

/-- Unfolding equation for `truncatedCandidateSetNonEquispaced`. -/
theorem truncatedCandidateSetNonEquispaced_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (θstar : EuclideanSpace ℝ (Fin n)) (L t : ℝ) :
    truncatedCandidateSetNonEquispaced hn x θstar L t =
      {θ ∈ threePieceNonEquispacedConcaveCone x |
        (∀ i : Fin n, θstar.ofLp ⟨0, hn⟩ - L ≤ θ.ofLp i) ∧
        (∀ i : Fin n, θ.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) ∧
        ‖θ - θstar‖ ≤ t} := rfl

/-- Any nondecreasing `θstar ∈ nonEquispacedConcaveCone x` belongs to
`truncatedCandidateSetNonEquispaced hn x θstar L t` for `0 ≤ L` and `0 ≤ t`. -/
theorem self_mem_truncatedCandidateSetNonEquispaced {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {θstar : EuclideanSpace ℝ (Fin n)} (hθstar : θstar ∈ nonEquispacedConcaveCone x)
    (hmono : Monotone θstar.ofLp) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    θstar ∈ truncatedCandidateSetNonEquispaced hn x θstar L t := by
  refine ⟨nonEquispacedConcaveCone_subset_threePiece x hθstar, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, hn⟩ : Fin n) ≤ i)]
  · linarith [hmono (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨n - 1, by omega⟩)]
  · simpa using ht

/-- `truncatedCandidateSetNonEquispaced hn x θstar L t` is Metric-bounded. -/
theorem isBounded_truncatedCandidateSetNonEquispaced {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (θstar : EuclideanSpace ℝ (Fin n)) (L t : ℝ) :
    Bornology.IsBounded (truncatedCandidateSetNonEquispaced hn x θstar L t) :=
  Metric.isBounded_closedBall.subset fun _ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ.2.2.2

/-- Diameter of `truncatedCandidateSetNonEquispaced hn x θstar L t` is at most `2 * t`. -/
theorem diam_truncatedCandidateSetNonEquispaced_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (θstar : EuclideanSpace ℝ (Fin n)) (L : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Metric.diam (truncatedCandidateSetNonEquispaced hn x θstar L t) ≤ 2 * t :=
  (Metric.diam_mono
    (fun _ hθ ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ.2.2.2)
    Metric.isBounded_closedBall).trans (Metric.diam_closedBall ht)

/-- Midpoint-centering inclusion into `boundedThreePieceNonEquispacedConcaveCone`. -/
theorem truncatedCandidateSetNonEquispaced_subset_shift {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) (L t : ℝ) :
    truncatedCandidateSetNonEquispaced hn x θstar L t ⊆
      (fun u ↦ u + ((θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2) • onesVec n) ''
        boundedThreePieceNonEquispacedConcaveCone x (vecRange θstar / 2 + L) := by
  intro θ hθ
  set c := (θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2
  refine ⟨θ + (-c) • onesVec n,
    ⟨add_const_mem_threePieceNonEquispacedConcaveCone hθ.1 (-c), fun i ↦ ?_⟩, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_ofLp, mul_one,
      ← sub_eq_add_neg]
    exact abs_sub_midpoint_le_half_vecRange_add hn hmono (hθ.2.1 i) (hθ.2.2.1 i)
  · dsimp only; rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

private lemma bddAbove_image_inner_sub_truncateSeq_ne {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (k : Fin n) {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
      (modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t)) := by
  refine ⟨t * ‖w‖, ?_⟩
  rintro _ ⟨θ, ⟨_, hball⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hnorm : ‖θ - truncateSeq hn θstar L θ‖ ≤ t :=
    (norm_sub_truncateSeq_le hn hmono hL θ).trans hball
  exact (real_inner_le_norm w _).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg w)).trans_eq (mul_comm _ _))

private lemma lipschitzWith_sSup_inner_sub_truncateSeq_ne {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (k : Fin n) {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp)
    {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal t) (fun w : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
        (modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t))) := by
  set S := modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    sSup ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal t ht, Real.dist_eq, dist_eq_norm]
  rcases S.eq_empty_or_nonempty with he | hne
  · simp only [he, Set.image_empty, Real.sSup_empty, sub_self, abs_zero]; positivity
  · have hsub : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin n), g u₁ - g u₂ ≤ t * ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hball : ‖θ - θstar‖ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
      have hres : ‖θ - truncateSeq hn θstar L θ‖ ≤ t :=
        (norm_sub_truncateSeq_le hn hmono hL θ).trans hball
      have hle2 : ⟪u₂, θ - truncateSeq hn θstar L θ⟫_ℝ ≤ g u₂ :=
        le_csSup (bddAbove_image_inner_sub_truncateSeq_ne hn x k hmono hL t u₂) ⟨θ, hθ, rfl⟩
      have hdiff : ⟪u₁ - u₂, θ - truncateSeq hn θstar L θ⟫_ℝ ≤ t * ‖u₁ - u₂‖ :=
        (real_inner_le_norm (u₁ - u₂) _).trans
          ((mul_le_mul_of_nonneg_left hres (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hsplit : ⟪u₁, θ - truncateSeq hn θstar L θ⟫_ℝ =
          ⟪u₂, θ - truncateSeq hn θstar L θ⟫_ℝ + ⟪u₁ - u₂, θ - truncateSeq hn θstar L θ⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    exact abs_sub_le_iff.mpr ⟨hsub w₁ w₂, by simpa [norm_sub_rev] using hsub w₂ w₁⟩

/-- Expected localized Gaussian width decomposition on `modeNonEquispacedConcaveCone x k`. -/
theorem gaussSupSet_modeNonEquispacedConcaveCone_le_add_truncated
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hθstar : θstar ∈ nonEquispacedConcaveCone x)
    (hmono : Monotone θstar.ofLp) {L t σ : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    gaussSupSet P z (modeNonEquispacedConcaveCone x k) θstar t ≤
      ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
          (modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t)) ∂P +
        ∫ ω, sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) ''
          truncatedCandidateSetNonEquispaced hn x θstar L t) ∂P := by
  set S := modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t
  set A' := truncatedCandidateSetNonEquispaced hn x θstar L t
  have hθstar_mem : θstar ∈ A' :=
    self_mem_truncatedCandidateSetNonEquispaced hn hθstar hmono hL ht
  have hA'_bdd : Bornology.IsBounded A' :=
    isBounded_truncatedCandidateSetNonEquispaced hn x θstar L t
  have hint_lhs : Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' S)) P :=
    ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw
      (Optimization.lipschitzWith_localizedInnerSup (modeNonEquispacedConcaveCone x k) θstar ht)
  have hint_res :
      Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)) P :=
    ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw
      (lipschitzWith_sSup_inner_sub_truncateSeq_ne hn x k hmono hL ht)
  have hint_cand : Integrable (fun ω ↦ sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A')) P :=
    ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord hA'_bdd hθstar_mem hσ hindep hlaw
  have hbdd_cand : ∀ w : EuclideanSpace ℝ (Fin n),
      BddAbove ((fun θ' ↦ ⟪w, θ' - θstar⟫_ℝ) '' A') := fun w ↦ by
    refine ⟨t * ‖w‖, ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    exact (real_inner_le_norm w _).trans
      ((mul_le_mul_of_nonneg_left hθ'.2.2.2 (norm_nonneg w)).trans_eq (mul_comm _ _))
  have hpt : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' S) ≤
      sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S) +
        sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') := fun ω ↦ by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, Set.image_empty, Real.sSup_empty, zero_add]
      exact le_csSup (hbdd_cand (z ω)) ⟨θstar, hθstar_mem, by simp⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hball : ‖θ - θstar‖ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
      have htrunc_mem : truncateSeq hn θstar L θ ∈ A' :=
        ⟨truncateSeq_mem_threePieceNonEquispacedConcaveCone hn hx hmono hL hθ.1.1,
          fun i ↦ (truncateSeq_ofLp_mem_Icc hn hmono hL θ i).1,
          fun i ↦ (truncateSeq_ofLp_mem_Icc hn hmono hL θ i).2,
          (norm_truncateSeq_sub_le hn hmono hL θ).trans hball⟩
      have h1 : ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ ≤
          sSup ((fun u ↦ ⟪z ω, u - truncateSeq hn θstar L u⟫_ℝ) '' S) :=
        le_csSup (bddAbove_image_inner_sub_truncateSeq_ne hn x k hmono hL t (z ω)) ⟨θ, hθ, rfl⟩
      have h2 : ⟪z ω, truncateSeq hn θstar L θ - θstar⟫_ℝ ≤
          sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') :=
        le_csSup (hbdd_cand (z ω)) ⟨truncateSeq hn θstar L θ, htrunc_mem, rfl⟩
      have hsplit : ⟪z ω, θ - θstar⟫_ℝ =
          ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ +
            ⟪z ω, truncateSeq hn θstar L θ - θstar⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      linarith
  rw [gaussSupSet_def, ← integral_add hint_res hint_cand]
  exact integral_mono hint_lhs (hint_res.add hint_cand) hpt

/-! ### 2. Dyadic excursion peeling for the truncation residual -/

private lemma exists_dyadic_shell_ne {L t d : ℝ} (hL : 0 < L) (hLd : L < d) (hdt : d ≤ t) :
    ∃ j ∈ Finset.range ⌈t / L⌉₊, (2 : ℝ) ^ j * L < d ∧ d ≤ (2 : ℝ) ^ (j + 1) * L := by
  classical
  set J : ℕ := ⌈t / L⌉₊
  have ht_lt : t < (2 : ℝ) ^ J * L := by
    have h1 : t / L ≤ (J : ℝ) := Nat.le_ceil (t / L)
    have h2 : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast J.lt_two_pow_self
    exact (div_lt_iff₀ hL).mp (h1.trans_lt h2)
  have hJ_pos : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · exfalso; rw [h0, pow_zero, one_mul] at ht_lt; linarith
    · exact hpos
  have hex : ∃ j : ℕ, d ≤ (2 : ℝ) ^ (j + 1) * L :=
    ⟨J - 1, by rw [Nat.sub_add_cancel hJ_pos]; exact (hdt.trans_lt ht_lt).le⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_le : j₀ ≤ J - 1 := Nat.find_min' hex
    (by rw [Nat.sub_add_cancel hJ_pos]; exact (hdt.trans_lt ht_lt).le)
  refine ⟨j₀, Finset.mem_range.mpr (by omega), ?_, Nat.find_spec hex⟩
  cases h : j₀ with
  | zero => simpa using hLd
  | succ m =>
    have hmin := Nat.find_min hex (show m < j₀ by omega)
    exact not_le.mp hmin

private def tailFinsetNE (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 < m ∨ n - m ≤ i.1)

private def modeFinsetNE (n : ℕ) (k : Fin n) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1 + m ∧ i.1 < k.1 + m)

private lemma card_tailFinsetNE_le (n m : ℕ) : (tailFinsetNE n m).card ≤ 2 * m := by
  let Lset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < m)
  let Rset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  have hsub : tailFinsetNE n m ⊆ Lset ∪ Rset := fun i hi ↦ by
    simp only [tailFinsetNE, Lset, Rset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi ⊢; exact hi
  have hL : Lset.card ≤ m := by
    let f : {i // i ∈ Lset} → Fin m := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
    have hf : Function.Injective f := fun x₁ x₂ h ↦
      Subtype.ext (Fin.ext (by simpa [f] using Fin.ext_iff.mp h))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hR : Rset.card ≤ m := by
    let f : {i // i ∈ Rset} → Fin m := fun y ↦
      ⟨y.1.1 - (n - m), by have := (Finset.mem_filter.mp y.2).2; have := y.1.2; omega⟩
    have hf : Function.Injective f := fun x₁ x₂ h ↦ by
      have hx₁ := (Finset.mem_filter.mp x₁.2).2
      have hx₂ := (Finset.mem_filter.mp x₂.2).2
      have heq : x₁.1.1 - (n - m) = x₂.1.1 - (n - m) := Fin.ext_iff.mp h
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  calc (tailFinsetNE n m).card ≤ (Lset ∪ Rset).card := Finset.card_le_card hsub
    _ ≤ Lset.card + Rset.card := Finset.card_union_le Lset Rset
    _ ≤ m + m := Nat.add_le_add hL hR
    _ = 2 * m := (Nat.two_mul m).symm

private lemma card_modeFinsetNE_le (n : ℕ) (k : Fin n) (m : ℕ) :
    (modeFinsetNE n k m).card ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : modeFinsetNE n k 0 = ∅ := by
      ext i; simp only [modeFinsetNE, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; omega
    simp [hemp]
  · let f : {i // i ∈ modeFinsetNE n k m} → Fin (2 * m) := fun y ↦
      ⟨y.1.1 + m - (k.1 + 1), by have := (Finset.mem_filter.mp y.2).2; omega⟩
    have hf : Function.Injective f := fun x₁ x₂ h ↦ by
      have hx₁ := (Finset.mem_filter.mp x₁.2).2
      have hx₂ := (Finset.mem_filter.mp x₂.2).2
      have heq : x₁.1.1 + m - (k.1 + 1) = x₂.1.1 + m - (k.1 + 1) := Fin.ext_iff.mp h
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private lemma ncard_excursion_le_floor_ne {n : ℕ} {θ θstar : EuclideanSpace ℝ (Fin n)} {t r : ℝ}
    (hr : 0 < r) (hdist : ‖θ - θstar‖ ≤ t) :
    {i : Fin n | r < |θ.ofLp i - θstar.ofLp i|}.ncard ≤ ⌊t ^ 2 / r ^ 2⌋₊ := by
  have hmul : (({i : Fin n | r < |θ.ofLp i - θstar.ofLp i|}.ncard : ℕ) : ℝ) * r ^ 2 ≤ t ^ 2 :=
    (ncard_lt_abs_sub_mul_sq_le θ θstar hr.le).trans (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
  exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ (pow_pos hr 2)).mpr hmul)

private lemma inner_sub_truncateSeq_ne_le_dyadic_sum {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : StrictMono x) (k : Fin n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L t : ℝ} (hL : 0 < L) (w : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t) :
    let v : ℕ → ℕ := fun j ↦ ⌊t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)⌋₊
    ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ ≤
      ∑ j ∈ Finset.range ⌈t / L⌉₊, (2 : ℝ) ^ (j + 1) * L *
        ((∑ i ∈ tailFinsetNE n (v j), |w.ofLp i|) +
          (∑ i ∈ modeFinsetNE n k (v j), |w.ofLp i|)) := by
  intro v
  set J : ℕ := ⌈t / L⌉₊
  set lo : ℝ := θstar.ofLp ⟨0, hn⟩ - L
  set hi : ℝ := θstar.ofLp ⟨n - 1, by omega⟩ + L
  have hlo_hi : lo ≤ hi := by
    dsimp only [lo, hi]
    linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, hn⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)]
  have hdist : ‖θ - θstar‖ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
  have hv_card : ∀ j : ℕ,
      {i : Fin n | (2 : ℝ) ^ j * L < |θ.ofLp i - θstar.ofLp i|}.ncard ≤ v j := fun j ↦ by
    have hr_sq : ((2 : ℝ) ^ j * L) ^ 2 = (2 : ℝ) ^ (2 * j) * L ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    have hnc := ncard_excursion_le_floor_ne (r := (2 : ℝ) ^ j * L) (by positivity) hdist
    rwa [hr_sq] at hnc
  have hlow_mem : ∀ (j : ℕ) (i : Fin n),
      θ.ofLp i < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L → i ∈ tailFinsetNE n (v j) := by
    intro j i hi_lt
    have hsub_exc : {m : Fin n | θ.ofLp m < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L} ⊆
        {m : Fin n | (2 : ℝ) ^ j * L < |θ.ofLp m - θstar.ofLp m|} := fun m hm ↦ by
      rw [Set.mem_ofPred_eq] at hm ⊢
      have hm0 : θstar.ofLp ⟨0, hn⟩ ≤ θstar.ofLp m := hmono (Fin.le_def.mpr (Nat.zero_le _))
      exact (by linarith : (2 : ℝ) ^ j * L < θstar.ofLp m - θ.ofLp m).trans_le
        ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have hnc : {m : Fin n | θ.ofLp m < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L}.ncard ≤ v j :=
      (Set.ncard_le_ncard hsub_exc (Set.toFinite _)).trans (hv_card j)
    simpa [tailFinsetNE] using sublevel_subset_tails_of_mem_nonEquispacedConcaveCone hx hθ.1.1 hnc
      hi_lt
  have hhigh_mem : ∀ (j : ℕ) (i : Fin n),
      θstar.ofLp ⟨n - 1, by omega⟩ + (2 : ℝ) ^ j * L < θ.ofLp i →
      i ∈ modeFinsetNE n k (v j) := by
    intro j i hi_gt
    have hsub_exc : {m : Fin n | θstar.ofLp ⟨n - 1, by omega⟩ + (2 : ℝ) ^ j * L < θ.ofLp m} ⊆
        {m : Fin n | (2 : ℝ) ^ j * L < |θ.ofLp m - θstar.ofLp m|} := fun m hm ↦ by
      rw [Set.mem_ofPred_eq] at hm ⊢
      have hmn : θstar.ofLp m ≤ θstar.ofLp ⟨n - 1, by omega⟩ :=
        hmono (Fin.le_def.mpr (by dsimp; omega))
      exact (by linarith : (2 : ℝ) ^ j * L < θ.ofLp m - θstar.ofLp m).trans_le (le_abs_self _)
    have hnc :
        {m : Fin n | θstar.ofLp ⟨n - 1, by omega⟩ + (2 : ℝ) ^ j * L < θ.ofLp m}.ncard ≤ v j :=
      (Set.ncard_le_ncard hsub_exc (Set.toFinite _)).trans (hv_card j)
    simpa [modeFinsetNE] using
      superlevel_subset_interval_of_mem_modeNonEquispacedConcaveCone hx hθ.1 hnc hi_gt
  let term : ℕ → Fin n → ℝ := fun j i ↦
    (2 : ℝ) ^ (j + 1) * L *
      ((if i ∈ tailFinsetNE n (v j) then |w.ofLp i| else 0) +
        (if i ∈ modeFinsetNE n k (v j) then |w.ofLp i| else 0))
  have hrhs_eq : (∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinsetNE n (v j), |w.ofLp i|) +
        (∑ i ∈ modeFinsetNE n k (v j), |w.ofLp i|))) =
      ∑ i : Fin n, ∑ j ∈ Finset.range J, term j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [term, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [hrhs_eq, PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, truncateSeq_ofLp]
  have hterm_nn : ∀ j ∈ Finset.range J, 0 ≤ term j i := fun j _ ↦ by
    dsimp only [term]
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
  rcases lt_or_ge (θ.ofLp i) lo with hlt_lo | hge_lo
  · rw [max_eq_right hlt_lo.le, min_eq_left hlo_hi]
    set d₁ : ℝ := θstar.ofLp ⟨0, hn⟩ - θ.ofLp i
    have hd₁_gt : L < d₁ := by dsimp only [d₁]; dsimp only [lo] at hlt_lo; linarith
    have hd₁_le : d₁ ≤ t := by
      have hi0 : θstar.ofLp ⟨0, hn⟩ ≤ θstar.ofLp i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      have hcoord : |θ.ofLp i - θstar.ofLp i| ≤ ‖θ - θstar‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (θ - θstar) i
      have h1 : d₁ ≤ θstar.ofLp i - θ.ofLp i := by dsimp only [d₁]; linarith
      exact h1.trans (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (hcoord.trans hdist))
    obtain ⟨j₀, hj₀_mem, hj₀_lo, hj₀_hi⟩ := exists_dyadic_shell_ne hL hd₁_gt hd₁_le
    have hi_tail : i ∈ tailFinsetNE n (v j₀) :=
      hlow_mem j₀ i (by dsimp only [d₁] at hj₀_lo; linarith)
    have hprod_le : (θ.ofLp i - lo) * w.ofLp i ≤ (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| := by
      have habs : |θ.ofLp i - lo| ≤ (2 : ℝ) ^ (j₀ + 1) * L := by
        rw [abs_of_neg (sub_neg.mpr hlt_lo)]
        dsimp only [lo]; dsimp only [d₁] at hj₀_hi; linarith
      calc (θ.ofLp i - lo) * w.ofLp i
          ≤ |(θ.ofLp i - lo) * w.ofLp i| := le_abs_self _
        _ = |θ.ofLp i - lo| * |w.ofLp i| := abs_mul _ _
        _ ≤ (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    refine hprod_le.trans ((?_: (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| ≤ term j₀ i).trans
      (Finset.single_le_sum hterm_nn hj₀_mem))
    dsimp only [term]; rw [ite_eq_left hi_tail]
    have hmode_nn : 0 ≤ (if i ∈ modeFinsetNE n k (v j₀) then |w.ofLp i| else 0) := by
      split_ifs <;> positivity
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) * L by positivity]
  · rw [max_eq_left hge_lo]
    rcases le_or_gt (θ.ofLp i) hi with hle_hi | hgt_hi
    · rw [min_eq_left hle_hi, sub_self, zero_mul]
      exact Finset.sum_nonneg hterm_nn
    · rw [min_eq_right hgt_hi.le]
      set d₂ : ℝ := θ.ofLp i - θstar.ofLp ⟨n - 1, by omega⟩
      have hd₂_gt : L < d₂ := by dsimp only [d₂]; dsimp only [hi] at hgt_hi; linarith
      have hd₂_le : d₂ ≤ t := by
        have hin : θstar.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ :=
          hmono (Fin.le_def.mpr (by dsimp; omega))
        have hcoord : |θ.ofLp i - θstar.ofLp i| ≤ ‖θ - θstar‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (θ - θstar) i
        have h1 : d₂ ≤ θ.ofLp i - θstar.ofLp i := by dsimp only [d₂]; linarith
        exact h1.trans ((le_abs_self _).trans (hcoord.trans hdist))
      obtain ⟨j₀, hj₀_mem, hj₀_lo, hj₀_hi⟩ := exists_dyadic_shell_ne hL hd₂_gt hd₂_le
      have hi_mode : i ∈ modeFinsetNE n k (v j₀) :=
        hhigh_mem j₀ i (by dsimp only [d₂] at hj₀_lo; linarith)
      have hprod_le : (θ.ofLp i - hi) * w.ofLp i ≤ (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| := by
        have habs : |θ.ofLp i - hi| ≤ (2 : ℝ) ^ (j₀ + 1) * L := by
          rw [abs_of_pos (sub_pos.mpr hgt_hi)]
          dsimp only [hi]; dsimp only [d₂] at hj₀_hi; linarith
        calc (θ.ofLp i - hi) * w.ofLp i
            ≤ |(θ.ofLp i - hi) * w.ofLp i| := le_abs_self _
          _ = |θ.ofLp i - hi| * |w.ofLp i| := abs_mul _ _
          _ ≤ (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| :=
              mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      refine hprod_le.trans ((?_: (2 : ℝ) ^ (j₀ + 1) * L * |w.ofLp i| ≤ term j₀ i).trans
        (Finset.single_le_sum hterm_nn hj₀_mem))
      dsimp only [term]; rw [ite_eq_left hi_mode]
      have htail_nn : 0 ≤ (if i ∈ tailFinsetNE n (v j₀) then |w.ofLp i| else 0) := by
        split_ifs <;> positivity
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) * L by positivity]

private lemma sum_range_half_pow_le_two_ne (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) J
  rw [show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring] at hgeom
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

/-- Non-equispaced dyadic excursion peeling bound (`L = 256 * σ`), yielding `≤ t ^ 2 / 16`. -/
theorem integral_sSup_inner_sub_truncateSeq_nonEquispaced_le_div_sixteen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : StrictMono x) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < σ) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar (256 * σ) θ⟫_ℝ) ''
        (modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t)) ∂P ≤
      t ^ 2 / 16 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set L : ℝ := 256 * σ
  have hL : 0 < L := by dsimp only [L]; positivity
  set S := modeNonEquispacedConcaveCone x k ∩ Metric.closedBall θstar t
  set J : ℕ := ⌈t / L⌉₊
  let v : ℕ → ℕ := fun j ↦ ⌊t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)⌋₊
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinsetNE n (v j), |w.ofLp i|) + (∑ i ∈ modeFinsetNE n k (v j), |w.ofLp i|))
  have hU_nn : ∀ w, 0 ≤ U w := fun w ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hpt : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S) ≤ U (z ω) := by
    intro ω
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, Set.image_empty, Real.sSup_empty]; exact hU_nn (z ω)
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact inner_sub_truncateSeq_ne_le_dyadic_sum hn hx k hmono hL (z ω) hθ
  have hint_lhs :
      Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)) P :=
    ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ.le hindep hlaw
      (lipschitzWith_sSup_inner_sub_truncateSeq_ne hn x k hmono hL.le ht)
  have hint_abs : ∀ i : Fin n, Integrable (fun ω ↦ |(z ω).ofLp i|) P :=
    fun i ↦ (integral_abs_coord_le hσ.le hlaw i).1
  have hle_abs : ∀ i : Fin n, ∫ ω, |(z ω).ofLp i| ∂P ≤ σ :=
    fun i ↦ (integral_abs_coord_le hσ.le hlaw i).2
  let shellFn : ℕ → Ω → ℝ := fun j ω ↦
    (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinsetNE n (v j), |(z ω).ofLp i|) +
        (∑ i ∈ modeFinsetNE n k (v j), |(z ω).ofLp i|))
  have hshell_int : ∀ j ∈ Finset.range J, Integrable (shellFn j) P := fun j _ ↦
    ((integrable_finsetSum _ fun i _ ↦ hint_abs i).add
      (integrable_finsetSum _ fun i _ ↦ hint_abs i)).const_mul _
  have hint_U : Integrable (fun ω ↦ U (z ω)) P :=
    (integrable_finsetSum (Finset.range J) hshell_int).congr
      (.of_forall fun ω ↦ by simp [U, shellFn])
  have hshell_le : ∀ j ∈ Finset.range J,
      ∫ ω, shellFn j ω ∂P ≤ (8 * t ^ 2 * σ / L) * (1 / 2 : ℝ) ^ j := by
    intro j _
    have hint1 : Integrable (fun ω ↦ ∑ i ∈ tailFinsetNE n (v j), |(z ω).ofLp i|) P :=
      integrable_finsetSum _ fun i _ ↦ hint_abs i
    have hint2 : Integrable (fun ω ↦ ∑ i ∈ modeFinsetNE n k (v j), |(z ω).ofLp i|) P :=
      integrable_finsetSum _ fun i _ ↦ hint_abs i
    have hsum1 : ∫ ω, (∑ i ∈ tailFinsetNE n (v j), |(z ω).ofLp i|) ∂P ≤ (2 * v j : ℕ) * σ := by
      rw [integral_finsetSum _ fun i _ ↦ hint_abs i]
      calc ∑ i ∈ tailFinsetNE n (v j), ∫ ω, |(z ω).ofLp i| ∂P
          ≤ ∑ _i ∈ tailFinsetNE n (v j), σ := Finset.sum_le_sum fun i _ ↦ hle_abs i
        _ = ((tailFinsetNE n (v j)).card : ℝ) * σ := by simp
        _ ≤ ((2 * v j : ℕ) : ℝ) * σ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_tailFinsetNE_le n (v j)) hσ.le
    have hsum2 : ∫ ω, (∑ i ∈ modeFinsetNE n k (v j), |(z ω).ofLp i|) ∂P ≤ (2 * v j : ℕ) * σ := by
      rw [integral_finsetSum _ fun i _ ↦ hint_abs i]
      calc ∑ i ∈ modeFinsetNE n k (v j), ∫ ω, |(z ω).ofLp i| ∂P
          ≤ ∑ _i ∈ modeFinsetNE n k (v j), σ := Finset.sum_le_sum fun i _ ↦ hle_abs i
        _ = ((modeFinsetNE n k (v j)).card : ℝ) * σ := by simp
        _ ≤ ((2 * v j : ℕ) : ℝ) * σ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_modeFinsetNE_le n k (v j)) hσ.le
    have hv_le : (v j : ℝ) ≤ t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2) := Nat.floor_le (by positivity)
    have hcomb : ∫ ω, shellFn j ω ∂P ≤
        (2 : ℝ) ^ (j + 1) * L * (4 * (t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)) * σ) := by
      dsimp only [shellFn]
      rw [integral_const_mul, integral_add hint1 hint2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      push_cast at hsum1 hsum2; nlinarith
    refine hcomb.trans_eq ?_
    rw [pow_succ, Nat.two_mul, pow_add, one_div, inv_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hL.ne', h2j]; ring
  calc ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S) ∂P
      ≤ ∫ ω, U (z ω) ∂P := integral_mono hint_lhs hint_U hpt
    _ = ∑ j ∈ Finset.range J, ∫ ω, shellFn j ω ∂P := by
        rw [show (fun ω ↦ U (z ω)) = fun ω ↦ ∑ j ∈ Finset.range J, shellFn j ω from
          funext fun _ ↦ by simp [U, shellFn], integral_finsetSum _ hshell_int]
    _ ≤ ∑ j ∈ Finset.range J, (8 * t ^ 2 * σ / L) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum hshell_le
    _ = (8 * t ^ 2 * σ / L) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * t ^ 2 * σ / L) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_half_pow_le_two_ne J) (by positivity)
    _ = t ^ 2 / 16 := by dsimp only [L]; field_simp [hσ.ne']; ring

end Papers.arxiv_1512_04658
