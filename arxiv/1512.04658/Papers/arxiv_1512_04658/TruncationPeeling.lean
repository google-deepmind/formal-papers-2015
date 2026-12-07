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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1512_04658.Defs

import PaperLib.Statistics.Nonparametric.ConvexProjection

/-!
# Sequence Truncation, Dyadic Excursion Peeling, and Entropy-Integral Helpers in Concave Regression

Localized empirical-process decomposition and dyadic excursion peeling for fixed-mode concave
sequences around a nondecreasing concave reference sequence in Sabyasachi Chatterjee, *"An Improved
Global Risk Bound in Concave Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658)):

1. **Truncated three-piece candidate set and midpoint centering**: the clamped candidate set
   `truncatedCandidateSet` (`A'`) around `θstar` with coordinate bounds
   `[θstar_0 - L, θstar_{n-1} + L]` and Euclidean radius `t`, its diameter bound `2 * t`,
   stability under `truncateSeq`, and translation inclusion into
   `boundedThreePieceConcaveCone n (vecRange θstar / 2 + L)`.
2. **Gaussian absolute coordinate moment and localized supremum splitting**: the first absolute
   moment bound `∫ |(z ω)_i| ≤ σ` for `N(0, σ ^ 2)` coordinates, `t`-Lipschitzness of the truncation
   residual supremum, and the expected localized Gaussian width decomposition separating the
   truncation residual on `modeConcaveCone n k` from the supremum over `truncatedCandidateSet`.
3. **Finite-horizon dyadic peeling of the truncation residual**: deterministic dyadic shell
   decomposition of lower-tail and mode-interval excursions via
   `sublevel_subset_tails_of_mem_concaveCone` and
   `superlevel_subset_interval_of_mem_modeConcaveCone`, yielding the `16 * t ^ 2 * σ / L`
   expectation bound and its specializations `t ^ 2 / 8` (`L = 128 * σ`) and `t ^ 2 / 16`
   (`L = 256 * σ`).
4. **Dudley integrand evaluation and Young absorption**: explicit upper bound for
   `∫ ε in Set.Ioc 0 (2 * t), √(A / √ε + B)` and polynomial `(4 / 5, 1 / 5)` Young absorption of
   `K * σ * √(2 * log (n + 2)) * t` into
   `C * σ * (V + σ) ^ (1 / 4) * n ^ (1 / 8) * t ^ (3 / 4) + t ^ 2 / 16`.

## Main declarations

- `Papers.arxiv_1512_04658.truncatedCandidateSet`,
  `Papers.arxiv_1512_04658.self_mem_truncatedCandidateSet`,
  `Papers.arxiv_1512_04658.isBounded_truncatedCandidateSet`,
  `Papers.arxiv_1512_04658.diam_truncatedCandidateSet_le`,
  `Papers.arxiv_1512_04658.truncateSeq_mem_truncatedCandidateSet`,
  `Papers.arxiv_1512_04658.truncatedCandidateSet_subset_shift_boundedThreePieceConcaveCone`.
- `Papers.arxiv_1512_04658.integral_abs_coord_le`,
  `Papers.arxiv_1512_04658.norm_sub_truncateSeq_le`,
  `Papers.arxiv_1512_04658.lipschitzWith_sSup_inner_sub_truncateSeq`,
  `Papers.arxiv_1512_04658.gaussSupSet_modeConcaveCone_le_add_truncatedCandidateSet`.
- `Papers.arxiv_1512_04658.integral_sSup_inner_sub_truncateSeq_le_div`,
  `Papers.arxiv_1512_04658.integral_sSup_inner_sub_truncateSeq_le_div_eight`,
  `Papers.arxiv_1512_04658.integral_sSup_inner_sub_truncateSeq_le_div_sixteen`.
- `Papers.arxiv_1512_04658.setIntegral_sqrt_div_sqrt_add_le`,
  `Papers.arxiv_1512_04658.exists_mul_sqrt_log_add_two_mul_le`.

## Source correspondence

Anchored to Subsection 3.2 of `conv7.tex` (`arXiv:1512.04658v3`):
- Proof of Lemma 3.5 (`conv7.tex` lines 559--663, Eq. (3.5), and Figure 1):
  `truncatedCandidateSet`, `truncateSeq_mem_truncatedCandidateSet`,
  `truncatedCandidateSet_subset_shift_boundedThreePieceConcaveCone`,
  `gaussSupSet_modeConcaveCone_le_add_truncatedCandidateSet`.
- Dyadic excursion peeling in Lemma 3.5 (`conv7.tex` lines 665--765, Eqs. (3.6) and (3.9)--(3.12),
  and Figure 2): `integral_abs_coord_le`, `integral_sSup_inner_sub_truncateSeq_le_div`,
  `integral_sSup_inner_sub_truncateSeq_le_div_eight`,
  `integral_sSup_inner_sub_truncateSeq_le_div_sixteen`.
- Entropy-integral calculus and logarithmic-term absorption for Lemmas 3.5--3.6 and Proposition 3.1
  (`conv7.tex` lines 776--837, Eq. (3.13)): `diam_truncatedCandidateSet_le`,
  `setIntegral_sqrt_div_sqrt_add_le`, `exists_mul_sqrt_log_add_two_mul_le`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

/-! ### 1. Truncated three-piece candidate set and midpoint-shift inclusion -/

section TruncatedCandidateSet

/-- The truncated three-piece concave candidate set around `θstar` at radius `t` and clamping margin
`L`, consisting of sequences `θ ∈ threePieceConcaveCone n` with coordinates in
`[θstar_0 - L, θstar_{n-1} + L]` and `‖θ - θstar‖ ≤ t`. -/
def truncatedCandidateSet {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n)) (L t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ threePieceConcaveCone n |
    (∀ i : Fin n, θstar.ofLp ⟨0, hn⟩ - L ≤ θ.ofLp i) ∧
    (∀ i : Fin n, θ.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) ∧
    ‖θ - θstar‖ ≤ t}

/-- Unfolding equation for `truncatedCandidateSet`. -/
theorem truncatedCandidateSet_def {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n))
    (L t : ℝ) :
    truncatedCandidateSet hn θstar L t =
      {θ ∈ threePieceConcaveCone n |
        (∀ i : Fin n, θstar.ofLp ⟨0, hn⟩ - L ≤ θ.ofLp i) ∧
        (∀ i : Fin n, θ.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) ∧
        ‖θ - θstar‖ ≤ t} := rfl

/-- Membership characterization for `truncatedCandidateSet`. -/
@[simp, grind =] theorem mem_truncatedCandidateSet_iff {n : ℕ} {hn : 0 < n}
    {θstar : EuclideanSpace ℝ (Fin n)} {L t : ℝ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ truncatedCandidateSet hn θstar L t ↔
      θ ∈ threePieceConcaveCone n ∧
      (∀ i : Fin n, θstar.ofLp ⟨0, hn⟩ - L ≤ θ.ofLp i) ∧
      (∀ i : Fin n, θ.ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) ∧
      ‖θ - θstar‖ ≤ t := Iff.rfl

/-- Any nondecreasing sequence `θstar ∈ concaveCone n` lies in `truncatedCandidateSet hn θstar L t`
whenever `0 ≤ L` and `0 ≤ t`. -/
theorem self_mem_truncatedCandidateSet {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hθstar : θstar ∈ concaveCone n) (hmono : Monotone θstar.ofLp) {L t : ℝ}
    (hL : 0 ≤ L) (ht : 0 ≤ t) :
    θstar ∈ truncatedCandidateSet hn θstar L t := by
  refine ⟨concaveCone_subset_threePieceConcaveCone n hθstar, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, hn⟩ : Fin n) ≤ i)]
  · linarith [hmono (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨n - 1, by omega⟩)]
  · simpa using ht

/-- Every element of `truncatedCandidateSet hn θstar L t` lies within Euclidean distance `t` of
`θstar`. -/
theorem norm_sub_le_of_mem_truncatedCandidateSet {n : ℕ} {hn : 0 < n}
    {θstar : EuclideanSpace ℝ (Fin n)} {L t : ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ truncatedCandidateSet hn θstar L t) :
    ‖θ - θstar‖ ≤ t := hθ.2.2.2

/-- `truncatedCandidateSet hn θstar L t` is Metric-bounded for all `θstar`, `L`, and `t`. -/
theorem isBounded_truncatedCandidateSet {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n))
    (L t : ℝ) :
    Bornology.IsBounded (truncatedCandidateSet hn θstar L t) :=
  Metric.isBounded_closedBall.subset fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ.2.2.2

/-- For `0 ≤ t`, the Euclidean diameter of `truncatedCandidateSet hn θstar L t` is at most
`2 * t`. -/
theorem diam_truncatedCandidateSet_le {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n))
    (L : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Metric.diam (truncatedCandidateSet hn θstar L t) ≤ 2 * t :=
  (Metric.diam_mono
    (fun θ hθ ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ.2.2.2)
    Metric.isBounded_closedBall).trans (Metric.diam_closedBall ht)

/-- Clamping any `θ ∈ concaveCone n` with `‖θ - θstar‖ ≤ t` via `truncateSeq hn θstar L θ` yields
an element of `truncatedCandidateSet hn θstar L t` whenever `θstar` is nondecreasing and `0 ≤ L`. -/
theorem truncateSeq_mem_truncatedCandidateSet {n : ℕ} (hn : 0 < n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L t : ℝ} (hL : 0 ≤ L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) (hdist : ‖θ - θstar‖ ≤ t) :
    truncateSeq hn θstar L θ ∈ truncatedCandidateSet hn θstar L t :=
  ⟨truncateSeq_mem_threePieceConcaveCone hn hmono hL hθ,
    fun i ↦ (truncateSeq_ofLp_mem_Icc hn hmono hL θ i).1,
    fun i ↦ (truncateSeq_ofLp_mem_Icc hn hmono hL θ i).2,
    (norm_truncateSeq_sub_le hn hmono hL θ).trans hdist⟩

/-- Midpoint-shift inclusion: for `0 < n` and nondecreasing `θstar`, every sequence in
`truncatedCandidateSet hn θstar L t` is the translate by
`((θstar_0 + θstar_{n-1}) / 2) • onesVec n` of an element of
`boundedThreePieceConcaveCone n (vecRange θstar / 2 + L)`. -/
theorem truncatedCandidateSet_subset_shift_boundedThreePieceConcaveCone {n : ℕ} (hn : 0 < n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) (L t : ℝ) :
    truncatedCandidateSet hn θstar L t ⊆
      (fun u ↦ u + ((θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2) • onesVec n) ''
        boundedThreePieceConcaveCone n (vecRange θstar / 2 + L) := by
  intro θ hθ
  set c := (θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2
  refine ⟨θ + (-c) • onesVec n, ⟨add_const_mem_threePieceConcaveCone hθ.1 (-c), fun i ↦ ?_⟩, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_ofLp, mul_one,
      ← sub_eq_add_neg]
    exact abs_sub_midpoint_le_half_vecRange_add hn hmono (hθ.2.1 i) (hθ.2.2.1 i)
  · dsimp only
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

end TruncatedCandidateSet

/-! ### 2. Gaussian coordinate absolute moment and localized supremum splitting -/

section GaussianSplitting

/-- First absolute moment bound for Gaussian coordinates: if each coordinate `(z ω)_i` has law
`gaussianReal 0 (σ ^ 2)` (`0 ≤ σ`) on a probability space, then `ω ↦ |(z ω)_i|` is integrable and
`∫ ω, |(z ω)_i| ∂P ≤ σ`. -/
theorem integral_abs_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (i : Fin n) :
    Integrable (fun ω ↦ |(z ω).ofLp i|) P ∧ ∫ ω, |(z ω).ofLp i| ∂P ≤ σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let X : Ω → ℝ := fun ω ↦ (z ω).ofLp i
  have hX := hlaw i
  have hmem2 : MemLp X 2 P :=
    (memLp_map_measure_iff measurable_id'.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hmem1 : MemLp X 1 P :=
    (memLp_map_measure_iff measurable_id'.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 1)
  have hint_abs : Integrable (fun ω ↦ |X ω|) P := (hmem1.integrable le_rfl).norm
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) P := hmem2.integrable_sq
  have hsq_eq : ∫ ω, X ω ^ 2 ∂P = σ ^ 2 := by
    have hmap_sq : ∫ ω, X ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal 0 v := by
      rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal] at hvar
    simp_rw [sub_zero] at hvar
    exact hmap_sq.trans hvar
  refine ⟨hint_abs, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  set s : ℝ := σ + ε
  have hs_pos : 0 < s := by linarith
  have hpt : ∀ ω, |X ω| ≤ (X ω ^ 2 + s ^ 2) / (2 * s) := fun ω ↦ by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|X ω| - s), sq_abs (X ω)]
  have hint_dom : Integrable (fun ω ↦ (X ω ^ 2 + s ^ 2) / (2 * s)) P :=
    (hint_sq.add (integrable_const (s ^ 2))).div_const (2 * s)
  calc ∫ ω, |X ω| ∂P
      ≤ ∫ ω, (X ω ^ 2 + s ^ 2) / (2 * s) ∂P := integral_mono hint_abs hint_dom hpt
    _ = (σ ^ 2 + s ^ 2) / (2 * s) := by
        rw [integral_div, integral_add hint_sq (integrable_const (s ^ 2)), hsq_eq, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
    _ ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- Euclidean contraction of the truncation residual:
`‖θ - truncateSeq hn θstar L θ‖ ≤ ‖θ - θstar‖` whenever `θstar` is nondecreasing and `0 ≤ L`. -/
theorem norm_sub_truncateSeq_le {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖θ - truncateSeq hn θstar L θ‖ ≤ ‖θ - θstar‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq]
  simpa using abs_sub_truncateSeq_ofLp_le hn hmono hL θ i

private lemma bddAbove_image_inner_sub_truncateSeq {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
      (modeConcaveCone n k ∩ Metric.closedBall θstar t)) := by
  refine ⟨t * ‖w‖, ?_⟩
  rintro _ ⟨θ, ⟨_, hball⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hnorm : ‖θ - truncateSeq hn θstar L θ‖ ≤ t :=
    (norm_sub_truncateSeq_le hn hmono hL θ).trans hball
  exact (real_inner_le_norm w _).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg w)).trans_eq (mul_comm _ _))

/-- For `0 < n`, `k : Fin n`, nondecreasing `θstar`, `0 ≤ L`, and `0 ≤ t`, the truncation-residual
supremum functional `w ↦ sSup ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) '' ...)` over
`modeConcaveCone n k ∩ Metric.closedBall θstar t` is `Real.toNNReal t`-Lipschitz. -/
theorem lipschitzWith_sSup_inner_sub_truncateSeq {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L t : ℝ}
    (hL : 0 ≤ L) (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal t) (fun w : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
        (modeConcaveCone n k ∩ Metric.closedBall θstar t))) := by
  set S := modeConcaveCone n k ∩ Metric.closedBall θstar t
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    sSup ((fun θ ↦ ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal t ht, Real.dist_eq, dist_eq_norm]
  rcases S.eq_empty_or_nonempty with he | hne
  · simp only [he, Set.image_empty, Real.sSup_empty, sub_self, abs_zero]
    positivity
  · have hsub : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin n), g u₁ - g u₂ ≤ t * ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hball : ‖θ - θstar‖ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
      have hres : ‖θ - truncateSeq hn θstar L θ‖ ≤ t :=
        (norm_sub_truncateSeq_le hn hmono hL θ).trans hball
      have hle2 : ⟪u₂, θ - truncateSeq hn θstar L θ⟫_ℝ ≤ g u₂ :=
        le_csSup (bddAbove_image_inner_sub_truncateSeq hn k hmono hL t u₂) ⟨θ, hθ, rfl⟩
      have hdiff : ⟪u₁ - u₂, θ - truncateSeq hn θstar L θ⟫_ℝ ≤ t * ‖u₁ - u₂‖ :=
        (real_inner_le_norm (u₁ - u₂) _).trans
          ((mul_le_mul_of_nonneg_left hres (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hsplit : ⟪u₁, θ - truncateSeq hn θstar L θ⟫_ℝ =
          ⟪u₂, θ - truncateSeq hn θstar L θ⟫_ℝ + ⟪u₁ - u₂, θ - truncateSeq hn θstar L θ⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    exact abs_sub_le_iff.mpr ⟨hsub w₁ w₂, by simpa [norm_sub_rev] using hsub w₂ w₁⟩

/-- Expected localized Gaussian width decomposition on `modeConcaveCone n k`: for `0 < n`,
nondecreasing `θstar ∈ concaveCone n`, `0 ≤ L`, `0 ≤ t`, and independent `N(0, σ ^ 2)` coordinates
(`0 ≤ σ`), `gaussSupSet P z (modeConcaveCone n k) θstar t` is bounded by the sum of the expected
truncation-residual supremum and the expected supremum over `truncatedCandidateSet`. -/
theorem gaussSupSet_modeConcaveCone_le_add_truncatedCandidateSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hθstar : θstar ∈ concaveCone n)
    (hmono : Monotone θstar.ofLp) {L t σ : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    gaussSupSet P z (modeConcaveCone n k) θstar t ≤
      ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
          (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P +
        ∫ ω, sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' truncatedCandidateSet hn θstar L t) ∂P := by
  set S := modeConcaveCone n k ∩ Metric.closedBall θstar t
  set A' := truncatedCandidateSet hn θstar L t
  have hθstar_mem : θstar ∈ A' := self_mem_truncatedCandidateSet hn hθstar hmono hL ht
  have hA'_bdd : Bornology.IsBounded A' := isBounded_truncatedCandidateSet hn θstar L t
  have hint_lhs : Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' S)) P := by
    have hl := Optimization.lipschitzWith_localizedInnerSup (modeConcaveCone n k) θstar ht
    exact (ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw hl).congr
      (.of_forall fun _ ↦ Optimization.localizedInnerSup_def _ _ _ _)
  have hint_res :
      Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)) P :=
    ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw
      (lipschitzWith_sSup_inner_sub_truncateSeq hn k hmono hL ht)
  have hint_cand : Integrable (fun ω ↦ sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A')) P :=
    ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord hA'_bdd hθstar_mem hσ hindep hlaw
  have hbdd_cand : ∀ w : EuclideanSpace ℝ (Fin n),
      BddAbove ((fun θ' ↦ ⟪w, θ' - θstar⟫_ℝ) '' A') := fun w ↦ by
    refine ⟨t * ‖w‖, ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    exact (real_inner_le_norm w _).trans
      ((mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_truncatedCandidateSet hθ')
        (norm_nonneg w)).trans_eq (mul_comm _ _))
  have hpt : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' S) ≤
      sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S) +
        sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') := fun ω ↦ by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, Set.image_empty, Real.sSup_empty, zero_add]
      have h0 : (0 : ℝ) ∈ (fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A' :=
        ⟨θstar, hθstar_mem, by simp⟩
      exact le_csSup (hbdd_cand (z ω)) h0
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hball : ‖θ - θstar‖ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
      have htrunc_mem : truncateSeq hn θstar L θ ∈ A' :=
        truncateSeq_mem_truncatedCandidateSet hn hmono hL hθ.1.1 hball
      have h1 : ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ ≤
          sSup ((fun u ↦ ⟪z ω, u - truncateSeq hn θstar L u⟫_ℝ) '' S) :=
        le_csSup (bddAbove_image_inner_sub_truncateSeq hn k hmono hL t (z ω)) ⟨θ, hθ, rfl⟩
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

end GaussianSplitting

/-! ### 3. Finite-horizon dyadic excursion peeling for the truncation residual -/

section DyadicPeeling

private lemma exists_dyadic_shell {L t d : ℝ} (hL : 0 < L) (hLd : L < d) (hdt : d ≤ t) :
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

private def tailFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 < m ∨ n - m ≤ i.1)

private def modeFinset (n : ℕ) (k : Fin n) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1 + m ∧ i.1 < k.1 + m)

private lemma card_tailFinset_le (n m : ℕ) : (tailFinset n m).card ≤ 2 * m := by
  let Lset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < m)
  let Rset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  have hsub : tailFinset n m ⊆ Lset ∪ Rset := fun i hi ↦ by
    simp only [tailFinset, Lset, Rset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi ⊢
    exact hi
  have hL : Lset.card ≤ m := by
    let f : {i // i ∈ Lset} → Fin m := fun x ↦
      ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Fin.ext (by simpa [f] using Fin.ext_iff.mp hxy))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hR : Rset.card ≤ m := by
    let f : {i // i ∈ Rset} → Fin m := fun x ↦
      ⟨x.1.1 - (n - m), by
        have hx := (Finset.mem_filter.mp x.2).2
        have hlt := x.1.2
        omega⟩
    have hf : Function.Injective f := fun x y hxy ↦ by
      have hx := (Finset.mem_filter.mp x.2).2
      have hy := (Finset.mem_filter.mp y.2).2
      have heq : x.1.1 - (n - m) = y.1.1 - (n - m) := Fin.ext_iff.mp hxy
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  calc (tailFinset n m).card
      ≤ (Lset ∪ Rset).card := Finset.card_le_card hsub
    _ ≤ Lset.card + Rset.card := Finset.card_union_le Lset Rset
    _ ≤ m + m := Nat.add_le_add hL hR
    _ = 2 * m := (Nat.two_mul m).symm

private lemma card_modeFinset_le (n : ℕ) (k : Fin n) (m : ℕ) :
    (modeFinset n k m).card ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : modeFinset n k 0 = ∅ := by
      ext i; simp only [modeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; omega
    simp [hemp]
  · let f : {i // i ∈ modeFinset n k m} → Fin (2 * m) := fun x ↦
      ⟨x.1.1 + m - (k.1 + 1), by
        have hx := (Finset.mem_filter.mp x.2).2
        omega⟩
    have hf : Function.Injective f := fun x y hxy ↦ by
      have hx := (Finset.mem_filter.mp x.2).2
      have hy := (Finset.mem_filter.mp y.2).2
      have heq : x.1.1 + m - (k.1 + 1) = y.1.1 + m - (k.1 + 1) := Fin.ext_iff.mp hxy
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private lemma ncard_excursion_le_floor {n : ℕ} {θ θstar : EuclideanSpace ℝ (Fin n)} {t r : ℝ}
    (hr : 0 < r) (hdist : ‖θ - θstar‖ ≤ t) :
    {i : Fin n | r < |θ.ofLp i - θstar.ofLp i|}.ncard ≤ ⌊t ^ 2 / r ^ 2⌋₊ := by
  have hmul : (({i : Fin n | r < |θ.ofLp i - θstar.ofLp i|}.ncard : ℕ) : ℝ) * r ^ 2 ≤ t ^ 2 :=
    (ncard_lt_abs_sub_mul_sq_le θ θstar hr.le).trans (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
  exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ (pow_pos hr 2)).mpr hmul)

private lemma inner_sub_truncateSeq_le_dyadic_sum {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L t : ℝ}
    (hL : 0 < L) (w : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ modeConcaveCone n k ∩ Metric.closedBall θstar t) :
    let v : ℕ → ℕ := fun j ↦ ⌊t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)⌋₊
    ⟪w, θ - truncateSeq hn θstar L θ⟫_ℝ ≤
      ∑ j ∈ Finset.range ⌈t / L⌉₊, (2 : ℝ) ^ (j + 1) * L *
        ((∑ i ∈ tailFinset n (v j), |w.ofLp i|) +
          (∑ i ∈ modeFinset n k (v j), |w.ofLp i|)) := by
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
    have hnc := ncard_excursion_le_floor (r := (2 : ℝ) ^ j * L) (by positivity) hdist
    rwa [hr_sq] at hnc
  have hlow_mem : ∀ (j : ℕ) (i : Fin n),
      θ.ofLp i < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L → i ∈ tailFinset n (v j) := by
    intro j i hi_lt
    have hsub_exc : {m : Fin n | θ.ofLp m < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L} ⊆
        {m : Fin n | (2 : ℝ) ^ j * L < |θ.ofLp m - θstar.ofLp m|} := fun m hm ↦ by
      rw [Set.mem_ofPred_eq] at hm ⊢
      have hm0 : θstar.ofLp ⟨0, hn⟩ ≤ θstar.ofLp m :=
        hmono (Fin.le_def.mpr (Nat.zero_le _))
      exact (by linarith : (2 : ℝ) ^ j * L < θstar.ofLp m - θ.ofLp m).trans_le
        ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have hnc : {m : Fin n | θ.ofLp m < θstar.ofLp ⟨0, hn⟩ - (2 : ℝ) ^ j * L}.ncard ≤ v j :=
      (Set.ncard_le_ncard hsub_exc (Set.toFinite _)).trans (hv_card j)
    have htail := sublevel_subset_tails_of_mem_concaveCone hθ.1.1 hnc hi_lt
    simpa [tailFinset] using htail
  have hhigh_mem : ∀ (j : ℕ) (i : Fin n),
      θstar.ofLp ⟨n - 1, by omega⟩ + (2 : ℝ) ^ j * L < θ.ofLp i →
      i ∈ modeFinset n k (v j) := by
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
    have hmode := superlevel_subset_interval_of_mem_modeConcaveCone hθ.1 hnc hi_gt
    simpa [modeFinset] using hmode
  let term : ℕ → Fin n → ℝ := fun j i ↦
    (2 : ℝ) ^ (j + 1) * L *
      ((if i ∈ tailFinset n (v j) then |w.ofLp i| else 0) +
        (if i ∈ modeFinset n k (v j) then |w.ofLp i| else 0))
  have hrhs_eq : (∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinset n (v j), |w.ofLp i|) +
        (∑ i ∈ modeFinset n k (v j), |w.ofLp i|))) =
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
    obtain ⟨j₀, hj₀_mem, hj₀_lo, hj₀_hi⟩ := exists_dyadic_shell hL hd₁_gt hd₁_le
    have hi_tail : i ∈ tailFinset n (v j₀) := hlow_mem j₀ i (by dsimp only [d₁] at hj₀_lo; linarith)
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
    have hmode_nn : 0 ≤ (if i ∈ modeFinset n k (v j₀) then |w.ofLp i| else 0) := by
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
      obtain ⟨j₀, hj₀_mem, hj₀_lo, hj₀_hi⟩ := exists_dyadic_shell hL hd₂_gt hd₂_le
      have hi_mode : i ∈ modeFinset n k (v j₀) :=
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
      have htail_nn : 0 ≤ (if i ∈ tailFinset n (v j₀) then |w.ofLp i| else 0) := by
        split_ifs <;> positivity
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) * L by positivity]

private lemma sum_range_half_pow_le_two (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) J
  rw [show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring] at hgeom
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

/-- Dyadic excursion peeling bound for the expected truncation residual: for `0 < n`, `k : Fin n`,
nondecreasing `θstar`, `0 < L`, `0 ≤ t`, and independent `N(0, σ ^ 2)` coordinates (`0 ≤ σ`), the
expected supremum of `⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ` over
`modeConcaveCone n k ∩ Metric.closedBall θstar t` is at most `16 * t ^ 2 * σ / L`. -/
theorem integral_sSup_inner_sub_truncateSeq_le_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L t σ : ℝ}
    (hL : 0 < L) (ht : 0 ≤ t) (hσ : 0 ≤ σ) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
        (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P ≤
      16 * t ^ 2 * σ / L := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set S := modeConcaveCone n k ∩ Metric.closedBall θstar t
  set J : ℕ := ⌈t / L⌉₊
  let v : ℕ → ℕ := fun j ↦ ⌊t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)⌋₊
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinset n (v j), |w.ofLp i|) + (∑ i ∈ modeFinset n k (v j), |w.ofLp i|))
  have hU_nn : ∀ w, 0 ≤ U w := fun w ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hpt : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S) ≤ U (z ω) := by
    intro ω
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, Set.image_empty, Real.sSup_empty]
      exact hU_nn (z ω)
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact inner_sub_truncateSeq_le_dyadic_sum hn k hmono hL (z ω) hθ
  have hint_lhs :
      Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) '' S)) P :=
    ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw
      (lipschitzWith_sSup_inner_sub_truncateSeq hn k hmono hL.le ht)
  have hint_abs : ∀ i : Fin n, Integrable (fun ω ↦ |(z ω).ofLp i|) P :=
    fun i ↦ (integral_abs_coord_le hσ hlaw i).1
  have hle_abs : ∀ i : Fin n, ∫ ω, |(z ω).ofLp i| ∂P ≤ σ :=
    fun i ↦ (integral_abs_coord_le hσ hlaw i).2
  let shellFn : ℕ → Ω → ℝ := fun j ω ↦
    (2 : ℝ) ^ (j + 1) * L *
      ((∑ i ∈ tailFinset n (v j), |(z ω).ofLp i|) +
        (∑ i ∈ modeFinset n k (v j), |(z ω).ofLp i|))
  have hshell_int : ∀ j ∈ Finset.range J, Integrable (shellFn j) P := fun j _ ↦
    ((integrable_finsetSum _ fun i _ ↦ hint_abs i).add
      (integrable_finsetSum _ fun i _ ↦ hint_abs i)).const_mul _
  have hint_U : Integrable (fun ω ↦ U (z ω)) P :=
    (integrable_finsetSum (Finset.range J) hshell_int).congr
      (.of_forall fun ω ↦ by simp [U, shellFn])
  have hshell_le : ∀ j ∈ Finset.range J,
      ∫ ω, shellFn j ω ∂P ≤ (8 * t ^ 2 * σ / L) * (1 / 2 : ℝ) ^ j := by
    intro j _
    have hint1 : Integrable (fun ω ↦ ∑ i ∈ tailFinset n (v j), |(z ω).ofLp i|) P :=
      integrable_finsetSum _ fun i _ ↦ hint_abs i
    have hint2 : Integrable (fun ω ↦ ∑ i ∈ modeFinset n k (v j), |(z ω).ofLp i|) P :=
      integrable_finsetSum _ fun i _ ↦ hint_abs i
    have hsum1 : ∫ ω, (∑ i ∈ tailFinset n (v j), |(z ω).ofLp i|) ∂P ≤ (2 * v j : ℕ) * σ := by
      rw [integral_finsetSum _ fun i _ ↦ hint_abs i]
      calc ∑ i ∈ tailFinset n (v j), ∫ ω, |(z ω).ofLp i| ∂P
          ≤ ∑ _i ∈ tailFinset n (v j), σ := Finset.sum_le_sum fun i _ ↦ hle_abs i
        _ = ((tailFinset n (v j)).card : ℝ) * σ := by simp
        _ ≤ ((2 * v j : ℕ) : ℝ) * σ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_tailFinset_le n (v j)) hσ
    have hsum2 : ∫ ω, (∑ i ∈ modeFinset n k (v j), |(z ω).ofLp i|) ∂P ≤ (2 * v j : ℕ) * σ := by
      rw [integral_finsetSum _ fun i _ ↦ hint_abs i]
      calc ∑ i ∈ modeFinset n k (v j), ∫ ω, |(z ω).ofLp i| ∂P
          ≤ ∑ _i ∈ modeFinset n k (v j), σ := Finset.sum_le_sum fun i _ ↦ hle_abs i
        _ = ((modeFinset n k (v j)).card : ℝ) * σ := by simp
        _ ≤ ((2 * v j : ℕ) : ℝ) * σ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_modeFinset_le n k (v j)) hσ
    have hv_le : (v j : ℝ) ≤ t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2) :=
      Nat.floor_le (by positivity)
    have hcomb : ∫ ω, shellFn j ω ∂P ≤
        (2 : ℝ) ^ (j + 1) * L * (4 * (t ^ 2 / ((2 : ℝ) ^ (2 * j) * L ^ 2)) * σ) := by
      dsimp only [shellFn]
      rw [integral_const_mul, integral_add hint1 hint2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      push_cast at hsum1 hsum2
      nlinarith
    refine hcomb.trans_eq ?_
    rw [pow_succ, Nat.two_mul, pow_add, one_div, inv_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hL.ne', h2j]
    ring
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
        mul_le_mul_of_nonneg_left (sum_range_half_pow_le_two J) (by positivity)
    _ = 16 * t ^ 2 * σ / L := by ring

/-- Specialization of `integral_sSup_inner_sub_truncateSeq_le_div` at `L = 128 * σ` (`0 < σ`),
yielding `≤ t ^ 2 / 8`. -/
theorem integral_sSup_inner_sub_truncateSeq_le_div_eight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < σ) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar (128 * σ) θ⟫_ℝ) ''
        (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P ≤
      t ^ 2 / 8 :=
  (integral_sSup_inner_sub_truncateSeq_le_div hn k hmono (L := 128 * σ) (by positivity) ht hσ.le
    hindep hlaw).trans_eq (by field_simp [hσ.ne']; ring)

/-- Specialization of `integral_sSup_inner_sub_truncateSeq_le_div` at `L = 256 * σ` (`0 < σ`),
yielding `≤ t ^ 2 / 16`. -/
theorem integral_sSup_inner_sub_truncateSeq_le_div_sixteen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n) (k : Fin n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < σ) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar (256 * σ) θ⟫_ℝ) ''
        (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P ≤
      t ^ 2 / 16 :=
  (integral_sSup_inner_sub_truncateSeq_le_div hn k hmono (L := 256 * σ) (by positivity) ht hσ.le
    hindep hlaw).trans_eq (by field_simp [hσ.ne']; ring)

end DyadicPeeling

/-! ### 4. Entropy-integral evaluation and polynomial Young absorption -/

section EntropyAndYoungHelpers

/-- Upper bound for the three-piece concave Dudley integrand over `(0, 2 * t]`: for `0 ≤ A`,
`0 ≤ B`, and `0 ≤ t`, `∫ ε in Set.Ioc 0 (2 * t), √(A / √ε + B)` is bounded above by
`(8 / 3) * 2 ^ (3 / 4) * √A * t ^ (3 / 4) + 2 * √B * t`. -/
theorem setIntegral_sqrt_div_sqrt_add_le {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    ∫ ε in Set.Ioc 0 (2 * t), √(A / √ε + B) ≤
      (8 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * √A * t ^ (3 / 4 : ℝ) + 2 * √B * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  · have h2t : 0 < 2 * t := by positivity
    let lhsFn : ℝ → ℝ := fun ε ↦ √(A / √ε + B)
    let rhsFn : ℝ → ℝ := fun ε ↦ √A * ε ^ (-(1 / 4 : ℝ)) + √B
    have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) (2 * t), lhsFn ε ≤ rhsFn ε := fun ε hε ↦ by
      have hε_pos : 0 < ε := hε.1
      have hsubadd : √(A / √ε + B) ≤ √(A / √ε) + √B := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hB]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (A / √ε)) (Real.sqrt_nonneg B)]
      have hquarter : √(A / √ε) = √A * ε ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_div hA, Real.sqrt_eq_rpow (√ε), Real.sqrt_eq_rpow ε,
          ← Real.rpow_mul hε_pos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          div_eq_mul_inv, ← Real.rpow_neg hε_pos.le, Real.sqrt_eq_rpow A]
      dsimp only [lhsFn, rhsFn]
      linarith
    have hrpow_int : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 (2 * t)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * t)
        (by norm_num : (-1 : ℝ) < -(1 / 4))).1
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ √B) (Set.Ioc 0 (2 * t)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hrhs_int : IntegrableOn rhsFn (Set.Ioc 0 (2 * t)) :=
      (hrpow_int.const_mul √A).add hconst_int
    have hlhs_cont : ContinuousOn lhsFn (Set.Ioc 0 (2 * t)) := by
      refine ContinuousOn.sqrt (ContinuousOn.add ?_ continuousOn_const)
      exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun ε hε ↦
        (Real.sqrt_pos.mpr hε.1).ne'
    have hlhs_int : IntegrableOn lhsFn (Set.Ioc 0 (2 * t)) :=
      Integrable.mono' hrhs_int (hlhs_cont.aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact hpt ε hε)
    have hmono := setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc hpt
    have hrpow_eval : ∫ ε in Set.Ioc (0 : ℝ) (2 * t), ε ^ (-(1 / 4 : ℝ)) =
        (4 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) := by
      rw [← intervalIntegral.integral_of_le h2t.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4))),
        show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num,
        Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), sub_zero,
        Real.mul_rpow zero_le_two ht_pos.le]
      ring
    have hrhs_eval : ∫ ε in Set.Ioc (0 : ℝ) (2 * t), rhsFn ε =
        (4 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * √A * t ^ (3 / 4 : ℝ) + 2 * √B * t := by
      dsimp only [rhsFn]
      rw [integral_add (hrpow_int.const_mul √A) hconst_int, integral_const_mul, hrpow_eval,
        setIntegral_const, Real.volume_real_Ioc_of_le h2t.le, sub_zero, smul_eq_mul]
      ring
    have hterm_nn : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * √A * t ^ (3 / 4 : ℝ) := by positivity
    linarith

private lemma log_add_two_le_ten_mul_rpow {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) + 2) ≤ 10 * (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) + 2
  have hx_pos : 0 < x := by dsimp only [x]; linarith
  have hlog_fifth : (1 / 5 : ℝ) * Real.log x ≤ x ^ (1 / 5 : ℝ) := by
    rw [← Real.log_rpow hx_pos (1 / 5 : ℝ), Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hx_pos _)]
    linarith [Real.add_one_le_exp (x ^ (1 / 5 : ℝ))]
  have hx_le_two : x ^ (1 / 5 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by
    set u : ℝ := x ^ (1 / 5 : ℝ)
    set v : ℝ := 2 * (n : ℝ) ^ (1 / 5 : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by positivity
    have hu5 : u ^ (5 : ℕ) = x := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
        show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hv5 : v ^ (5 : ℕ) = 32 * (n : ℝ) := by
      dsimp only [v]
      rw [mul_pow, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hpow : u ^ (5 : ℕ) ≤ v ^ (5 : ℕ) := by rw [hu5, hv5]; dsimp only [x]; linarith
    exact (pow_le_pow_iff_left₀ hu_nn hv_nn (by omega : 5 ≠ 0)).mp hpow
  linarith

private lemma young_four_fifths_one_fifth {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ 4 * B ≤ (4 / 5 : ℝ) * A ^ 5 + (1 / 5 : ℝ) * B ^ 5 := by
  have hid : 4 * A ^ 5 + B ^ 5 - 5 * (A ^ 4 * B) =
      (A - B) ^ 2 * (4 * A ^ 3 + 3 * A ^ 2 * B + 2 * A * B ^ 2 + B ^ 3) := by ring
  have hnn : 0 ≤ (A - B) ^ 2 * (4 * A ^ 3 + 3 * A ^ 2 * B + 2 * A * B ^ 2 + B ^ 3) := by
    positivity
  linarith

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (m : ℕ) :
    (x ^ r) ^ m = x ^ (r * (m : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

/-- Polynomial Young absorption of the logarithmic linear term: for any `0 ≤ K`, there exists a
constant `C > 0` such that for all `0 < n` and all `0 ≤ V`, `0 ≤ σ`, `0 ≤ t`,
`K * σ * √(2 * log (n + 2)) * t` is bounded above by
`C * σ * (V + σ) ^ (1 / 4) * n ^ (1 / 8) * t ^ (3 / 4) + t ^ 2 / 16`. -/
theorem exists_mul_sqrt_log_add_two_mul_le {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (V σ t : ℝ), 0 ≤ V → 0 ≤ σ → 0 ≤ t →
      K * σ * √(2 * Real.log ((n : ℝ) + 2)) * t ≤
        C * σ * (V + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          t ^ 2 / 16 := by
  set M : ℝ := K * √20 + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set c₀ : ℝ := (5 / 16 : ℝ) ^ (1 / 5 : ℝ)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set α : ℝ := (M / c₀) ^ (1 / 4 : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  refine ⟨(4 / 5 : ℝ) * α ^ 5, by positivity, fun n hn V σ t hV hσ ht ↦ ?_⟩
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp only [mul_zero, zero_mul, zero_add]; positivity
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]; rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : √(2 * Real.log ((n : ℝ) + 2)) ≤ √20 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hlog := log_add_two_le_ten_mul_rpow hn
    calc √(2 * Real.log ((n : ℝ) + 2))
        ≤ √(20 * (n : ℝ) ^ (1 / 5 : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = √20 * √((n : ℝ) ^ (1 / 5 : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = √20 * (n : ℝ) ^ (1 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 5 : ℝ)), ← Real.rpow_mul hn_pos.le,
            show (1 / 5 : ℝ) * (1 / 2 : ℝ) = 1 / 10 by norm_num]
  have hlhs_le : K * σ * √(2 * Real.log ((n : ℝ) + 2)) * t ≤
      M * σ * (n : ℝ) ^ (1 / 10 : ℝ) * t := by
    have h1 : K * √(2 * Real.log ((n : ℝ) + 2)) ≤ M * (n : ℝ) ^ (1 / 10 : ℝ) := by
      have hk := mul_le_mul_of_nonneg_left hsqrt_le hK
      have hn10 : 0 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by positivity
      dsimp only [M]; nlinarith
    have hst : 0 ≤ σ * t := by positivity
    nlinarith
  set A : ℝ := α * σ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) * t ^ (3 / 20 : ℝ)
  set B : ℝ := c₀ * t ^ (2 / 5 : ℝ)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hAB : A ^ 4 * B = M * σ * (n : ℝ) ^ (1 / 10 : ℝ) * t := by
    dsimp only [A, B]
    rw [mul_pow, mul_pow, mul_pow,
      show α ^ 4 = M / c₀ by
        dsimp only [α]
        rw [rpow_pow_nat (by positivity) (1 / 4 : ℝ) 4,
          show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one],
      rpow_pow_nat hσ_pos.le (1 / 4 : ℝ) 4,
      rpow_pow_nat hn_pos.le (1 / 40 : ℝ) 4,
      rpow_pow_nat ht_pos.le (3 / 20 : ℝ) 4,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
      show (1 / 40 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 10 by norm_num,
      show (3 / 20 : ℝ) * ((4 : ℕ) : ℝ) = 3 / 5 by norm_num,
      Real.rpow_one]
    calc M / c₀ * σ * (n : ℝ) ^ (1 / 10 : ℝ) * t ^ (3 / 5 : ℝ) * (c₀ * t ^ (2 / 5 : ℝ))
        = (M / c₀ * c₀) * σ * (n : ℝ) ^ (1 / 10 : ℝ) * (t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ)) := by
            ring
      _ = M * σ * (n : ℝ) ^ (1 / 10 : ℝ) * t := by
            rw [div_mul_cancel₀ M hc₀_pos.ne', ← Real.rpow_add ht_pos,
              show (3 / 5 : ℝ) + (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hB5 : (1 / 5 : ℝ) * B ^ 5 = t ^ 2 / 16 := by
    dsimp only [B, c₀]
    rw [mul_pow, rpow_pow_nat (by norm_num) (1 / 5 : ℝ) 5,
      rpow_pow_nat ht_pos.le (2 / 5 : ℝ) 5,
      show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num,
      show (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_one, Real.rpow_natCast]
    ring
  have hA5_le : (4 / 5 : ℝ) * A ^ 5 ≤
      (4 / 5 : ℝ) * α ^ 5 * σ * (V + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) := by
    dsimp only [A]
    rw [mul_pow, mul_pow, mul_pow,
      rpow_pow_nat hσ_pos.le (1 / 4 : ℝ) 5,
      rpow_pow_nat hn_pos.le (1 / 40 : ℝ) 5,
      rpow_pow_nat ht_pos.le (3 / 20 : ℝ) 5,
      show (1 / 4 : ℝ) * ((5 : ℕ) : ℝ) = 1 + 1 / 4 by norm_num,
      show (1 / 40 : ℝ) * ((5 : ℕ) : ℝ) = 1 / 8 by norm_num,
      show (3 / 20 : ℝ) * ((5 : ℕ) : ℝ) = 3 / 4 by norm_num,
      Real.rpow_add hσ_pos, Real.rpow_one]
    have hVσ : σ ^ (1 / 4 : ℝ) ≤ (V + σ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hσ_pos.le (by linarith) (by norm_num)
    have hfac : 0 ≤ (4 / 5 : ℝ) * α ^ 5 * σ * ((n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ)) := by
      positivity
    calc (4 / 5 : ℝ) * (α ^ 5 * (σ * σ ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ))
        = (4 / 5 : ℝ) * α ^ 5 * σ * ((n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ)) *
            σ ^ (1 / 4 : ℝ) := by ring
      _ ≤ (4 / 5 : ℝ) * α ^ 5 * σ * ((n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ)) *
            (V + σ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hVσ hfac
      _ = (4 / 5 : ℝ) * α ^ 5 * σ * (V + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) := by ring
  linarith [young_four_fifths_one_fifth hA_nn hB_nn]

end EntropyAndYoungHelpers

end Papers.arxiv_1512_04658
