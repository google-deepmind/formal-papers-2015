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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1512_04658.Defs
public import Papers.arxiv_1512_04658.NonEquispacedCone

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Equispaced Truncation Geometry, Mode Cones, and `[0, 1]` Interpolation (Remark 3.2)

Mode/three-piece/bounded cone geometry, sequence clamping into three-piece concave cones,
tail/mode excursion localization, `[0, 1]` affine grid normalization `normDesign`, and quasi-uniform
piecewise-linear `L²([0, 1])` lower bounds for non-equispaced concave regression in
Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave Regression"*
([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), Remark 3.2):

1. **Bounded, three-piece, and mode cones**: `boundedNonEquispacedConcaveCone`,
   `threePieceNonEquispacedConcaveCone`, `boundedThreePieceNonEquispacedConcaveCone`, and
   `modeNonEquispacedConcaveCone` with unimodality, reversal symmetry, truncation inclusion, and
   level-set tail/mode localization.
2. **`[0, 1]` grid normalization and piecewise-linear interpolation**: `normDesign`,
   `one_div_kappa_mul_n_le_gap_normDesign`, `nonEquispacedInterp`, concavity and boundedness on
   `[0, 1]`, and `(1 / (6 * κ * n)) * ‖θ - ν‖ ^ 2 ≤ ∫ t in Icc 0 1, ...`.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`, Remark 3.2, lines 454--456).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1512_04658

/-! ### 1. Bounded, three-piece, and mode cones with truncation & level-set geometry -/

section NonEquispacedTruncation

/-- Uniformly bounded non-equispaced concave sequences. -/
@[expose] def boundedNonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) (B : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ nonEquispacedConcaveCone x | ∀ i : Fin n, |θ.ofLp i| ≤ B}

/-- Unfolding equation for `boundedNonEquispacedConcaveCone`. -/
theorem boundedNonEquispacedConcaveCone_def {n : ℕ} (x : Fin n → ℝ) (B : ℝ) :
    boundedNonEquispacedConcaveCone x B =
      {θ ∈ nonEquispacedConcaveCone x | ∀ i : Fin n, |θ.ofLp i| ≤ B} := rfl

/-- Sequences with at most three contiguous blocks concave with respect to `subdesign`. -/
@[expose] def threePieceNonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∃ a b : ℕ, ∃ hab : a ≤ b, ∃ hbn : b ≤ n,
    subvec 0 a (by omega) θ ∈ nonEquispacedConcaveCone (subdesign 0 a (by omega) x) ∧
    subvec a (b - a) (by omega) θ ∈ nonEquispacedConcaveCone (subdesign a (b - a) (by omega) x) ∧
    subvec b (n - b) (by omega) θ ∈ nonEquispacedConcaveCone (subdesign b (n - b) (by omega) x)}

/-- Unfolding equation for `threePieceNonEquispacedConcaveCone`. -/
theorem threePieceNonEquispacedConcaveCone_def {n : ℕ} (x : Fin n → ℝ) :
    threePieceNonEquispacedConcaveCone x = {θ | ∃ a b : ℕ, ∃ hab : a ≤ b, ∃ hbn : b ≤ n,
      subvec 0 a (by omega) θ ∈ nonEquispacedConcaveCone (subdesign 0 a (by omega) x) ∧
      subvec a (b - a) (by omega) θ ∈
        nonEquispacedConcaveCone (subdesign a (b - a) (by omega) x) ∧
      subvec b (n - b) (by omega) θ ∈
        nonEquispacedConcaveCone (subdesign b (n - b) (by omega) x)} := rfl

/-- Uniformly bounded three-piece non-equispaced concave sequences. -/
@[expose] def boundedThreePieceNonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) (B : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ threePieceNonEquispacedConcaveCone x | ∀ i : Fin n, |θ.ofLp i| ≤ B}

/-- Unfolding equation for `boundedThreePieceNonEquispacedConcaveCone`. -/
theorem boundedThreePieceNonEquispacedConcaveCone_def {n : ℕ} (x : Fin n → ℝ) (B : ℝ) :
    boundedThreePieceNonEquispacedConcaveCone x B =
      {θ ∈ threePieceNonEquispacedConcaveCone x | ∀ i : Fin n, |θ.ofLp i| ≤ B} := rfl

/-- Subcone of `nonEquispacedConcaveCone x` attaining a maximum at index `k`. -/
@[expose] def modeNonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ nonEquispacedConcaveCone x | ∀ i : Fin n, θ.ofLp i ≤ θ.ofLp k}

/-- Unfolding equation for `modeNonEquispacedConcaveCone`. -/
theorem modeNonEquispacedConcaveCone_def {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    modeNonEquispacedConcaveCone x k =
      {θ ∈ nonEquispacedConcaveCone x | ∀ i : Fin n, θ.ofLp i ≤ θ.ofLp k} := rfl

/-- `modeNonEquispacedConcaveCone x k` is closed. -/
theorem isClosed_modeNonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    IsClosed (modeNonEquispacedConcaveCone x k) := by
  rw [show modeNonEquispacedConcaveCone x k = nonEquispacedConcaveCone x ∩
    ⋂ i : Fin n, {θ : EuclideanSpace ℝ (Fin n) | θ.ofLp i ≤ θ.ofLp k} by
      ext θ; simp [modeNonEquispacedConcaveCone_def]]
  exact (isClosed_nonEquispacedConcaveCone x).inter <|
    isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- `nonEquispacedConcaveCone x ⊆ threePieceNonEquispacedConcaveCone x`. -/
theorem nonEquispacedConcaveCone_subset_threePiece {n : ℕ} (x : Fin n → ℝ) :
    nonEquispacedConcaveCone x ⊆ threePieceNonEquispacedConcaveCone x := fun _ hθ ↦
  ⟨0, n, Nat.zero_le n, le_rfl, subvec_mem_nonEquispacedConcaveCone _ hθ,
    subvec_mem_nonEquispacedConcaveCone _ hθ, subvec_mem_nonEquispacedConcaveCone _ hθ⟩

/-- Translating by `c • onesVec n` preserves `threePieceNonEquispacedConcaveCone x`. -/
theorem add_const_mem_threePieceNonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ threePieceNonEquispacedConcaveCone x) (c : ℝ) :
    θ + c • onesVec n ∈ threePieceNonEquispacedConcaveCone x := by
  rcases hθ with ⟨a, b, hab, hbn, h1, h2, h3⟩
  have hconst : ∀ (m : ℕ) (y : Fin m → ℝ), c • onesVec m ∈ nonEquispacedConcaveCone y := by
    intro m y i hi; simp [PiLp.smul_apply]
  refine ⟨a, b, hab, hbn, ?_, ?_, ?_⟩ <;>
    (rw [subvec_add, subvec_smul, subvec_onesVec]
     exact add_mem_nonEquispacedConcaveCone ‹_› (hconst _ _))

/-- For `0 < n`, `nonEquispacedConcaveCone x` is the union of `modeNonEquispacedConcaveCone x k`. -/
theorem iUnion_modeNonEquispacedConcaveCone {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (⋃ k : Fin n, modeNonEquispacedConcaveCone x k) = nonEquispacedConcaveCone x := by
  ext θ; simp only [Set.mem_iUnion, modeNonEquispacedConcaveCone_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hθ, _⟩ ↦ hθ, fun hθ ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ θ.ofLp i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨k, hθ, fun i ↦ hk i (Finset.mem_univ i)⟩

/-- Coordinate reversal maps `modeNonEquispacedConcaveCone x (Fin.rev k)` onto
`modeNonEquispacedConcaveCone (revDesign x) k`. -/
@[grind =] theorem revEquiv_mem_modeNonEquispacedConcaveCone_iff {n : ℕ} {x : Fin n → ℝ}
    {k : Fin n} {θ : EuclideanSpace ℝ (Fin n)} :
    revEquiv n θ ∈ modeNonEquispacedConcaveCone (revDesign x) k ↔
      θ ∈ modeNonEquispacedConcaveCone x (Fin.rev k) := by
  simp only [modeNonEquispacedConcaveCone_def, Set.mem_ofPred_eq,
    revEquiv_mem_nonEquispacedConcaveCone_iff, revEquiv_ofLp]
  exact and_congr_right fun _ ↦
    ⟨fun h i ↦ by simpa using h (Fin.rev i), fun h i ↦ h (Fin.rev i)⟩

/-- Unimodality of sequences in `modeNonEquispacedConcaveCone x k` for strictly increasing `x`. -/
theorem unimodal_of_mem_modeNonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {k : Fin n} {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ modeNonEquispacedConcaveCone x k) :
    (∀ ⦃i j : Fin n⦄, i ≤ j → j ≤ k → θ.ofLp i ≤ θ.ofLp j) ∧
      (∀ ⦃i j : Fin n⦄, k ≤ i → i ≤ j → θ.ofLp j ≤ θ.ofLp i) :=
  ⟨fun _ _ hij hjk ↦ le_ofLp_of_mem_nonEquispacedConcaveCone hx hθ.1 hij hjk le_rfl (hθ.2 _),
    fun _ _ hki hij ↦ le_ofLp_of_mem_nonEquispacedConcaveCone hx hθ.1 hki hij (hθ.2 _) le_rfl⟩

/-- Clamping `θ ∈ nonEquispacedConcaveCone x` to `[θstar_0 - L, θstar_{n-1} + L]` lies in
`threePieceNonEquispacedConcaveCone x`. -/
theorem truncateSeq_mem_threePieceNonEquispacedConcaveCone {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : StrictMono x) {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L : ℝ}
    (hL : 0 ≤ L) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x) :
    truncateSeq hn θstar L θ ∈ threePieceNonEquispacedConcaveCone x := by
  classical
  set lo := θstar.ofLp ⟨0, hn⟩ - L; set hi := θstar.ofLp ⟨n - 1, by omega⟩ + L
  have hlo_hi : lo ≤ hi := by
    dsimp only [lo, hi]
    linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, hn⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)]
  have htail : ∀ (a len : ℕ) (h : a + len ≤ n),
      (∀ j : Fin len, θ.ofLp ⟨a + j.1, by omega⟩ < lo) →
      subvec a len h (truncateSeq hn θstar L θ) ∈
        nonEquispacedConcaveCone (subdesign a len h x) := fun a len h hlt ↦ by
    rw [show subvec a len h (truncateSeq hn θstar L θ) = WithLp.toLp 2 (fun _ : Fin len ↦ lo) by
      ext j; simp only [subvec_ofLp, truncateSeq_ofLp]
      rw [max_eq_right (hlt j).le, min_eq_left hlo_hi]]
    exact const_mem_nonEquispacedConcaveCone _ lo
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ lo ≤ θ.ofLp i)
  by_cases hS : S.Nonempty
  · let imin := S.min' hS; let imax := S.max' hS
    have himin_val : imin.1 ≤ imax.1 := Finset.min'_le S imax (Finset.max'_mem S hS)
    have himin_mem : lo ≤ θ.ofLp imin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have himax_mem : lo ≤ θ.ofLp imax := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    refine ⟨imin.1, imax.1 + 1, by omega, by omega, htail 0 imin.1 _ fun j ↦ ?_, ?_,
      htail (imax.1 + 1) (n - (imax.1 + 1)) _ fun j ↦ ?_⟩
    · by_contra hge
      have hlo_j : lo ≤ θ.ofLp ⟨j.1, by omega⟩ := by simpa using not_lt.mp hge
      have hmem : (⟨j.1, by omega⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_j⟩
      exact not_le.mpr (show (⟨j.1, by omega⟩ : Fin n) < imin from Fin.lt_def.mpr j.2)
        (Finset.min'_le S _ hmem)
    · have hxsub : StrictMono (subdesign imin.1 (imax.1 + 1 - imin.1) (by omega) x) :=
        fun a b hab ↦ hx (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab))
      rw [show subvec imin.1 (imax.1 + 1 - imin.1) (by omega) (truncateSeq hn θstar L θ) =
          WithLp.toLp 2 (fun j : Fin (imax.1 + 1 - imin.1) ↦
            min ((subvec imin.1 (imax.1 + 1 - imin.1) (by omega) θ).ofLp j)
              ((WithLp.toLp 2 (fun _ : Fin (imax.1 + 1 - imin.1) ↦ hi) :
                EuclideanSpace ℝ (Fin (imax.1 + 1 - imin.1))).ofLp j)) by
        ext j; simp only [subvec_ofLp, truncateSeq_ofLp]
        rw [max_eq_left (le_ofLp_of_mem_nonEquispacedConcaveCone hx hθ
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
          himin_mem himax_mem)]]
      exact min_mem_nonEquispacedConcaveCone hxsub (subvec_mem_nonEquispacedConcaveCone _ hθ)
        (const_mem_nonEquispacedConcaveCone _ hi)
    · by_contra hge
      have hlo_j : lo ≤ θ.ofLp ⟨imax.1 + 1 + j.1, by omega⟩ := not_lt.mp hge
      have hmem : (⟨imax.1 + 1 + j.1, by omega⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_j⟩
      exact not_le.mpr (show imax < ⟨imax.1 + 1 + j.1, by omega⟩ from
        Fin.lt_def.mpr (by dsimp; omega)) (Finset.le_max' S _ hmem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hfull := htail 0 n (by omega) fun j ↦ by
      by_contra hge
      have hlo_j : lo ≤ θ.ofLp j := by simpa using not_lt.mp hge
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_j⟩
      rw [hS] at hmem; exact Finset.notMem_empty j hmem
    have hid : subvec 0 n (by omega) (truncateSeq hn θstar L θ) = truncateSeq hn θstar L θ := by
      ext j; simp
    have hxid : subdesign 0 n (by omega) x = x := by ext j; simp
    rw [hid, hxid] at hfull
    exact nonEquispacedConcaveCone_subset_threePiece x hfull

/-- Lower-tail localization for `θ ∈ nonEquispacedConcaveCone x` (`StrictMono x`). -/
theorem sublevel_subset_tails_of_mem_nonEquispacedConcaveCone {n m : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x)
    {a : ℝ} (hcard : {i : Fin n | θ.ofLp i < a}.ncard ≤ m) :
    {i : Fin n | θ.ofLp i < a} ⊆ {i : Fin n | i.1 < m ∨ n - m ≤ i.1} := by
  classical
  intro i hi; rw [Set.mem_ofPred_eq] at hi ⊢
  by_contra hmid; push Not at hmid; rcases hmid with ⟨hmi, hin⟩
  let F := Finset.univ.filter (fun j : Fin n ↦ θ.ofLp j < a)
  have hFcard : F.card ≤ m := by
    rwa [show {j : Fin n | θ.ofLp j < a} = (F : Set (Fin n)) by ext j; simp [F],
      Set.ncard_coe_finset] at hcard
  have hLnot : ¬ Finset.Iic i ⊆ F := fun hsub ↦ by
    have hc := (Finset.card_le_card hsub).trans hFcard; simp at hc; omega
  have hRnot : ¬ Finset.Ici i ⊆ F := fun hsub ↦ by
    have hc := (Finset.card_le_card hsub).trans hFcard; simp at hc; omega
  obtain ⟨jL, hjL_mem, hjL_not⟩ := Finset.not_subset.mp hLnot
  obtain ⟨jR, hjR_mem, hjR_not⟩ := Finset.not_subset.mp hRnot
  simp only [Finset.mem_Iic, Finset.mem_Ici, F, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt] at hjL_mem hjL_not hjR_mem hjR_not
  linarith [le_ofLp_of_mem_nonEquispacedConcaveCone hx hθ hjL_mem hjR_mem hjL_not hjR_not]

/-- Upper-excursion localization around the mode for `θ ∈ modeNonEquispacedConcaveCone x k`. -/
theorem superlevel_subset_interval_of_mem_modeNonEquispacedConcaveCone {n m : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) {k : Fin n} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ modeNonEquispacedConcaveCone x k) {b : ℝ}
    (hcard : {i : Fin n | b < θ.ofLp i}.ncard ≤ m) :
    {i : Fin n | b < θ.ofLp i} ⊆ {i : Fin n | k.1 < i.1 + m ∧ i.1 < k.1 + m} := by
  classical
  intro i hi; rw [Set.mem_ofPred_eq] at hi ⊢
  let F := Finset.univ.filter (fun j : Fin n ↦ b < θ.ofLp j)
  have hFcard : F.card ≤ m := by
    rwa [show {j : Fin n | b < θ.ofLp j} = (F : Set (Fin n)) by ext j; simp [F],
      Set.ncard_coe_finset] at hcard
  have huni := unimodal_of_mem_modeNonEquispacedConcaveCone hx hθ
  rcases le_total i k with hik | hki
  · have hsub : Finset.Icc i k ⊆ F := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hi (huni.1 hj.1 hj.2)
    have hc := (Finset.card_le_card hsub).trans hFcard; rw [Fin.card_Icc] at hc
    have hik_val : i.1 ≤ k.1 := hik; omega
  · have hsub : Finset.Icc k i ⊆ F := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hi (huni.2 hj.1 hj.2)
    have hc := (Finset.card_le_card hsub).trans hFcard; rw [Fin.card_Icc] at hc
    have hki_val : k.1 ≤ i.1 := hki; omega

end NonEquispacedTruncation

/-! ### 2. `[0, 1]` normalization, piecewise-linear interpolation, and `L²([0, 1])` lower bound -/

section NonEquispacedInterpolation

/-- Affine normalization of an ordered design `x` (`2 ≤ n`) onto `[0, 1]`. -/
@[expose] noncomputable def normDesign {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (x i - x ⟨0, by omega⟩) / (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩)

/-- Endpoint values and monotonicity of `normDesign`. -/
theorem normDesign_props {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    normDesign hn x ⟨0, by omega⟩ = 0 ∧
    normDesign hn x ⟨n - 1, by omega⟩ = 1 ∧
    StrictMono (normDesign hn x) ∧
    nonEquispacedConcaveCone (normDesign hn x) = nonEquispacedConcaveCone x := by
  have hspan : 0 < x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
  refine ⟨by simp [normDesign], by simp [normDesign, div_self hspan.ne'],
    fun i j hij ↦ div_lt_div_of_pos_right (sub_lt_sub_right (hx hij) _) hspan,
    nonEquispacedConcaveCone_affine_transform x _ hspan⟩

/-- Under `IsQuasiUniformDesign x h_lo κ` (`2 ≤ n`), every normalized grid gap of `normDesign hn x`
is at least `1 / (κ * n)`. -/
theorem one_div_kappa_mul_n_le_gap_normDesign {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} {h_lo κ : ℝ}
    (hx : IsQuasiUniformDesign x h_lo κ) {k : ℕ} (hk : k + 1 < n) :
    1 / (κ * (n : ℝ)) ≤
      normDesign hn x ⟨k + 1, hk⟩ - normDesign hn x ⟨k, by omega⟩ := by
  have hmono := strictMono_of_isQuasiUniformDesign hx
  have hspan_pos : 0 < x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ :=
    sub_pos.mpr (hmono (Fin.lt_def.mpr (by dsimp; omega)))
  have hsum : ∀ (m : ℕ) (hm : m < n),
      x ⟨m, hm⟩ - x ⟨0, by omega⟩ ≤ (m : ℝ) * (κ * h_lo) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hgap := (hx.2.2 r hr).2
      rw [Nat.cast_add, Nat.cast_one]; linarith
  have hspan_le : x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ ≤ (n : ℝ) * (κ * h_lo) := by
    have h1 := hsum (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    have hnn : 0 ≤ κ * h_lo := mul_nonneg (zero_le_one.trans hx.2.1) hx.1.le
    nlinarith
  have hgap_lo := (hx.2.2 k hk).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hx.2.1
  have hgap_nn : 0 ≤ x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ := by linarith [hx.1, hgap_lo]
  have hdiv : h_lo / ((n : ℝ) * (κ * h_lo)) ≤
      (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) / (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) :=
    (div_le_div_iff₀ (mul_pos hn_pos (mul_pos hκ_pos hx.1)) hspan_pos).mpr
      (mul_le_mul hgap_lo hspan_le hspan_pos.le hgap_nn)
  have hlhs : h_lo / ((n : ℝ) * (κ * h_lo)) = 1 / (κ * (n : ℝ)) := by
    field_simp [hx.1.ne', hκ_pos.ne']
  have hrhs : normDesign hn x ⟨k + 1, hk⟩ - normDesign hn x ⟨k, by omega⟩ =
      (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) / (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) := by
    simp only [normDesign]; ring
  linarith

/-- Active interval index `k < n - 1` for non-equispaced piecewise-linear interpolation at `t`. -/
@[expose] noncomputable def nonEquispacedInterpSeg {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (t : ℝ) : ℕ :=
  let S : Finset (Fin (n - 1)) :=
    @Finset.filter (Fin (n - 1)) (fun k : Fin (n - 1) ↦ y ⟨k.1, by omega⟩ ≤ t)
      (Classical.decPred _) Finset.univ
  if hS : S.Nonempty then (S.max' hS).1 else 0

private lemma nonEquispacedInterpSeg_lt {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (t : ℝ) :
    nonEquispacedInterpSeg hn y t < n - 1 := by
  classical
  dsimp only [nonEquispacedInterpSeg]
  split_ifs with hS
  · exact (Finset.max' _ hS).2
  · omega

/-- Piecewise-linear interpolation of `θ : EuclideanSpace ℝ (Fin n)` over ordered knots `y`. -/
@[expose] noncomputable def nonEquispacedInterp {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  let k : ℕ := nonEquispacedInterpSeg hn y t
  have hk : k + 1 < n := by have := nonEquispacedInterpSeg_lt hn y t; omega
  θ.ofLp ⟨k, by omega⟩ +
    ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) / (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) *
      (t - y ⟨k, by omega⟩)

/-- Unfolding equation for `nonEquispacedInterp`. -/
theorem nonEquispacedInterp_def {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonEquispacedInterp hn y θ t =
      let k : ℕ := nonEquispacedInterpSeg hn y t
      have hk : k + 1 < n := by have := nonEquispacedInterpSeg_lt hn y t; omega
      θ.ofLp ⟨k, by omega⟩ +
        ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) / (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) *
          (t - y ⟨k, by omega⟩) := rfl

private lemma nonEquispacedInterp_of_seg {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (t : ℝ) {k : ℕ} (hk : k + 1 < n)
    (hseg : nonEquispacedInterpSeg hn y t = k) :
    nonEquispacedInterp hn y θ t =
      θ.ofLp ⟨k, by omega⟩ +
        ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) /
          (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) := by
  rw [nonEquispacedInterp_def]; dsimp only
  have h1 : ∀ (m : ℕ) (hm1 : m < n) (hm2 : m + 1 < n), m = k →
      θ.ofLp ⟨m, hm1⟩ + ((θ.ofLp ⟨m + 1, hm2⟩ - θ.ofLp ⟨m, hm1⟩) /
        (y ⟨m + 1, hm2⟩ - y ⟨m, hm1⟩)) * (t - y ⟨m, hm1⟩) =
      θ.ofLp ⟨k, by omega⟩ + ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) /
        (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) := by
    rintro _ hm1 hm2 rfl; rfl
  exact h1 (nonEquispacedInterpSeg hn y t) _ _ hseg

/-- Linearity of `nonEquispacedInterp` under subtraction of vectors. -/
theorem nonEquispacedInterp_sub {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (θ ν : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonEquispacedInterp hn y θ t - nonEquispacedInterp hn y ν t =
      nonEquispacedInterp hn y (θ - ν) t := by
  simp only [nonEquispacedInterp_def, PiLp.sub_apply]; ring

/-- On `[y_k, y_{k+1}]` (`k + 1 < n`), `nonEquispacedInterp hn y θ` equals the secant interpolant
between `(y_k, θ_k)` and `(y_{k+1}, θ_{k+1})`. -/
theorem nonEquispacedInterp_eq_on_subinterval {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : StrictMono y) (θ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (ht0 : y ⟨k, by omega⟩ ≤ t) (ht1 : t ≤ y ⟨k + 1, hk⟩) :
    nonEquispacedInterp hn y θ t =
      θ.ofLp ⟨k, by omega⟩ +
        ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) /
          (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) := by
  classical
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun j : Fin (n - 1) ↦ y ⟨j.1, by omega⟩ ≤ t)
  have hk_mem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ S := by simp [S, ht0]
  have hS : S.Nonempty := ⟨⟨k, by omega⟩, hk_mem⟩
  rcases lt_or_eq_of_le ht1 with hlt | heq
  · have hseg : nonEquispacedInterpSeg hn y t = k := by
      have hmax : S.max' hS = ⟨k, by omega⟩ := by
        refine le_antisymm (Finset.max'_le S hS _ fun j hj ↦ ?_) (Finset.le_max' S _ hk_mem)
        have hj_le : y ⟨j.1, by omega⟩ < y ⟨k + 1, hk⟩ :=
          lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hlt
        have hj_idx : (⟨j.1, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := hy.lt_iff_lt.mp hj_le
        change j.1 ≤ k; exact Nat.lt_succ_iff.mp (Fin.lt_def.mp hj_idx)
      rw [nonEquispacedInterpSeg, dite_eq_left hS]
      exact congrArg Fin.val hmax
    exact nonEquispacedInterp_of_seg hn y θ t hk hseg
  · by_cases hk2 : k + 1 < n - 1
    · have hk1_mem : (⟨k + 1, hk2⟩ : Fin (n - 1)) ∈ S := by simp [S, heq]
      have hmax : S.max' hS = ⟨k + 1, hk2⟩ := by
        refine le_antisymm (Finset.max'_le S hS _ fun j hj ↦ ?_) (Finset.le_max' S _ hk1_mem)
        have hj_le : y ⟨j.1, by omega⟩ ≤ y ⟨k + 1, hk⟩ :=
          (Finset.mem_filter.mp hj).2.trans heq.le
        exact Fin.le_def.mp (hy.le_iff_le.mp hj_le)
      have hseg : nonEquispacedInterpSeg hn y t = k + 1 := by
        rw [nonEquispacedInterpSeg, dite_eq_left hS]
        exact congrArg Fin.val hmax
      have hd : y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≠ 0 :=
        (sub_pos.mpr (hy (Fin.lt_def.mpr (by dsimp; omega)))).ne'
      rw [nonEquispacedInterp_of_seg hn y θ t (by omega) hseg]
      have ht_eq : t - y ⟨k + 1, by omega⟩ = 0 := sub_eq_zero.mpr heq
      have ht_eq' : t - y ⟨k, by omega⟩ = y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ := by linarith [heq]
      rw [ht_eq, mul_zero, add_zero, ht_eq', div_mul_cancel₀ _ hd]
      ring
    · have hk_eq : k = n - 2 := by omega
      have hmax : S.max' hS = ⟨k, by omega⟩ := by
        refine le_antisymm (Finset.max'_le S hS _ fun j _ ↦ ?_) (Finset.le_max' S _ hk_mem)
        change j.1 ≤ k
        have hj := j.2
        omega
      have hseg : nonEquispacedInterpSeg hn y t = k := by
        rw [nonEquispacedInterpSeg, dite_eq_left hS]
        exact congrArg Fin.val hmax
      exact nonEquispacedInterp_of_seg hn y θ t hk hseg

private lemma nonEquispacedInterpSeg_bounds {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (_hy : StrictMono y) (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨n - 1, by omega⟩ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    y ⟨nonEquispacedInterpSeg hn y t, by have := nonEquispacedInterpSeg_lt hn y t; omega⟩ ≤ t ∧
      t ≤ y ⟨nonEquispacedInterpSeg hn y t + 1,
        by have := nonEquispacedInterpSeg_lt hn y t; omega⟩ := by
  classical
  have hseg_lt := nonEquispacedInterpSeg_lt hn y t
  set k : ℕ := nonEquispacedInterpSeg hn y t
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun j : Fin (n - 1) ↦ y ⟨j.1, by omega⟩ ≤ t)
  have h0_mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ S := by simp [S, hy0, ht.1]
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
  have hkeq : k = (S.max' hS).1 := by
    dsimp only [k, nonEquispacedInterpSeg]; rw [dite_eq_left hS]
  refine ⟨?_, ?_⟩
  · have hm := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    simpa [← hkeq] using hm
  · by_cases hk2 : k + 1 < n - 1
    · by_contra hgt; push Not at hgt
      have hle_y : y ⟨k + 1, by omega⟩ ≤ t := hgt.le
      have hmem : (⟨k + 1, hk2⟩ : Fin (n - 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_y⟩
      have hle : k + 1 ≤ (S.max' hS).1 := Fin.le_def.mp (Finset.le_max' S _ hmem)
      omega
    · have hk_eq : k + 1 = n - 1 := by omega
      change t ≤ y ⟨k + 1, by omega⟩
      have hyeq : (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hk_eq
      rw [hyeq, hy1]
      exact ht.2

/-- For `y` normalized to `y_0 = 0, y_{n-1} = 1` (`StrictMono y`) and
`θ ∈ nonEquispacedConcaveCone y`, `nonEquispacedInterp hn y θ` is concave on `[0, 1]`. -/
theorem concaveOn_Icc_nonEquispacedInterp {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : StrictMono y) (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨n - 1, by omega⟩ = 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone y) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (nonEquispacedInterp hn y θ) := by
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let slope : Fin (n - 1) → ℝ := fun j ↦
    (θ.ofLp ⟨j.1 + 1, by omega⟩ - θ.ofLp ⟨j.1, by omega⟩) /
      (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩)
  let c : Fin (n - 1) → ℝ := fun j ↦ θ.ofLp ⟨j.1, by omega⟩ - slope j * y ⟨j.1, by omega⟩
  refine (concaveOn_inf_affine_nonEquispaced (convex_Icc 0 1) hne c slope).congr fun t ht ↦ ?_
  have hseg_lt := nonEquispacedInterpSeg_lt hn y t
  set k : ℕ := nonEquispacedInterpSeg hn y t
  obtain ⟨hk0, hk1⟩ := nonEquispacedInterpSeg_bounds hn hy hy0 hy1 ht
  have hdk : 0 < y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩ :=
    sub_pos.mpr (hy (Fin.lt_def.mpr (by dsimp; omega)))
  set u : ℝ := (t - y ⟨k, by omega⟩) / (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩)
  have hu_ge : 0 ≤ u := div_nonneg (sub_nonneg.mpr hk0) hdk.le
  have hu_le : u ≤ 1 := (div_le_one hdk).mpr (by linarith)
  rw [nonEquispacedInterp_eq_on_subinterval hn hy θ (by omega) hk0 hk1]
  rw [show θ.ofLp ⟨k, by omega⟩ + ((θ.ofLp ⟨k + 1, by omega⟩ - θ.ofLp ⟨k, by omega⟩) /
      (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) =
      c ⟨k, hseg_lt⟩ + slope ⟨k, hseg_lt⟩ * t by dsimp only [c, slope, k]; ring]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (⟨k, hseg_lt⟩ : Fin (n - 1))))
    (Finset.le_inf' hne _ fun j _ ↦ ?_)
  have hL0 := ofLp_le_secant_line_nonEquispaced hy hθ (k := j.1) (by omega) ⟨k, by omega⟩
  have hL1 := ofLp_le_secant_line_nonEquispaced hy hθ (k := j.1) (by omega) ⟨k + 1, by omega⟩
  have hcomb : c ⟨k, hseg_lt⟩ + slope ⟨k, hseg_lt⟩ * t =
      (1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩ := by
    dsimp only [c, slope, u, k]; field_simp [hdk.ne']; ring
  have hline : c j + slope j * t =
      (1 - u) * (θ.ofLp ⟨j.1, by omega⟩ + slope j * (y ⟨k, by omega⟩ - y ⟨j.1, by omega⟩)) +
        u * (θ.ofLp ⟨j.1, by omega⟩ + slope j * (y ⟨k + 1, by omega⟩ - y ⟨j.1, by omega⟩)) := by
    dsimp only [c, u]; field_simp [hdk.ne']; ring
  rw [hcomb, hline]
  nlinarith [hu_ge, hu_le]

/-- Uniform bound for `nonEquispacedInterp` on `[0, 1]` under `y_0 = 0, y_{n-1} = 1`. -/
theorem abs_nonEquispacedInterp_le {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hy : StrictMono y)
    (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨n - 1, by omega⟩ = 1)
    {θ : EuclideanSpace ℝ (Fin n)} {B : ℝ} (hB : ∀ i : Fin n, |θ.ofLp i| ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |nonEquispacedInterp hn y θ t| ≤ B := by
  have hseg_lt := nonEquispacedInterpSeg_lt hn y t
  set k : ℕ := nonEquispacedInterpSeg hn y t
  obtain ⟨hk0, hk1⟩ := nonEquispacedInterpSeg_bounds hn hy hy0 hy1 ht
  have hdk : 0 < y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩ :=
    sub_pos.mpr (hy (Fin.lt_def.mpr (by dsimp; omega)))
  set u : ℝ := (t - y ⟨k, by omega⟩) / (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hk0) hdk.le
  have hu1 : u ≤ 1 := (div_le_one hdk).mpr (by linarith)
  rw [nonEquispacedInterp_eq_on_subinterval hn hy θ (by omega) hk0 hk1,
    show θ.ofLp ⟨k, by omega⟩ + ((θ.ofLp ⟨k + 1, by omega⟩ - θ.ofLp ⟨k, by omega⟩) /
        (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) =
        (1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩ by
      dsimp only [u]; field_simp [hdk.ne']; ring]
  calc |(1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩|
      ≤ |(1 - u) * θ.ofLp ⟨k, by omega⟩| + |u * θ.ofLp ⟨k + 1, by omega⟩| := abs_add_le _ _
    _ = (1 - u) * |θ.ofLp ⟨k, by omega⟩| + u * |θ.ofLp ⟨k + 1, by omega⟩| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
    _ ≤ (1 - u) * B + u * B := by nlinarith [hB ⟨k, by omega⟩, hB ⟨k + 1, by omega⟩]
    _ = B := by ring

private lemma continuousOn_nonEquispacedInterp_Icc {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : StrictMono y) (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨n - 1, by omega⟩ = 1)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (nonEquispacedInterp hn y θ) (Set.Icc (0 : ℝ) 1) := by
  have hstep : ∀ r : ℕ, (hr : r ≤ n - 1) →
      ContinuousOn (nonEquispacedInterp hn y θ) (Set.Icc 0 (y ⟨r, by omega⟩)) := by
    intro r hr
    induction r with
    | zero => rw [hy0]; simp
    | succ k ih =>
      have hk : k + 1 < n := by omega
      have h0k : 0 ≤ y ⟨k, by omega⟩ := by rw [← hy0]; exact hy.monotone (Nat.zero_le _)
      have hkk : y ⟨k, by omega⟩ ≤ y ⟨k + 1, hk⟩ :=
        (hy (Fin.lt_def.mpr (by dsimp; omega))).le
      rw [← Set.Icc_union_Icc_eq_Icc h0k hkk]
      refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
      have haff : Continuous fun t : ℝ ↦ θ.ofLp ⟨k, by omega⟩ +
          ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) /
            (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)) * (t - y ⟨k, by omega⟩) := by fun_prop
      exact haff.continuousOn.congr fun t ht ↦
        nonEquispacedInterp_eq_on_subinterval hn hy θ hk ht.1 ht.2
  simpa [hy1] using hstep (n - 1) le_rfl

/-- **Quasi-uniform discrete-to-continuous `L²([0, 1])` lower bound (Remark 3.2):**
For `2 ≤ n` and `IsQuasiUniformDesign x h_lo κ`, setting `y := normDesign hn x`,
`(1 / (6 * κ * n)) * ‖θ - ν‖ ^ 2 ≤ ∫ t in Set.Icc 0 1, (f_θ(t) - f_ν(t)) ^ 2`. -/
theorem norm_sub_sq_div_le_integral_nonEquispacedInterp_sq {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} {h_lo κ : ℝ} (hx : IsQuasiUniformDesign x h_lo κ)
    (θ ν : EuclideanSpace ℝ (Fin n)) :
    (1 / (6 * κ * (n : ℝ))) * ‖θ - ν‖ ^ 2 ≤
      ∫ t in Set.Icc (0 : ℝ) 1,
        (nonEquispacedInterp hn (normDesign hn x) θ t -
          nonEquispacedInterp hn (normDesign hn x) ν t) ^ 2 := by
  set y := normDesign hn x
  have hmono_x := strictMono_of_isQuasiUniformDesign hx
  obtain ⟨hy0, hy1, hy_mono, _⟩ := normDesign_props hn hmono_x
  set d := θ - ν
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hx.2.1
  simp_rw [nonEquispacedInterp_sub hn y θ ν]
  let g : ℝ → ℝ := fun t ↦ (nonEquispacedInterp hn y d t) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_nonEquispacedInterp_Icc hn hy_mono hy0 hy1 d).pow 2
  change (1 / (6 * κ * (n : ℝ))) * ‖d‖ ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, g t
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let knot : ℕ → ℝ := fun k ↦ if hk : k < n then y ⟨k, hk⟩ else 1
  have hknot_eq : ∀ (k : ℕ) (hk : k < n), knot k = y ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hknot_mem : ∀ k ≤ n - 1, knot k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    rw [hknot_eq k (by omega)]
    exact ⟨by rw [← hy0]; exact hy_mono.monotone (Nat.zero_le _),
      by rw [← hy1]; exact hy_mono.monotone (Fin.le_def.mpr (by dsimp; omega))⟩
  have hint : ∀ k < n - 1, IntervalIntegrable g MeasureTheory.volume (knot k) (knot (k + 1)) :=
    fun k hk ↦ (hg_cont.mono <| Set.uIcc_subset_Icc (hknot_mem k (by omega))
      (hknot_mem (k + 1) (by omega))).intervalIntegrable
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := knot) (n := n - 1) hint
  rw [hknot_eq 0 (by omega), show y ⟨0, by omega⟩ = 0 from hy0,
    hknot_eq (n - 1) (by omega), show y ⟨n - 1, by omega⟩ = 1 from hy1] at hadj
  rw [← hadj, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in knot k..knot (k + 1), g t) (n - 1)]
  have hseg : ∀ k : Fin (n - 1),
      (1 / (6 * κ * (n : ℝ))) * (d.ofLp ⟨k.1, by omega⟩ ^ 2 + d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2) ≤
        ∫ t in knot k.1..knot (k.1 + 1), g t := by
    intro k
    have hk1 : k.1 + 1 < n := by omega
    rw [hknot_eq k.1 (by omega), hknot_eq (k.1 + 1) hk1]
    set a := d.ofLp ⟨k.1, by omega⟩; set b := d.ofLp ⟨k.1 + 1, hk1⟩
    set y0 := y ⟨k.1, by omega⟩; set Δ := y ⟨k.1 + 1, hk1⟩ - y0
    have hΔ_pos : 0 < Δ := sub_pos.mpr (hy_mono (Fin.lt_def.mpr (by dsimp; omega)))
    have hΔ_lo : 1 / (κ * (n : ℝ)) ≤ Δ :=
      one_div_kappa_mul_n_le_gap_normDesign hn hx hk1
    let p : ℝ → ℝ := fun t ↦ (a + ((b - a) / Δ) * (t - y0)) ^ 2
    have hcongr : Set.EqOn g p (Set.uIcc y0 (y ⟨k.1 + 1, hk1⟩)) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro t ht; dsimp only [g, p]
      rw [nonEquispacedInterp_eq_on_subinterval hn hy_mono d hk1 ht.1 ht.2]
    rw [intervalIntegral.integral_congr hcongr]
    let ufn : ℝ → ℝ := fun t ↦ (t - y0) / Δ
    let F : ℝ → ℝ := fun t ↦ Δ * (a ^ 2 * ufn t + a * (b - a) * (ufn t * ufn t) +
      (1 / 3) * (b - a) ^ 2 * (ufn t * ufn t * ufn t))
    have hderiv : ∀ t ∈ Set.uIcc y0 (y ⟨k.1 + 1, hk1⟩), HasDerivAt F (p t) t := by
      intro t _
      have hu : HasDerivAt ufn (1 / Δ) t := by
        simpa [ufn, div_eq_mul_inv] using
          ((hasDerivAt_id t).sub (hasDerivAt_const t y0)).mul_const (1 / Δ)
      refine HasDerivAt.const_mul Δ (((HasDerivAt.const_mul (a ^ 2) hu).add
        (HasDerivAt.const_mul (a * (b - a)) (HasDerivAt.mul hu hu))).add
        (HasDerivAt.const_mul ((1 / 3 : ℝ) * (b - a) ^ 2)
          (HasDerivAt.mul (HasDerivAt.mul hu hu) hu))) |>.congr_deriv ?_
      simp only [p, ufn, Pi.mul_apply]; field_simp [hΔ_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.continuousOn (by dsimp only [p]; fun_prop)).intervalIntegrable)]
    have u0 : ufn y0 = 0 := by dsimp [ufn]; simp
    have u1 : ufn (y ⟨k.1 + 1, hk1⟩) = 1 := by dsimp [ufn, Δ]; exact div_self hΔ_pos.ne'
    dsimp only [F]; rw [u0, u1]
    have hquad : Δ * (a ^ 2 * 1 + a * (b - a) * (1 * 1) + (1 / 3) * (b - a) ^ 2 * (1 * 1 * 1)) -
        Δ * (a ^ 2 * 0 + a * (b - a) * (0 * 0) + (1 / 3) * (b - a) ^ 2 * (0 * 0 * 0)) =
        Δ / 6 * (a ^ 2 + b ^ 2 + (a + b) ^ 2) := by ring
    have hstep1 : (Δ / 6) * (a ^ 2 + b ^ 2) ≤ Δ / 6 * (a ^ 2 + b ^ 2 + (a + b) ^ 2) := by
      nlinarith [sq_nonneg (a + b), hΔ_pos]
    have hstep2 : (1 / (6 * κ * (n : ℝ))) * (a ^ 2 + b ^ 2) ≤ (Δ / 6) * (a ^ 2 + b ^ 2) := by
      have hdiv6 : 1 / (6 * κ * (n : ℝ)) ≤ Δ / 6 := by
        rw [show (1 : ℝ) / (6 * κ * (n : ℝ)) = (1 / (κ * (n : ℝ))) / 6 by ring]; linarith
      exact mul_le_mul_of_nonneg_right hdiv6 (add_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun k _ ↦ hseg k)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]
  let fn : ℕ → ℝ := fun i ↦ if hi : i < n then d.ofLp ⟨i, hi⟩ ^ 2 else 0
  have hL : (∑ i : Fin n, d.ofLp i ^ 2) = ∑ i ∈ Finset.range n, fn i := by
    rw [← Fin.sum_univ_eq_sum_range fn n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [fn]; rw [dite_eq_left i.2]
  have hR : (∑ k : Fin (n - 1), d.ofLp ⟨k.1, by omega⟩ ^ 2) =
      ∑ k ∈ Finset.range (n - 1), fn k := by
    rw [← Fin.sum_univ_eq_sum_range fn (n - 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [fn]; rw [dite_eq_left (by omega)]
  have hsplit : (∑ i : Fin n, d.ofLp i ^ 2) =
      (∑ k : Fin (n - 1), d.ofLp ⟨k.1, by omega⟩ ^ 2) + d.ofLp ⟨n - 1, by omega⟩ ^ 2 := by
    rw [hL, hR, show Finset.range n = Finset.range ((n - 1) + 1) from
      congr_arg Finset.range (by omega), Finset.sum_range_succ]
    dsimp only [fn]; rw [dite_eq_left (show n - 1 < n by omega)]
  have hlast : d.ofLp ⟨n - 1, by omega⟩ ^ 2 ≤
      ∑ k : Fin (n - 1), d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2 := by
    have hmem := Finset.single_le_sum
      (f := fun k : Fin (n - 1) ↦ d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨n - 2, by omega⟩ : Fin (n - 1)))
    rwa [show (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hmem
  linarith

end NonEquispacedInterpolation

end Papers.arxiv_1512_04658
