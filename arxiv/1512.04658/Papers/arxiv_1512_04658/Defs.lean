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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carrier Cones, Projections, Truncation Geometry, and Interpolation in Concave Regression

Carrier definitions and deterministic geometric infrastructure for the sequence formulation of
univariate concave regression in Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave
Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658)):

1. **Concave sequence cone and symmetry**: the polyhedral second-difference cone `concaveCone n`,
   its characterization via evaluations of globally concave functions on equispaced grids, discrete
   first-difference and secant monotonicity, and the coordinate-reversal linear isometry `revEquiv`.
2. **Least squares estimators, affine subspace, range, risk, and Gaussian width**: the unconstrained
   concave LSE `lse`, the 2-dimensional affine sequence subspace `affineSeqSubspace` and its
   orthogonal projection invariance, the constrained LSE `lseOrthogonal` with orthogonal projection
   splitting, the sequence range `vecRange` and misspecified range `misspecRange`, the normalized
   mean squared error risk `mseRisk`, and the localized Gaussian suprema functionals `gaussSupSet`
   and `gaussSupFun`.
3. **Bounded cones, three-piece concave cones, mode cones, truncation, and interpolation**:
   bounded concave sequences `boundedConcaveCone`, contiguous block extraction `subvec`, the
   three-piece concave set `threePieceConcaveCone` and `boundedThreePieceConcaveCone`, fixed-mode
   subcones `modeConcaveCone` with unimodality, the two-sided sequence clamping `truncateSeq` with
   contraction, three-piece concavity, and tail/mode level-set localization, and piecewise-linear
   interpolation `piecewiseLinInterp` on `[0, 1]` with concavity and the `L²` lower bound.

## Main declarations

- `Papers.arxiv_1512_04658.concaveCone`,
  `Papers.arxiv_1512_04658.mem_concaveCone_iff_exists_concaveOn`,
  `Papers.arxiv_1512_04658.diff_antitone_of_mem_concaveCone`,
  `Papers.arxiv_1512_04658.secant_le_of_mem_concaveCone`,
  `Papers.arxiv_1512_04658.revEquiv`.
- `Papers.arxiv_1512_04658.lse`, `Papers.arxiv_1512_04658.onesVec`,
  `Papers.arxiv_1512_04658.indexVec`, `Papers.arxiv_1512_04658.affineSeqSubspace`,
  `Papers.arxiv_1512_04658.lseOrthogonal`,
  `Papers.arxiv_1512_04658.lse_eq_lseOrthogonal_add_starProjection`.
- `Papers.arxiv_1512_04658.vecRange`, `Papers.arxiv_1512_04658.misspecRange`,
  `Papers.arxiv_1512_04658.mseRisk`, `Papers.arxiv_1512_04658.gaussSupSet`,
  `Papers.arxiv_1512_04658.gaussSupFun`.
- `Papers.arxiv_1512_04658.boundedConcaveCone`, `Papers.arxiv_1512_04658.subvec`,
  `Papers.arxiv_1512_04658.threePieceConcaveCone`,
  `Papers.arxiv_1512_04658.boundedThreePieceConcaveCone`,
  `Papers.arxiv_1512_04658.modeConcaveCone`.
- `Papers.arxiv_1512_04658.truncateSeq`,
  `Papers.arxiv_1512_04658.truncateSeq_mem_threePieceConcaveCone`,
  `Papers.arxiv_1512_04658.sublevel_subset_tails_of_mem_concaveCone`,
  `Papers.arxiv_1512_04658.superlevel_subset_interval_of_mem_modeConcaveCone`.
- `Papers.arxiv_1512_04658.piecewiseLinInterp`,
  `Papers.arxiv_1512_04658.concaveOn_Icc_piecewiseLinInterp`,
  `Papers.arxiv_1512_04658.norm_sub_sq_div_six_le_integral_piecewiseLinInterp_sq`.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`):
- Section 1 (`conv7.tex` lines 290--316): `concaveCone`, `mem_concaveCone_iff_exists_concaveOn`,
  `lse`, `mseRisk`, `onesVec`, `indexVec`, `affineSeqSubspace`.
- Section 2 (`conv7.tex` lines 324, 356--358): `vecRange`, `gaussSupSet`, `gaussSupFun`.
- Subsection 3.1 (`conv7.tex` lines 385--388, 415--425): `lseOrthogonal`,
  `starProjection_orthogonal_mem_concaveCone`, `lse_eq_lseOrthogonal_add_starProjection`.
- Subsection 3.2 (`conv7.tex` lines 490--537, 559--753, 822--831): `boundedConcaveCone`,
  `piecewiseLinInterp`, `norm_sub_sq_div_six_le_integral_piecewiseLinInterp_sq`, `subvec`,
  `inner_eq_inner_subvec_add`, `threePieceConcaveCone`, `boundedThreePieceConcaveCone`,
  `modeConcaveCone`, `truncateSeq` (clamping to `[\theta^*_1 - L, \theta^*_n + L]` depicted in
  Figure 1 and lines 633--691, where line 578 omits `-\theta_i` inside the indicator shorthand),
  `truncateSeq_mem_threePieceConcaveCone`, `ncard_lt_abs_sub_mul_sq_le`,
  `sublevel_subset_tails_of_mem_concaveCone`,
  `superlevel_subset_interval_of_mem_modeConcaveCone`.
- Section 4 (`conv7.tex` lines 856, 884--894): `misspecRange`,
  `lse_eq_lseOrthogonal_of_mem_orthogonal`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1512_04658

/-! ### 1. Concave sequence cone, slope monotonicity, equispaced evaluation, and reversal -/

section ConcaveCone

/-- Constant all-ones vector `(1, …, 1)` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
/-- Unfolding equation for `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl
/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =] theorem onesVec_ofLp (n : ℕ) (i : Fin n) : (onesVec n).ofLp i = 1 := rfl

/-- Linearly indexed sequence `(1, 2, …, n)` in `EuclideanSpace ℝ (Fin n)`. -/
def indexVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (i : ℝ) + 1)
/-- Unfolding equation for `indexVec`. -/
theorem indexVec_def (n : ℕ) : indexVec n = WithLp.toLp 2 (fun i : Fin n ↦ (i : ℝ) + 1) := rfl
/-- Coordinate evaluation of `indexVec`. -/
@[simp, grind =] theorem indexVec_ofLp (n : ℕ) (i : Fin n) :
    (indexVec n).ofLp i = (i : ℝ) + 1 := rfl

/-- The polyhedral cone of discrete concave sequences in `EuclideanSpace ℝ (Fin n)`, defined by
nonpositivity of second differences `θ_{i+2} - θ_{i+1} ≤ θ_{i+1} - θ_i`. -/
def concaveCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∀ i : ℕ, (h : i + 2 < n) →
    θ.ofLp ⟨i + 2, h⟩ - θ.ofLp ⟨i + 1, by omega⟩ ≤ θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩}
/-- Unfolding equation for `concaveCone`. -/
theorem concaveCone_def (n : ℕ) : concaveCone n = {θ | ∀ i : ℕ, (h : i + 2 < n) →
    θ.ofLp ⟨i + 2, h⟩ - θ.ofLp ⟨i + 1, by omega⟩ ≤
      θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩} := rfl
/-- Second-difference membership characterization of `concaveCone n`. -/
@[simp, grind =] theorem mem_concaveCone_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ concaveCone n ↔ ∀ i : ℕ, (h : i + 2 < n) →
      θ.ofLp ⟨i + 2, h⟩ - θ.ofLp ⟨i + 1, by omega⟩ ≤
        θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩ := Iff.rfl

/-- For `n ≤ 2`, `concaveCone n` equals `Set.univ`. -/
theorem concaveCone_eq_univ_of_le_two {n : ℕ} (hn : n ≤ 2) : concaveCone n = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h ↦ by omega
/-- The zero vector belongs to `concaveCone n`. -/
theorem zero_mem_concaveCone (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ concaveCone n :=
  fun _ _ ↦ by simp
/-- `concaveCone n` is nonempty for every dimension `n`. -/
theorem nonempty_concaveCone (n : ℕ) : (concaveCone n).Nonempty := ⟨0, zero_mem_concaveCone n⟩

/-- `concaveCone n` is closed as an intersection of closed half-spaces. -/
theorem isClosed_concaveCone (n : ℕ) : IsClosed (concaveCone n) := by
  rw [show concaveCone n = ⋂ (i : ℕ) (h : i + 2 < n),
      {θ : EuclideanSpace ℝ (Fin n) | θ.ofLp ⟨i + 2, h⟩ - θ.ofLp ⟨i + 1, by omega⟩ ≤
        θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩} by ext θ; simp]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- `concaveCone n` is closed under vector addition. -/
theorem add_mem_concaveCone {n : ℕ} {θ ν : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) (hν : ν ∈ concaveCone n) : θ + ν ∈ concaveCone n := fun i h ↦ by
  have h1 := hθ i h; have h2 := hν i h; simp only [PiLp.add_apply]; linarith
/-- `concaveCone n` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_concaveCone {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) : c • θ ∈ concaveCone n := fun i h ↦ by
  have h1 := hθ i h; simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
/-- `concaveCone n` is convex. -/
theorem convex_concaveCone (n : ℕ) : Convex ℝ (concaveCone n) :=
  fun _ hθ _ hν _ _ ha hb _ ↦
    add_mem_concaveCone (smul_mem_concaveCone ha hθ) (smul_mem_concaveCone hb hν)
/-- Every constant vector belongs to `concaveCone n`. -/
theorem const_mem_concaveCone (n : ℕ) (c : ℝ) :
    WithLp.toLp 2 (fun _ : Fin n ↦ c) ∈ concaveCone n := fun _ _ ↦ by simp
/-- Every affine-linear sequence `i ↦ a + b * i` belongs to `concaveCone n`. -/
theorem linear_mem_concaveCone (n : ℕ) (a b : ℝ) :
    WithLp.toLp 2 (fun i : Fin n ↦ a + b * (i : ℝ)) ∈ concaveCone n := fun _ _ ↦ by
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- The pointwise minimum of two concave sequences belongs to `concaveCone n`. -/
theorem min_mem_concaveCone {n : ℕ} {θ ν : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) (hν : ν ∈ concaveCone n) :
    WithLp.toLp 2 (fun i : Fin n ↦ min (θ.ofLp i) (ν.ofLp i)) ∈ concaveCone n := fun i h ↦ by
  have h1 := hθ i h; have h2 := hν i h
  rcases min_cases (θ.ofLp ⟨i + 1, by omega⟩) (ν.ofLp ⟨i + 1, by omega⟩) with ⟨hm, _⟩ | ⟨hm, _⟩
  · linarith [min_le_left (θ.ofLp ⟨i + 2, h⟩) (ν.ofLp ⟨i + 2, h⟩),
      min_le_left (θ.ofLp ⟨i, by omega⟩) (ν.ofLp ⟨i, by omega⟩)]
  · linarith [min_le_right (θ.ofLp ⟨i + 2, h⟩) (ν.ofLp ⟨i + 2, h⟩),
      min_le_right (θ.ofLp ⟨i, by omega⟩) (ν.ofLp ⟨i, by omega⟩)]

/-- Discrete first differences of a sequence in `concaveCone n` are nonincreasing. -/
theorem diff_antitone_of_mem_concaveCone {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n) :
    θ.ofLp ⟨j + 1, hj⟩ - θ.ofLp ⟨j, by omega⟩ ≤
      θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (hθ k hj).trans (ih (by omega))

private lemma sub_ofLp_le_mul_of_diff_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) {d : ℝ}
    (hd : ∀ m : ℕ, a ≤ m → (hm : m + 1 ≤ b) → θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩ ≤ d) :
    θ.ofLp ⟨b, hb⟩ - θ.ofLp ⟨a, by omega⟩ ≤ ((b : ℝ) - (a : ℝ)) * d := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hprev := ih (by omega) fun r har _ ↦ hd r har (by omega)
    rw [Nat.cast_add, Nat.cast_one]; linarith [hd m ham le_rfl]

private lemma mul_le_sub_ofLp_of_le_diff {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) {d : ℝ}
    (hd : ∀ m : ℕ, a ≤ m → (hm : m + 1 ≤ b) → d ≤ θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) :
    ((b : ℝ) - (a : ℝ)) * d ≤ θ.ofLp ⟨b, hb⟩ - θ.ofLp ⟨a, by omega⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hprev := ih (by omega) fun r har _ ↦ hd r har (by omega)
    rw [Nat.cast_add, Nat.cast_one]; linarith [hd m ham le_rfl]

/-- Discrete secant monotonicity: for `θ ∈ concaveCone n` and index pairs `i₁ < j₁`, `i₂ < j₂`
with `i₁ ≤ i₂` and `j₁ ≤ j₂`, the secant slope over `[i₂, j₂]` is at most that over `[i₁, j₁]`. -/
theorem secant_le_of_mem_concaveCone {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (θ.ofLp j₂ - θ.ofLp i₂) / ((j₂ : ℝ) - (i₂ : ℝ)) ≤
      (θ.ofLp j₁ - θ.ofLp i₁) / ((j₁ : ℝ) - (i₁ : ℝ)) := by
  have h12 : i₁ < j₂ := lt_of_lt_of_le h₁ hj
  have hd12 : (0 : ℝ) < (j₂ : ℝ) - (i₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h12)
  have hstepR : (θ.ofLp j₂ - θ.ofLp i₁) / ((j₂ : ℝ) - (i₁ : ℝ)) ≤
      (θ.ofLp j₁ - θ.ofLp i₁) / ((j₁ : ℝ) - (i₁ : ℝ)) := by
    rw [div_le_div_iff₀ hd12 (sub_pos.mpr (Nat.cast_lt.mpr h₁))]
    set d := θ.ofLp j₁ - θ.ofLp ⟨j₁.1 - 1, by omega⟩
    have hj1 : (⟨(j₁.1 - 1) + 1, by omega⟩ : Fin n) = j₁ := Fin.ext (by dsimp; omega)
    have hlow : θ.ofLp j₂ - θ.ofLp j₁ ≤ ((j₂ : ℝ) - (j₁ : ℝ)) * d :=
      sub_ofLp_le_mul_of_diff_le θ hj j₂.2 fun m hm1 _ ↦ by
        simpa [d, hj1] using diff_antitone_of_mem_concaveCone hθ (i := j₁.1 - 1) (j := m)
          (by omega) (by omega)
    have hhigh : ((j₁ : ℝ) - (i₁ : ℝ)) * d ≤ θ.ofLp j₁ - θ.ofLp i₁ :=
      mul_le_sub_ofLp_of_le_diff θ (le_of_lt h₁) j₁.2 fun m _ _ ↦ by
        simpa [d, hj1] using diff_antitone_of_mem_concaveCone hθ (i := m) (j := j₁.1 - 1)
          (by omega) (by omega)
    nlinarith [sub_nonneg.mpr (Nat.cast_le.mpr hj : (j₁ : ℝ) ≤ j₂),
      sub_pos.mpr (Nat.cast_lt.mpr h₁ : (i₁ : ℝ) < j₁)]
  have hstepL : (θ.ofLp j₂ - θ.ofLp i₂) / ((j₂ : ℝ) - (i₂ : ℝ)) ≤
      (θ.ofLp j₂ - θ.ofLp i₁) / ((j₂ : ℝ) - (i₁ : ℝ)) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr h₂)) hd12]
    set d := θ.ofLp ⟨i₂.1 + 1, by omega⟩ - θ.ofLp i₂
    have hlow := mul_le_sub_ofLp_of_le_diff θ hi i₂.2 (d := d) fun m _ _ ↦
      diff_antitone_of_mem_concaveCone hθ (i := m) (j := i₂.1) (by omega) (by omega)
    have hhigh := sub_ofLp_le_mul_of_diff_le θ (le_of_lt h₂) j₂.2 (d := d) fun m hm1 _ ↦
      diff_antitone_of_mem_concaveCone hθ (i := i₂.1) (j := m) hm1 (by omega)
    nlinarith [sub_nonneg.mpr (Nat.cast_le.mpr hi : (i₁ : ℝ) ≤ i₂),
      sub_pos.mpr (Nat.cast_lt.mpr h₂ : (i₂ : ℝ) < j₂)]
  exact hstepL.trans hstepR

/-- Superlevel convexity along discrete indices: if `θ ∈ concaveCone n` satisfies `a ≤ θ_i` and
`a ≤ θ_k` with `i ≤ j ≤ k`, then `a ≤ θ_j`. -/
theorem le_ofLp_of_mem_concaveCone {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) {a : ℝ}
    (hi : a ≤ θ.ofLp i) (hk : a ≤ θ.ofLp k) : a ≤ θ.ofLp j := by
  rcases eq_or_lt_of_le hij with rfl | hij'; · exact hi
  rcases eq_or_lt_of_le hjk with rfl | hjk'; · exact hk
  have hsec := secant_le_of_mem_concaveCone hθ hij' hjk' (le_of_lt hij') (le_of_lt hjk')
  have hd1 : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hij')
  have hd2 : (0 : ℝ) < (k : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk')
  rw [div_le_div_iff₀ hd2 hd1] at hsec; nlinarith

private lemma ofLp_le_secant_line {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) {k : ℕ} (hk : k + 1 < n) (i : Fin n) :
    θ.ofLp i ≤ θ.ofLp ⟨k, by omega⟩ +
      (θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) * ((i : ℝ) - (k : ℝ)) := by
  rcases le_or_gt i.1 k with hle | hgt
  · linarith [mul_le_sub_ofLp_of_le_diff θ hle (by omega)
      (d := θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) fun m _ _ ↦
        diff_antitone_of_mem_concaveCone hθ (i := m) (j := k) (by omega) hk]
  · have h := sub_ofLp_le_mul_of_diff_le θ (show k + 1 ≤ i.1 by omega) i.2
      (d := θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) fun m _ _ ↦
        diff_antitone_of_mem_concaveCone hθ (i := k) (j := m) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h; linarith

private lemma concaveOn_inf_affine {ι : Type*} [Fintype ι] {s : Set ℝ} (hs : Convex ℝ s)
    (hne : (Finset.univ : Finset ι).Nonempty) (c slope : ι → ℝ) :
    ConcaveOn ℝ s (fun x ↦ Finset.univ.inf' hne (fun j ↦ c j + slope j * x)) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ Finset.le_inf' hne _ fun j _ ↦ ?_⟩
  have hx := Finset.inf'_le (fun r : ι ↦ c r + slope r * x) (Finset.mem_univ j)
  have hy := Finset.inf'_le (fun r : ι ↦ c r + slope r * y) (Finset.mem_univ j)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : c j = (a + b) * c j := by rw [hab, one_mul]
  nlinarith

/-- Equispaced concave-function evaluation characterization: for any base point `x₀ : ℝ` and
positive grid spacing `0 < δ`, `θ ∈ concaveCone n` holds if and only if its coordinates are the
evaluations `f (x₀ + i * δ)` of some globally concave function `f : ℝ → ℝ`. -/
theorem mem_concaveCone_iff_exists_concaveOn {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    θ ∈ concaveCone n ↔
      ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ i : Fin n, θ.ofLp i = f (x₀ + (i : ℝ) * δ) := by
  constructor
  · intro hθ; rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact ⟨fun _ ↦ 0, concaveOn_const 0 convex_univ, fun i ↦ Fin.elim0 i⟩
      · exact ⟨fun _ ↦ θ.ofLp ⟨0, by omega⟩, concaveOn_const _ convex_univ,
          fun i ↦ by rw [Subsingleton.elim i ⟨0, by omega⟩]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      let slope : Fin (m + 1) → ℝ := fun k ↦
        (θ.ofLp ⟨k.1 + 1, by omega⟩ - θ.ofLp ⟨k.1, by omega⟩) / δ
      let c : Fin (m + 1) → ℝ := fun k ↦ θ.ofLp ⟨k.1, by omega⟩ - slope k * (x₀ + (k.1 : ℝ) * δ)
      refine ⟨fun x ↦ Finset.univ.inf' hne (fun k ↦ c k + slope k * x),
        concaveOn_inf_affine convex_univ hne c slope, fun i ↦ le_antisymm ?_ ?_⟩
      · refine Finset.le_inf' hne _ fun k _ ↦ ?_
        have hsec := ofLp_le_secant_line hθ (k := k.1) (by omega) i
        have hid : c k + slope k * (x₀ + (i : ℝ) * δ) = θ.ofLp ⟨k.1, by omega⟩ +
            (θ.ofLp ⟨k.1 + 1, by omega⟩ - θ.ofLp ⟨k.1, by omega⟩) * ((i : ℝ) - (k.1 : ℝ)) := by
          dsimp only [c, slope]; field_simp [hδ.ne']; ring
        linarith
      · by_cases hi : i.1 < m + 1
        · refine (Finset.inf'_le _ (Finset.mem_univ (⟨i.1, hi⟩ : Fin (m + 1)))).trans ?_
          dsimp only [c, slope]; linarith
        · refine (Finset.inf'_le _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))).trans ?_
          have hfin : (⟨m + 1, by omega⟩ : Fin (m + 2)) = i := Fin.ext (by dsimp; omega)
          rw [← hfin]; dsimp only [c, slope]; rw [Nat.cast_add, Nat.cast_one]
          field_simp [hδ.ne']; ring_nf; exact le_rfl
  · rintro ⟨f, hf, hfeq⟩ i h
    have hmid : (1 / 2 : ℝ) • (x₀ + (i : ℝ) * δ) +
        (1 / 2 : ℝ) • (x₀ + ((i + 2 : ℕ) : ℝ) * δ) = x₀ + ((i + 1 : ℕ) : ℝ) * δ := by
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    have hconc := hf.2 (x := x₀ + (i : ℝ) * δ) trivial (y := x₀ + ((i + 2 : ℕ) : ℝ) * δ) trivial
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hconc
    linarith [hfeq ⟨i, by omega⟩, hfeq ⟨i + 1, by omega⟩, hfeq ⟨i + 2, h⟩]

/-- Coordinate-reversal linear isometry equivalence on `EuclideanSpace ℝ (Fin n)`. -/
def revEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun θ := WithLp.toLp 2 (fun i : Fin n ↦ θ.ofLp (Fin.rev i))
  invFun θ := WithLp.toLp 2 (fun i : Fin n ↦ θ.ofLp (Fin.rev i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := by ext i; simp
  right_inv θ := by ext i; simp
  norm_map' θ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
/-- Unfolding equation for `revEquiv`. -/
theorem revEquiv_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    revEquiv n θ = WithLp.toLp 2 (fun i : Fin n ↦ θ.ofLp (Fin.rev i)) := rfl
/-- Coordinate evaluation of `revEquiv`. -/
@[simp, grind =] theorem revEquiv_ofLp (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (revEquiv n θ).ofLp i = θ.ofLp (Fin.rev i) := rfl
/-- `revEquiv n` is self-inverse as a linear isometry equivalence. -/
@[simp] theorem revEquiv_symm (n : ℕ) : (revEquiv n).symm = revEquiv n := rfl
/-- Applying `revEquiv n` twice returns the original sequence. -/
@[simp, grind =] theorem revEquiv_revEquiv (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    revEquiv n (revEquiv n θ) = θ := (revEquiv n).left_inv θ

/-- Coordinate reversal preserves `concaveCone n`. -/
@[grind =] theorem revEquiv_mem_concaveCone_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    revEquiv n θ ∈ concaveCone n ↔ θ ∈ concaveCone n := by
  have haux : ∀ ν : EuclideanSpace ℝ (Fin n), ν ∈ concaveCone n → revEquiv n ν ∈ concaveCone n := by
    intro ν hν i h; have hj := hν (n - 3 - i) (by omega)
    have hr0 : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨(n - 3 - i) + 2, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have hr1 : Fin.rev (⟨i + 1, by omega⟩ : Fin n) = ⟨(n - 3 - i) + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have hr2 : Fin.rev (⟨i + 2, h⟩ : Fin n) = ⟨n - 3 - i, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    simp only [revEquiv_ofLp, hr0, hr1, hr2]; linarith
  exact ⟨fun h ↦ revEquiv_revEquiv n θ ▸ haux _ h, haux θ⟩

/-- Coordinate reversal swaps `Monotone` and `Antitone` coordinate orderings. -/
theorem monotone_revEquiv_ofLp_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    Monotone (fun i : Fin n ↦ (revEquiv n θ).ofLp i) ↔ Antitone (fun i : Fin n ↦ θ.ofLp i) :=
  ⟨fun h _ _ hij ↦ by simpa using h (Fin.rev_le_rev.mpr hij),
    fun h _ _ hij ↦ h (Fin.rev_le_rev.mpr hij)⟩
/-- Coordinate reversal swaps `Antitone` and `Monotone` coordinate orderings. -/
theorem antitone_revEquiv_ofLp_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    Antitone (fun i : Fin n ↦ (revEquiv n θ).ofLp i) ↔ Monotone (fun i : Fin n ↦ θ.ofLp i) :=
  ⟨fun h _ _ hij ↦ by simpa using h (Fin.rev_le_rev.mpr hij),
    fun h _ _ hij ↦ h (Fin.rev_le_rev.mpr hij)⟩

end ConcaveCone

/-! ### 2. LSE, affine sequence subspace, constrained LSE, range, risk, and Gaussian width -/

section EstimatorsAndRisk

private lemma norm_sub_metricProj_sq_add_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (y : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Ω) :
    ‖y - Optimization.metricProj Ω y‖ ^ 2 + ‖θ - Optimization.metricProj Ω y‖ ^ 2 ≤
      ‖y - θ‖ ^ 2 := by
  set p := Optimization.metricProj Ω y
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hθ
  have hexp : ‖y - θ‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪y - p, θ - p⟫_ℝ + ‖θ - p‖ ^ 2 := by
    rw [show y - θ = (y - p) - (θ - p) by abel, norm_sub_sq_real]
  linarith

private lemma eq_metricProj_iff_forall_norm_sub_sq_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {y p : EuclideanSpace ℝ (Fin n)} :
    p = Optimization.metricProj Ω y ↔ p ∈ Ω ∧ ∀ θ ∈ Ω, ‖y - p‖ ^ 2 ≤ ‖y - θ‖ ^ 2 := by
  refine ⟨fun hp ↦ hp ▸ ⟨Optimization.metricProj_mem hne hclosed hconv y, fun θ hθ ↦ ?_⟩, ?_⟩
  · linarith [norm_sub_metricProj_sq_add_le hne hclosed hconv y hθ,
      sq_nonneg ‖θ - Optimization.metricProj Ω y‖]
  · rintro ⟨hp, hmin⟩
    have h1 := hmin _ (Optimization.metricProj_mem hne hclosed hconv y)
    have h2 := norm_sub_metricProj_sq_add_le hne hclosed hconv y hp
    have h0 : ‖p - Optimization.metricProj Ω y‖ = 0 := by
      nlinarith [sq_nonneg ‖p - Optimization.metricProj Ω y‖,
        norm_nonneg (p - Optimization.metricProj Ω y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The concave Least Squares Estimator `lse n y`, defined as the Euclidean metric projection of
`y` onto `concaveCone n`. -/
noncomputable def lse (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (concaveCone n) y
/-- Unfolding equation for `lse`. -/
theorem lse_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    lse n y = Optimization.metricProj (concaveCone n) y := rfl
/-- The concave LSE always lies in `concaveCone n`. -/
theorem lse_mem_concaveCone (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : lse n y ∈ concaveCone n :=
  Optimization.metricProj_mem (nonempty_concaveCone n) (isClosed_concaveCone n)
    (convex_concaveCone n) y
/-- If `θ ∈ concaveCone n`, then `lse n θ = θ`. -/
@[simp] theorem lse_eq_self {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    lse n θ = θ := Optimization.metricProj_eq_self hθ
/-- Obtuse-angle variational inequality for `lse n y` over `concaveCone n`. -/
theorem inner_sub_lse_le_zero (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    ⟪y - lse n y, θ - lse n y⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero (nonempty_concaveCone n) (isClosed_concaveCone n)
    (convex_concaveCone n) y hθ
/-- Variational least-squares uniqueness characterization of `lse n y`. -/
theorem eq_lse_iff_forall_norm_sub_sq_le {n : ℕ} {y p : EuclideanSpace ℝ (Fin n)} :
    p = lse n y ↔ p ∈ concaveCone n ∧ ∀ θ ∈ concaveCone n, ‖y - p‖ ^ 2 ≤ ‖y - θ‖ ^ 2 :=
  eq_metricProj_iff_forall_norm_sub_sq_le (nonempty_concaveCone n) (isClosed_concaveCone n)
    (convex_concaveCone n)
/-- Least-squares optimality of `lse n y` over `concaveCone n`. -/
theorem norm_sub_lse_sq_le (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    ‖y - lse n y‖ ^ 2 ≤ ‖y - θ‖ ^ 2 :=
  (eq_lse_iff_forall_norm_sub_sq_le.mp rfl).2 θ hθ

/-- The 2-dimensional subspace of affine sequences in `EuclideanSpace ℝ (Fin n)`, spanned by
`onesVec n` and `indexVec n`. -/
def affineSeqSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {onesVec n, indexVec n}
/-- Unfolding equation for `affineSeqSubspace`. -/
theorem affineSeqSubspace_def (n : ℕ) :
    affineSeqSubspace n = Submodule.span ℝ {onesVec n, indexVec n} := rfl
/-- `onesVec n` belongs to `affineSeqSubspace n`. -/
theorem onesVec_mem_affineSeqSubspace (n : ℕ) : onesVec n ∈ affineSeqSubspace n :=
  Submodule.subset_span (by simp)
/-- `indexVec n` belongs to `affineSeqSubspace n`. -/
theorem indexVec_mem_affineSeqSubspace (n : ℕ) : indexVec n ∈ affineSeqSubspace n :=
  Submodule.subset_span (by simp)

/-- Coordinate characterization of `affineSeqSubspace n` as sequences `i ↦ a + b * (i + 1)`. -/
@[simp, grind =] theorem mem_affineSeqSubspace_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ affineSeqSubspace n ↔ ∃ a b : ℝ, ∀ i : Fin n, v.ofLp i = a + b * ((i : ℝ) + 1) := by
  rw [affineSeqSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, fun i ↦ by rw [← hab]; simp [PiLp.add_apply, PiLp.smul_apply]⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨a, b, by ext i; simp [hab i, PiLp.add_apply, PiLp.smul_apply]⟩⟩

/-- Every affine sequence lies in `concaveCone n`. -/
theorem affineSeqSubspace_le_concaveCone (n : ℕ) :
    (affineSeqSubspace n : Set (EuclideanSpace ℝ (Fin n))) ⊆ concaveCone n := by
  intro v hv; rcases mem_affineSeqSubspace_iff.mp hv with ⟨a, b, hab⟩
  intro _ _; simp only [hab, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linarith
/-- Translating a concave sequence by an affine sequence preserves `concaveCone n`. -/
theorem add_mem_concaveCone_of_mem_affineSeqSubspace {n : ℕ} {θ v : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) (hv : v ∈ affineSeqSubspace n) : θ + v ∈ concaveCone n :=
  add_mem_concaveCone hθ (affineSeqSubspace_le_concaveCone n hv)
/-- Subtracting an affine sequence from a concave sequence preserves `concaveCone n`. -/
theorem sub_mem_concaveCone_of_mem_affineSeqSubspace {n : ℕ} {θ v : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) (hv : v ∈ affineSeqSubspace n) : θ - v ∈ concaveCone n :=
  sub_eq_add_neg θ v ▸ add_mem_concaveCone_of_mem_affineSeqSubspace hθ
    ((affineSeqSubspace n).neg_mem hv)

/-- Orthogonal projection onto `(affineSeqSubspace n)ᗮ` maps `concaveCone n` into
`concaveCone n ∩ (affineSeqSubspace n)ᗮ`. -/
theorem starProjection_orthogonal_mem_concaveCone {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) :
    (affineSeqSubspace n)ᗮ.starProjection θ ∈
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨?_, Submodule.starProjection_apply_mem _ θ⟩
  rw [Submodule.starProjection_orthogonal_val]
  exact sub_mem_concaveCone_of_mem_affineSeqSubspace hθ (Submodule.starProjection_apply_mem _ θ)

/-- The dimension of `affineSeqSubspace n` is at most `2`. -/
theorem finrank_affineSeqSubspace_le_two (n : ℕ) :
    Module.finrank ℝ (affineSeqSubspace n) ≤ 2 := by
  classical
  rw [affineSeqSubspace_def, show ({onesVec n, indexVec n} : Set (EuclideanSpace ℝ (Fin n))) =
    ↑({onesVec n, indexVec n} : Finset (EuclideanSpace ℝ (Fin n))) by simp]
  exact (finrank_span_finset_le_card _).trans (Finset.card_insert_le _ _)

/-- For `2 ≤ n`, `affineSeqSubspace n` has dimension `2`. -/
theorem finrank_affineSeqSubspace_eq_two {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (affineSeqSubspace n) = 2 := by
  have hli : LinearIndependent ℝ ![onesVec n, indexVec n] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨1, by omega⟩) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, onesVec_ofLp, indexVec_ofLp, PiLp.zero_apply, Nat.cast_zero,
      Nat.cast_one] at h0 h1
    intro i; fin_cases i <;> (dsimp; linarith)
  have hrange : Set.range ![onesVec n, indexVec n] = {onesVec n, indexVec n} := by
    ext x; simp [or_comm]
  rw [affineSeqSubspace_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- The least squares estimator constrained to `concaveCone n ∩ (affineSeqSubspace n)ᗮ`. -/
noncomputable def lseOrthogonal (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj
    (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) y
/-- Unfolding equation for `lseOrthogonal`. -/
theorem lseOrthogonal_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    lseOrthogonal n y = Optimization.metricProj
      (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) y := rfl
/-- `concaveCone n ∩ (affineSeqSubspace n)ᗮ` is nonempty. -/
theorem nonempty_concaveCone_inter_orthogonal (n : ℕ) :
    (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
  ⟨0, zero_mem_concaveCone n, (affineSeqSubspace n)ᗮ.zero_mem⟩
/-- `concaveCone n ∩ (affineSeqSubspace n)ᗮ` is closed. -/
theorem isClosed_concaveCone_inter_orthogonal (n : ℕ) :
    IsClosed (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) :=
  (isClosed_concaveCone n).inter (Submodule.isClosed_of_finiteDimensional _)
/-- `concaveCone n ∩ (affineSeqSubspace n)ᗮ` is convex. -/
theorem convex_concaveCone_inter_orthogonal (n : ℕ) :
    Convex ℝ (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) :=
  (convex_concaveCone n).inter (affineSeqSubspace n)ᗮ.convex
/-- `lseOrthogonal n y` belongs to `concaveCone n ∩ (affineSeqSubspace n)ᗮ`. -/
theorem lseOrthogonal_mem (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    lseOrthogonal n y ∈
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))) :=
  Optimization.metricProj_mem (nonempty_concaveCone_inter_orthogonal n)
    (isClosed_concaveCone_inter_orthogonal n) (convex_concaveCone_inter_orthogonal n) y
/-- Variational least-squares uniqueness characterization of `lseOrthogonal n y`. -/
theorem eq_lseOrthogonal_iff_forall_norm_sub_sq_le {n : ℕ} {y p : EuclideanSpace ℝ (Fin n)} :
    p = lseOrthogonal n y ↔
      p ∈ concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ θ ∈ concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))),
          ‖y - p‖ ^ 2 ≤ ‖y - θ‖ ^ 2 :=
  eq_metricProj_iff_forall_norm_sub_sq_le (nonempty_concaveCone_inter_orthogonal n)
    (isClosed_concaveCone_inter_orthogonal n) (convex_concaveCone_inter_orthogonal n)
/-- Least-squares optimality of `lseOrthogonal n y` on `concaveCone n ∩ (affineSeqSubspace n)ᗮ`. -/
theorem norm_sub_lseOrthogonal_sq_le (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖y - lseOrthogonal n y‖ ^ 2 ≤ ‖y - θ‖ ^ 2 :=
  (eq_lseOrthogonal_iff_forall_norm_sub_sq_le.mp rfl).2 θ hθ

/-- Adding a vector in `affineSeqSubspace n` leaves `lseOrthogonal n` unchanged. -/
theorem lseOrthogonal_add_of_mem_affineSeqSubspace {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ affineSeqSubspace n) :
    lseOrthogonal n (y + v) = lseOrthogonal n y := by
  symm
  rw [lseOrthogonal_def (y := y + v), Optimization.eq_metricProj_iff
    (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
    (convex_concaveCone_inter_orthogonal n)]
  refine ⟨lseOrthogonal_mem n y, fun u hu ↦ ?_⟩
  have horth : ⟪v, u - lseOrthogonal n y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      ((affineSeqSubspace n)ᗮ.sub_mem hu.2 (lseOrthogonal_mem n y).2) v hv
  rw [show y + v - lseOrthogonal n y = (y - lseOrthogonal n y) + v by abel,
    inner_add_left, horth, add_zero, lseOrthogonal_def]
  exact Optimization.inner_sub_metricProj_le_zero (nonempty_concaveCone_inter_orthogonal n)
    (isClosed_concaveCone_inter_orthogonal n) (convex_concaveCone_inter_orthogonal n) y hu

/-- `lseOrthogonal n` depends on `y` only through its `(affineSeqSubspace n)ᗮ` projection. -/
theorem lseOrthogonal_starProjection_orthogonal (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection y) = lseOrthogonal n y := by
  have h := lseOrthogonal_add_of_mem_affineSeqSubspace ((affineSeqSubspace n)ᗮ.starProjection y)
    (Submodule.starProjection_apply_mem (affineSeqSubspace n) y)
  have hsum : (affineSeqSubspace n)ᗮ.starProjection y +
      (affineSeqSubspace n).starProjection y = y := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  rw [hsum] at h; exact h.symm

/-- Orthogonal decomposition of `lse n y` into `lseOrthogonal n y` and
`(affineSeqSubspace n).starProjection y`. -/
theorem lse_eq_lseOrthogonal_add_starProjection (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    lse n y = lseOrthogonal n y + (affineSeqSubspace n).starProjection y := by
  symm
  rw [lse_def, Optimization.eq_metricProj_iff (nonempty_concaveCone n)
    (isClosed_concaveCone n) (convex_concaveCone n)]
  set L := affineSeqSubspace n; set p := lseOrthogonal n y; set q := L.starProjection y
  refine ⟨add_mem_concaveCone_of_mem_affineSeqSubspace (lseOrthogonal_mem n y).1
    (Submodule.starProjection_apply_mem _ y), fun θ hθ ↦ ?_⟩
  have hy_sub : y - (p + q) = Lᗮ.starProjection y - p := by
    dsimp only [q]; rw [Submodule.starProjection_orthogonal_val]; abel
  have hθ_sub : θ - (p + q) = (Lᗮ.starProjection θ - p) + (L.starProjection θ - q) := by
    dsimp only [q]; rw [Submodule.starProjection_orthogonal_val]; abel
  have horth : ⟪Lᗮ.starProjection y - p, L.starProjection θ - q⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp
      (Lᗮ.sub_mem (Submodule.starProjection_apply_mem _ y) (lseOrthogonal_mem n y).2) _
      (L.sub_mem (Submodule.starProjection_apply_mem _ θ) (Submodule.starProjection_apply_mem _ y))
  rw [hy_sub, hθ_sub, inner_add_right, horth, add_zero,
    show p = lseOrthogonal n (Lᗮ.starProjection y) from
      (lseOrthogonal_starProjection_orthogonal n y).symm, lseOrthogonal_def]
  exact Optimization.inner_sub_metricProj_le_zero (nonempty_concaveCone_inter_orthogonal n)
    (isClosed_concaveCone_inter_orthogonal n) (convex_concaveCone_inter_orthogonal n) _
    (starProjection_orthogonal_mem_concaveCone hθ)

/-- On `(affineSeqSubspace n)ᗮ`, `lse n` coincides with `lseOrthogonal n`. -/
theorem lse_eq_lseOrthogonal_of_mem_orthogonal {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ (affineSeqSubspace n)ᗮ) : lse n μ = lseOrthogonal n μ := by
  have h := Submodule.starProjection_orthogonal_val (K := affineSeqSubspace n) μ
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hμ (by simp)] at h
  rw [lse_eq_lseOrthogonal_add_starProjection, sub_eq_self.mp h.symm, add_zero]

/-- Pythagorean decomposition of `‖lse n (θstar + z) - θstar‖ ^ 2`. -/
theorem norm_lse_add_sub_sq (n : ℕ) (θstar z : EuclideanSpace ℝ (Fin n)) :
    ‖lse n (θstar + z) - θstar‖ ^ 2 =
      ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar + z) -
          (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 +
        ‖(affineSeqSubspace n).starProjection z‖ ^ 2 := by
  set L := affineSeqSubspace n
  have horth : lseOrthogonal n (θstar + z) = lseOrthogonal n (Lᗮ.starProjection θstar + z) := by
    rw [show θstar + z = (Lᗮ.starProjection θstar + z) + L.starProjection θstar by
      rw [Submodule.starProjection_orthogonal_val]; abel]
    exact lseOrthogonal_add_of_mem_affineSeqSubspace _ (Submodule.starProjection_apply_mem L _)
  have hsplit : lse n (θstar + z) - θstar =
      (lseOrthogonal n (Lᗮ.starProjection θstar + z) - Lᗮ.starProjection θstar) +
        L.starProjection z := by
    rw [lse_eq_lseOrthogonal_add_starProjection, horth, map_add,
      Submodule.starProjection_orthogonal_val]; abel
  have horth_inner : ⟪lseOrthogonal n (Lᗮ.starProjection θstar + z) - Lᗮ.starProjection θstar,
      L.starProjection z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp
      (Lᗮ.sub_mem (lseOrthogonal_mem n _).2 (Submodule.starProjection_apply_mem _ _)) _
      (Submodule.starProjection_apply_mem L z)
  rw [hsplit, norm_add_sq_real, horth_inner]; ring

/-- Coordinate range `max_i θ_i - min_i θ_i` of `θ : EuclideanSpace ℝ (Fin n)` (`0` at `n = 0`). -/
noncomputable def vecRange {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ θ.ofLp i) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ θ.ofLp i)
  else 0
/-- Unfolding equation for `vecRange`. -/
theorem vecRange_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    vecRange θ = if h : 0 < n then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ θ.ofLp i) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ θ.ofLp i)
    else 0 := rfl

/-- `vecRange θ` is always nonnegative. -/
theorem vecRange_nonneg {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecRange θ := by
  rw [vecRange_def]; split_ifs with h
  · exact sub_nonneg.mpr <| (Finset.inf'_le _ (Finset.mem_univ (⟨0, h⟩ : Fin n))).trans
      (Finset.le_sup' (fun i : Fin n ↦ θ.ofLp i) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Any pairwise coordinate difference is bounded in magnitude by `vecRange θ`. -/
theorem abs_sub_le_vecRange {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |θ.ofLp i - θ.ofLp j| ≤ vecRange θ := by
  rw [vecRange_def, dite_eq_left (Nat.zero_lt_of_lt i.2), abs_le]
  constructor <;> linarith [Finset.le_sup' (fun k : Fin n ↦ θ.ofLp k) (Finset.mem_univ i),
    Finset.le_sup' (fun k : Fin n ↦ θ.ofLp k) (Finset.mem_univ j),
    Finset.inf'_le (fun k : Fin n ↦ θ.ofLp k) (Finset.mem_univ i),
    Finset.inf'_le (fun k : Fin n ↦ θ.ofLp k) (Finset.mem_univ j)]

/-- For a nondecreasing sequence `θ` with `0 < n`, `vecRange θ = θ_{n-1} - θ_0`. -/
theorem vecRange_eq_of_monotone {n : ℕ} (hn : 0 < n) {θ : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θ.ofLp) :
    vecRange θ = θ.ofLp ⟨n - 1, by omega⟩ - θ.ofLp ⟨0, hn⟩ := by
  rw [vecRange_def, dite_eq_left hn]
  rw [le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hmono (Fin.le_def.mpr (by dsimp; omega)))
      (Finset.le_sup' (fun i : Fin n ↦ θ.ofLp i) (Finset.mem_univ ⟨n - 1, by omega⟩)),
    le_antisymm (Finset.inf'_le (fun i : Fin n ↦ θ.ofLp i) (Finset.mem_univ ⟨0, hn⟩))
      (Finset.le_inf' _ _ fun i _ ↦ hmono (Fin.le_def.mpr (Nat.zero_le _)))]

/-- Coordinate reversal preserves `vecRange`. -/
@[simp, grind =] theorem vecRange_revEquiv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    vecRange (revEquiv n θ) = vecRange θ := by
  rw [vecRange_def, vecRange_def]; split_ifs with hn
  · let hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩
    have hsup : Finset.univ.sup' hne (fun i ↦ (revEquiv n θ).ofLp i) =
        Finset.univ.sup' hne (fun i ↦ θ.ofLp i) :=
      le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦
          Finset.le_sup' (fun j : Fin n ↦ θ.ofLp j) (Finset.mem_univ (Fin.rev i)))
        (Finset.sup'_le _ _ fun i _ ↦ by
          rw [← Fin.rev_rev i, ← revEquiv_ofLp]
          exact Finset.le_sup' (fun j : Fin n ↦ (revEquiv n θ).ofLp j) (Finset.mem_univ _))
    have hinf : Finset.univ.inf' hne (fun i ↦ (revEquiv n θ).ofLp i) =
        Finset.univ.inf' hne (fun i ↦ θ.ofLp i) :=
      le_antisymm
        (Finset.le_inf' _ _ fun i _ ↦ by
          rw [← Fin.rev_rev i, ← revEquiv_ofLp]
          exact Finset.inf'_le (fun j : Fin n ↦ (revEquiv n θ).ofLp j) (Finset.mem_univ _))
        (Finset.le_inf' _ _ fun i _ ↦
          Finset.inf'_le (fun j : Fin n ↦ θ.ofLp j) (Finset.mem_univ (Fin.rev i)))
    rw [hsup, hinf]
  · rfl

/-- For a nonincreasing sequence `θ` with `0 < n`, `vecRange θ = θ_0 - θ_{n-1}`. -/
theorem vecRange_eq_of_antitone {n : ℕ} (hn : 0 < n) {θ : EuclideanSpace ℝ (Fin n)}
    (hanti : Antitone θ.ofLp) :
    vecRange θ = θ.ofLp ⟨0, hn⟩ - θ.ofLp ⟨n - 1, by omega⟩ := by
  rw [← vecRange_revEquiv, vecRange_eq_of_monotone hn (monotone_revEquiv_ofLp_iff.mpr hanti)]
  simp only [revEquiv_ofLp]
  have hr1 : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp [Fin.rev]; omega)
  have hr0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp [Fin.rev])
  rw [hr1, hr0]

/-- Translating a sequence by a constant multiple of `onesVec n` leaves `vecRange` unchanged. -/
@[simp, grind =] theorem vecRange_add_const {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    vecRange (θ + c • onesVec n) = vecRange θ := by
  rw [vecRange_def, vecRange_def]; split_ifs with hn
  · let hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩
    have hfun : (fun i : Fin n ↦ (θ + c • onesVec n).ofLp i) = fun i : Fin n ↦ θ.ofLp i + c := by
      ext i; simp [PiLp.add_apply, PiLp.smul_apply]
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ θ.ofLp j)
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin n ↦ θ.ofLp j)
    have hsup : Finset.univ.sup' hne (fun i ↦ θ.ofLp i + c) =
        Finset.univ.sup' hne (fun i ↦ θ.ofLp i) + c :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦
        add_le_add_left (Finset.le_sup' (fun j : Fin n ↦ θ.ofLp j) (Finset.mem_univ i)) c)
        (himax ▸ Finset.le_sup' (fun j : Fin n ↦ θ.ofLp j + c) (Finset.mem_univ imax))
    have hinf : Finset.univ.inf' hne (fun i ↦ θ.ofLp i + c) =
        Finset.univ.inf' hne (fun i : Fin n ↦ θ.ofLp i) + c :=
      le_antisymm (himin ▸ Finset.inf'_le (fun j : Fin n ↦ θ.ofLp j + c) (Finset.mem_univ imin))
        (Finset.le_inf' _ _ fun i _ ↦
          add_le_add_left (Finset.inf'_le (fun j : Fin n ↦ θ.ofLp j) (Finset.mem_univ i)) c)
    simp_rw [hfun, hsup, hinf]; ring
  · rfl

/-- Midpoint centering bound: for `0 < n` and nondecreasing `θstar`, any scalar `x` in
`[θstar_0 - L, θstar_{n-1} + L]` lies within `vecRange θstar / 2 + L` of
`(θstar_0 + θstar_{n-1}) / 2`. -/
theorem abs_sub_midpoint_le_half_vecRange_add {n : ℕ} (hn : 0 < n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L x : ℝ}
    (hlo : θstar.ofLp ⟨0, hn⟩ - L ≤ x) (hhi : x ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L) :
    |x - (θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2| ≤ vecRange θstar / 2 + L := by
  rw [vecRange_eq_of_monotone hn hmono, abs_le]; constructor <;> linarith

/-- The misspecification range functional `misspecRange θstar`, equal to `vecRange` of the metric
projection onto `concaveCone n` of `(affineSeqSubspace n)ᗮ.starProjection θstar`. -/
noncomputable def misspecRange {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  vecRange (Optimization.metricProj (concaveCone n) ((affineSeqSubspace n)ᗮ.starProjection θstar))
/-- Unfolding equation for `misspecRange`. -/
theorem misspecRange_def {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n)) :
    misspecRange θstar = vecRange (Optimization.metricProj (concaveCone n)
      ((affineSeqSubspace n)ᗮ.starProjection θstar)) := rfl
/-- `misspecRange θstar` is always nonnegative. -/
theorem misspecRange_nonneg {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n)) : 0 ≤ misspecRange θstar :=
  vecRange_nonneg _
/-- When `θstar ∈ concaveCone n`, `misspecRange θstar` equals
`vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar)`. -/
theorem misspecRange_eq_of_mem_concaveCone {n : ℕ} {θstar : EuclideanSpace ℝ (Fin n)}
    (hθ : θstar ∈ concaveCone n) :
    misspecRange θstar = vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar) := by
  rw [misspecRange_def,
    Optimization.metricProj_eq_self (starProjection_orthogonal_mem_concaveCone hθ).1]

/-- Normalized mean squared error risk `(1 / n) 𝔼 ‖θhat - θstar‖²` with respect to a measure `P`. -/
noncomputable def mseRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (θhat : Ω → EuclideanSpace ℝ (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, (1 / (n : ℝ)) * ‖θhat ω - θstar‖ ^ 2 ∂P
/-- Unfolding equation for `mseRisk`. -/
theorem mseRisk_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (θhat : Ω → EuclideanSpace ℝ (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) :
    mseRisk P θhat θstar = ∫ ω, (1 / (n : ℝ)) * ‖θhat ω - θstar‖ ^ 2 ∂P := rfl
/-- `mseRisk` is always nonnegative. -/
theorem mseRisk_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (θhat : Ω → EuclideanSpace ℝ (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) : 0 ≤ mseRisk P θhat θstar :=
  MeasureTheory.integral_nonneg fun _ ↦ by positivity

/-- Expected localized supremum of `⟪z ω, θ - θstar⟫_ℝ` over `θ ∈ S ∩ Metric.closedBall θstar t`. -/
noncomputable def gaussSupSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (z : Ω → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' (S ∩ Metric.closedBall θstar t)) ∂P
/-- Unfolding equation for `gaussSupSet`. -/
theorem gaussSupSet_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (z : Ω → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gaussSupSet P z S θstar t =
      ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' (S ∩ Metric.closedBall θstar t)) ∂P := rfl
/-- Expected localized Gaussian width functional over `concaveCone n` around `θstar` at radius
`t`. -/
noncomputable def gaussSupFun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (z : Ω → EuclideanSpace ℝ (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  gaussSupSet P z (concaveCone n) θstar t
/-- Unfolding equation for `gaussSupFun`. -/
theorem gaussSupFun_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) (z : Ω → EuclideanSpace ℝ (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gaussSupFun P z θstar t = gaussSupSet P z (concaveCone n) θstar t := rfl

/-- The image of `S ∩ Metric.closedBall θstar t` under `θ ↦ ⟪z, θ - θstar⟫_ℝ` is bounded above. -/
theorem bddAbove_inner_image_inter_closedBall {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    BddAbove ((fun θ ↦ ⟪z, θ - θstar⟫_ℝ) '' (S ∩ Metric.closedBall θstar t)) := by
  refine ⟨‖z‖ * max t 0, ?_⟩; rintro _ ⟨θ, ⟨_, hball⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  exact (real_inner_le_norm _ _).trans <|
    mul_le_mul_of_nonneg_left (hball.trans (le_max_left t 0)) (norm_nonneg z)

end EstimatorsAndRisk

/-! ### 3. Bounded cones, blocks, three-piece cones, mode cones, truncation, and interpolation -/

section TruncationAndInterpolation

/-- Uniformly bounded concave sequences `{θ ∈ concaveCone n | ∀ i, |θ_i| ≤ B}`. -/
def boundedConcaveCone (n : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ concaveCone n | ∀ i : Fin n, |θ.ofLp i| ≤ B}
/-- Unfolding equation for `boundedConcaveCone`. -/
theorem boundedConcaveCone_def (n : ℕ) (B : ℝ) :
    boundedConcaveCone n B = {θ ∈ concaveCone n | ∀ i : Fin n, |θ.ofLp i| ≤ B} := rfl
/-- Membership characterization for `boundedConcaveCone`. -/
@[simp, grind =] theorem mem_boundedConcaveCone_iff {n : ℕ} {B : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ boundedConcaveCone n B ↔ θ ∈ concaveCone n ∧ ∀ i : Fin n, |θ.ofLp i| ≤ B := Iff.rfl

/-- Contiguous subvector of length `len` starting at offset `a` (`a + len ≤ n`). -/
def subvec {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin len) :=
  WithLp.toLp 2 (fun j : Fin len ↦ θ.ofLp ⟨a + j.1, by omega⟩)
/-- Unfolding equation for `subvec`. -/
theorem subvec_def {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (θ : EuclideanSpace ℝ (Fin n)) :
    subvec a len h θ = WithLp.toLp 2 (fun j : Fin len ↦ θ.ofLp ⟨a + j.1, by omega⟩) := rfl
/-- Coordinate evaluation of `subvec`. -/
@[simp, grind =] theorem subvec_ofLp {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (j : Fin len) :
    (subvec a len h θ).ofLp j = θ.ofLp ⟨a + j.1, by omega⟩ := rfl
/-- `subvec` commutes with vector addition. -/
@[simp] theorem subvec_add {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    (θ ν : EuclideanSpace ℝ (Fin n)) :
    subvec a len h (θ + ν) = subvec a len h θ + subvec a len h ν := by ext j; simp
/-- `subvec` commutes with vector subtraction. -/
@[simp] theorem subvec_sub {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    (θ ν : EuclideanSpace ℝ (Fin n)) :
    subvec a len h (θ - ν) = subvec a len h θ - subvec a len h ν := by ext j; simp
/-- `subvec` commutes with scalar multiplication. -/
@[simp] theorem subvec_smul {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    subvec a len h (c • θ) = c • subvec a len h θ := by ext j; simp
/-- Extracting any contiguous block of `onesVec n` yields `onesVec len`. -/
@[simp] theorem subvec_onesVec {n : ℕ} (a len : ℕ) (h : a + len ≤ n) :
    subvec a len h (onesVec n) = onesVec len := by ext j; simp

/-- Characterization of `subvec a len h θ ∈ concaveCone len` directly in coordinates of `θ`. -/
theorem subvec_mem_concaveCone_iff {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    subvec a len h θ ∈ concaveCone len ↔
      ∀ i : ℕ, (hi : i + 2 < len) →
        θ.ofLp ⟨a + (i + 2), by omega⟩ - θ.ofLp ⟨a + (i + 1), by omega⟩ ≤
          θ.ofLp ⟨a + (i + 1), by omega⟩ - θ.ofLp ⟨a + i, by omega⟩ := Iff.rfl

/-- Any contiguous block of a sequence in `concaveCone n` lies in `concaveCone len`. -/
theorem subvec_mem_concaveCone {n : ℕ} {a len : ℕ} (h : a + len ≤ n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    subvec a len h θ ∈ concaveCone len :=
  fun i _ ↦ by simpa [Nat.add_assoc] using hθ (a + i) (by omega)

/-- Euclidean norm monotonicity for contiguous block extraction `subvec`. -/
theorem norm_subvec_le {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖subvec a len h θ‖ ≤ ‖θ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let emb : Fin len ↪ Fin n :=
    ⟨fun j ↦ ⟨a + j.1, by omega⟩, fun _ _ heq ↦ Fin.ext (by simpa using Fin.ext_iff.mp heq)⟩
  calc ∑ j : Fin len, ‖(subvec a len h θ).ofLp j‖ ^ 2
    _ = ∑ i ∈ Finset.univ.map emb, ‖θ.ofLp i‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ i : Fin n, ‖θ.ofLp i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Range monotonicity for contiguous block extraction `subvec`. -/
theorem vecRange_subvec_le {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (θ : EuclideanSpace ℝ (Fin n)) :
    vecRange (subvec a len h θ) ≤ vecRange θ := by
  rw [vecRange_def (subvec a len h θ)]; split_ifs with hlen
  · let hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hlen⟩ : Fin len)⟩
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ (subvec a len h θ).ofLp j
    obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' hne fun j ↦ (subvec a len h θ).ofLp j
    change Finset.univ.sup' hne _ - Finset.univ.inf' hne _ ≤ vecRange θ; rw [hjmax, hjmin]
    exact (le_abs_self _).trans
      (abs_sub_le_vecRange θ ⟨a + jmax.1, by omega⟩ ⟨a + jmin.1, by omega⟩)
  · exact vecRange_nonneg θ

/-- Two-block orthogonal splitting of the Euclidean inner product at index `k ≤ n`. -/
theorem inner_eq_inner_subvec_add {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ⟪subvec 0 k (by omega) u, subvec 0 k (by omega) v⟫_ℝ +
      ⟪subvec k (n - k) (by omega) u, subvec k (n - k) (by omega) v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subvec_ofLp, Nat.zero_add]
  let f : ℕ → ℝ := fun m ↦ if hm : m < n then v.ofLp ⟨m, hm⟩ * u.ofLp ⟨m, hm⟩ else 0
  have hfull : (∑ i : Fin n, v.ofLp i * u.ofLp i) = ∑ m ∈ Finset.Ico 0 n, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [f]; rw [dite_eq_left i.2]
  have h1 : (∑ j : Fin k, v.ofLp ⟨j.1, by omega⟩ * u.ofLp ⟨j.1, by omega⟩) =
      ∑ m ∈ Finset.Ico 0 k, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [f]; rw [dite_eq_left (by omega)]
  have h2 : (∑ j : Fin (n - k), v.ofLp ⟨k + j.1, by omega⟩ * u.ofLp ⟨k + j.1, by omega⟩) =
      ∑ m ∈ Finset.Ico k n, f m := by
    rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun r ↦ f (k + r)) (n - k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [f]; rw [dite_eq_left (by omega)]
  rw [hfull, h1, h2, Finset.sum_Ico_consecutive f (Nat.zero_le k) hk]

/-- The set of sequences in `EuclideanSpace ℝ (Fin n)` with at most three contiguous concave blocks,
parametrized by integers `0 ≤ m₁ < m₂ ≤ n + 1`. -/
def threePieceConcaveCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∃ m₁ m₂ : ℕ, ∃ hm₁ : m₁ < m₂, ∃ hm₂ : m₂ ≤ n + 1,
    subvec 0 m₁ (by omega) θ ∈ concaveCone m₁ ∧
    subvec m₁ (m₂ - m₁ - 1) (by omega) θ ∈ concaveCone (m₂ - m₁ - 1) ∧
    subvec (m₂ - 1) (n + 1 - m₂) (by omega) θ ∈ concaveCone (n + 1 - m₂)}
/-- Unfolding equation for `threePieceConcaveCone`. -/
theorem threePieceConcaveCone_def (n : ℕ) :
    threePieceConcaveCone n = {θ | ∃ m₁ m₂ : ℕ, ∃ hm₁ : m₁ < m₂, ∃ hm₂ : m₂ ≤ n + 1,
      subvec 0 m₁ (by omega) θ ∈ concaveCone m₁ ∧
      subvec m₁ (m₂ - m₁ - 1) (by omega) θ ∈ concaveCone (m₂ - m₁ - 1) ∧
      subvec (m₂ - 1) (n + 1 - m₂) (by omega) θ ∈ concaveCone (n + 1 - m₂)} := rfl
/-- Membership characterization for `threePieceConcaveCone`. -/
@[simp, grind =] theorem mem_threePieceConcaveCone_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ threePieceConcaveCone n ↔
      ∃ m₁ m₂ : ℕ, ∃ hm₁ : m₁ < m₂, ∃ hm₂ : m₂ ≤ n + 1,
        subvec 0 m₁ (by omega) θ ∈ concaveCone m₁ ∧
        subvec m₁ (m₂ - m₁ - 1) (by omega) θ ∈ concaveCone (m₂ - m₁ - 1) ∧
        subvec (m₂ - 1) (n + 1 - m₂) (by omega) θ ∈ concaveCone (n + 1 - m₂) := Iff.rfl

/-- Equivalent block-boundary characterization of `threePieceConcaveCone n` via `0 ≤ a ≤ b ≤ n`. -/
theorem mem_threePieceConcaveCone_iff_blocks {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ threePieceConcaveCone n ↔
      ∃ a b : ℕ, ∃ hab : a ≤ b, ∃ hbn : b ≤ n,
        subvec 0 a (by omega) θ ∈ concaveCone a ∧
        subvec a (b - a) (by omega) θ ∈ concaveCone (b - a) ∧
        subvec b (n - b) (by omega) θ ∈ concaveCone (n - b) := by
  simp only [mem_threePieceConcaveCone_iff, subvec_mem_concaveCone_iff]
  exact ⟨fun ⟨m₁, m₂, hm₁, hm₂, h1, h2, h3⟩ ↦ ⟨m₁, m₂ - 1, by omega, by omega, h1,
      fun i _ ↦ h2 i (by omega), fun i _ ↦ h3 i (by omega)⟩,
    fun ⟨a, b, hab, hbn, h1, h2, h3⟩ ↦ ⟨a, b + 1, by omega, by omega, h1,
      fun i _ ↦ h2 i (by omega), fun i _ ↦ by simpa [Nat.add_sub_cancel] using h3 i (by omega)⟩⟩

/-- Every globally concave sequence belongs to `threePieceConcaveCone n`. -/
theorem concaveCone_subset_threePieceConcaveCone (n : ℕ) :
    concaveCone n ⊆ threePieceConcaveCone n := fun _ hθ ↦
  mem_threePieceConcaveCone_iff_blocks.mpr ⟨0, n, Nat.zero_le n, le_rfl,
    subvec_mem_concaveCone _ hθ, subvec_mem_concaveCone _ hθ, subvec_mem_concaveCone _ hθ⟩

/-- Translating a sequence in `threePieceConcaveCone n` by `c • onesVec n` preserves membership. -/
theorem add_const_mem_threePieceConcaveCone {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ threePieceConcaveCone n) (c : ℝ) :
    θ + c • onesVec n ∈ threePieceConcaveCone n := by
  rw [mem_threePieceConcaveCone_iff_blocks] at hθ ⊢
  rcases hθ with ⟨a, b, hab, hbn, h1, h2, h3⟩
  have hconst : ∀ m : ℕ, c • onesVec m ∈ concaveCone m := fun m _ _ ↦ by simp [PiLp.smul_apply]
  refine ⟨a, b, hab, hbn, ?_, ?_, ?_⟩ <;>
    (rw [subvec_add, subvec_smul, subvec_onesVec]; exact add_mem_concaveCone ‹_› (hconst _))

/-- Uniformly bounded sequences with at most three concave pieces. -/
def boundedThreePieceConcaveCone (n : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ threePieceConcaveCone n | ∀ i : Fin n, |θ.ofLp i| ≤ B}
/-- Unfolding equation for `boundedThreePieceConcaveCone`. -/
theorem boundedThreePieceConcaveCone_def (n : ℕ) (B : ℝ) :
    boundedThreePieceConcaveCone n B =
      {θ ∈ threePieceConcaveCone n | ∀ i : Fin n, |θ.ofLp i| ≤ B} := rfl
/-- Membership characterization for `boundedThreePieceConcaveCone`. -/
@[simp, grind =] theorem mem_boundedThreePieceConcaveCone_iff {n : ℕ} {B : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ boundedThreePieceConcaveCone n B ↔
      θ ∈ threePieceConcaveCone n ∧ ∀ i : Fin n, |θ.ofLp i| ≤ B := Iff.rfl

/-- The subcone `modeConcaveCone n k` of concave sequences attaining a maximum at index `k`. -/
def modeConcaveCone (n : ℕ) (k : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ ∈ concaveCone n | ∀ i : Fin n, θ.ofLp i ≤ θ.ofLp k}
/-- Unfolding equation for `modeConcaveCone`. -/
theorem modeConcaveCone_def (n : ℕ) (k : Fin n) :
    modeConcaveCone n k = {θ ∈ concaveCone n | ∀ i : Fin n, θ.ofLp i ≤ θ.ofLp k} := rfl
/-- Membership characterization for `modeConcaveCone`. -/
@[simp, grind =] theorem mem_modeConcaveCone_iff {n : ℕ} {k : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ modeConcaveCone n k ↔ θ ∈ concaveCone n ∧ ∀ i : Fin n, θ.ofLp i ≤ θ.ofLp k := Iff.rfl

/-- `modeConcaveCone n k` is closed. -/
theorem isClosed_modeConcaveCone (n : ℕ) (k : Fin n) : IsClosed (modeConcaveCone n k) := by
  rw [show modeConcaveCone n k = concaveCone n ∩
    ⋂ i : Fin n, {θ : EuclideanSpace ℝ (Fin n) | θ.ofLp i ≤ θ.ofLp k} by ext θ; simp]
  exact (isClosed_concaveCone n).inter <| isClosed_iInter fun _ ↦ isClosed_le (by fun_prop)
    (by fun_prop)
/-- `modeConcaveCone n k` is convex. -/
theorem convex_modeConcaveCone (n : ℕ) (k : Fin n) : Convex ℝ (modeConcaveCone n k) := by
  rintro θ ⟨hθ, hmθ⟩ ν ⟨hν, hmν⟩ a b ha hb hab
  refine ⟨convex_concaveCone n hθ hν ha hb hab, fun i ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hmθ i, hmν i]

/-- For `0 < n`, `concaveCone n` is the union of `modeConcaveCone n k` over `k : Fin n`. -/
theorem iUnion_modeConcaveCone {n : ℕ} (hn : 0 < n) :
    (⋃ k : Fin n, modeConcaveCone n k) = concaveCone n := by
  ext θ; simp only [Set.mem_iUnion, mem_modeConcaveCone_iff]
  refine ⟨fun ⟨_, hθ, _⟩ ↦ hθ, fun hθ ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ θ.ofLp i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨k, hθ, fun i ↦ hk i (Finset.mem_univ i)⟩

/-- Coordinate reversal maps `modeConcaveCone n (Fin.rev k)` onto `modeConcaveCone n k`. -/
@[grind =] theorem revEquiv_mem_modeConcaveCone_iff {n : ℕ} {k : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)} :
    revEquiv n θ ∈ modeConcaveCone n k ↔ θ ∈ modeConcaveCone n (Fin.rev k) := by
  simp only [mem_modeConcaveCone_iff, revEquiv_mem_concaveCone_iff, revEquiv_ofLp]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (Fin.rev i), fun h i ↦ h (Fin.rev i)⟩

/-- Unimodality of sequences in `modeConcaveCone n k`: nondecreasing up to `k` and nonincreasing
from `k` onward. -/
theorem unimodal_of_mem_modeConcaveCone {n : ℕ} {k : Fin n} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ modeConcaveCone n k) :
    (∀ ⦃i j : Fin n⦄, i ≤ j → j ≤ k → θ.ofLp i ≤ θ.ofLp j) ∧
      (∀ ⦃i j : Fin n⦄, k ≤ i → i ≤ j → θ.ofLp j ≤ θ.ofLp i) := by
  have hleft : ∀ {m : Fin n} {ν : EuclideanSpace ℝ (Fin n)}, ν ∈ modeConcaveCone n m →
      ∀ ⦃i j : Fin n⦄, i ≤ j → j ≤ m → ν.ofLp i ≤ ν.ofLp j := by
    intro m ν hν i j hij hjm
    rcases eq_or_lt_of_le hij with rfl | hij'; · exact le_rfl
    rcases eq_or_lt_of_le hjm with rfl | hjm'; · exact hν.2 i
    have hsec := secant_le_of_mem_concaveCone hν.1 hij' hjm' (le_of_lt hij') (le_of_lt hjm')
    have hd1 : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hij')
    have hd2 : (0 : ℝ) < (m : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjm')
    have hmul := mul_le_mul_of_nonneg_right
      ((div_nonneg (sub_nonneg.mpr (hν.2 j)) hd2.le).trans hsec) hd1.le
    rw [zero_mul, div_mul_cancel₀ _ hd1.ne'] at hmul; linarith
  refine ⟨hleft hθ, fun i j hki hij ↦ ?_⟩
  have hrev : revEquiv n θ ∈ modeConcaveCone n (Fin.rev k) := by
    rwa [revEquiv_mem_modeConcaveCone_iff, Fin.rev_rev]
  simpa using hleft hrev (Fin.rev_le_rev.mpr hij) (Fin.rev_le_rev.mpr hki)

/-- Two-sided clamping of `θ` to the interval `[θstar_0 - L, θstar_{n-1} + L]` for `0 < n`. -/
def truncateSeq {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    min (max (θ.ofLp i) (θstar.ofLp ⟨0, hn⟩ - L)) (θstar.ofLp ⟨n - 1, by omega⟩ + L)
/-- Unfolding equation for `truncateSeq`. -/
theorem truncateSeq_def {n : ℕ} (hn : 0 < n) (θstar : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    truncateSeq hn θstar L θ = WithLp.toLp 2 fun i : Fin n ↦
      min (max (θ.ofLp i) (θstar.ofLp ⟨0, hn⟩ - L)) (θstar.ofLp ⟨n - 1, by omega⟩ + L) := rfl
/-- Coordinate evaluation of `truncateSeq`. -/
@[simp, grind =] theorem truncateSeq_ofLp {n : ℕ} (hn : 0 < n)
    (θstar : EuclideanSpace ℝ (Fin n)) (L : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (truncateSeq hn θstar L θ).ofLp i =
      min (max (θ.ofLp i) (θstar.ofLp ⟨0, hn⟩ - L)) (θstar.ofLp ⟨n - 1, by omega⟩ + L) := rfl

/-- Entrywise lower and upper bounds for `truncateSeq hn θstar L θ` when `0 ≤ L` and `θstar` is
nondecreasing. -/
theorem truncateSeq_ofLp_mem_Icc {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L) (θ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    θstar.ofLp ⟨0, hn⟩ - L ≤ (truncateSeq hn θstar L θ).ofLp i ∧
      (truncateSeq hn θstar L θ).ofLp i ≤ θstar.ofLp ⟨n - 1, by omega⟩ + L := by
  simp only [truncateSeq_ofLp]
  have h0n : θstar.ofLp ⟨0, hn⟩ ≤ θstar.ofLp ⟨n - 1, by omega⟩ :=
    hmono (Fin.le_def.mpr (Nat.zero_le _))
  exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private lemma clamp_abs_le {lo hi x y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    |x - min (max x lo) hi| ≤ |x - y| ∧ |min (max x lo) hi - y| ≤ |x - y| := by
  rcases lt_or_ge x lo with hc1 | hc1
  · rw [max_eq_right hc1.le, min_eq_left (by linarith), abs_of_neg (by linarith),
      abs_of_neg (by linarith : x - y < 0), abs_of_nonpos (by linarith)]; constructor <;> linarith
  · rw [max_eq_left hc1]; rcases le_or_gt x hi with hc2 | hc2
    · rw [min_eq_left hc2, sub_self, abs_zero]; exact ⟨abs_nonneg _, le_rfl⟩
    · rw [min_eq_right hc2.le, abs_of_pos (by linarith), abs_of_pos (by linarith : 0 < x - y),
        abs_of_nonneg (by linarith)]; constructor <;> linarith

/-- Coordinatewise contraction of `truncateSeq` toward `θ` relative to `|θ_i - θstar_i|`. -/
theorem abs_sub_truncateSeq_ofLp_le {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L) (θ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    |θ.ofLp i - (truncateSeq hn θstar L θ).ofLp i| ≤ |θ.ofLp i - θstar.ofLp i| :=
  (clamp_abs_le (by linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hn⟩ ≤ i)])
    (by linarith [hmono (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨n - 1, by omega⟩)])).1

/-- Coordinatewise contraction of `truncateSeq` toward `θstar`. -/
theorem abs_truncateSeq_sub_ofLp_le {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L) (θ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    |(truncateSeq hn θstar L θ).ofLp i - θstar.ofLp i| ≤ |θ.ofLp i - θstar.ofLp i| :=
  (clamp_abs_le (by linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hn⟩ ≤ i)])
    (by linarith [hmono (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨n - 1, by omega⟩)])).2

/-- Euclidean distance contraction `‖truncateSeq hn θstar L θ - θstar‖ ≤ ‖θ - θstar‖`. -/
theorem norm_truncateSeq_sub_le {n : ℕ} (hn : 0 < n) {θstar : EuclideanSpace ℝ (Fin n)}
    (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖truncateSeq hn θstar L θ - θstar‖ ≤ ‖θ - θstar‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq]
  simpa using abs_truncateSeq_sub_ofLp_le hn hmono hL θ i

/-- Clamping a concave sequence `θ ∈ concaveCone n` to `[θstar_0 - L, θstar_{n-1} + L]` (for
`0 ≤ L` and nondecreasing `θstar`) produces a sequence in `threePieceConcaveCone n`. -/
theorem truncateSeq_mem_threePieceConcaveCone {n : ℕ} (hn : 0 < n)
    {θstar : EuclideanSpace ℝ (Fin n)} (hmono : Monotone θstar.ofLp) {L : ℝ} (hL : 0 ≤ L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    truncateSeq hn θstar L θ ∈ threePieceConcaveCone n := by
  classical
  set lo := θstar.ofLp ⟨0, hn⟩ - L; set hi := θstar.ofLp ⟨n - 1, by omega⟩ + L
  have hlo_hi : lo ≤ hi := by
    dsimp only [lo, hi]
    linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, hn⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)]
  have htail : ∀ (a len : ℕ) (h : a + len ≤ n),
      (∀ j : Fin len, θ.ofLp ⟨a + j.1, by omega⟩ < lo) →
      subvec a len h (truncateSeq hn θstar L θ) ∈ concaveCone len := fun a len h hlt ↦ by
    rw [show subvec a len h (truncateSeq hn θstar L θ) = WithLp.toLp 2 (fun _ : Fin len ↦ lo) by
      ext j; simp only [subvec_ofLp, truncateSeq_ofLp]
      rw [max_eq_right (hlt j).le, min_eq_left hlo_hi]]
    exact const_mem_concaveCone len lo
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ lo ≤ θ.ofLp i)
  by_cases hS : S.Nonempty
  · let imin := S.min' hS; let imax := S.max' hS
    have himin_val : imin.1 ≤ imax.1 := Finset.min'_le S imax (Finset.max'_mem S hS)
    have himin_mem : lo ≤ θ.ofLp imin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have himax_mem : lo ≤ θ.ofLp imax := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    rw [mem_threePieceConcaveCone_iff_blocks]
    refine ⟨imin.1, imax.1 + 1, by omega, by omega, htail 0 imin.1 _ fun j ↦ ?_, ?_,
      htail (imax.1 + 1) (n - (imax.1 + 1)) _ fun j ↦ ?_⟩
    · by_contra hge
      have hmem : (⟨j.1, by omega⟩ : Fin n) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; simpa using not_lt.mp hge
      exact not_le.mpr (show (⟨j.1, by omega⟩ : Fin n) < imin from
        Fin.lt_def.mpr j.2) (Finset.min'_le S _ hmem)
    · rw [show subvec imin.1 (imax.1 + 1 - imin.1) (by omega) (truncateSeq hn θstar L θ) =
          WithLp.toLp 2 (fun j : Fin (imax.1 + 1 - imin.1) ↦
            min ((subvec imin.1 (imax.1 + 1 - imin.1) (by omega) θ).ofLp j)
              ((WithLp.toLp 2 (fun _ : Fin (imax.1 + 1 - imin.1) ↦ hi) :
                EuclideanSpace ℝ (Fin (imax.1 + 1 - imin.1))).ofLp j)) by
        ext j; simp only [subvec_ofLp, truncateSeq_ofLp]
        rw [max_eq_left (le_ofLp_of_mem_concaveCone hθ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega)) himin_mem himax_mem)]]
      exact min_mem_concaveCone (subvec_mem_concaveCone _ hθ) (const_mem_concaveCone _ hi)
    · by_contra hge; exact not_le.mpr (show imax < ⟨imax.1 + 1 + j.1, by omega⟩ from
        Fin.lt_def.mpr (by dsimp; omega)) (Finset.le_max' S _ (by simp [S, not_lt.mp hge]))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hfull := htail 0 n (by omega) fun j ↦ by
      by_contra hge
      have hmem : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; simpa using not_lt.mp hge
      simp [hS] at hmem
    have hid : subvec 0 n (by omega) (truncateSeq hn θstar L θ) = truncateSeq hn θstar L θ := by
      ext j; simp
    rw [hid] at hfull; exact concaveCone_subset_threePieceConcaveCone n hfull

/-- Chebyshev-type index count bound: for `0 ≤ r`,
`({i : Fin n | r < |θ_i - ν_i|}.ncard : ℝ) * r ^ 2 ≤ ‖θ - ν‖ ^ 2`. -/
theorem ncard_lt_abs_sub_mul_sq_le {n : ℕ} (θ ν : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    (({i : Fin n | r < |θ.ofLp i - ν.ofLp i|}.ncard : ℕ) : ℝ) * r ^ 2 ≤ ‖θ - ν‖ ^ 2 := by
  classical
  let F := Finset.univ.filter (fun i : Fin n ↦ r < |θ.ofLp i - ν.ofLp i|)
  have hnc : {i : Fin n | r < |θ.ofLp i - ν.ofLp i|}.ncard = F.card := by
    rw [show {i : Fin n | r < |θ.ofLp i - ν.ofLp i|} = (F : Set (Fin n)) by ext i; simp [F],
      Set.ncard_coe_finset]
  rw [hnc, PiLp.norm_sq_eq_of_L2]
  calc (F.card : ℝ) * r ^ 2 = ∑ _i ∈ F, r ^ 2 := by simp
    _ ≤ ∑ i ∈ F, ‖(θ - ν).ofLp i‖ ^ 2 := Finset.sum_le_sum fun i hi ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [abs_nonneg (θ.ofLp i - ν.ofLp i)]
    _ ≤ ∑ i : Fin n, ‖(θ - ν).ofLp i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Lower-tail localization for concave sequences: if `θ ∈ concaveCone n` has at most `m`
coordinates strictly below `a`, then every such coordinate lies in `{i | i.1 < m ∨ n - m ≤ i.1}`. -/
theorem sublevel_subset_tails_of_mem_concaveCone {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ concaveCone n) {a : ℝ} (hcard : {i : Fin n | θ.ofLp i < a}.ncard ≤ m) :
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
  linarith [le_ofLp_of_mem_concaveCone hθ hjL_mem hjR_mem hjL_not hjR_not]

/-- Upper-excursion localization around the mode: if `θ ∈ modeConcaveCone n k` has at most `m`
coordinates strictly above `b`, then every such coordinate satisfies `k.1 < i.1 + m` and
`i.1 < k.1 + m`. -/
theorem superlevel_subset_interval_of_mem_modeConcaveCone {n m : ℕ} {k : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ modeConcaveCone n k) {b : ℝ}
    (hcard : {i : Fin n | b < θ.ofLp i}.ncard ≤ m) :
    {i : Fin n | b < θ.ofLp i} ⊆ {i : Fin n | k.1 < i.1 + m ∧ i.1 < k.1 + m} := by
  classical
  intro i hi; rw [Set.mem_ofPred_eq] at hi ⊢
  let F := Finset.univ.filter (fun j : Fin n ↦ b < θ.ofLp j)
  have hFcard : F.card ≤ m := by
    rwa [show {j : Fin n | b < θ.ofLp j} = (F : Set (Fin n)) by ext j; simp [F],
      Set.ncard_coe_finset] at hcard
  have huni := unimodal_of_mem_modeConcaveCone hθ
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

/-- Piecewise-linear interpolation of `θ : EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) on `[0, 1]` with
equispaced knots `i / (n - 1)` for `0 ≤ i < n`. -/
noncomputable def piecewiseLinInterp {n : ℕ} (hn : 2 ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
  θ.ofLp ⟨k, by omega⟩ +
    (θ.ofLp ⟨k + 1, by omega⟩ - θ.ofLp ⟨k, by omega⟩) * (x * ((n : ℝ) - 1) - (k : ℝ))
/-- Unfolding equation for `piecewiseLinInterp`. -/
theorem piecewiseLinInterp_def {n : ℕ} (hn : 2 ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    piecewiseLinInterp hn θ x =
      let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
      θ.ofLp ⟨k, by omega⟩ +
        (θ.ofLp ⟨k + 1, by omega⟩ - θ.ofLp ⟨k, by omega⟩) *
          (x * ((n : ℝ) - 1) - (k : ℝ)) := rfl

private lemma interp_param_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
    0 ≤ x * ((n : ℝ) - 1) - (k : ℝ) ∧ x * ((n : ℝ) - 1) - (k : ℝ) ≤ 1 := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
  change 0 ≤ x * ((n : ℝ) - 1) - (k : ℝ) ∧ x * ((n : ℝ) - 1) - (k : ℝ) ≤ 1
  have hfl0 : 0 ≤ ⌊x * ((n : ℝ) - 1)⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hm.le)
  have hto : (⌊x * ((n : ℝ) - 1)⌋.toNat : ℝ) = (⌊x * ((n : ℝ) - 1)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl0
  refine ⟨?_, ?_⟩
  · have h1 : (k : ℝ) ≤ (⌊x * ((n : ℝ) - 1)⌋.toNat : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    linarith [Int.floor_le (x * ((n : ℝ) - 1))]
  · by_cases hlt : ⌊x * ((n : ℝ) - 1)⌋.toNat ≤ n - 2
    · have hk : (k : ℝ) = (⌊x * ((n : ℝ) - 1)⌋ : ℝ) := by
        rw [show k = ⌊x * ((n : ℝ) - 1)⌋.toNat from min_eq_left hlt, hto]
      linarith [Int.lt_floor_add_one (x * ((n : ℝ) - 1))]
    · rw [show k = n - 2 from min_eq_right (by omega), Nat.cast_sub (by omega)]
      push_cast; nlinarith [hx.2]

/-- On each grid subinterval `[k / (n - 1), (k + 1) / (n - 1)]` (`k + 1 < n`),
`piecewiseLinInterp hn θ` agrees with the affine interpolant between `θ_k` and `θ_{k+1}`. -/
theorem piecewiseLinInterp_eq_on_subinterval {n : ℕ} (hn : 2 ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k + 1 < n) {x : ℝ}
    (hx0 : (k : ℝ) / ((n : ℝ) - 1) ≤ x) (hx1 : x ≤ ((k : ℝ) + 1) / ((n : ℝ) - 1)) :
    piecewiseLinInterp hn θ x = θ.ofLp ⟨k, by omega⟩ +
      (θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) * (x * ((n : ℝ) - 1) - (k : ℝ)) := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs0 : (k : ℝ) ≤ x * ((n : ℝ) - 1) := (div_le_iff₀ hm).mp hx0
  have hs1 : x * ((n : ℝ) - 1) ≤ (k : ℝ) + 1 := (le_div_iff₀ hm).mp hx1
  rw [piecewiseLinInterp_def]
  rcases lt_or_eq_of_le hs1 with hslt | hseq
  · have hfl : ⌊x * ((n : ℝ) - 1)⌋ = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs0, by exact_mod_cast hslt⟩
    have hmin : min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2) = k := by
      rw [hfl, Int.toNat_natCast, min_eq_left (by omega)]
    dsimp only; simp_rw [hmin]
  · have hfl : ⌊x * ((n : ℝ) - 1)⌋ = (k : ℤ) + 1 := by
      rw [hseq, show (k : ℝ) + 1 = (((k : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    have htoNat : ⌊x * ((n : ℝ) - 1)⌋.toNat = k + 1 := by rw [hfl]; omega
    by_cases hk2 : k + 1 ≤ n - 2
    · have hmin : min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2) = k + 1 := by
        rw [htoNat, min_eq_left hk2]
      dsimp only; simp_rw [hmin, hseq, Nat.cast_add, Nat.cast_one]; ring
    · have hmin : min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2) = k := by
        rw [htoNat, show k = n - 2 by omega, min_eq_right (by omega)]
      dsimp only; simp_rw [hmin]

/-- Knot evaluation: `piecewiseLinInterp hn θ (i / (n - 1)) = θ_i` for every `i : Fin n`. -/
@[simp] theorem piecewiseLinInterp_knot {n : ℕ} (hn : 2 ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    piecewiseLinInterp hn θ ((i : ℝ) / ((n : ℝ) - 1)) = θ.ofLp i := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hi : i.1 + 1 < n
  · rw [piecewiseLinInterp_eq_on_subinterval hn θ hi le_rfl
      (div_le_div_of_nonneg_right (by linarith) hm.le), div_mul_cancel₀ _ hm.ne']; simp
  · have hieq : i.1 = n - 1 := by omega
    have h1 : ((i : ℝ) / ((n : ℝ) - 1)) = (((n - 2 : ℕ) : ℝ) + 1) / ((n : ℝ) - 1) := by
      congr 1; rw [show (i : ℝ) = ((n - 1 : ℕ) : ℝ) by exact_mod_cast hieq]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [piecewiseLinInterp_eq_on_subinterval hn θ (k := n - 2) (by omega)
        (by rw [h1]; exact div_le_div_of_nonneg_right (by linarith) hm.le) (by rw [h1]),
      h1, div_mul_cancel₀ _ hm.ne',
      show (⟨(n - 2) + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
    ring

/-- Linearity of `piecewiseLinInterp` under subtraction of vectors. -/
theorem piecewiseLinInterp_sub {n : ℕ} (hn : 2 ≤ n)
    (θ ν : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    piecewiseLinInterp hn θ x - piecewiseLinInterp hn ν x = piecewiseLinInterp hn (θ - ν) x := by
  simp only [piecewiseLinInterp_def, PiLp.sub_apply]; ring

/-- For `θ ∈ concaveCone n`, `piecewiseLinInterp hn θ` is concave on `[0, 1]`. -/
theorem concaveOn_Icc_piecewiseLinInterp {n : ℕ} (hn : 2 ≤ n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseLinInterp hn θ) := by
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let slope : Fin (n - 1) → ℝ := fun j ↦
    (θ.ofLp ⟨j.1 + 1, by omega⟩ - θ.ofLp ⟨j.1, by omega⟩) * ((n : ℝ) - 1)
  let c : Fin (n - 1) → ℝ := fun j ↦
    θ.ofLp ⟨j.1, by omega⟩ - (θ.ofLp ⟨j.1 + 1, by omega⟩ - θ.ofLp ⟨j.1, by omega⟩) * (j.1 : ℝ)
  refine (concaveOn_inf_affine (convex_Icc 0 1) hne c slope).congr fun x hx ↦ ?_
  let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
  have hu := interp_param_mem_Icc hn hx; dsimp only at hu
  set u := x * ((n : ℝ) - 1) - (k : ℝ)
  rw [show piecewiseLinInterp hn θ x = c ⟨k, by omega⟩ + slope ⟨k, by omega⟩ * x by
    rw [piecewiseLinInterp_def]; dsimp only [c, slope, k]; ring]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (⟨k, by omega⟩ : Fin (n - 1))))
    (Finset.le_inf' hne _ fun j _ ↦ ?_)
  have hL0 := ofLp_le_secant_line hθ (k := j.1) (by omega) ⟨k, by omega⟩
  have hL1 := ofLp_le_secant_line hθ (k := j.1) (by omega) ⟨k + 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one] at hL0 hL1
  rw [show c ⟨k, by omega⟩ + slope ⟨k, by omega⟩ * x =
      (1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩ by dsimp [c, slope, u]; ring,
    show c j + slope j * x = (1 - u) * (θ.ofLp ⟨j.1, by omega⟩ +
        (θ.ofLp ⟨j.1 + 1, by omega⟩ - θ.ofLp ⟨j.1, by omega⟩) * ((k : ℝ) - (j.1 : ℝ))) +
      u * (θ.ofLp ⟨j.1, by omega⟩ + (θ.ofLp ⟨j.1 + 1, by omega⟩ - θ.ofLp ⟨j.1, by omega⟩) *
        ((k : ℝ) + 1 - (j.1 : ℝ))) by dsimp [c, slope, u]; ring]
  nlinarith [hu.1, hu.2]

/-- Uniform supremum bound: if `|θ_i| ≤ B` for all `i : Fin n`, then
`|piecewiseLinInterp hn θ x| ≤ B` for all `x ∈ Set.Icc 0 1`. -/
theorem abs_piecewiseLinInterp_le {n : ℕ} (hn : 2 ≤ n) {θ : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB : ∀ i : Fin n, |θ.ofLp i| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |piecewiseLinInterp hn θ x| ≤ B := by
  let k : ℕ := min (⌊x * ((n : ℝ) - 1)⌋.toNat) (n - 2)
  have hu := interp_param_mem_Icc hn hx; dsimp only at hu
  set u := x * ((n : ℝ) - 1) - (k : ℝ)
  rw [show piecewiseLinInterp hn θ x =
      (1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩ by
    rw [piecewiseLinInterp_def]; dsimp only [k, u]; ring]
  calc |(1 - u) * θ.ofLp ⟨k, by omega⟩ + u * θ.ofLp ⟨k + 1, by omega⟩|
    _ ≤ |(1 - u) * θ.ofLp ⟨k, by omega⟩| + |u * θ.ofLp ⟨k + 1, by omega⟩| := abs_add_le _ _
    _ = (1 - u) * |θ.ofLp ⟨k, by omega⟩| + u * |θ.ofLp ⟨k + 1, by omega⟩| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
    _ ≤ (1 - u) * B + u * B := by nlinarith [hB ⟨k, by omega⟩, hB ⟨k + 1, by omega⟩, hu.1, hu.2]
    _ = B := by ring

private lemma continuousOn_piecewiseLinInterp_Icc {n : ℕ} (hn : 2 ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (piecewiseLinInterp hn θ) (Set.Icc (0 : ℝ) 1) := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hstep : ∀ r : ℕ, r ≤ n - 1 →
      ContinuousOn (piecewiseLinInterp hn θ) (Set.Icc 0 ((r : ℝ) / ((n : ℝ) - 1))) := by
    intro r hr; induction r with
    | zero => simp
    | succ k ih =>
      have hk : k + 1 < n := by omega
      rw [← Set.Icc_union_Icc_eq_Icc (div_nonneg (Nat.cast_nonneg k) hm.le)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hm.le)]
      refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
      have haff : Continuous fun x : ℝ ↦ θ.ofLp ⟨k, by omega⟩ +
          (θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) * (x * ((n : ℝ) - 1) - (k : ℝ)) := by
        fun_prop
      refine haff.continuousOn.congr fun x hx ↦ ?_
      rw [Nat.cast_add, Nat.cast_one] at hx
      exact piecewiseLinInterp_eq_on_subinterval hn θ hk hx.1 hx.2
  have h1 : (((n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hm.ne']
  simpa [h1] using hstep (n - 1) le_rfl

/-- Discrete-to-continuous `L²` lower bound for piecewise-linear interpolation: for `2 ≤ n` and
any `θ, ν : EuclideanSpace ℝ (Fin n)`, `(1 / (6 * n)) * ‖θ - ν‖ ^ 2` is bounded above by
`∫ x in Set.Icc 0 1, (piecewiseLinInterp hn θ x - piecewiseLinInterp hn ν x) ^ 2`. -/
theorem norm_sub_sq_div_six_le_integral_piecewiseLinInterp_sq {n : ℕ} (hn : 2 ≤ n)
    (θ ν : EuclideanSpace ℝ (Fin n)) :
    (1 / (6 * (n : ℝ))) * ‖θ - ν‖ ^ 2 ≤
      ∫ x in Set.Icc (0 : ℝ) 1,
        (piecewiseLinInterp hn θ x - piecewiseLinInterp hn ν x) ^ 2 := by
  set d := θ - ν; set m : ℝ := (n : ℝ) - 1
  have hm : 0 < m := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [m]; linarith
  simp_rw [piecewiseLinInterp_sub hn θ ν]
  let g : ℝ → ℝ := fun x ↦ (piecewiseLinInterp hn d x) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_piecewiseLinInterp_Icc hn d).pow 2
  change (1 / (6 * (n : ℝ))) * ‖d‖ ^ 2 ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let knot : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  have hknot_mem : ∀ k ≤ n - 1, knot k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg k) hm.le, (div_le_one hm).mpr ?_⟩
    have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hint : ∀ k < n - 1, IntervalIntegrable g MeasureTheory.volume (knot k) (knot (k + 1)) :=
    fun k hk ↦ (hg_cont.mono <| Set.uIcc_subset_Icc (hknot_mem k (by omega))
      (hknot_mem (k + 1) (by omega))).intervalIntegrable
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := knot) (n := n - 1) hint
  rw [show knot 0 = 0 by simp [knot], show knot (n - 1) = 1 by
    simp only [knot, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]; exact div_self hm.ne']
    at hadj
  rw [← hadj, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in knot k..knot (k + 1), g x) (n - 1)]
  have hseg : ∀ k : Fin (n - 1),
      (d.ofLp ⟨k.1, by omega⟩ ^ 2 + d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2) / (6 * m) ≤
        ∫ x in knot k.1..knot (k.1 + 1), g x := by
    intro k; set a := d.ofLp ⟨k.1, by omega⟩; set b := d.ofLp ⟨k.1 + 1, by omega⟩
    let p : ℝ → ℝ := fun x ↦ (a + (b - a) * (x * m - (k.1 : ℝ))) ^ 2
    have hcongr : Set.EqOn g p (Set.uIcc (knot k.1) (knot (k.1 + 1))) := by
      rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) hm.le)]
      intro x hx; dsimp only [g, p, knot, m] at hx ⊢; rw [Nat.cast_add, Nat.cast_one] at hx
      rw [piecewiseLinInterp_eq_on_subinterval hn d (by omega) hx.1 hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    let ufn : ℝ → ℝ := fun x ↦ x * m - (k.1 : ℝ)
    let F : ℝ → ℝ := fun x ↦ (1 / m) * (a ^ 2 * ufn x + a * (b - a) * (ufn x * ufn x) +
      (1 / 3) * (b - a) ^ 2 * (ufn x * ufn x * ufn x))
    have hderiv : ∀ x ∈ Set.uIcc (knot k.1) (knot (k.1 + 1)), HasDerivAt F (p x) x := by
      intro x _
      have hu : HasDerivAt ufn m x :=
        ((HasDerivAt.mul_const (hasDerivAt_id x) m).sub
          (hasDerivAt_const x (k.1 : ℝ))).congr_deriv (by ring)
      refine HasDerivAt.const_mul (1 / m) (((HasDerivAt.const_mul (a ^ 2) hu).add
        (HasDerivAt.const_mul (a * (b - a)) (HasDerivAt.mul hu hu))).add
        (HasDerivAt.const_mul ((1 / 3 : ℝ) * (b - a) ^ 2)
          (HasDerivAt.mul (HasDerivAt.mul hu hu) hu))) |>.congr_deriv ?_
      simp only [p, ufn, Pi.mul_apply]; field_simp [hm.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.continuousOn (by dsimp only [p]; fun_prop)).intervalIntegrable)]
    have u0 : ufn (knot k.1) = 0 := by dsimp [ufn, knot]; rw [div_mul_cancel₀ _ hm.ne', sub_self]
    have u1 : ufn (knot (k.1 + 1)) = 1 := by
      dsimp [ufn, knot]; rw [div_mul_cancel₀ _ hm.ne', Nat.cast_add, Nat.cast_one]; ring
    dsimp only [F]; rw [u0, u1]
    have hdiff : (1 / m) * (a ^ 2 * 1 + a * (b - a) * (1 * 1) +
          (1 / 3) * (b - a) ^ 2 * (1 * 1 * 1)) -
        (1 / m) * (a ^ 2 * 0 + a * (b - a) * (0 * 0) +
          (1 / 3) * (b - a) ^ 2 * (0 * 0 * 0)) -
        (a ^ 2 + b ^ 2) / (6 * m) = (a + b) ^ 2 / (6 * m) := by field_simp [hm.ne']; ring
    linarith [div_nonneg (sq_nonneg (a + b)) (by positivity : (0 : ℝ) ≤ 6 * m)]
  refine le_trans ?_ (Finset.sum_le_sum fun k _ ↦ hseg k)
  rw [← Finset.sum_div]
  have hnorm : ‖d‖ ^ 2 ≤
      ∑ k : Fin (n - 1), (d.ofLp ⟨k.1, by omega⟩ ^ 2 + d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2) := by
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
  have hm_le_n : 6 * m ≤ 6 * (n : ℝ) := by dsimp only [m]; linarith
  calc (1 / (6 * (n : ℝ))) * ‖d‖ ^ 2 = ‖d‖ ^ 2 / (6 * (n : ℝ)) := by ring
    _ ≤ ‖d‖ ^ 2 / (6 * m) := div_le_div_of_nonneg_left (sq_nonneg ‖d‖) (by positivity) hm_le_n
    _ ≤ (∑ k : Fin (n - 1),
          (d.ofLp ⟨k.1, by omega⟩ ^ 2 + d.ofLp ⟨k.1 + 1, by omega⟩ ^ 2)) / (6 * m) :=
        div_le_div_of_nonneg_right hnorm (by positivity)

end TruncationAndInterpolation

end Papers.arxiv_1512_04658
