module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Tao, Liqun Zhang, "On The Continuous
   Periodic Weak Solutions Of Boussinesq Equations", arXiv:1511.03448v2 (2015-11-11),
   https://arxiv.org/abs/1511.03448v2. Original paper copyright (c) 2015 Tao Tao, Liqun Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Geometric Lemma, Beltrami Vector Identities, and Lattice Partition of Unity

This module formalizes the geometric ingredients underlying convex integration for the
three-dimensional periodic Boussinesq equations under standard Lean axioms:

1. **Beltrami vectors and projection identity**: complex Beltrami vectors
   `B_k = A + i (k / |k|) × A` and the outer-product identity
   `2 Re(B_k ⊗ B_{-k}) = Id - (k / |k|) ⊗ (k / |k|)`.
2. **Geometric Lemma**: for every `N : ℕ`, constructive existence of `r₀ > 0`, integer radius
   `lamBar > 1`, pairwise disjoint symmetric subsets `Λ_j ⊆ {k ∈ ℤ³ : |k| = lamBar}`, smooth
   positive functions `γ_k^(j)` on `B_{r₀}(Id)`, orthogonal vectors `A_k^j` of norm `1 / √2`,
   and smooth linear functionals `g_k^(j)` realizing simultaneous symmetric-matrix and vector
   decompositions, together with an explicit six-mode realization for `N = 1`.
3. **Lattice partition of unity and 8-coloring**: smooth compactly supported cutoff family
   `{α_l}_{l ∈ ℤ³}` with `∑' l, (α_l v)^2 = 1`, `supp α_l ⊆ B_{19/20}(l)`, uniform derivative
   bounds independent of `l`, and a parity 8-coloring separating all overlapping lattice points.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped Matrix Matrix.Norms.Elementwise ContDiff BigOperators Topology

/-! ### Vector and Matrix Preliminaries -/

/-- Three-dimensional Euclidean space `ℝ³` with the Euclidean `ℓ²` norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Space of real `3 × 3` matrices with the entrywise supremum norm `‖R‖ = max_{i,j} |R i j|`. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Three-dimensional complex vector space `ℂ³`. -/
abbrev CVec3 := Fin 3 → ℂ

/-- Embed an integer lattice vector `k : Fin 3 → ℤ` into `EuclideanSpace ℝ (Fin 3)`. -/
def intVecToReal (k : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

theorem intVecToReal_def (k : Fin 3 → ℤ) :
    intVecToReal k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := by rfl

@[simp] theorem intVecToReal_apply (k : Fin 3 → ℤ) (i : Fin 3) : intVecToReal k i = (k i : ℝ) := by
  rfl
@[simp] theorem intVecToReal_zero : intVecToReal 0 = 0 := by ext i; simp
@[simp] theorem intVecToReal_neg (k : Fin 3 → ℤ) : intVecToReal (-k) = -intVecToReal k := by
  ext i; simp
theorem intVecToReal_add (k l : Fin 3 → ℤ) :
    intVecToReal (k + l) = intVecToReal k + intVecToReal l := by ext i; simp
theorem intVecToReal_sub (k l : Fin 3 → ℤ) :
    intVecToReal (k - l) = intVecToReal k - intVecToReal l := by ext i; simp
theorem intVecToReal_smul (c : ℤ) (k : Fin 3 → ℤ) :
    intVecToReal (c • k) = (c : ℝ) • intVecToReal k := by ext i; simp

theorem intVecToReal_injective : Function.Injective intVecToReal := by
  intro k l h; funext i; exact Int.cast_injective (congrArg (fun v : Vec3 ↦ v i) h)

@[simp] theorem intVecToReal_eq_zero_iff (k : Fin 3 → ℤ) : intVecToReal k = 0 ↔ k = 0 :=
  ⟨fun h ↦ intVecToReal_injective (by simpa using h), fun h ↦ by simp [h]⟩

theorem norm_intVecToReal_sq (k : Fin 3 → ℤ) :
    ‖intVecToReal k‖ ^ 2 = ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem norm_intVecToReal_pos {k : Fin 3 → ℤ} (hk : k ≠ 0) : 0 < ‖intVecToReal k‖ :=
  norm_pos_iff.mpr ((intVecToReal_eq_zero_iff k).not.mpr hk)

theorem norm_intVecToReal_neg (k : Fin 3 → ℤ) : ‖intVecToReal (-k)‖ = ‖intVecToReal k‖ := by
  rw [intVecToReal_neg, norm_neg]

/-- Characterization of the matrix norm on `Mat3` as the maximum absolute entry. -/
theorem norm_mat3_eq_max (R : Mat3) :
    ‖R‖ = Finset.sup' Finset.univ Finset.univ_nonempty (fun p : Fin 3 × Fin 3 ↦ |R p.1 p.2|) := by
  apply le_antisymm
  · rw [Matrix.norm_le_iff]
    · intro i j; rw [Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun p : Fin 3 × Fin 3 ↦ |R p.1 p.2|) (Finset.mem_univ (i, j))
    · exact (abs_nonneg (R 0 0)).trans
        (Finset.le_sup' (f := fun p : Fin 3 × Fin 3 ↦ |R p.1 p.2|) (Finset.mem_univ (0, 0)))
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm R (i := p.1) (j := p.2)

theorem abs_apply_le_norm_mat3 (R : Mat3) (i j : Fin 3) : |R i j| ≤ ‖R‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm R (i := i) (j := j)

theorem norm_mat3_le_iff {r : ℝ} (hr : 0 ≤ r) (R : Mat3) :
    ‖R‖ ≤ r ↔ ∀ i j : Fin 3, |R i j| ≤ r := by
  simpa [Real.norm_eq_abs] using Matrix.norm_le_iff hr (A := R)

theorem norm_mat3_lt_iff {r : ℝ} (hr : 0 < r) (R : Mat3) :
    ‖R‖ < r ↔ ∀ i j : Fin 3, |R i j| < r := by
  simpa [Real.norm_eq_abs] using Matrix.norm_lt_iff hr (A := R)

/-- Real cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def crossVec (u v : Vec3) : Vec3 := WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
theorem crossVec_def (u v : Vec3) :
    crossVec u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by rfl
@[simp] theorem crossVec_apply_zero (u v : Vec3) : crossVec u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl
@[simp] theorem crossVec_apply_one (u v : Vec3) : crossVec u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl
@[simp] theorem crossVec_apply_two (u v : Vec3) : crossVec u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl
@[simp] theorem crossVec_neg_left (u v : Vec3) : crossVec (-u) v = -crossVec u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Real outer product `(u ⊗ v)_{ij} = u_i v_j` of two vectors in `ℝ³`. -/
def outerProd (u v : Vec3) : Mat3 := Matrix.of fun i j ↦ u i * v j
theorem outerProd_def (u v : Vec3) : outerProd u v = Matrix.of fun i j ↦ u i * v j := by rfl
@[simp] theorem outerProd_apply (u v : Vec3) (i j : Fin 3) : outerProd u v i j = u i * v j := by rfl
theorem outerProd_symm (u : Vec3) : (outerProd u u).IsSymm := by ext i j; simp [mul_comm]
@[simp] theorem outerProd_neg_self (u : Vec3) : outerProd (-u) (-u) = outerProd u u := by
  ext i j; simp
theorem outerProd_smul_self (c : ℝ) (u : Vec3) :
    outerProd (c • u) (c • u) = c ^ 2 • outerProd u u := by ext i j; simp; ring

/-- Complex outer product `(u ⊗ v)_{ij} = u_i v_j` of two vectors in `ℂ³`. -/
def complexOuterProd (u v : CVec3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ u i * v j
theorem complexOuterProd_def (u v : CVec3) :
    complexOuterProd u v = Matrix.of fun i j ↦ u i * v j := by rfl
@[simp] theorem complexOuterProd_apply (u v : CVec3) (i j : Fin 3) :
    complexOuterProd u v i j = u i * v j := by rfl

/-- Rank-one orthogonal projection `(k / |k|) ⊗ (k / |k|)` along an integer vector `k`. -/
def unitRankOne (k : Fin 3 → ℤ) : Mat3 :=
  outerProd (‖intVecToReal k‖⁻¹ • intVecToReal k) (‖intVecToReal k‖⁻¹ • intVecToReal k)
theorem unitRankOne_def (k : Fin 3 → ℤ) :
    unitRankOne k = outerProd (‖intVecToReal k‖⁻¹ • intVecToReal k)
      (‖intVecToReal k‖⁻¹ • intVecToReal k) := by rfl
@[simp] theorem unitRankOne_apply (k : Fin 3 → ℤ) (i j : Fin 3) :
    unitRankOne k i j =
      (‖intVecToReal k‖⁻¹ * (k i : ℝ)) * (‖intVecToReal k‖⁻¹ * (k j : ℝ)) := by rfl
theorem unitRankOne_symm (k : Fin 3 → ℤ) : (unitRankOne k).IsSymm := outerProd_symm _
@[simp] theorem unitRankOne_neg (k : Fin 3 → ℤ) : unitRankOne (-k) = unitRankOne k := by
  ext i j; simp
theorem unitRankOne_smul_pos {c : ℤ} (hc : 0 < c) (k : Fin 3 → ℤ) :
    unitRankOne (c • k) = unitRankOne k := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  ext i j
  simp only [unitRankOne_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, intVecToReal_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hcR]
  field_simp [hcR.ne']

/-- Rank-two orthogonal projection `Id - (k / |k|) ⊗ (k / |k|)` onto `k^⊥`. -/
def projOrtho (k : Fin 3 → ℤ) : Mat3 := 1 - unitRankOne k
theorem projOrtho_def (k : Fin 3 → ℤ) : projOrtho k = 1 - unitRankOne k := by rfl
@[simp] theorem projOrtho_apply (k : Fin 3 → ℤ) (i j : Fin 3) :
    projOrtho k i j = (1 : Mat3) i j -
      (‖intVecToReal k‖⁻¹ * (k i : ℝ)) * (‖intVecToReal k‖⁻¹ * (k j : ℝ)) := by rfl
theorem projOrtho_symm (k : Fin 3 → ℤ) : (projOrtho k).IsSymm := by
  rw [projOrtho_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    (unitRankOne_symm k).eq]
@[simp] theorem projOrtho_neg (k : Fin 3 → ℤ) : projOrtho (-k) = projOrtho k := by
  rw [projOrtho_def, projOrtho_def, unitRankOne_neg]
theorem projOrtho_smul_pos {c : ℤ} (hc : 0 < c) (k : Fin 3 → ℤ) :
    projOrtho (c • k) = projOrtho k := by
  rw [projOrtho_def, projOrtho_def, unitRankOne_smul_pos hc]

/-- For every nonzero `k ∈ ℤ³`, `projOrtho k` has trace `2`. -/
theorem trace_projOrtho {k : Fin 3 → ℤ} (hk : k ≠ 0) : (projOrtho k).trace = 2 := by
  have hnorm : ‖intVecToReal k‖ ≠ 0 := (norm_intVecToReal_pos hk).ne'
  rw [projOrtho_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr : (unitRankOne k).trace = 1 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, unitRankOne_apply]
    have hsum :
        ∑ i : Fin 3, (‖intVecToReal k‖⁻¹ * (k i : ℝ)) * (‖intVecToReal k‖⁻¹ * (k i : ℝ)) =
          (‖intVecToReal k‖ ^ 2)⁻¹ * ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, ← norm_intVecToReal_sq k, inv_mul_cancel₀ (pow_ne_zero 2 hnorm)]
  rw [htr]; norm_num

/-! ### Complex Beltrami Vectors and Real Outer-Product Identity -/

/-- Complex Beltrami vector `B_k = A + i (k / |k|) × A` for `k ∈ ℤ³` and `A ∈ ℝ³`. -/
def beltramiVec (k : Fin 3 → ℤ) (A : Vec3) : CVec3 :=
  fun j ↦ (A j : ℂ) + Complex.I * (crossVec (‖intVecToReal k‖⁻¹ • intVecToReal k) A j : ℂ)
theorem beltramiVec_def (k : Fin 3 → ℤ) (A : Vec3) : beltramiVec k A = fun j ↦
    (A j : ℂ) + Complex.I * (crossVec (‖intVecToReal k‖⁻¹ • intVecToReal k) A j : ℂ) := by rfl
@[simp] theorem beltramiVec_apply (k : Fin 3 → ℤ) (A : Vec3) (j : Fin 3) : beltramiVec k A j =
    (A j : ℂ) + Complex.I * (crossVec (‖intVecToReal k‖⁻¹ • intVecToReal k) A j : ℂ) := by rfl

/-- Negating the wave vector conjugates the Beltrami vector: `B_{-k} = star B_k`. -/
theorem beltramiVec_neg (k : Fin 3 → ℤ) (A : Vec3) :
    beltramiVec (-k) A = star (beltramiVec k A) := by
  funext j
  simp only [beltramiVec_apply, Pi.star_apply, Complex.star_def, intVecToReal_neg, norm_neg,
    smul_neg, crossVec_neg_left, PiLp.neg_apply, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma inner_intVecToReal_eq_zero_iff {k : Fin 3 → ℤ} {A : Vec3}
    (horth : inner ℝ (intVecToReal k) A = 0) :
    (k 0 : ℝ) * A 0 + (k 1 : ℝ) * A 1 + (k 2 : ℝ) * A 2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three] at horth
  simp only [RCLike.inner_apply, conj_trivial, intVecToReal_apply] at horth
  linarith

private lemma unit_intVec_sq_sum {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    let u : Vec3 := ‖intVecToReal k‖⁻¹ • intVecToReal k
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have hk0 : ‖intVecToReal k‖ ≠ 0 := (norm_intVecToReal_pos hk).ne'
  have hsq := (norm_intVecToReal_sq k).symm
  rw [Fin.sum_univ_three] at hsq
  simp only [PiLp.smul_apply, smul_eq_mul, intVecToReal_apply]
  field_simp [hk0]
  linarith

private lemma unit_intVec_orth {k : Fin 3 → ℤ} {A : Vec3}
    (horth : inner ℝ (intVecToReal k) A = 0) :
    let u : Vec3 := ‖intVecToReal k‖⁻¹ • intVecToReal k
    u 0 * A 0 + u 1 * A 1 + u 2 * A 2 = 0 := by
  have hdot := inner_intVecToReal_eq_zero_iff horth
  simp only [PiLp.smul_apply, smul_eq_mul, intVecToReal_apply]
  have : ‖intVecToReal k‖⁻¹ * (k 0 : ℝ) * A 0 + ‖intVecToReal k‖⁻¹ * (k 1 : ℝ) * A 1 +
      ‖intVecToReal k‖⁻¹ * (k 2 : ℝ) * A 2 =
      ‖intVecToReal k‖⁻¹ * ((k 0 : ℝ) * A 0 + (k 1 : ℝ) * A 1 + (k 2 : ℝ) * A 2) := by ring
  rw [this, hdot, mul_zero]

/-- Orthogonality of `B_k` to `k`: if `k · A = 0`, then `k · B_k = 0`. -/
theorem dot_beltramiVec_eq_zero {k : Fin 3 → ℤ} {A : Vec3}
    (horth : inner ℝ (intVecToReal k) A = 0) :
    (fun j ↦ (k j : ℂ)) ⬝ᵥ beltramiVec k A = 0 := by
  have hdot := inner_intVecToReal_eq_zero_iff horth
  apply Complex.ext
  · simp [dotProduct, Fin.sum_univ_three]; linarith
  · simp [dotProduct, Fin.sum_univ_three]; ring

/-- Curl eigenvector identity for Beltrami vectors: if `k ≠ 0` and `k · A = 0`, then
`i (k × B_k) = |k| B_k`. -/
theorem cross_beltramiVec {k : Fin 3 → ℤ} {A : Vec3}
    (hk : k ≠ 0) (horth : inner ℝ (intVecToReal k) A = 0) :
    Complex.I • ((fun j ↦ (k j : ℂ)) ⨯₃ beltramiVec k A) =
      (‖intVecToReal k‖ : ℂ) • beltramiVec k A := by
  have hnorm : ‖intVecToReal k‖ ≠ 0 := (norm_intVecToReal_pos hk).ne'
  have hsq : (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 = ‖intVecToReal k‖ ^ 2 := by
    have h := (norm_intVecToReal_sq k).symm; rw [Fin.sum_univ_three] at h; exact h
  have hdot := inner_intVecToReal_eq_zero_iff horth
  funext j
  fin_cases j
  · apply Complex.ext
    · simp [cross_apply]; field_simp [hnorm]; linear_combination A 0 * hsq - (k 0 : ℝ) * hdot
    · simp [cross_apply]; field_simp [hnorm]
  · apply Complex.ext
    · simp [cross_apply]; field_simp [hnorm]; linear_combination A 1 * hsq - (k 1 : ℝ) * hdot
    · simp [cross_apply]; field_simp [hnorm]
  · apply Complex.ext
    · simp [cross_apply]; field_simp [hnorm]; linear_combination A 2 * hsq - (k 2 : ℝ) * hdot
    · simp [cross_apply]; field_simp [hnorm]

/-- Real outer-product identity for Beltrami vectors: for any nonzero `k ∈ ℤ³` and `A ∈ ℝ³`
orthogonal to `k` with `‖A‖ = 1 / √2`,
`2 Re(B_k ⊗ B_{-k}) = Id - (k / |k|) ⊗ (k / |k|)`. -/
theorem beltrami_outer_real_part {k : Fin 3 → ℤ} {A : Vec3}
    (hk : k ≠ 0) (horth : inner ℝ (intVecToReal k) A = 0)
    (hnorm : ‖A‖ = (Real.sqrt 2)⁻¹) :
    (2 : ℝ) • (complexOuterProd (beltramiVec k A) (beltramiVec (-k) A)).map Complex.re =
      projOrtho k := by
  set u : Vec3 := ‖intVecToReal k‖⁻¹ • intVecToReal k
  set a : Vec3 := Real.sqrt 2 • A
  set b : Vec3 := crossVec u a
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := unit_intVec_sq_sum hk
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have hAsq : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 1 / 2 := by
      have h := EuclideanSpace.norm_sq_eq A
      rw [Fin.sum_univ_three, hnorm, inv_pow, hs2] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    simp only [a, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hAsq, hs2]
  have hua : u 0 * a 0 + u 1 * a 1 + u 2 * a 2 = 0 := by
    have h0 := unit_intVec_orth horth
    simp only [a, PiLp.smul_apply, smul_eq_mul]
    have : u 0 * (Real.sqrt 2 * A 0) + u 1 * (Real.sqrt 2 * A 1) + u 2 * (Real.sqrt 2 * A 2) =
        Real.sqrt 2 * (u 0 * A 0 + u 1 * A 1 + u 2 * A 2) := by ring
    rw [this, h0, mul_zero]
  set P : Mat3 := Matrix.of ![WithLp.ofLp u, WithLp.ofLp a, WithLp.ofLp b]
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq,
        not_false_eq_true, crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two, P, b]
    · linear_combination hu_sq
    · exact hua
    · ring
    · linear_combination hua
    · linear_combination ha_sq
    · ring
    · ring
    · ring
    · linear_combination (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * hu_sq + ha_sq -
        (u 0 * a 0 + u 1 * a 1 + u 2 * a 2) * hua
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hPPt
  ext i j
  have hij := congrArg (fun M : Mat3 ↦ M i j) hPtP
  simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
  have hb_eq : ∀ r : Fin 3, b r = Real.sqrt 2 * crossVec u A r := fun r ↦ by
    fin_cases r <;> simp [b, a] <;> ring
  have hscale :
      2 * (A i * A j + crossVec u A i * crossVec u A j) = a i * a j + b i * b j := by
    rw [hb_eq i, hb_eq j]
    simp only [a, PiLp.smul_apply, smul_eq_mul]
    have h1 : Real.sqrt 2 * A i * (Real.sqrt 2 * A j) +
        Real.sqrt 2 * crossVec u A i * (Real.sqrt 2 * crossVec u A j) =
        Real.sqrt 2 ^ 2 * (A i * A j + crossVec u A i * crossVec u A j) := by ring
    rw [h1, hs2]
  simp only [Matrix.smul_apply, Matrix.map_apply, complexOuterProd_apply, beltramiVec_neg,
    beltramiVec_apply, Pi.star_apply, Complex.star_def, smul_eq_mul, projOrtho_apply,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul, mul_neg, sub_neg_eq_add]
  have hu_ij : ‖intVecToReal k‖⁻¹ * (k i : ℝ) * (‖intVecToReal k‖⁻¹ * (k j : ℝ)) = u i * u j := rfl
  rw [hu_ij]
  linarith [hscale, hij]

/-- The complex dot product of a Beltrami vector with itself vanishes when `k ≠ 0` and `k · A = 0`.
-/
theorem dot_beltramiVec_self {k : Fin 3 → ℤ} {A : Vec3}
    (hk : k ≠ 0) (horth : inner ℝ (intVecToReal k) A = 0) :
    beltramiVec k A ⬝ᵥ beltramiVec k A = 0 := by
  set u : Vec3 := ‖intVecToReal k‖⁻¹ • intVecToReal k
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := unit_intVec_sq_sum hk
  have huA : u 0 * A 0 + u 1 * A 1 + u 2 * A 2 = 0 := unit_intVec_orth horth
  apply Complex.ext
  · simp only [dotProduct, Fin.sum_univ_three, beltramiVec_apply, Complex.add_re, Complex.mul_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero]
    change (A 0 * A 0 - crossVec u A 0 * crossVec u A 0) +
      (A 1 * A 1 - crossVec u A 1 * crossVec u A 1) +
      (A 2 * A 2 - crossVec u A 2 * crossVec u A 2) = 0
    simp only [crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
    linear_combination -(A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) * hu_sq +
      (u 0 * A 0 + u 1 * A 1 + u 2 * A 2) * huA
  · simp only [dotProduct, Fin.sum_univ_three, beltramiVec_apply, Complex.add_im, Complex.mul_im,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_im, mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero]
    change (A 0 * crossVec u A 0 + crossVec u A 0 * A 0) +
      (A 1 * crossVec u A 1 + crossVec u A 1 * A 1) +
      (A 2 * crossVec u A 2 + crossVec u A 2 * A 2) = 0
    simp only [crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
    ring

/-- The trace of `B_k ⊗ B_k` vanishes whenever `k ≠ 0` and `k · A = 0`. -/
theorem trace_beltrami_outer_self {k : Fin 3 → ℤ} {A : Vec3}
    (hk : k ≠ 0) (horth : inner ℝ (intVecToReal k) A = 0) :
    (complexOuterProd (beltramiVec k A) (beltramiVec k A)).trace = 0 := by
  simpa [Matrix.trace, Matrix.diag_apply, dotProduct] using dot_beltramiVec_self hk horth

/-- Sum of squared complex moduli of the Beltrami vector entries equals `2 ‖A‖²`. -/
theorem normSq_beltramiVec {k : Fin 3 → ℤ} {A : Vec3}
    (hk : k ≠ 0) (horth : inner ℝ (intVecToReal k) A = 0) :
    ∑ j : Fin 3, Complex.normSq (beltramiVec k A j) = 2 * ‖A‖ ^ 2 := by
  set u : Vec3 := ‖intVecToReal k‖⁻¹ • intVecToReal k
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := unit_intVec_sq_sum hk
  have huA : u 0 * A 0 + u 1 * A 1 + u 2 * A 2 = 0 := unit_intVec_orth horth
  have hAnorm : ‖A‖ ^ 2 = A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
  rw [hAnorm, Fin.sum_univ_three]
  simp only [Complex.normSq_apply, beltramiVec_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero]
  change (A 0 * A 0 + crossVec u A 0 * crossVec u A 0) +
    (A 1 * A 1 + crossVec u A 1 * crossVec u A 1) +
    (A 2 * A 2 + crossVec u A 2 * crossVec u A 2) = 2 * (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2)
  simp only [crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
  linear_combination (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) * hu_sq -
    (u 0 * A 0 + u 1 * A 1 + u 2 * A 2) * huA

/-! ### Explicit Six-Mode Geometric Frame and Concrete `N = 1` Construction -/

/-- Integer frequency radius `λ₀ = 5` for the concrete six-mode geometric frame. -/
def geomLambda : ℕ := 5
theorem geomLambda_def : geomLambda = 5 := by rfl

/-- Open-ball radius `r₀ = 1/16` around `Id` for the concrete six-mode geometric frame. -/
def geomRadius : ℝ := 1 / 16
theorem geomRadius_def : geomRadius = 1 / 16 := by rfl
theorem geomRadius_pos : 0 < geomRadius := by rw [geomRadius_def]; norm_num

/-- Six explicit integer wave vectors of Euclidean norm `5`:
`(0,3,4)`, `(4,0,3)`, `(3,4,0)`, `(0,3,-4)`, `(-4,0,3)`, `(3,-4,0)`. -/
def geomK : Fin 6 → (Fin 3 → ℤ) :=
  ![![0, 3, 4], ![4, 0, 3], ![3, 4, 0], ![0, 3, -4], ![-4, 0, 3], ![3, -4, 0]]
theorem geomK_def :
    geomK = ![![0, 3, 4], ![4, 0, 3], ![3, 4, 0], ![0, 3, -4], ![-4, 0, 3], ![3, -4, 0]] := by rfl

theorem geomK_norm (i : Fin 6) : ‖intVecToReal (geomK i)‖ = 5 := by
  have hsq : ‖intVecToReal (geomK i)‖ ^ 2 = (5 : ℝ) ^ 2 := by
    rw [norm_intVecToReal_sq, Fin.sum_univ_three]; fin_cases i <;> norm_num [geomK]
  nlinarith [norm_nonneg (intVecToReal (geomK i))]

theorem geomK_ne_zero (i : Fin 6) : geomK i ≠ 0 := by
  intro h; have hn := geomK_norm i; rw [h, intVecToReal_zero, norm_zero] at hn; norm_num at hn

theorem geomK_injective : Function.Injective geomK := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem geomK_ne_neg (i j : Fin 6) : geomK i ≠ -geomK j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Auxiliary orthogonal amplitude vectors `A_i ∈ ℝ³` of norm `1 / √2` with
`A_0 = A_3 = (1/√2) e_0`, `A_1 = A_4 = (1/√2) e_1`, `A_2 = A_5 = (1/√2) e_2`. -/
def geomA (i : Fin 6) : Vec3 :=
  (Real.sqrt 2)⁻¹ • EuclideanSpace.single ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ 1
theorem geomA_eq_single (i : Fin 6) :
    geomA i = (Real.sqrt 2)⁻¹ • EuclideanSpace.single ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ 1 := by
  rfl

theorem geomA_norm (i : Fin 6) : ‖geomA i‖ = (Real.sqrt 2)⁻¹ := by
  rw [geomA_eq_single, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  simp

theorem geomA_orth (i : Fin 6) : inner ℝ (intVecToReal (geomK i)) (geomA i) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases i <;> simp [geomK, geomA]

/-- Complex Beltrami vectors associated to the six base modes `(geomK i, geomA i)`. -/
def geomB (i : Fin 6) : CVec3 := beltramiVec (geomK i) (geomA i)
theorem geomB_def (i : Fin 6) : geomB i = beltramiVec (geomK i) (geomA i) := by rfl
@[simp] theorem geomB_apply (i : Fin 6) (j : Fin 3) :
    geomB i j = beltramiVec (geomK i) (geomA i) j := by rfl

theorem geomB_outer_real_part (i : Fin 6) :
    (2 : ℝ) • (complexOuterProd (geomB i) (beltramiVec (-geomK i) (geomA i))).map Complex.re =
      projOrtho (geomK i) :=
  beltrami_outer_real_part (geomK_ne_zero i) (geomA_orth i) (geomA_norm i)

theorem geomB_cross (i : Fin 6) :
    Complex.I • ((fun j ↦ (geomK i j : ℂ)) ⨯₃ geomB i) = (5 : ℂ) • geomB i := by
  simpa [geomB_def, geomK_norm i] using cross_beltramiVec (geomK_ne_zero i) (geomA_orth i)

private def baseCoeff (m : Fin 6) (R : Mat3) : ℝ :=
  match m with
  | ⟨0, _⟩ => (481 * R 0 0 + 31 * R 1 1 - 319 * R 2 2) / 772 - (25 / 48) * (R 1 2 + R 2 1)
  | ⟨1, _⟩ => (-319 * R 0 0 + 481 * R 1 1 + 31 * R 2 2) / 772 - (25 / 48) * (R 0 2 + R 2 0)
  | ⟨2, _⟩ => (31 * R 0 0 - 319 * R 1 1 + 481 * R 2 2) / 772 - (25 / 48) * (R 0 1 + R 1 0)
  | ⟨3, _⟩ => (481 * R 0 0 + 31 * R 1 1 - 319 * R 2 2) / 772 + (25 / 48) * (R 1 2 + R 2 1)
  | ⟨4, _⟩ => (-319 * R 0 0 + 481 * R 1 1 + 31 * R 2 2) / 772 + (25 / 48) * (R 0 2 + R 2 0)
  | ⟨5, _⟩ => (31 * R 0 0 - 319 * R 1 1 + 481 * R 2 2) / 772 + (25 / 48) * (R 0 1 + R 1 0)

private def baseCoeffLin (m : Fin 6) : Mat3 →ₗ[ℝ] ℝ where
  toFun := baseCoeff m
  map_add' R S := by fin_cases m <;> simp [baseCoeff] <;> ring
  map_smul' c R := by fin_cases m <;> simp [baseCoeff] <;> ring

private lemma baseCoeff_one (m : Fin 6) : baseCoeff m 1 = 1 / 4 := by
  fin_cases m <;> norm_num [baseCoeff]

private lemma contDiff_baseCoeff (m : Fin 6) : ContDiff ℝ ∞ (baseCoeff m) :=
  (LinearMap.toContinuousLinearMap (baseCoeffLin m)).contDiff

private lemma abs_baseCoeff_le (m : Fin 6) (A : Mat3) : |baseCoeff m A| ≤ 3 * ‖A‖ := by
  have h := fun i j ↦ abs_le.mp (abs_apply_le_norm_mat3 A i j)
  fin_cases m <;>
    · simp only [baseCoeff]; rw [abs_le]
      constructor <;> linarith [h 0 0, h 1 1, h 2 2, h 0 1, h 1 0, h 0 2, h 2 0, h 1 2, h 2 1]

private lemma baseCoeff_bounds_of_norm_lt {R : Mat3} (hR : ‖R - 1‖ < 1 / 16) (m : Fin 6) :
    1 / 16 < baseCoeff m R ∧ baseCoeff m R < 7 / 16 := by
  have hdiff : |baseCoeff m R - 1 / 4| ≤ 3 * ‖R - 1‖ := by
    rw [← baseCoeff_one m, show baseCoeff m R - baseCoeff m 1 = baseCoeff m (R - 1) from
      (map_sub (baseCoeffLin m) R 1).symm]
    exact abs_baseCoeff_le m (R - 1)
  have habs := abs_le.mp hdiff; constructor <;> linarith

private lemma sum_baseCoeff_projOrtho {R : Mat3} (hsym : R.IsSymm) :
    ∑ m : Fin 6, baseCoeff m R • projOrtho (geomK m) = R := by
  have h10 : R 1 0 = R 0 1 := (congrArg (fun M : Mat3 ↦ M 1 0) hsym.eq).symm
  have h20 : R 2 0 = R 0 2 := (congrArg (fun M : Mat3 ↦ M 2 0) hsym.eq).symm
  have h21 : R 2 1 = R 1 2 := (congrArg (fun M : Mat3 ↦ M 2 1) hsym.eq).symm
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_six]
  simp only [Matrix.smul_apply, smul_eq_mul, projOrtho_apply, geomK_norm]
  fin_cases i <;> fin_cases j <;> (simp [geomK, baseCoeff]; linarith [h10, h20, h21])

/-- Smooth positive amplitude functions `γ_i` on `B_{1/16}(Id)` for the six-mode frame. -/
def geomGamma (i : Fin 6) (R : Mat3) : ℝ := Real.sqrt (baseCoeff i R)

theorem geomGamma_pos (i : Fin 6) {R : Mat3} (hR : R ∈ Metric.ball (1 : Mat3) geomRadius) :
    0 < geomGamma i R := by
  rw [Metric.mem_ball, dist_eq_norm, geomRadius_def] at hR
  exact Real.sqrt_pos.mpr (by linarith [(baseCoeff_bounds_of_norm_lt hR i).1])

theorem geomGamma_bounds_ball (i : Fin 6) {R : Mat3}
    (hR : R ∈ Metric.ball (1 : Mat3) geomRadius) :
    1 / 4 ≤ geomGamma i R ∧ geomGamma i R ≤ 1 := by
  rw [Metric.mem_ball, dist_eq_norm, geomRadius_def] at hR
  have hb := baseCoeff_bounds_of_norm_lt hR i; rw [geomGamma]
  refine ⟨?_, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hb.2])⟩
  rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hb.1.le

/-- Uniform positive lower and upper bounds for `geomGamma` on `‖R - 1‖ ≤ geomRadius / 2`. -/
theorem geomGamma_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (i : Fin 6) (R : Mat3), R.IsSymm → ‖R - 1‖ ≤ geomRadius / 2 →
        c₁ ≤ geomGamma i R ∧ geomGamma i R ≤ c₂ := by
  refine ⟨1 / 4, 1, by norm_num, by norm_num, fun i R _ hR ↦ geomGamma_bounds_ball i ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]; linarith [geomRadius_pos]

theorem geomGamma_contDiffOn (i : Fin 6) :
    ContDiffOn ℝ ∞ (geomGamma i) (Metric.ball (1 : Mat3) geomRadius) := by
  refine (contDiff_baseCoeff i).contDiffOn.sqrt fun R hR ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, geomRadius_def] at hR
  linarith [(baseCoeff_bounds_of_norm_lt hR i).1]

/-- Symmetric-matrix decomposition for the concrete six-mode geometric frame. -/
theorem geomGamma_decomp {R : Mat3} (hR : R ∈ Metric.ball (1 : Mat3) geomRadius) (hsym : R.IsSymm) :
    R = ∑ i : Fin 6, (geomGamma i R) ^ 2 • projOrtho (geomK i) := by
  rw [Metric.mem_ball, dist_eq_norm, geomRadius_def] at hR
  have hsq : ∀ i : Fin 6, (geomGamma i R) ^ 2 = baseCoeff i R := fun i ↦
    Real.sq_sqrt (by linarith [(baseCoeff_bounds_of_norm_lt hR i).1])
  simp_rw [hsq]; exact (sum_baseCoeff_projOrtho hsym).symm

/-- Linear coordinate functionals `g_i : Vec3 →L[ℝ] ℝ` with `g_0(f) = √2 f_0`, `g_1(f) = √2 f_1`,
`g_2(f) = √2 f_2`, and `g_i = 0` for `i ≥ 3`. -/
def geomG (i : Fin 6) : Vec3 →L[ℝ] ℝ :=
  match i with
  | ⟨0, _⟩ => Real.sqrt 2 • EuclideanSpace.proj 0
  | ⟨1, _⟩ => Real.sqrt 2 • EuclideanSpace.proj 1
  | ⟨2, _⟩ => Real.sqrt 2 • EuclideanSpace.proj 2
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 0

@[simp] theorem geomG_apply_zero (f : Vec3) : geomG 0 f = Real.sqrt 2 * f 0 := by rfl
@[simp] theorem geomG_apply_one (f : Vec3) : geomG 1 f = Real.sqrt 2 * f 1 := by rfl
@[simp] theorem geomG_apply_two (f : Vec3) : geomG 2 f = Real.sqrt 2 * f 2 := by rfl

theorem geomG_eq_zero_of_three_le {i : Fin 6} (hi : 3 ≤ (i : ℕ)) : geomG i = 0 := by
  match i, hi with
  | ⟨0, _⟩, h | ⟨1, _⟩, h | ⟨2, _⟩, h => simp at h
  | ⟨3, _⟩, _ | ⟨4, _⟩, _ | ⟨5, _⟩, _ => rfl

/-- Three-term vector decomposition `f = ∑ i : Fin 3, geomG i f • geomA i`. -/
theorem geomG_decomp_three (f : Vec3) :
    f = ∑ i : Fin 3, geomG (Fin.castLE (by decide : 3 ≤ 6) i) f •
      geomA (Fin.castLE (by decide : 3 ≤ 6) i) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext j; rw [Fin.sum_univ_three]
  fin_cases j <;> (simp [Fin.castLE, geomG, geomA]; field_simp [hs2])

/-- Six-term vector decomposition `f = ∑ i : Fin 6, geomG i f • geomA i`. -/
theorem geomG_decomp_six (f : Vec3) : f = ∑ i : Fin 6, geomG i f • geomA i := by
  rw [Fin.sum_univ_six, geomG_eq_zero_of_three_le (i := 3) (by decide),
    geomG_eq_zero_of_three_le (i := 4) (by decide), geomG_eq_zero_of_three_le (i := 5) (by decide)]
  simp only [zero_apply, zero_smul, add_zero]
  simpa [Fin.sum_univ_three] using geomG_decomp_three f

/-- Bundled geometric frame of `L` integer wave-vector pairs realizing simultaneous symmetric-matrix
and vector decompositions. -/
structure GeometricFrame (L : ℕ) where
  /-- Common integer radius of all wave vectors. -/
  lam0 : ℕ
  /-- Radius of the open ball around `Id` where amplitudes are smooth and positive. -/
  r0 : ℝ
  /-- Wave vectors `k_i ∈ ℤ³` of Euclidean norm `lam0`. -/
  kVec : Fin L → (Fin 3 → ℤ)
  /-- Orthogonal amplitude vectors `A_i ∈ ℝ³` of norm `1 / √2`. -/
  aVec : Fin L → Vec3
  /-- Smooth positive matrix-decomposition amplitudes `γ_i` on `B_{r0}(Id)`. -/
  gamma : Fin L → Mat3 → ℝ
  /-- Linear vector-decomposition functionals `g_i : ℝ³ →L[ℝ] ℝ`. -/
  gLin : Fin L → (Vec3 →L[ℝ] ℝ)
  /-- Strict lower bound `1 < lam0`. -/
  one_lt_lam0 : 1 < lam0
  /-- Positivity of `r0`. -/
  r0_pos : 0 < r0
  /-- Every wave vector lies on the sphere of radius `lam0`. -/
  norm_kVec : ∀ i, ‖intVecToReal (kVec i)‖ = (lam0 : ℝ)
  /-- Distinct indices yield distinct wave vectors. -/
  kVec_injective : Function.Injective kVec
  /-- No wave vector equals the negation of another wave vector. -/
  kVec_ne_neg : ∀ i j, kVec i ≠ -kVec j
  /-- Every amplitude vector has norm `1 / √2`. -/
  norm_aVec : ∀ i, ‖aVec i‖ = (Real.sqrt 2)⁻¹
  /-- Every amplitude vector is orthogonal to its wave vector. -/
  orth_aVec : ∀ i, inner ℝ (intVecToReal (kVec i)) (aVec i) = 0
  /-- Smoothness of `gamma i` on `B_{r0}(Id)`. -/
  contDiffOn_gamma : ∀ i, ContDiffOn ℝ ∞ (gamma i) (Metric.ball (1 : Mat3) r0)
  /-- Positivity of `gamma i` on `B_{r0}(Id)`. -/
  pos_gamma : ∀ i, ∀ R ∈ Metric.ball (1 : Mat3) r0, 0 < gamma i R
  /-- Symmetric-matrix decomposition on `B_{r0}(Id)`. -/
  matrix_decomp : ∀ R ∈ Metric.ball (1 : Mat3) r0, R.IsSymm →
    R = ∑ i : Fin L, (gamma i R) ^ 2 • projOrtho (kVec i)
  /-- Vector decomposition on `ℝ³`. -/
  vec_decomp : ∀ f : Vec3, f = ∑ i : Fin L, gLin i f • aVec i

/-- Concrete six-mode geometric frame with `lam0 = 5`, `r0 = 1/16`, and `gLin i = 0` for
`i ≥ 3`. -/
def geomDataOne : GeometricFrame 6 where
  lam0 := geomLambda; r0 := geomRadius; kVec := geomK; aVec := geomA
  gamma := geomGamma; gLin := geomG
  one_lt_lam0 := by decide
  r0_pos := geomRadius_pos
  norm_kVec := fun i ↦ by simpa [geomLambda_def] using geomK_norm i
  kVec_injective := geomK_injective
  kVec_ne_neg := geomK_ne_neg
  norm_aVec := geomA_norm
  orth_aVec := geomA_orth
  contDiffOn_gamma := geomGamma_contDiffOn
  pos_gamma := fun i R hR ↦ geomGamma_pos i hR
  matrix_decomp := fun R hR hsym ↦ geomGamma_decomp hR hsym
  vec_decomp := geomG_decomp_six

@[simp] theorem geomDataOne_lam0 : geomDataOne.lam0 = geomLambda := by rfl
@[simp] theorem geomDataOne_r0 : geomDataOne.r0 = geomRadius := by rfl
@[simp] theorem geomDataOne_kVec (i : Fin 6) : geomDataOne.kVec i = geomK i := by rfl
@[simp] theorem geomDataOne_aVec (i : Fin 6) : geomDataOne.aVec i = geomA i := by rfl
@[simp] theorem geomDataOne_gamma (i : Fin 6) (R : Mat3) :
    geomDataOne.gamma i R = geomGamma i R := by rfl
@[simp] theorem geomDataOne_gLin (i : Fin 6) : geomDataOne.gLin i = geomG i := by rfl

/-! ### General Geometric Lemma for Arbitrary `N : ℕ` -/

private def rotZ (t : ℕ) : Mat3 :=
  let d : ℝ := (t : ℝ) ^ 2 + 1
  !![((t : ℝ) ^ 2 - 1) / d, -(2 * (t : ℝ)) / d, 0;
     (2 * (t : ℝ)) / d, ((t : ℝ) ^ 2 - 1) / d, 0;
     0, 0, 1]

private def rotZInt (t : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(t : ℤ) ^ 2 - 1, -(2 * (t : ℤ)), 0;
     2 * (t : ℤ), (t : ℤ) ^ 2 - 1, 0;
     0, 0, (t : ℤ) ^ 2 + 1]

private lemma rotZ_denom_pos (t : ℕ) : (0 : ℝ) < (t : ℝ) ^ 2 + 1 := by positivity

private lemma rotZ_transpose_mul (t : ℕ) : (rotZ t)ᵀ * rotZ t = 1 := by
  have hd : (t : ℝ) ^ 2 + 1 ≠ 0 := (rotZ_denom_pos t).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    · field_simp [hd]; ring

private lemma rotZ_mul_transpose (t : ℕ) : rotZ t * (rotZ t)ᵀ = 1 :=
  mul_eq_one_comm.mp (rotZ_transpose_mul t)

private lemma abs_rotZ_le_one (t : ℕ) (i j : Fin 3) : |rotZ t i j| ≤ 1 := by
  have hd : (0 : ℝ) < (t : ℝ) ^ 2 + 1 := rotZ_denom_pos t
  have h1 : |((t : ℝ) ^ 2 - 1) / ((t : ℝ) ^ 2 + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]; constructor <;> nlinarith
  have h2 : |2 * (t : ℝ) / ((t : ℝ) ^ 2 + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
    constructor <;> nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have h3 : |-(2 * (t : ℝ)) / ((t : ℝ) ^ 2 + 1)| ≤ 1 := by rw [neg_div, abs_neg]; exact h2
  fin_cases i <;> fin_cases j <;> simp [rotZ, h1, h2, h3]

private lemma norm_rotZ_conj_sub_one (t : ℕ) (R : Mat3) :
    ‖(rotZ t)ᵀ * R * rotZ t - 1‖ ≤ 9 * ‖R - 1‖ := by
  have hconj : (rotZ t)ᵀ * R * rotZ t - 1 = (rotZ t)ᵀ * (R - 1) * rotZ t := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, rotZ_transpose_mul]
  rw [hconj, norm_mat3_le_iff (by positivity)]
  intro i j; rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b : Fin 3, |((rotZ t)ᵀ * (R - 1)) i b * rotZ t b j|
      ≤ ∑ b : Fin 3, ∑ a : Fin 3, ‖R - 1‖ := Finset.sum_le_sum fun b _ ↦ by
        rw [abs_mul, Matrix.mul_apply]
        calc |∑ a : Fin 3, (rotZ t)ᵀ i a * (R - 1) a b| * |rotZ t b j|
            ≤ (∑ a : Fin 3, |rotZ t a i| * |(R - 1) a b|) * 1 := by
              gcongr
              · simpa only [abs_mul, Matrix.transpose_apply] using
                  Finset.abs_sum_le_sum_abs (fun a : Fin 3 ↦ (rotZ t)ᵀ i a * (R - 1) a b)
                    Finset.univ
              · exact abs_rotZ_le_one t b j
          _ ≤ ∑ a : Fin 3, ‖R - 1‖ := by
              rw [mul_one]; refine Finset.sum_le_sum fun a _ ↦ ?_
              simpa using mul_le_mul (abs_rotZ_le_one t a i) (abs_apply_le_norm_mat3 (R - 1) a b)
                (abs_nonneg _) zero_le_one
    _ = 9 * ‖R - 1‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private def applyRotZ (t : ℕ) (v : Vec3) : Vec3 := WithLp.toLp 2 (rotZ t *ᵥ WithLp.ofLp v)

private lemma applyRotZ_inner (t : ℕ) (u v : Vec3) :
    inner ℝ (applyRotZ t u) (applyRotZ t v) = inner ℝ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, applyRotZ]
  have hdot : (rotZ t *ᵥ WithLp.ofLp u) ⬝ᵥ (rotZ t *ᵥ WithLp.ofLp v) =
      WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, rotZ_transpose_mul t, Matrix.vecMul_one]
  simpa [dotProduct, mul_comm] using hdot

private lemma applyRotZ_norm (t : ℕ) (v : Vec3) : ‖applyRotZ t v‖ = ‖v‖ := by
  have hsq : ‖applyRotZ t v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, applyRotZ_inner]
  nlinarith [norm_nonneg (applyRotZ t v), norm_nonneg v]

private lemma applyRotZ_transpose_apply (t : ℕ) (v : Vec3) :
    applyRotZ t (WithLp.toLp 2 ((rotZ t)ᵀ *ᵥ WithLp.ofLp v)) = v := by
  ext i
  have h : rotZ t *ᵥ ((rotZ t)ᵀ *ᵥ WithLp.ofLp v) = WithLp.ofLp v := by
    rw [Matrix.mulVec_mulVec, rotZ_mul_transpose, Matrix.one_mulVec]
  exact congrFun h i

private lemma intVecToReal_rotZInt (t : ℕ) (k : Fin 3 → ℤ) :
    intVecToReal (rotZInt t *ᵥ k) = ((t : ℝ) ^ 2 + 1) • applyRotZ t (intVecToReal k) := by
  have hd : (t : ℝ) ^ 2 + 1 ≠ 0 := (rotZ_denom_pos t).ne'
  ext i
  fin_cases i <;> simp [applyRotZ, dotProduct, Fin.sum_univ_three, rotZInt, rotZ] <;>
    field_simp [hd]

private lemma rotZ_outerProd_conj (t : ℕ) (u : Vec3) :
    rotZ t * outerProd u u * (rotZ t)ᵀ = outerProd (applyRotZ t u) (applyRotZ t u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, outerProd_apply, applyRotZ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma projOrtho_rotZInt (t : ℕ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    projOrtho (rotZInt t *ᵥ k) = rotZ t * projOrtho k * (rotZ t)ᵀ := by
  have hd : (0 : ℝ) < (t : ℝ) ^ 2 + 1 := rotZ_denom_pos t
  have hvec := intVecToReal_rotZInt t k
  have hnorm : ‖intVecToReal (rotZInt t *ᵥ k)‖ = ((t : ℝ) ^ 2 + 1) * ‖intVecToReal k‖ := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hd, applyRotZ_norm]
  have hunit :
      ‖intVecToReal (rotZInt t *ᵥ k)‖⁻¹ • intVecToReal (rotZInt t *ᵥ k) =
        applyRotZ t (‖intVecToReal k‖⁻¹ • intVecToReal k) := by
    ext i; rw [hnorm, hvec]
    simp only [applyRotZ, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hd.ne', (norm_intVecToReal_pos hk).ne']
  rw [projOrtho_def, projOrtho_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    rotZ_mul_transpose, unitRankOne_def, unitRankOne_def, hunit, ← rotZ_outerProd_conj]

private lemma rotZ_mulVec_injective {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    Function.Injective (fun t : ℕ ↦ rotZ t *ᵥ u) := by
  intro t₁ t₂ h
  have h0 : (rotZ t₁ *ᵥ u) 0 = (rotZ t₂ *ᵥ u) 0 := congrFun h 0
  have h1 : (rotZ t₁ *ᵥ u) 1 = (rotZ t₂ *ᵥ u) 1 := congrFun h 1
  simp only [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, neg_div]
    at h0 h1
  set c₁ := ((t₁ : ℝ) ^ 2 - 1) / ((t₁ : ℝ) ^ 2 + 1)
  set c₂ := ((t₂ : ℝ) ^ 2 - 1) / ((t₂ : ℝ) ^ 2 + 1)
  set s₁ := 2 * (t₁ : ℝ) / ((t₁ : ℝ) ^ 2 + 1)
  set s₂ := 2 * (t₂ : ℝ) / ((t₂ : ℝ) ^ 2 + 1)
  have h0' : (c₁ - c₂) * u 0 = (s₁ - s₂) * u 1 := by linarith
  have h1' : (c₁ - c₂) * u 1 = -(s₁ - s₂) * u 0 := by linarith
  have hcomb : (c₁ - c₂) * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
    have : (c₁ - c₂) * (u 0 ^ 2 + u 1 ^ 2) =
        ((c₁ - c₂) * u 0) * u 0 + ((c₁ - c₂) * u 1) * u 1 := by ring
    rw [this, h0', h1']; ring
  have hc : c₁ = c₂ := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hu)
  dsimp only [c₁, c₂] at hc
  have hd₁ : (t₁ : ℝ) ^ 2 + 1 ≠ 0 := (rotZ_denom_pos t₁).ne'
  have hd₂ : (t₂ : ℝ) ^ 2 + 1 ≠ 0 := (rotZ_denom_pos t₂).ne'
  have hcross : ((t₁ : ℝ) ^ 2 - 1) * ((t₂ : ℝ) ^ 2 + 1) =
      ((t₂ : ℝ) ^ 2 - 1) * ((t₁ : ℝ) ^ 2 + 1) := by
    have := congrArg (fun x ↦ x * (((t₁ : ℝ) ^ 2 + 1) * ((t₂ : ℝ) ^ 2 + 1))) hc
    field_simp [hd₁, hd₂] at this; linarith
  exact Nat.cast_injective (show (t₁ : ℝ) = (t₂ : ℝ) by
    nlinarith [Nat.cast_nonneg (α := ℝ) t₁, Nat.cast_nonneg (α := ℝ) t₂])

private def baseSigned : Finset (Fin 3 → ℤ) :=
  (Finset.univ.image geomK) ∪ (Finset.univ.image fun m ↦ -geomK m)

private lemma baseSigned_xy_ne_zero {u : Fin 3 → ℤ} (hu : u ∈ baseSigned) :
    (u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2 ≠ 0 := by
  simp only [baseSigned, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> fin_cases m <;> norm_num [geomK]

private def rotRealSet (t : ℕ) : Finset (Fin 3 → ℝ) :=
  baseSigned.image fun u ↦ rotZ t *ᵥ WithLp.ofLp (intVecToReal u)

private lemma exists_disjoint_rotZParams :
    ∀ N : ℕ, ∃ t : Fin N → ℕ, Pairwise (fun i j ↦ Disjoint (rotRealSet (t i)) (rotRealSet (t j)))
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | N + 1 => by
    obtain ⟨t, ht⟩ := exists_disjoint_rotZParams N
    classical
    let used : Finset (Fin 3 → ℝ) := Finset.univ.biUnion fun i : Fin N ↦ rotRealSet (t i)
    have hfin : (⋃ u ∈ (baseSigned : Set (Fin 3 → ℤ)),
        {s : ℕ | rotZ s *ᵥ WithLp.ofLp (intVecToReal u) ∈ used}).Finite :=
      baseSigned.finite_toSet.biUnion fun u hu ↦
        used.finite_toSet.preimage (rotZ_mulVec_injective (baseSigned_xy_ne_zero hu)).injOn
    obtain ⟨s₀, hs₀⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ hfin.toFinset
    have hs₀' : ∀ u ∈ baseSigned, rotZ s₀ *ᵥ WithLp.ofLp (intVecToReal u) ∉ used :=
      fun u hu hmem ↦ hs₀.2 (hfin.mem_toFinset.mpr (Set.mem_biUnion hu hmem))
    refine ⟨Fin.snoc t s₀, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' hij ↦ ?_) j) i
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
      dsimp only; rw [Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left]
      intro x hx₁ hx₂; rw [rotRealSet, Finset.mem_image] at hx₁
      rcases hx₁ with ⟨u, hu, rfl⟩
      exact hs₀' u hu (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', hx₂⟩)
    · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_right]
      intro x hx₁ hx₂; rw [rotRealSet, Finset.mem_image] at hx₁
      rcases hx₁ with ⟨u, hu, rfl⟩
      exact hs₀' u hu (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hx₂⟩)
    · simp only [Fin.snoc_castSucc]; exact ht fun h ↦ hij (congrArg Fin.castSucc h)

private lemma contDiff_rotZ_conj_baseCoeff (t : ℕ) (m : Fin 6) :
    ContDiff ℝ ∞ (fun R : Mat3 ↦ baseCoeff m ((rotZ t)ᵀ * R * rotZ t)) := by
  let L : Mat3 →ₗ[ℝ] Mat3 :=
    { toFun := fun R ↦ (rotZ t)ᵀ * R * rotZ t
      map_add' := fun R S ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c R ↦ by simp }
  exact (contDiff_baseCoeff m).comp (LinearMap.toContinuousLinearMap L).contDiff

/-- Geometric decomposition for every `N : ℕ`: there exist `r₀ > 0`, an integer radius
`lamBar > 1`, pairwise disjoint symmetric subsets `Λ_j ⊆ {k ∈ ℤ³ : ‖k‖ = lamBar}`, smooth
positive functions `γ_k^(j)` on `B_{r₀}(Id)`, orthogonal vectors `A_k^j` of norm `1 / √2`,
and smooth functions `g_k^(j)` on `ℝ³` realizing simultaneous symmetric-matrix and vector
decompositions. -/
theorem geometric_lemma (N : ℕ) :
    ∃ (r₀ : ℝ) (lamBar : ℕ)
      (Λ : Fin N → Finset (Fin 3 → ℤ))
      (γ : Fin N → (Fin 3 → ℤ) → Mat3 → ℝ)
      (A : Fin N → (Fin 3 → ℤ) → Vec3)
      (g : Fin N → (Fin 3 → ℤ) → Vec3 → ℝ),
      0 < r₀ ∧ 1 < lamBar ∧
      (∀ j k, k ∈ Λ j → ‖intVecToReal k‖ = (lamBar : ℝ)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (Λ j₁) (Λ j₂)) ∧
      (∀ j k, k ∈ Λ j → ContDiffOn ℝ ∞ (γ j k) (Metric.ball (1 : Mat3) r₀)) ∧
      (∀ j k, k ∈ Λ j → ∀ R ∈ Metric.ball (1 : Mat3) r₀, 0 < γ j k R) ∧
      (∀ j k, k ∈ Λ j → ‖A j k‖ = (Real.sqrt 2)⁻¹ ∧ inner ℝ (intVecToReal k) (A j k) = 0) ∧
      (∀ j k, k ∈ Λ j → ContDiff ℝ ∞ (g j k)) ∧
      (∀ j k, k ∈ Λ j → -k ∈ Λ j ∧ γ j (-k) = γ j k ∧ A j (-k) = A j k) ∧
      (∀ j, ∀ R ∈ Metric.ball (1 : Mat3) r₀, R.IsSymm →
        R = (2 : ℝ)⁻¹ • ∑ k ∈ Λ j, (γ j k R) ^ 2 • projOrtho k) ∧
      (∀ j (f : Vec3), f = ∑ k ∈ Λ j, g j k f • A j k) := by
  classical
  obtain ⟨t, htDisj⟩ := exists_disjoint_rotZParams N
  let D : ℕ := ∏ i : Fin N, ((t i) ^ 2 + 1)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Nat.succ_pos _
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  let cof : Fin N → ℕ := fun j ↦ ∏ i ∈ Finset.univ.erase j, ((t i) ^ 2 + 1)
  have hcof_pos : ∀ j : Fin N, 0 < cof j := fun j ↦ Finset.prod_pos fun i _ ↦ Nat.succ_pos _
  have hcof_mul : ∀ j : Fin N, cof j * ((t j) ^ 2 + 1) = D := fun j ↦ by
    simpa [cof, D, mul_comm] using
      Finset.mul_prod_erase Finset.univ (fun i ↦ (t i) ^ 2 + 1) (Finset.mem_univ j)
  let rotK : Fin N → (Fin 3 → ℤ) → (Fin 3 → ℤ) :=
    fun j u ↦ (cof j : ℤ) • (rotZInt (t j) *ᵥ u)
  have hrotK_real : ∀ j u,
      intVecToReal (rotK j u) = (D : ℝ) • applyRotZ (t j) (intVecToReal u) := fun j u ↦ by
    rw [show rotK j u = (cof j : ℤ) • (rotZInt (t j) *ᵥ u) from rfl,
      intVecToReal_smul, intVecToReal_rotZInt, smul_smul]
    congr 1
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
      congrArg (fun n : ℕ ↦ (n : ℝ)) (hcof_mul j)
  have hrotK_neg : ∀ j u, rotK j (-u) = -rotK j u := fun j u ↦ by simp [rotK, Matrix.mulVec_neg]
  have hrotK_inj : ∀ j, Function.Injective (rotK j) := fun j u v h ↦ by
    have hR := congrArg intVecToReal h; rw [hrotK_real, hrotK_real] at hR
    have h1 := smul_right_injective Vec3 hD_posR.ne' hR
    have hleft : ∀ w : Vec3,
        WithLp.toLp 2 ((rotZ (t j))ᵀ *ᵥ WithLp.ofLp (applyRotZ (t j) w)) = w := fun w ↦ by
      ext i
      have hmul : (rotZ (t j))ᵀ *ᵥ (rotZ (t j) *ᵥ WithLp.ofLp w) = WithLp.ofLp w := by
        rw [Matrix.mulVec_mulVec, rotZ_transpose_mul, Matrix.one_mulVec]
      exact congrFun hmul i
    have h2 := congrArg (fun w : Vec3 ↦ WithLp.toLp 2 ((rotZ (t j))ᵀ *ᵥ WithLp.ofLp w)) h1
    exact intVecToReal_injective (by simpa [hleft] using h2)
  let Λ : Fin N → Finset (Fin 3 → ℤ) := fun j ↦ baseSigned.image (rotK j)
  let r₀ : ℝ := 1 / 144
  let rotGamma : Fin N → Fin 6 → Mat3 → ℝ :=
    fun j m R ↦ Real.sqrt (baseCoeff m ((rotZ (t j))ᵀ * R * rotZ (t j)))
  let rotA : Fin N → Fin 6 → Vec3 := fun j m ↦ applyRotZ (t j) (geomA m)
  let rotG : Fin N → Fin 6 → Vec3 → ℝ :=
    fun j m f ↦ geomG m (WithLp.toLp 2 ((rotZ (t j))ᵀ *ᵥ WithLp.ofLp f))
  let γ : Fin N → (Fin 3 → ℤ) → Mat3 → ℝ := fun j k R ↦
    ∑ m : Fin 6, if k = rotK j (geomK m) ∨ k = -rotK j (geomK m) then rotGamma j m R else 0
  let A : Fin N → (Fin 3 → ℤ) → Vec3 := fun j k ↦
    ∑ m : Fin 6, if k = rotK j (geomK m) ∨ k = -rotK j (geomK m) then rotA j m else 0
  let g : Fin N → (Fin 3 → ℤ) → Vec3 → ℝ := fun j k f ↦
    ∑ m : Fin 6, if k = rotK j (geomK m) then rotG j m f else 0
  have hneg_iff : ∀ j k m, (-k = rotK j (geomK m) ∨ -k = -rotK j (geomK m)) ↔
      (k = rotK j (geomK m) ∨ k = -rotK j (geomK m)) := fun j k m ↦
    ⟨fun h ↦ h.elim (fun h ↦ Or.inr (neg_eq_iff_eq_neg.mp h)) (fun h ↦ Or.inl (neg_injective h)),
     fun h ↦ h.elim (fun h ↦ Or.inr (congrArg Neg.neg h)) (fun h ↦ Or.inl (by rw [h, neg_neg]))⟩
  have hne_or : ∀ j (m m' : Fin 6), m' ≠ m →
      ¬(rotK j (geomK m) = rotK j (geomK m') ∨ rotK j (geomK m) = -rotK j (geomK m')) := by
    rintro j m m' hne (h | h)
    · exact hne (geomK_injective (hrotK_inj j h)).symm
    · rw [← hrotK_neg] at h; exact geomK_ne_neg m m' (hrotK_inj j h)
  have hγ_eq : ∀ j m, γ j (rotK j (geomK m)) = rotGamma j m := fun j m ↦ by
    funext R; simp only [γ]; rw [Finset.sum_eq_single m]
    · simp
    · exact fun m' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne_or j m m' hne h).elim
    · exact fun h ↦ (h (Finset.mem_univ m)).elim
  have hγ_neg : ∀ j k, γ j (-k) = γ j k := fun j k ↦ by
    funext R; exact Finset.sum_congr rfl fun m _ ↦ by simp only [hneg_iff]
  have hA_eq : ∀ j m, A j (rotK j (geomK m)) = rotA j m := fun j m ↦ by
    simp only [A]; rw [Finset.sum_eq_single m]
    · simp
    · exact fun m' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne_or j m m' hne h).elim
    · exact fun h ↦ (h (Finset.mem_univ m)).elim
  have hA_neg : ∀ j k, A j (-k) = A j k := fun j k ↦
    Finset.sum_congr rfl fun m _ ↦ by simp only [hneg_iff]
  have hg_pos : ∀ j m f, g j (rotK j (geomK m)) f = rotG j m f := fun j m f ↦ by
    simp only [g]; rw [Finset.sum_eq_single m]
    · simp
    · exact fun m' _ hne ↦
        ite_eq_right_iff.mpr fun h ↦ (hne (geomK_injective (hrotK_inj j h)).symm).elim
    · exact fun h ↦ (h (Finset.mem_univ m)).elim
  have hg_neg : ∀ j m f, g j (-rotK j (geomK m)) f = 0 := fun j m f ↦
    Finset.sum_eq_zero fun m' _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [← hrotK_neg] at h; exact (geomK_ne_neg m' m (hrotK_inj j h).symm).elim
  have hΛ_mem : ∀ j k, k ∈ Λ j ↔
      ∃ m : Fin 6, k = rotK j (geomK m) ∨ k = -rotK j (geomK m) := fun j k ↦ by
    simp only [Λ, baseSigned, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ hu.elim
        (fun ⟨m, hm⟩ ↦ ⟨m, Or.inl (heq.symm.trans (congrArg _ hm.symm))⟩)
        (fun ⟨m, hm⟩ ↦ ⟨m, Or.inr (heq.symm.trans (by rw [← hm, hrotK_neg]))⟩),
      fun ⟨m, hm⟩ ↦ hm.elim (fun h ↦ ⟨geomK m, Or.inl ⟨m, rfl⟩, h.symm⟩)
        (fun h ↦ ⟨-geomK m, Or.inr ⟨m, rfl⟩, (hrotK_neg j (geomK m)).trans h.symm⟩)⟩
  have hΛ_split : ∀ (j : Fin N) {α : Type} [AddCommMonoid α] (F : (Fin 3 → ℤ) → α),
      ∑ k ∈ Λ j, F k =
        (∑ m : Fin 6, F (rotK j (geomK m))) + ∑ m : Fin 6, F (-rotK j (geomK m)) := by
    intro j α _ F
    have hΛ_union : Λ j = (Finset.univ.image fun m : Fin 6 ↦ rotK j (geomK m)) ∪
        (Finset.univ.image fun m : Fin 6 ↦ -rotK j (geomK m)) := by
      ext k; simp only [hΛ_mem, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨m, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨m, h.symm⟩) (fun h ↦ Or.inr ⟨m, h.symm⟩),
        fun h ↦ h.elim (fun ⟨m, h⟩ ↦ ⟨m, Or.inl h.symm⟩) (fun ⟨m, h⟩ ↦ ⟨m, Or.inr h.symm⟩)⟩
    have hdisj_pm : Disjoint (Finset.univ.image fun m : Fin 6 ↦ rotK j (geomK m))
        (Finset.univ.image fun m : Fin 6 ↦ -rotK j (geomK m)) := by
      rw [Finset.disjoint_left]; intro k hk₁ hk₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk₁ hk₂
      rcases hk₁ with ⟨m₁, rfl⟩; rcases hk₂ with ⟨m₂, hm₂⟩
      rw [← hrotK_neg] at hm₂; exact geomK_ne_neg m₁ m₂ (hrotK_inj j hm₂.symm)
    have hinj_pos : Function.Injective (fun m : Fin 6 ↦ rotK j (geomK m)) :=
      (hrotK_inj j).comp geomK_injective
    have hinj_neg : Function.Injective (fun m : Fin 6 ↦ -rotK j (geomK m)) :=
      neg_injective.comp hinj_pos
    rw [hΛ_union, Finset.sum_union hdisj_pm,
      Finset.sum_image (fun a _ b _ h ↦ hinj_pos h),
      Finset.sum_image (fun a _ b _ h ↦ hinj_neg h)]
  have hrotGamma_bounds : ∀ j m, ∀ R ∈ Metric.ball (1 : Mat3) r₀,
      1 / 16 < baseCoeff m ((rotZ (t j))ᵀ * R * rotZ (t j)) := fun j m R hR ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hR; dsimp only [r₀] at hR
    exact (baseCoeff_bounds_of_norm_lt (by linarith [norm_rotZ_conj_sub_one (t j) R]) m).1
  refine ⟨r₀, 5 * D, Λ, γ, A, g, by norm_num [r₀], by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k hk
    obtain ⟨m, rfl | rfl⟩ := (hΛ_mem j k).mp hk <;>
      · simp only [norm_intVecToReal_neg, hrotK_real, norm_smul, Real.norm_eq_abs,
          abs_of_pos hD_posR, applyRotZ_norm, geomK_norm]
        push_cast; ring
  · intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Λ, Finset.mem_image] at hk₁ hk₂
    rcases hk₁ with ⟨u₁, hu₁, rfl⟩; rcases hk₂ with ⟨u₂, hu₂, hEq⟩
    have hR := congrArg intVecToReal hEq; rw [hrotK_real, hrotK_real] at hR
    have h1 := congrArg WithLp.ofLp (smul_right_injective Vec3 hD_posR.ne' hR)
    dsimp only [applyRotZ] at h1
    exact Finset.disjoint_left.mp (htDisj hne) (Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩)
      (by rw [← h1]; exact Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩)
  · intro j k hk
    obtain ⟨m, rfl | rfl⟩ := (hΛ_mem j k).mp hk <;>
      · simp only [hγ_neg, hγ_eq]
        exact (contDiff_rotZ_conj_baseCoeff (t j) m).contDiffOn.sqrt fun R hR ↦
          by linarith [hrotGamma_bounds j m R hR]
  · intro j k hk R hR
    obtain ⟨m, rfl | rfl⟩ := (hΛ_mem j k).mp hk <;>
      · simp only [hγ_neg, hγ_eq]; exact Real.sqrt_pos.mpr (by linarith [hrotGamma_bounds j m R hR])
  · intro j k hk
    obtain ⟨m, rfl | rfl⟩ := (hΛ_mem j k).mp hk <;>
      · simp only [hA_neg, hA_eq, intVecToReal_neg, inner_neg_left]
        exact ⟨by simp [rotA, applyRotZ_norm, geomA_norm],
          by rw [hrotK_real, real_inner_smul_left]; simp [rotA, applyRotZ_inner, geomA_orth]⟩
  · intro j k _
    let L : Vec3 →ₗ[ℝ] Vec3 :=
      { toFun := fun f ↦ WithLp.toLp 2 ((rotZ (t j))ᵀ *ᵥ WithLp.ofLp f)
        map_add' := fun f₁ f₂ ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c f ↦ by ext i; simp [Matrix.mulVec_smul] }
    refine ContDiff.sum fun m _ ↦ ?_
    split_ifs
    · exact (geomG m).contDiff.comp (LinearMap.toContinuousLinearMap L).contDiff
    · exact contDiff_const
  · intro j k hk
    refine ⟨?_, hγ_neg j k, hA_neg j k⟩
    obtain ⟨m, rfl | rfl⟩ := (hΛ_mem j k).mp hk
    · exact (hΛ_mem j _).mpr ⟨m, Or.inr rfl⟩
    · rw [neg_neg]; exact (hΛ_mem j _).mpr ⟨m, Or.inl rfl⟩
  · intro j R hR hsym
    rw [hΛ_split j (fun k ↦ (γ j k R) ^ 2 • projOrtho k)]
    have hsum_neg :
        ∑ m : Fin 6, (γ j (-rotK j (geomK m)) R) ^ 2 • projOrtho (-rotK j (geomK m)) =
          ∑ m : Fin 6, (γ j (rotK j (geomK m)) R) ^ 2 • projOrtho (rotK j (geomK m)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hγ_neg, projOrtho_neg]
    rw [hsum_neg, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have hterm : ∀ m : Fin 6, (γ j (rotK j (geomK m)) R) ^ 2 • projOrtho (rotK j (geomK m)) =
        rotZ (t j) * (baseCoeff m ((rotZ (t j))ᵀ * R * rotZ (t j)) • projOrtho (geomK m)) *
          (rotZ (t j))ᵀ := fun m ↦ by
      rw [hγ_eq, Real.sq_sqrt (by linarith [hrotGamma_bounds j m R hR]),
        show rotK j (geomK m) = (cof j : ℤ) • (rotZInt (t j) *ᵥ geomK m) from rfl,
        projOrtho_smul_pos (Int.natCast_pos.mpr (hcof_pos j)),
        projOrtho_rotZInt (t j) (geomK_ne_zero m), Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hterm]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsym' : ((rotZ (t j))ᵀ * R * rotZ (t j)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsym.eq, Matrix.mul_assoc]
    rw [sum_baseCoeff_projOrtho hsym']
    calc R = 1 * R * 1 := by simp
      _ = (rotZ (t j) * (rotZ (t j))ᵀ) * R * (rotZ (t j) * (rotZ (t j))ᵀ) := by
            rw [rotZ_mul_transpose]
      _ = rotZ (t j) * ((rotZ (t j))ᵀ * R * rotZ (t j)) * (rotZ (t j))ᵀ := by
            simp only [Matrix.mul_assoc]
  · intro j f
    rw [hΛ_split j (fun k ↦ g j k f • A j k)]
    have hzero : ∑ m : Fin 6, g j (-rotK j (geomK m)) f • A j (-rotK j (geomK m)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hg_neg, zero_smul]
    rw [hzero, add_zero]
    set f' : Vec3 := WithLp.toLp 2 ((rotZ (t j))ᵀ *ᵥ WithLp.ofLp f)
    have hlin : ∀ (s : Finset (Fin 6)) (c : Fin 6 → ℝ) (v : Fin 6 → Vec3),
        ∑ m ∈ s, c m • applyRotZ (t j) (v m) = applyRotZ (t j) (∑ m ∈ s, c m • v m) := by
      intro s c v; ext i
      simp only [applyRotZ, WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum,
        Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply]
    calc f = applyRotZ (t j) f' := (applyRotZ_transpose_apply (t j) f).symm
      _ = applyRotZ (t j) (∑ m : Fin 6, geomG m f' • geomA m) := by rw [← geomG_decomp_six f']
      _ = ∑ m : Fin 6, geomG m f' • applyRotZ (t j) (geomA m) := (hlin _ _ _).symm
      _ = ∑ m : Fin 6, g j (rotK j (geomK m)) f • A j (rotK j (geomK m)) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hg_pos, hA_eq]

/-! ### Lattice Partition of Unity and 8-Coloring -/

/-- Inner cutoff radius `9/10 > √3 / 2` for the lattice partition of unity. -/
def latticeRIn : ℝ := 9 / 10
theorem latticeRIn_def : latticeRIn = 9 / 10 := by rfl

/-- Outer cutoff radius `19/20 < 1` for the lattice partition of unity. -/
def latticeROut : ℝ := 19 / 20
theorem latticeROut_def : latticeROut = 19 / 20 := by rfl

theorem latticeRadii_bounds :
    Real.sqrt 3 / 2 < latticeRIn ∧ latticeRIn < latticeROut ∧ latticeROut < 1 := by
  refine ⟨?_, by norm_num [latticeRIn_def, latticeROut_def], by norm_num [latticeROut_def]⟩
  rw [latticeRIn_def]
  have hsq : (Real.sqrt 3 / 2) ^ 2 < (9 / 10 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

private def baseBump : ContDiffBump (0 : Vec3) where
  rIn := latticeRIn; rOut := latticeROut
  rIn_pos := by norm_num [latticeRIn_def]
  rIn_lt_rOut := by norm_num [latticeRIn_def, latticeROut_def]

/-- Active `2 × 2 × 2` integer lattice cube `{l : ∀ i, ⌊v i⌋ ≤ l i ≤ ⌊v i⌋ + 1}` containing all
lattice points within distance `< 1` of `v`. -/
def activeLatticeCube (v : Vec3) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc ⌊v i⌋ (⌊v i⌋ + 1)
theorem activeLatticeCube_def (v : Vec3) :
    activeLatticeCube v = Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc ⌊v i⌋ (⌊v i⌋ + 1) := by rfl
@[simp] theorem mem_activeLatticeCube_iff (v : Vec3) (l : Fin 3 → ℤ) :
    l ∈ activeLatticeCube v ↔ ∀ i : Fin 3, ⌊v i⌋ ≤ l i ∧ l i ≤ ⌊v i⌋ + 1 := by
  simp [activeLatticeCube, Fintype.mem_piFinset, Finset.mem_Icc]
theorem card_activeLatticeCube (v : Vec3) : (activeLatticeCube v).card = 8 := by
  rw [activeLatticeCube_def, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin 3, (Finset.Icc ⌊v i⌋ (⌊v i⌋ + 1)).card = 2 := fun i ↦ by
    rw [Int.card_Icc]; omega
  simp [hcoord]

private lemma mem_activeLatticeCube_of_norm_lt_one {v : Vec3} {l : Fin 3 → ℤ}
    (h : ‖v - intVecToReal l‖ < 1) : l ∈ activeLatticeCube v := by
  rw [mem_activeLatticeCube_iff]; intro i
  have hle : |v i - (l i : ℝ)| ≤ ‖v - intVecToReal l‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - intVecToReal l) i
  have habs := abs_lt.mp (hle.trans_lt h)
  have hfl := Int.floor_le (v i); have hlt := Int.lt_floor_add_one (v i)
  have h1 : ⌊v i⌋ - 1 < l i := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have h2 : l i < ⌊v i⌋ + 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  omega

private lemma baseBump_shift_eq_zero_of_notMem {v₀ w : Vec3} (hw : w ∈ Metric.ball v₀ (1 / 20))
    {l : Fin 3 → ℤ} (hl : l ∉ activeLatticeCube v₀) : baseBump (w - intVecToReal l) = 0 := by
  by_contra hne
  have hmem : w - intVecToReal l ∈ Metric.ball (0 : Vec3) (19 / 20) := by
    have hs : w - intVecToReal l ∈ Function.support baseBump := hne
    rw [baseBump.support_eq] at hs; exact hs
  rw [Metric.mem_ball, dist_zero_right] at hmem; rw [Metric.mem_ball, dist_eq_norm] at hw
  have htri : ‖v₀ - intVecToReal l‖ < 1 := by
    rw [show v₀ - intVecToReal l = (v₀ - w) + (w - intVecToReal l) by abel]
    calc ‖(v₀ - w) + (w - intVecToReal l)‖ ≤ ‖v₀ - w‖ + ‖w - intVecToReal l‖ := norm_add_le _ _
      _ = ‖w - v₀‖ + ‖w - intVecToReal l‖ := by rw [norm_sub_rev]
      _ < 1 / 20 + 19 / 20 := add_lt_add hw hmem
      _ = 1 := by norm_num
  exact hl (mem_activeLatticeCube_of_norm_lt_one htri)

private def latticeSumSq (v : Vec3) : ℝ :=
  ∑' l : Fin 3 → ℤ, (baseBump (v - intVecToReal l)) ^ 2

private lemma latticeSumSq_eq_finset_sum_on_ball (v₀ : Vec3) {w : Vec3}
    (hw : w ∈ Metric.ball v₀ (1 / 20)) :
    latticeSumSq w = ∑ l ∈ activeLatticeCube v₀, (baseBump (w - intVecToReal l)) ^ 2 := by
  rw [latticeSumSq, tsum_eq_sum]
  intro l hl; rw [baseBump_shift_eq_zero_of_notMem hw hl]; norm_num

private lemma one_le_latticeSumSq (v : Vec3) : 1 ≤ latticeSumSq v := by
  let l₀ : Fin 3 → ℤ := fun i ↦ round (v i)
  have hdist : ‖v - intVecToReal l₀‖ ≤ 9 / 10 := by
    have hsq : ‖v - intVecToReal l₀‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have s : ∀ i : Fin 3, (v i - (l₀ i : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
        nlinarith [abs_le.mp (abs_sub_round (v i))]
      simp only [PiLp.sub_apply, intVecToReal_apply, Real.norm_eq_abs, sq_abs]
      linarith [s 0, s 1, s 2]
    nlinarith [norm_nonneg (v - intVecToReal l₀)]
  have hone : baseBump (v - intVecToReal l₀) = 1 :=
    baseBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hdist)
  have hmem : l₀ ∈ activeLatticeCube v :=
    mem_activeLatticeCube_of_norm_lt_one (lt_of_le_of_lt hdist (by norm_num))
  rw [latticeSumSq_eq_finset_sum_on_ball v (Metric.mem_ball_self (by norm_num))]
  calc (1 : ℝ) = (baseBump (v - intVecToReal l₀)) ^ 2 := by rw [hone]; norm_num
    _ ≤ ∑ l ∈ activeLatticeCube v, (baseBump (v - intVecToReal l)) ^ 2 :=
      Finset.single_le_sum (f := fun l ↦ (baseBump (v - intVecToReal l)) ^ 2)
        (fun l _ ↦ sq_nonneg _) hmem

private lemma latticeSumSq_shift (v : Vec3) (m : Fin 3 → ℤ) :
    latticeSumSq (v - intVecToReal m) = latticeSumSq v := by
  unfold latticeSumSq
  have hrew : ∀ l : Fin 3 → ℤ, v - intVecToReal m - intVecToReal l = v - intVecToReal (l + m) :=
    fun l ↦ by rw [intVecToReal_add]; abel
  simp_rw [hrew]
  exact Equiv.tsum_eq (Equiv.addRight m) (fun l ↦ (baseBump (v - intVecToReal l)) ^ 2)

private lemma contDiff_latticeSumSq : ContDiff ℝ ∞ latticeSumSq := by
  rw [contDiff_iff_contDiffAt]; intro v₀
  have hev : latticeSumSq =ᶠ[𝓝 v₀]
      fun w ↦ ∑ l ∈ activeLatticeCube v₀, (baseBump (w - intVecToReal l)) ^ 2 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds v₀ (by norm_num : (0 : ℝ) < 1 / 20))
      fun w hw ↦ latticeSumSq_eq_finset_sum_on_ball v₀ hw
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (ContDiff.sum fun l _ ↦
    (baseBump.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).contDiffAt

/-- Smooth lattice partition-of-unity function `α_l(v) = φ(v - l) / √(∑_m φ(v - m)²)` for
`l ∈ ℤ³` and `v ∈ ℝ³`. -/
def latticeCutoff (l : Fin 3 → ℤ) (v : Vec3) : ℝ :=
  baseBump (v - intVecToReal l) / Real.sqrt (latticeSumSq v)

theorem latticeCutoff_nonneg (l : Fin 3 → ℤ) (v : Vec3) : 0 ≤ latticeCutoff l v :=
  div_nonneg baseBump.nonneg (Real.sqrt_nonneg _)

theorem latticeCutoff_le_one (l : Fin 3 → ℤ) (v : Vec3) : latticeCutoff l v ≤ 1 := by
  rw [latticeCutoff]
  have hge : 1 ≤ Real.sqrt (latticeSumSq v) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_latticeSumSq v)
  calc baseBump (v - intVecToReal l) / Real.sqrt (latticeSumSq v)
      ≤ 1 / 1 := div_le_div₀ zero_le_one baseBump.le_one zero_lt_one hge
    _ = 1 := div_one 1

/-- Support bound: if `latticeCutoff l v ≠ 0`, then `‖v - l‖ < 19/20`. -/
theorem latticeCutoff_support {l : Fin 3 → ℤ} {v : Vec3} (h : latticeCutoff l v ≠ 0) :
    ‖v - intVecToReal l‖ < 19 / 20 := by
  have hb : baseBump (v - intVecToReal l) ≠ 0 := fun h0 ↦ h (by simp [latticeCutoff, h0])
  have hmem : v - intVecToReal l ∈ Function.support baseBump := hb
  rw [baseBump.support_eq, Metric.mem_ball, dist_zero_right] at hmem
  simpa [baseBump, latticeROut_def] using hmem

theorem latticeCutoff_support_lt_one {l : Fin 3 → ℤ} {v : Vec3} (h : latticeCutoff l v ≠ 0) :
    ‖v - intVecToReal l‖ < 1 := (latticeCutoff_support h).trans (by norm_num)

theorem latticeCutoff_eq_zero_of_le {l : Fin 3 → ℤ} {v : Vec3}
    (h : 19 / 20 ≤ ‖v - intVecToReal l‖) : latticeCutoff l v = 0 := by
  by_contra hne; linarith [latticeCutoff_support hne]

theorem mem_activeLatticeCube_of_latticeCutoff_ne_zero {l : Fin 3 → ℤ} {v : Vec3}
    (h : latticeCutoff l v ≠ 0) : l ∈ activeLatticeCube v :=
  mem_activeLatticeCube_of_norm_lt_one (latticeCutoff_support_lt_one h)

private lemma norm_sub_lt_of_overlap {l l' : Fin 3 → ℤ} {v : Vec3}
    (hl : latticeCutoff l v ≠ 0) (hl' : latticeCutoff l' v ≠ 0) :
    ‖intVecToReal l - intVecToReal l'‖ < 19 / 10 := by
  have h1 := latticeCutoff_support hl; have h2 := latticeCutoff_support hl'
  rw [show intVecToReal l - intVecToReal l' = (v - intVecToReal l') - (v - intVecToReal l) by abel]
  calc ‖(v - intVecToReal l') - (v - intVecToReal l)‖
      ≤ ‖v - intVecToReal l'‖ + ‖v - intVecToReal l‖ := norm_sub_le _ _
    _ < 19 / 20 + 19 / 20 := add_lt_add h2 h1
    _ = 19 / 10 := by norm_num

/-- Disjointness of cutoffs separated by Euclidean distance `≥ 2`. -/
theorem latticeCutoff_disjoint {l l' : Fin 3 → ℤ}
    (h : 2 ≤ ‖intVecToReal l - intVecToReal l'‖) (v : Vec3) :
    latticeCutoff l v * latticeCutoff l' v = 0 := by
  by_contra hne
  linarith [norm_sub_lt_of_overlap (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]

/-- Overlapping lattice points differ by at most `1` in every coordinate. -/
theorem latticeCutoff_overlap_coord {l l' : Fin 3 → ℤ} {v : Vec3}
    (hl : latticeCutoff l v ≠ 0) (hl' : latticeCutoff l' v ≠ 0) (j : Fin 3) :
    |l j - l' j| ≤ 1 := by
  have hdist : ‖intVecToReal l - intVecToReal l'‖ < 2 :=
    (norm_sub_lt_of_overlap hl hl').trans (by norm_num)
  have hle : |(l j : ℝ) - (l' j : ℝ)| ≤ ‖intVecToReal l - intVecToReal l'‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVecToReal l - intVecToReal l') j
  have hjZ : |l j - l' j| < 2 :=
    (Int.cast_lt (R := ℝ)).mp (by simpa [Int.cast_abs, Int.cast_sub] using hle.trans_lt hdist)
  omega

theorem latticeCutoff_disjoint_coord {l l' : Fin 3 → ℤ} (h : ∃ j : Fin 3, 2 ≤ |l j - l' j|)
    (v : Vec3) : latticeCutoff l v * latticeCutoff l' v = 0 := by
  by_contra hne; obtain ⟨j, hj⟩ := h
  have hle := latticeCutoff_overlap_coord (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) j
  omega

/-- Parity 8-coloring `l ↦ (l_0 mod 2) + 2(l_1 mod 2) + 4(l_2 mod 2) ∈ Fin 8` of `ℤ³`. -/
def latticeColor (l : Fin 3 → ℤ) : Fin 8 :=
  ⟨(l 0 % 2).toNat + 2 * (l 1 % 2).toNat + 4 * (l 2 % 2).toNat, by
    have hlt : ∀ j : Fin 3, (l j % 2).toNat < 2 := fun j ↦ by
      have := Int.emod_lt_of_pos (l j) (by decide : (0 : ℤ) < 2); omega
    have := hlt 0; have := hlt 1; have := hlt 2; omega⟩

theorem latticeColor_val (l : Fin 3 → ℤ) :
    (latticeColor l : ℕ) = (l 0 % 2).toNat + 2 * (l 1 % 2).toNat + 4 * (l 2 % 2).toNat := by rfl

private lemma eq_of_abs_sub_le_one_of_emod_eq {a b : ℤ} (h : |a - b| ≤ 1)
    (hm : (a % 2).toNat = (b % 2).toNat) : a = b := by
  have ha := Int.emod_nonneg a (by decide : (2 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by decide : (2 : ℤ) ≠ 0)
  have hmZ : a % 2 = b % 2 := by
    have hZ := congrArg (fun n : ℕ ↦ (n : ℤ)) hm
    rwa [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at hZ
  have h1 := abs_le.mp h; omega

/-- Distinct lattice points with overlapping cutoff supports receive distinct 8-colors. -/
theorem latticeColor_ne_of_overlap {l l' : Fin 3 → ℤ} {v : Vec3}
    (hne : l ≠ l') (hl : latticeCutoff l v ≠ 0) (hl' : latticeCutoff l' v ≠ 0) :
    latticeColor l ≠ latticeColor l' := by
  intro hcol
  have hval : (latticeColor l : ℕ) = (latticeColor l' : ℕ) := congrArg Fin.val hcol
  simp only [latticeColor_val] at hval
  have hlt : ∀ x : ℤ, (x % 2).toNat < 2 := fun x ↦ by
    have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 2); omega
  have h0 := hlt (l 0); have h0' := hlt (l' 0); have h1 := hlt (l 1); have h1' := hlt (l' 1)
  have hm0 : (l 0 % 2).toNat = (l' 0 % 2).toNat := by omega
  have hm1 : (l 1 % 2).toNat = (l' 1 % 2).toNat := by omega
  have hm2 : (l 2 % 2).toNat = (l' 2 % 2).toNat := by omega
  exact hne (funext fun j ↦ by
    fin_cases j
    · exact eq_of_abs_sub_le_one_of_emod_eq (latticeCutoff_overlap_coord hl hl' 0) hm0
    · exact eq_of_abs_sub_le_one_of_emod_eq (latticeCutoff_overlap_coord hl hl' 1) hm1
    · exact eq_of_abs_sub_le_one_of_emod_eq (latticeCutoff_overlap_coord hl hl' 2) hm2)

/-- Dyadic integer frequency multiplier `2 ^ latticeColor l ∈ {1, 2, 4, 8, 16, 32, 64, 128}`. -/
def freqMult (l : Fin 3 → ℤ) : ℕ := 2 ^ (latticeColor l : ℕ)
theorem freqMult_def (l : Fin 3 → ℤ) : freqMult l = 2 ^ (latticeColor l : ℕ) := by rfl
theorem one_le_freqMult (l : Fin 3 → ℤ) : 1 ≤ freqMult l := Nat.one_le_pow _ _ (by decide)
theorem freqMult_le (l : Fin 3 → ℤ) : freqMult l ≤ 128 :=
  (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (latticeColor l).isLt)).trans (by decide)

/-- Distinct lattice points with overlapping cutoff supports have distinct frequency multipliers. -/
theorem freqMult_ne_of_overlap {l l' : Fin 3 → ℤ} {v : Vec3}
    (hne : l ≠ l') (hl : latticeCutoff l v ≠ 0) (hl' : latticeCutoff l' v ≠ 0) :
    freqMult l ≠ freqMult l' := fun heq ↦
  latticeColor_ne_of_overlap hne hl hl'
    (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) heq))

theorem freqMult_separation_of_overlap {l l' : Fin 3 → ℤ} {v : Vec3}
    (hne : l ≠ l') (hl : latticeCutoff l v ≠ 0) (hl' : latticeCutoff l' v ≠ 0) :
    1 ≤ |(freqMult l : ℤ) - (freqMult l' : ℤ)| ∧ 2 ≤ freqMult l + freqMult l' := by
  have hne' := freqMult_ne_of_overlap hne hl hl'
  have h1 := one_le_freqMult l; have h2 := one_le_freqMult l'
  refine ⟨?_, by omega⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_pos (by omega)]; omega

/-- Finite set of active lattice points `{l ∈ activeLatticeCube v | latticeCutoff l v ≠ 0}`. -/
def activeLatticeSet (v : Vec3) : Finset (Fin 3 → ℤ) :=
  (activeLatticeCube v).filter fun l ↦ latticeCutoff l v ≠ 0
@[simp] theorem mem_activeLatticeSet_iff (v : Vec3) (l : Fin 3 → ℤ) :
    l ∈ activeLatticeSet v ↔ latticeCutoff l v ≠ 0 := by
  simp only [activeLatticeSet, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_activeLatticeCube_of_latticeCutoff_ne_zero
theorem card_active_le_eight (v : Vec3) : (activeLatticeSet v).card ≤ 8 :=
  (Finset.card_filter_le _ _).trans (card_activeLatticeCube v).le
theorem latticeCutoff_locally_finite (v : Vec3) :
    (Function.support fun l ↦ latticeCutoff l v) ⊆ (activeLatticeCube v : Set (Fin 3 → ℤ)) :=
  fun _ hl ↦ mem_activeLatticeCube_of_latticeCutoff_ne_zero hl

/-- Finite sum of squared lattice cutoffs over any `Finset` containing `activeLatticeCube v`
equals `1`. -/
theorem latticeCutoff_finset_sum_sq (v : Vec3) {S : Finset (Fin 3 → ℤ)}
    (hS : activeLatticeCube v ⊆ S) : ∑ l ∈ S, (latticeCutoff l v) ^ 2 = 1 := by
  have hpos : 0 < latticeSumSq v := lt_of_lt_of_le zero_lt_one (one_le_latticeSumSq v)
  have hsq : ∀ l : Fin 3 → ℤ,
      (latticeCutoff l v) ^ 2 = (baseBump (v - intVecToReal l)) ^ 2 / latticeSumSq v := fun l ↦ by
    rw [latticeCutoff, div_pow, Real.sq_sqrt hpos.le]
  simp_rw [hsq, ← Finset.sum_div]
  have hsum : ∑ l ∈ S, (baseBump (v - intVecToReal l)) ^ 2 =
        ∑ l ∈ activeLatticeCube v, (baseBump (v - intVecToReal l)) ^ 2 := by
    refine (Finset.sum_subset hS fun l _ hnot ↦ ?_).symm
    rw [baseBump_shift_eq_zero_of_notMem (Metric.mem_ball_self (by norm_num)) hnot]; norm_num
  rw [hsum, ← latticeSumSq_eq_finset_sum_on_ball v (Metric.mem_ball_self (by norm_num)),
    div_self hpos.ne']

/-- Partition of unity: `∑' l : Fin 3 → ℤ, (latticeCutoff l v)^2 = 1` for all `v ∈ ℝ³`. -/
theorem latticeCutoff_sum_sq (v : Vec3) : ∑' l : Fin 3 → ℤ, (latticeCutoff l v) ^ 2 = 1 := by
  rw [tsum_eq_sum (s := activeLatticeCube v)]
  · exact latticeCutoff_finset_sum_sq v (Finset.Subset.refl _)
  · intro l hl
    have h0 : latticeCutoff l v = 0 := by
      by_contra hne; exact hl (mem_activeLatticeCube_of_latticeCutoff_ne_zero hne)
    rw [h0]; norm_num

/-- Translation invariance: `latticeCutoff l v = latticeCutoff 0 (v - l)`. -/
theorem latticeCutoff_periodic_shift (l : Fin 3 → ℤ) (v : Vec3) :
    latticeCutoff l v = latticeCutoff 0 (v - intVecToReal l) := by
  simp only [latticeCutoff, intVecToReal_zero, sub_zero, latticeSumSq_shift]

/-- Every `latticeCutoff l` is `C^∞` on `ℝ³`. -/
theorem contDiff_latticeCutoff (l : Fin 3 → ℤ) : ContDiff ℝ ∞ (latticeCutoff l) := by
  refine (baseBump.contDiff.comp (contDiff_id.sub contDiff_const)).div ?_ ?_
  · exact contDiff_latticeSumSq.sqrt fun v ↦
      (lt_of_lt_of_le zero_lt_one (one_le_latticeSumSq v)).ne'
  · exact fun v ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_latticeSumSq v))).ne'

/-- Iterated Fréchet derivatives of `latticeCutoff l` are translates of those of
`latticeCutoff 0`. -/
theorem iteratedFDeriv_latticeCutoff_shift (m : ℕ) (l : Fin 3 → ℤ) (v : Vec3) :
    iteratedFDeriv ℝ m (latticeCutoff l) v =
      iteratedFDeriv ℝ m (latticeCutoff 0) (v - intVecToReal l) := by
  have heq : latticeCutoff l = fun x ↦ latticeCutoff 0 (x - intVecToReal l) :=
    funext (latticeCutoff_periodic_shift l)
  rw [heq]; exact iteratedFDeriv_comp_sub m (intVecToReal l) v (f := latticeCutoff 0)

/-- The supremum norm of the `m`-th Fréchet derivative of `latticeCutoff l` is independent of
`l`. -/
theorem sSup_norm_iteratedFDeriv_latticeCutoff (m : ℕ) (l : Fin 3 → ℤ) :
    sSup (Set.range fun v : Vec3 ↦ ‖iteratedFDeriv ℝ m (latticeCutoff l) v‖) =
      sSup (Set.range fun v : Vec3 ↦ ‖iteratedFDeriv ℝ m (latticeCutoff 0) v‖) := by
  congr 1; ext r; rw [Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v - intVecToReal l, (congrArg norm (iteratedFDeriv_latticeCutoff_shift m l v)).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w + intVecToReal l, by rw [iteratedFDeriv_latticeCutoff_shift, add_sub_cancel_right]⟩

/-- Every iterated Fréchet derivative of `latticeCutoff l` is uniformly bounded by a finite
constant independent of `l` and `v`. -/
theorem exists_bound_iteratedFDeriv_latticeCutoff (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin 3 → ℤ) (v : Vec3),
      ‖iteratedFDeriv ℝ m (latticeCutoff l) v‖ ≤ C := by
  have hcont : Continuous (fun v : Vec3 ↦ ‖iteratedFDeriv ℝ m (latticeCutoff 0) v‖) :=
    ((contDiff_latticeCutoff 0).continuous_iteratedFDeriv (m := m) (mod_cast le_top)).norm
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
  refine ⟨‖iteratedFDeriv ℝ m (latticeCutoff 0) x₀‖, norm_nonneg _, fun l v ↦ ?_⟩
  rw [iteratedFDeriv_latticeCutoff_shift]; set w := v - intVecToReal l
  by_cases hw : ‖w‖ ≤ 1
  · exact hx₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  · have hzero : latticeCutoff 0 =ᶠ[𝓝 w] (0 : Vec3 → ℝ) := by
      refine Filter.eventually_of_mem
        (Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 20)) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy_ge : 19 / 20 ≤ ‖y - intVecToReal 0‖ := by
        rw [intVecToReal_zero, sub_zero]
        have htri : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := by
          simpa [add_sub_cancel] using norm_add_le y (w - y)
        rw [norm_sub_rev w y] at htri; linarith
      exact latticeCutoff_eq_zero_of_le hy_ge
    have hderiv : iteratedFDeriv ℝ m (latticeCutoff 0) w = 0 := by
      have hev := Filter.EventuallyEq.iteratedFDeriv ℝ hzero m
      rw [hev.eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
    rw [hderiv, norm_zero]; exact norm_nonneg _

/-- Integer cube `[-M, M]^3 ⊆ ℤ³`. -/
def latticeBox (M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
theorem latticeBox_def (M : ℕ) :
    latticeBox M = Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := by rfl
@[simp] theorem mem_latticeBox_iff (M : ℕ) (l : Fin 3 → ℤ) :
    l ∈ latticeBox M ↔ ∀ i : Fin 3, -(M : ℤ) ≤ l i ∧ l i ≤ (M : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
theorem card_latticeBox (M : ℕ) : (latticeBox M).card = (2 * M + 1) ^ 3 := by
  rw [latticeBox_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  simp [hcard]

/-- Norm bound on active lattice indices for a bounded argument `μ • v`. -/
theorem norm_le_of_latticeCutoff_ne_zero {μ R : ℝ} (hμ : 0 ≤ μ) {v : Vec3} (hv : ‖v‖ ≤ R)
    {l : Fin 3 → ℤ} (hl : latticeCutoff l (μ • v) ≠ 0) :
    ‖intVecToReal l‖ ≤ μ * R + 1 := by
  have hsup : ‖μ • v - intVecToReal l‖ < 1 := latticeCutoff_support_lt_one hl
  have htri : ‖intVecToReal l‖ ≤ ‖μ • v‖ + ‖μ • v - intVecToReal l‖ := by
    calc ‖intVecToReal l‖ = ‖μ • v - (μ • v - intVecToReal l)‖ := by congr 1; abel
      _ ≤ ‖μ • v‖ + ‖μ • v - intVecToReal l‖ := norm_sub_le _ _
  have hsmul : ‖μ • v‖ ≤ μ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]; exact mul_le_mul_of_nonneg_left hv hμ
  linarith

/-- Box containment: if `‖v‖ ≤ R` and `latticeCutoff l (μ • v) ≠ 0`, then `l` belongs to
`latticeBox ⌈μ * R + 1⌉₊`. -/
theorem mem_latticeBox_of_latticeCutoff_ne_zero {μ R : ℝ} (hμ : 0 ≤ μ) {v : Vec3} (hv : ‖v‖ ≤ R)
    {l : Fin 3 → ℤ} (hl : latticeCutoff l (μ • v) ≠ 0) :
    l ∈ latticeBox ⌈μ * R + 1⌉₊ := by
  rw [mem_latticeBox_iff]
  have hnorm := norm_le_of_latticeCutoff_ne_zero hμ hv hl
  have hceil : μ * R + 1 ≤ (⌈μ * R + 1⌉₊ : ℝ) := Nat.le_ceil _
  intro i
  have hle : |(l i : ℝ)| ≤ ‖intVecToReal l‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVecToReal l) i
  have habs := abs_le.mp (hle.trans (hnorm.trans hceil))
  exact ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; exact habs.1),
    (Int.cast_le (R := ℝ)).mp (by push_cast; exact habs.2)⟩

end Papers.arxiv_1511_03448
