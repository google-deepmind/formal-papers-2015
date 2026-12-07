module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wensheng Cao, "Congruence classes of points
   in quaternionic hyperbolic spaces", arXiv:1505.01240 (v2), https://arxiv.org/abs/1505.01240,
   DOI: https://doi.org/10.1007/s10711-015-0099-z. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1505_01240.ModuliParameters

/-!
# Gram Discriminant, Moduli Parameter Sets, and Boundary Lift Solver

Quaternionic and complex Gram discriminants $D(G)$, raw, sharp, and generic moduli parameter sets
(`rawModuliSet`, `sharpModuliSet`, `genModuliSet`) with interior non-vacuity witnesses, the
quaternionic Cauchy–Schwarz inequality with right-linear dependence equality characterization, and
complete solvability of the boundary lift $(\alpha, \beta)$ system for Wensheng Cao, *Congruence
classes of points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`). All results rely only
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.gramDiscriminantQuat`, `gramDiscriminantQuat_eq_norm_sq_add`,
  `gramDiscriminantQuat_pi_div_two_nonneg`, `gramDiscriminantQuat_pi_div_two_eq_zero_iff`,
  `gramDiscriminant`, `gramDiscriminant_eq_quat`, `continuous_gramDiscriminant`: quaternionic and
  complex Gram discriminants $D(G)$, sum-of-squares decomposition, the $A = \pi / 2$ boundary
  case, coordinate equivalence, and continuity.
* `Papers.arxiv_1505_01240.quatModuliCond`, `rawModuliSet`, `sharpModuliSet`, `genModuliSet`,
  `mem_rawModuliSet_iff`, `mem_sharpModuliSet_iff`, `mem_genModuliSet_iff`,
  `genModuliSet_subset_sharpModuliSet`, `nonempty_rawModuliSet`, `nonempty_sharpModuliSet`,
  `nonempty_genModuliSet`: moduli parameter predicates, sets, inclusions, and interior witnesses.
* `Papers.arxiv_1505_01240.norm_sq_star_dotProduct_le`, `norm_sq_star_dotProduct_eq_iff`,
  `norm_sq_star_dotProduct_eq_iff_exists_mul_add_eq_zero`: quaternionic Cauchy–Schwarz inequality
  and right-linear dependence characterization of equality.
* `Papers.arxiv_1505_01240.gramDiscriminantQuat_nonpos_of_alpha_beta`,
  `gramDiscriminantQuat_eq_zero_of_alpha_beta_fin_one`,
  `gramDiscriminantQuat_eq_zero_iff_of_alpha_beta`, `exists_alpha_beta_of_gramDiscriminantQuat`,
  `exists_alpha_beta_iff_gramDiscriminantQuat`, `exists_alpha_beta_of_quatModuliCond`: converse
  Cauchy–Schwarz bounds and explicit solver for the underdetermined $(\alpha, \beta)$ system.
-/

public section

open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

/-! ### 1. Private quaternion norm and summation helpers -/

private lemma norm_sq_eq_normSq_quat (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

private lemma norm_sq_quat_coords (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [norm_sq_eq_normSq_quat, Quaternion.normSq_def']

private lemma star_mul_self_quat (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, ← norm_sq_eq_normSq_quat]

private lemma norm_sq_sub_quat (x y : ℍ[ℝ]) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (star x * y).re + ‖y‖ ^ 2 := by
  rw [norm_sq_quat_coords, norm_sq_quat_coords, norm_sq_quat_coords]
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

private lemma re_sum_quat {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)) f s

/-! ### 2. Quaternionic and complex Gram discriminants -/

/-- Quaternionic Gram discriminant $D(G)$ of `modelGramMatrix κ₁ κ₂ A`. -/
noncomputable def gramDiscriminantQuat (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) : ℝ :=
  1 + ‖κ₁‖ ^ 2 + ‖κ₂‖ ^ 2 - 2 * κ₁.re +
    2 * (κ₂ * expIQuat (-A)).re + 2 * (star κ₁ * κ₂ * expIQuat A).re

/-- Defining formula for `gramDiscriminantQuat`. -/
theorem gramDiscriminantQuat_def (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    gramDiscriminantQuat κ₁ κ₂ A =
      1 + ‖κ₁‖ ^ 2 + ‖κ₂‖ ^ 2 - 2 * κ₁.re +
        2 * (κ₂ * expIQuat (-A)).re + 2 * (star κ₁ * κ₂ * expIQuat A).re := by
  rfl

/-- Fundamental sum-of-squares identity:
`gramDiscriminantQuat κ₁ κ₂ A = ‖1 + κ₂ * expIQuat (-A) - κ₁‖ ^ 2 + 4 * cos A * (κ₁ * star κ₂).re`.
-/
theorem gramDiscriminantQuat_eq_norm_sq_add (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    gramDiscriminantQuat κ₁ κ₂ A =
      ‖(1 : ℍ[ℝ]) + κ₂ * expIQuat (-A) - κ₁‖ ^ 2 + 4 * Real.cos A * (κ₁ * star κ₂).re := by
  rw [gramDiscriminantQuat_def, norm_sq_quat_coords, norm_sq_quat_coords, norm_sq_quat_coords]
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, re_expIQuat, imI_expIQuat,
    imJ_expIQuat, imK_expIQuat, Real.cos_neg, Real.sin_neg]
  linear_combination -(κ₂.re ^ 2 + κ₂.imI ^ 2 + κ₂.imJ ^ 2 + κ₂.imK ^ 2) *
    Real.cos_sq_add_sin_sq A

/-- At `A = π / 2`, `gramDiscriminantQuat` simplifies to `‖1 + κ₂ * expIQuat (-π / 2) - κ₁‖ ^ 2`. -/
theorem gramDiscriminantQuat_pi_div_two (κ₁ κ₂ : ℍ[ℝ]) :
    gramDiscriminantQuat κ₁ κ₂ (Real.pi / 2) =
      ‖(1 : ℍ[ℝ]) + κ₂ * expIQuat (-(Real.pi / 2)) - κ₁‖ ^ 2 := by
  rw [gramDiscriminantQuat_eq_norm_sq_add, Real.cos_pi_div_two]; ring

/-- At `A = π / 2`, `gramDiscriminantQuat κ₁ κ₂ (π / 2)` is always nonnegative. -/
theorem gramDiscriminantQuat_pi_div_two_nonneg (κ₁ κ₂ : ℍ[ℝ]) :
    0 ≤ gramDiscriminantQuat κ₁ κ₂ (Real.pi / 2) := by
  rw [gramDiscriminantQuat_pi_div_two]
  exact sq_nonneg _

/-- At `A = π / 2`, `gramDiscriminantQuat κ₁ κ₂ (π / 2) = 0` holds if and only if
`κ₁ = 1 + κ₂ * expIQuat (-π / 2)`. -/
theorem gramDiscriminantQuat_pi_div_two_eq_zero_iff (κ₁ κ₂ : ℍ[ℝ]) :
    gramDiscriminantQuat κ₁ κ₂ (Real.pi / 2) = 0 ↔
      κ₁ = 1 + κ₂ * expIQuat (-(Real.pi / 2)) := by
  rw [gramDiscriminantQuat_pi_div_two, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Complex-coordinate Gram discriminant $D(G)$ in terms of `(c₁, c₂, c₃, t, A)`. -/
noncomputable def gramDiscriminant (c₁ c₂ c₃ : ℂ) (t A : ℝ) : ℝ :=
  1 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + t ^ 2 - 2 * c₁.re +
    2 * (c₂ * Complex.exp (-((A : ℂ) * Complex.I))).re +
    2 * ((star c₁ * c₂ + (t : ℂ) * star c₃) * Complex.exp ((A : ℂ) * Complex.I)).re

/-- Defining formula for `gramDiscriminant`. -/
theorem gramDiscriminant_def (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    gramDiscriminant c₁ c₂ c₃ t A =
      1 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + t ^ 2 - 2 * c₁.re +
        2 * (c₂ * Complex.exp (-((A : ℂ) * Complex.I))).re +
        2 * ((star c₁ * c₂ + (t : ℂ) * star c₃) * Complex.exp ((A : ℂ) * Complex.I)).re := by
  rfl

/-- Real part `(κ₁OfCoord c₁ t * star (κOfComplex c₂ c₃)).re` equals
`(c₁ * star c₂).re + t * c₃.re`. -/
theorem re_κ₁OfCoord_mul_star_κOfComplex (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    (κ₁OfCoord c₁ t * star (κOfComplex c₂ c₃)).re = (c₁ * star c₂).re + t * c₃.re := by
  rw [κ₁OfCoord_def, κOfComplex_def]
  exact re_mul_star_complexCoord c₁ c₂ c₃ t

/-- Equivalence between the complex Gram discriminant `gramDiscriminant c₁ c₂ c₃ t A` and the
quaternionic Gram discriminant `gramDiscriminantQuat (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A`. -/
theorem gramDiscriminant_eq_quat (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    gramDiscriminant c₁ c₂ c₃ t A =
      gramDiscriminantQuat (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A := by
  have h1 : (κOfComplex c₂ c₃ * expIQuat (-A)).re =
      (c₂ * Complex.exp (-((A : ℂ) * Complex.I))).re := by
    rw [← star_expIQuat A, κOfComplex_def, expIQuat_def]
    exact re_mul_star_exp_i c₂ c₃ A
  have h2 : (star (κ₁OfCoord c₁ t) * κOfComplex c₂ c₃ * expIQuat A).re =
      ((star c₁ * c₂ + (t : ℂ) * star c₃) * Complex.exp ((A : ℂ) * Complex.I)).re := by
    rw [κ₁OfCoord_def, κOfComplex_def, expIQuat_def]
    exact re_star_mul_mul_exp_i c₁ c₂ c₃ t A
  rw [gramDiscriminant_def, gramDiscriminantQuat_def, norm_sq_κ₁OfCoord, norm_sq_κOfComplex,
    re_κ₁OfCoord, h1, h2]
  ring

/-- Continuity of `gramDiscriminant` on `ℂ × ℂ × ℂ × ℝ × ℝ`. -/
theorem continuous_gramDiscriminant :
    Continuous fun p : ℂ × ℂ × ℂ × ℝ × ℝ ↦
      gramDiscriminant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp only [gramDiscriminant_def]
  fun_prop

/-! ### 3. Moduli parameter predicates and sets -/

/-- Quaternionic moduli conditions on `(κ₁, κ₂, A)` in dimension `n`. -/
def quatModuliCond (n : ℕ) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) : Prop :=
  A ∈ Set.Icc 0 (Real.pi / 2) ∧
    (κ₁ * star κ₂).re ≤ 0 ∧
    κ₂.re ≤ 0 ∧
    κ₁ ≠ 0 ∧
    κ₂ ≠ 0 ∧
    if n = 2 then gramDiscriminantQuat κ₁ κ₂ A = 0
    else gramDiscriminantQuat κ₁ κ₂ A ≤ 0

/-- Defining equivalence for `quatModuliCond`. -/
theorem quatModuliCond_def (n : ℕ) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    quatModuliCond n κ₁ κ₂ A ↔
      A ∈ Set.Icc 0 (Real.pi / 2) ∧
        (κ₁ * star κ₂).re ≤ 0 ∧
        κ₂.re ≤ 0 ∧
        κ₁ ≠ 0 ∧
        κ₂ ≠ 0 ∧
        if n = 2 then gramDiscriminantQuat κ₁ κ₂ A = 0
        else gramDiscriminantQuat κ₁ κ₂ A ≤ 0 :=
  Iff.rfl

/-- Parameter set `M(n) ⊆ ℂ × ℂ × ℂ × ℝ × ℝ` defined by the complex discriminant equation (`n = 2`)
or inequality (`n ≠ 2`) and sign/nonvanishing constraints. -/
def rawModuliSet (n : ℕ) : Set (ℂ × ℂ × ℂ × ℝ × ℝ) :=
  {p |
    p.2.2.2.2 ∈ Set.Icc 0 (Real.pi / 2) ∧
      (p.1 * star p.2.1).re + p.2.2.2.1 * p.2.2.1.re ≤ 0 ∧
      p.2.1.re ≤ 0 ∧
      0 ≤ p.2.2.2.1 ∧
      ‖p.1‖ ^ 2 + p.2.2.2.1 ^ 2 ≠ 0 ∧
      ‖p.2.1‖ ^ 2 + ‖p.2.2.1‖ ^ 2 ≠ 0 ∧
      if n = 2 then gramDiscriminant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0
      else gramDiscriminant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≤ 0}

/-- Defining formula for `rawModuliSet`. -/
theorem rawModuliSet_def (n : ℕ) :
    rawModuliSet n =
      {p |
        p.2.2.2.2 ∈ Set.Icc 0 (Real.pi / 2) ∧
          (p.1 * star p.2.1).re + p.2.2.2.1 * p.2.2.1.re ≤ 0 ∧
          p.2.1.re ≤ 0 ∧
          0 ≤ p.2.2.2.1 ∧
          ‖p.1‖ ^ 2 + p.2.2.2.1 ^ 2 ≠ 0 ∧
          ‖p.2.1‖ ^ 2 + ‖p.2.2.1‖ ^ 2 ≠ 0 ∧
          if n = 2 then gramDiscriminant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0
          else gramDiscriminant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≤ 0} := by
  rfl

/-- Membership characterization for `rawModuliSet n`. -/
@[simp]
theorem mem_rawModuliSet_iff (n : ℕ) (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    (c₁, c₂, c₃, t, A) ∈ rawModuliSet n ↔
      A ∈ Set.Icc 0 (Real.pi / 2) ∧
        (c₁ * star c₂).re + t * c₃.re ≤ 0 ∧
        c₂.re ≤ 0 ∧
        0 ≤ t ∧
        ‖c₁‖ ^ 2 + t ^ 2 ≠ 0 ∧
        ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 ≠ 0 ∧
        if n = 2 then gramDiscriminant c₁ c₂ c₃ t A = 0
        else gramDiscriminant c₁ c₂ c₃ t A ≤ 0 :=
  Iff.rfl

/-- Membership of `(c₁, c₂, c₃, t, A)` in `rawModuliSet n` is equivalent to `0 ≤ t` together with
`quatModuliCond n (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A`. -/
theorem mem_rawModuliSet_iff_quatModuliCond (n : ℕ) (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    (c₁, c₂, c₃, t, A) ∈ rawModuliSet n ↔
      0 ≤ t ∧ quatModuliCond n (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A := by
  rw [mem_rawModuliSet_iff, quatModuliCond_def, re_κ₁OfCoord_mul_star_κOfComplex, re_κOfComplex,
    κ₁OfCoord_ne_zero_iff, κOfComplex_ne_zero_iff, gramDiscriminant_eq_quat]
  tauto

/-- Non-vacuity witness: `(2, -2, 0, 1, π / 3)` has strictly positive `t = 1`, interior angle
`π / 3 ∈ (0, π / 2)`, satisfies `sharpModuliCond`, and lies in `rawModuliSet n` for every `n`. -/
theorem mem_rawModuliSet_witness (n : ℕ) :
    ((2 : ℂ), (-2 : ℂ), (0 : ℂ), (1 : ℝ), Real.pi / 3) ∈ rawModuliSet n ∧
      sharpModuliCond 2 (-2) 0 1 (Real.pi / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdisc : gramDiscriminant 2 (-2) 0 1 (Real.pi / 3) = 0 := by
    rw [gramDiscriminant_eq_quat, gramDiscriminantQuat_eq_norm_sq_add, norm_sq_quat_coords,
      re_κ₁OfCoord_mul_star_κOfComplex, Real.cos_pi_div_three]
    have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, re_κ₁OfCoord, imI_κ₁OfCoord, imJ_κ₁OfCoord, imK_κ₁OfCoord,
      re_κOfComplex, imI_κOfComplex, imJ_κOfComplex, imK_κOfComplex, re_expIQuat, imI_expIQuat,
      imJ_expIQuat, imK_expIQuat, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, hsin]
    norm_num
    linear_combination hsq3
  refine ⟨?_, (sharpModuliCond_def _ _ _ _ _).mpr
    ⟨(sigmaNormCond_def _ _).mpr fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h (by linarith)⟩⟩
  rw [mem_rawModuliSet_iff, hdisc]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by split_ifs <;> rfl⟩

/-- `rawModuliSet n` is nonempty for every `n`. -/
theorem nonempty_rawModuliSet (n : ℕ) : (rawModuliSet n).Nonempty :=
  ⟨_, (mem_rawModuliSet_witness n).1⟩

/-- Sharp transversal moduli parameter set `M♯(n) ⊆ rawModuliSet n` cut out by `sharpModuliCond`
across all boundary strata `t = 0` and `A = 0`. -/
def sharpModuliSet (n : ℕ) : Set (ℂ × ℂ × ℂ × ℝ × ℝ) :=
  {p ∈ rawModuliSet n | sharpModuliCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}

/-- Defining formula for `sharpModuliSet`. -/
theorem sharpModuliSet_def (n : ℕ) :
    sharpModuliSet n =
      {p ∈ rawModuliSet n | sharpModuliCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  rfl

/-- Membership characterization for `sharpModuliSet n`. -/
@[simp]
theorem mem_sharpModuliSet_iff (n : ℕ) (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    (c₁, c₂, c₃, t, A) ∈ sharpModuliSet n ↔
      (c₁, c₂, c₃, t, A) ∈ rawModuliSet n ∧ sharpModuliCond c₁ c₂ c₃ t A :=
  Iff.rfl

/-- `sharpModuliSet n` is a subset of `rawModuliSet n`. -/
theorem sharpModuliSet_subset_rawModuliSet (n : ℕ) :
    sharpModuliSet n ⊆ rawModuliSet n :=
  fun _ hp ↦ hp.1

/-- `sharpModuliSet n` is nonempty for every `n`. -/
theorem nonempty_sharpModuliSet (n : ℕ) : (sharpModuliSet n).Nonempty :=
  ⟨_, mem_rawModuliSet_witness n⟩

/-- Generic interior-gauge moduli parameter set `M∘(n) ⊆ rawModuliSet n` where `0 < t` and
`0 < A`. -/
def genModuliSet (n : ℕ) : Set (ℂ × ℂ × ℂ × ℝ × ℝ) :=
  {p ∈ rawModuliSet n | 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2}

/-- Defining formula for `genModuliSet`. -/
theorem genModuliSet_def (n : ℕ) :
    genModuliSet n = {p ∈ rawModuliSet n | 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2} := by
  rfl

/-- Membership characterization for `genModuliSet n`. -/
@[simp]
theorem mem_genModuliSet_iff (n : ℕ) (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    (c₁, c₂, c₃, t, A) ∈ genModuliSet n ↔
      (c₁, c₂, c₃, t, A) ∈ rawModuliSet n ∧ 0 < t ∧ 0 < A :=
  Iff.rfl

/-- `genModuliSet n` is a subset of `rawModuliSet n`. -/
theorem genModuliSet_subset_rawModuliSet (n : ℕ) :
    genModuliSet n ⊆ rawModuliSet n :=
  fun _ hp ↦ hp.1

/-- Every generic moduli parameter tuple (`0 < t` and `0 < A`) automatically lies in
`sharpModuliSet n`. -/
theorem genModuliSet_subset_sharpModuliSet (n : ℕ) :
    genModuliSet n ⊆ sharpModuliSet n := by
  rintro ⟨c₁, c₂, c₃, t, A⟩ ⟨hraw, ht, hA⟩
  exact ⟨hraw, (sharpModuliCond_def _ _ _ _ _).mpr
    ⟨(sigmaNormCond_def _ _).mpr fun ht0 ↦ absurd ht0 ht.ne', fun hA0 ↦ absurd hA0 hA.ne'⟩⟩

/-- `genModuliSet n` is nonempty for every `n`. -/
theorem nonempty_genModuliSet (n : ℕ) : (genModuliSet n).Nonempty :=
  ⟨((2 : ℂ), (-2 : ℂ), (0 : ℂ), (1 : ℝ), Real.pi / 3),
    (mem_rawModuliSet_witness n).1, zero_lt_one, div_pos Real.pi_pos (by norm_num)⟩

/-! ### 4. Quaternionic Cauchy–Schwarz and the underdetermined `(α, β)` system -/

private lemma sum_norm_sq_sub_mul {m : ℕ} (α β : Fin m → ℍ[ℝ]) (μ : ℍ[ℝ]) :
    ∑ k : Fin m, ‖β k - α k * μ‖ ^ 2 =
      (∑ k, ‖β k‖ ^ 2) - 2 * ((star β ⬝ᵥ α) * μ).re + (∑ k, ‖α k‖ ^ 2) * ‖μ‖ ^ 2 := by
  have hterm : ∀ k : Fin m, ‖β k - α k * μ‖ ^ 2 =
      ‖β k‖ ^ 2 - 2 * ((star (β k) * α k) * μ).re + ‖α k‖ ^ 2 * ‖μ‖ ^ 2 := fun k ↦ by
    rw [norm_sq_sub_quat, norm_mul, mul_pow, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← re_sum_quat, ← Finset.sum_mul]
  rfl

/-- **Quaternionic Cauchy–Schwarz inequality**: for any `α, β : Fin m → ℍ[ℝ]`,
`‖star β ⬝ᵥ α‖ ^ 2 ≤ (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2)`. -/
theorem norm_sq_star_dotProduct_le {m : ℕ} (α β : Fin m → ℍ[ℝ]) :
    ‖star β ⬝ᵥ α‖ ^ 2 ≤ (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) := by
  set S : ℝ := ∑ k, ‖α k‖ ^ 2
  set P : ℍ[ℝ] := star β ⬝ᵥ α
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖α k‖
  by_cases hS0 : S = 0
  · have hα0 : ∀ k, α k = 0 := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖α i‖).mp hS0 k
        (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    have hP0 : P = 0 := by simp [P, dotProduct, hα0]
    rw [hP0, hS0, norm_zero, zero_pow two_ne_zero, zero_mul]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set μ : ℍ[ℝ] := S⁻¹ • star P
    have hnn : 0 ≤ ∑ k, ‖β k - α k * μ‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rw [sum_norm_sq_sub_mul] at hnn
    have hre : (P * μ).re = S⁻¹ * ‖P‖ ^ 2 := by
      rw [mul_smul_comm, Quaternion.self_mul_star, QuaternionAlgebra.re_smul, Quaternion.re_coe,
        ← norm_sq_eq_normSq_quat, smul_eq_mul]
    have hnorm_μ : ‖μ‖ ^ 2 = S⁻¹ ^ 2 * ‖P‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star]
    rw [hre, hnorm_μ] at hnn
    have hmul := mul_nonneg hS_pos.le hnn
    have hident : S * ((∑ k, ‖β k‖ ^ 2) - 2 * (S⁻¹ * ‖P‖ ^ 2) + S * (S⁻¹ ^ 2 * ‖P‖ ^ 2)) =
        S * (∑ k, ‖β k‖ ^ 2) - ‖P‖ ^ 2 := by
      field_simp [hS0]
      ring
    linarith

/-- **Equality in quaternionic Cauchy–Schwarz**: `‖star β ⬝ᵥ α‖ ^ 2` equals
`(∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2)` if and only if `β = fun k ↦ α k * μ` for some `μ ∈ ℍ[ℝ]`
or `α = fun k ↦ β k * ν` for some `ν ∈ ℍ[ℝ]`. -/
theorem norm_sq_star_dotProduct_eq_iff {m : ℕ} (α β : Fin m → ℍ[ℝ]) :
    ‖star β ⬝ᵥ α‖ ^ 2 = (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) ↔
      (∃ μ : ℍ[ℝ], β = fun k ↦ α k * μ) ∨ (∃ ν : ℍ[ℝ], α = fun k ↦ β k * ν) := by
  constructor
  · intro hEq
    set S : ℝ := ∑ k, ‖α k‖ ^ 2
    set P : ℍ[ℝ] := star β ⬝ᵥ α
    by_cases hS0 : S = 0
    · right
      refine ⟨0, funext fun k ↦ ?_⟩
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖α i‖).mp hS0 k
        (Finset.mem_univ k)
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hk)]
    · left
      set μ : ℍ[ℝ] := S⁻¹ • star P
      refine ⟨μ, funext fun k ↦ ?_⟩
      have hsum := sum_norm_sq_sub_mul α β μ
      have hre : (P * μ).re = S⁻¹ * ‖P‖ ^ 2 := by
        rw [mul_smul_comm, Quaternion.self_mul_star, QuaternionAlgebra.re_smul, Quaternion.re_coe,
          ← norm_sq_eq_normSq_quat, smul_eq_mul]
      have hnorm_μ : ‖μ‖ ^ 2 = S⁻¹ ^ 2 * ‖P‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star]
      rw [hre, hnorm_μ] at hsum
      have hzero : ∑ i : Fin m, ‖β i - α i * μ‖ ^ 2 = 0 := by
        rw [hsum]
        have : (∑ i, ‖β i‖ ^ 2) - 2 * (S⁻¹ * ‖P‖ ^ 2) + S * (S⁻¹ ^ 2 * ‖P‖ ^ 2) =
            S⁻¹ * (S * (∑ i, ‖β i‖ ^ 2) - ‖P‖ ^ 2) := by
          field_simp [hS0]
          ring
        rw [this, show S * (∑ i, ‖β i‖ ^ 2) - ‖P‖ ^ 2 = 0 by linarith, mul_zero]
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hzero k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))
  · rintro (⟨μ, rfl⟩ | ⟨ν, rfl⟩)
    · have hdot : (star fun k ↦ α k * μ) ⬝ᵥ α = (∑ k, ‖α k‖ ^ 2) • star μ := by
        simp only [dotProduct, Pi.star_apply, star_mul, mul_assoc, star_mul_self_quat,
          Quaternion.mul_coe_eq_smul, ← Finset.sum_smul]
      have hsum : ∑ k, ‖α k * μ‖ ^ 2 = (∑ k, ‖α k‖ ^ 2) * ‖μ‖ ^ 2 := by
        simp_rw [norm_mul, mul_pow, ← Finset.sum_mul]
      rw [hdot, hsum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star, sq, mul_assoc]
    · have hdot : star β ⬝ᵥ (fun k ↦ β k * ν) = (∑ k, ‖β k‖ ^ 2) • ν := by
        simp only [dotProduct, Pi.star_apply, ← mul_assoc, star_mul_self_quat,
          Quaternion.coe_mul_eq_smul, ← Finset.sum_smul]
      have hsum : ∑ k, ‖β k * ν‖ ^ 2 = (∑ k, ‖β k‖ ^ 2) * ‖ν‖ ^ 2 := by
        simp_rw [norm_mul, mul_pow, ← Finset.sum_mul]
      rw [hdot, hsum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring

/-- Right-linear dependence form of equality in quaternionic Cauchy–Schwarz: equality holds if and
only if there exist `μ, ν ∈ ℍ[ℝ]`, not both zero, with `α k * μ + β k * ν = 0` for all `k`. -/
theorem norm_sq_star_dotProduct_eq_iff_exists_mul_add_eq_zero {m : ℕ} (α β : Fin m → ℍ[ℝ]) :
    ‖star β ⬝ᵥ α‖ ^ 2 = (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) ↔
      ∃ μ ν : ℍ[ℝ], (μ ≠ 0 ∨ ν ≠ 0) ∧ ∀ k, α k * μ + β k * ν = 0 := by
  rw [norm_sq_star_dotProduct_eq_iff]
  constructor
  · rintro (⟨μ, rfl⟩ | ⟨ν, rfl⟩)
    · exact ⟨μ, -1, Or.inr (neg_ne_zero.mpr one_ne_zero), fun k ↦ by simp⟩
    · exact ⟨-1, ν, Or.inl (neg_ne_zero.mpr one_ne_zero), fun k ↦ by simp⟩
  · rintro ⟨μ, ν, hne, hrel⟩
    by_cases hν : ν ≠ 0
    · left
      refine ⟨-μ * ν⁻¹, funext fun k ↦ ?_⟩
      have hk := eq_neg_of_add_eq_zero_right (hrel k)
      calc β k = (β k * ν) * ν⁻¹ := by rw [mul_inv_cancel_right₀ hν]
        _ = -(α k * μ) * ν⁻¹ := by rw [hk]
        _ = α k * (-μ * ν⁻¹) := by simp [mul_assoc]
    · push Not at hν
      have hμ : μ ≠ 0 := hne.resolve_right (not_not.mpr hν)
      right
      refine ⟨0, funext fun k ↦ ?_⟩
      have hk : α k * μ = 0 := by simpa [hν] using hrel k
      simpa using (mul_eq_zero.mp hk).resolve_right hμ

/-- Whenever `α, β : Fin m → ℍ[ℝ]` solve the three underdetermined system equations for
`(κ₁, κ₂, A)`, `gramDiscriminantQuat κ₁ κ₂ A` equals
`‖star β ⬝ᵥ α‖ ^ 2 - (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2)`. -/
theorem gramDiscriminantQuat_eq_of_alpha_beta {m : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin m → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramDiscriminantQuat κ₁ κ₂ A =
      ‖star β ⬝ᵥ α‖ ^ 2 - (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) := by
  rw [gramDiscriminantQuat_eq_norm_sq_add, ← hαβ, hα, hβ]
  ring

/-- **Converse Cauchy–Schwarz bound**: if `α, β : Fin m → ℍ[ℝ]` satisfy the underdetermined system
for `(κ₁, κ₂, A)`, then `gramDiscriminantQuat κ₁ κ₂ A ≤ 0`. -/
theorem gramDiscriminantQuat_nonpos_of_alpha_beta {m : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin m → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramDiscriminantQuat κ₁ κ₂ A ≤ 0 := by
  rw [gramDiscriminantQuat_eq_of_alpha_beta hαβ hα hβ]
  linarith [norm_sq_star_dotProduct_le α β]

/-- When `m = 1` (`n = 2`), any solution `(α, β)` of the underdetermined system forces
`gramDiscriminantQuat κ₁ κ₂ A = 0`. -/
theorem gramDiscriminantQuat_eq_zero_of_alpha_beta_fin_one {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin 1 → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramDiscriminantQuat κ₁ κ₂ A = 0 := by
  rw [gramDiscriminantQuat_eq_of_alpha_beta hαβ hα hβ]
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, norm_star, mul_pow]
  ring

/-- For any solution `(α, β)` of the underdetermined system, `gramDiscriminantQuat κ₁ κ₂ A = 0`
holds if and only if `β = fun k ↦ α k * μ` or `α = fun k ↦ β k * ν` for right scalars `μ, ν ∈ ℍ[ℝ]`.
-/
theorem gramDiscriminantQuat_eq_zero_iff_of_alpha_beta {m : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin m → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramDiscriminantQuat κ₁ κ₂ A = 0 ↔
      (∃ μ : ℍ[ℝ], β = fun k ↦ α k * μ) ∨ (∃ ν : ℍ[ℝ], α = fun k ↦ β k * ν) := by
  rw [gramDiscriminantQuat_eq_of_alpha_beta hαβ hα hβ, sub_eq_zero, norm_sq_star_dotProduct_eq_iff]

/-- Right-linear dependence form of `gramDiscriminantQuat κ₁ κ₂ A = 0` for any solution `(α, β)` of
the underdetermined system. -/
theorem gramDiscriminantQuat_eq_zero_iff_exists_mul_add_eq_zero {m : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin m → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramDiscriminantQuat κ₁ κ₂ A = 0 ↔
      ∃ μ ν : ℍ[ℝ], (μ ≠ 0 ∨ ν ≠ 0) ∧ ∀ k, α k * μ + β k * ν = 0 := by
  rw [gramDiscriminantQuat_eq_of_alpha_beta hαβ hα hβ, sub_eq_zero,
    norm_sq_star_dotProduct_eq_iff_exists_mul_add_eq_zero]

private lemma sum_norm_sq_single {m : ℕ} (i : Fin m) (x : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i x : Fin m → ℍ[ℝ]) k‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_norm_sq_add_single {m : ℕ} {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (x y : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
      ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hk0, hk1]
  rw [hrest, add_zero]
  simp [h01, h01.symm]

/-- **Underdetermined system solver**: for `n ≥ 2`, `A ∈ [0, π / 2]`, `(κ₁ * star κ₂).re ≤ 0`, and
`(n = 2 ∧ gramDiscriminantQuat κ₁ κ₂ A = 0) ∨ (2 < n ∧ gramDiscriminantQuat κ₁ κ₂ A ≤ 0)`, there
exist `α, β : Fin (n - 1) → ℍ[ℝ]` satisfying `star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁`,
`∑ k, ‖α k‖ ^ 2 = 2 * cos A`, and `∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re`. -/
theorem exists_alpha_beta_of_gramDiscriminantQuat {n : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hn : 2 ≤ n) (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hre : (κ₁ * star κ₂).re ≤ 0)
    (hD : (n = 2 ∧ gramDiscriminantQuat κ₁ κ₂ A = 0) ∨
      (2 < n ∧ gramDiscriminantQuat κ₁ κ₂ A ≤ 0)) :
    ∃ α β : Fin (n - 1) → ℍ[ℝ],
      star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁ ∧
        (∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A) ∧
        (∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set w : ℍ[ℝ] := 1 + κ₂ * expIQuat (-A) - κ₁
  by_cases hApi : A = Real.pi / 2
  · subst hApi
    have hD_le : gramDiscriminantQuat κ₁ κ₂ (Real.pi / 2) ≤ 0 := by
      rcases hD with ⟨_, h0⟩ | ⟨_, hle⟩
      · exact h0.le
      · exact hle
    have hD0 : gramDiscriminantQuat κ₁ κ₂ (Real.pi / 2) = 0 :=
      le_antisymm hD_le (gramDiscriminantQuat_pi_div_two_nonneg κ₁ κ₂)
    have hw0 : w = 0 := by
      rw [gramDiscriminantQuat_pi_div_two_eq_zero_iff] at hD0
      simp [w, hD0]
    set s : ℝ := Real.sqrt (-2 * (κ₁ * star κ₂).re)
    refine ⟨0, Pi.single i₀ (s : ℍ[ℝ]), ?_, ?_, ?_⟩
    · simp [hw0]
    · simp [Real.cos_pi_div_two]
    · rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (by linarith)
  · have hA_lt : A < Real.pi / 2 := lt_of_le_of_ne hA.2 hApi
    have hcos_pos : 0 < Real.cos A :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hA.1, Real.pi_pos], hA_lt⟩
    have h2cos_pos : 0 < 2 * Real.cos A := by positivity
    set r : ℝ := Real.sqrt (2 * Real.cos A)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h2cos_pos
    have hr_sq : r ^ 2 = 2 * Real.cos A := Real.sq_sqrt h2cos_pos.le
    rcases hD with ⟨_, hD0⟩ | ⟨hn2, hD_le⟩
    · refine ⟨Pi.single i₀ (r : ℍ[ℝ]), Pi.single i₀ (r⁻¹ • star w), ?_, ?_, ?_⟩
      · rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, QuaternionAlgebra.star_smul,
          star_star, smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul,
          inv_mul_cancel₀ hr_pos.ne', one_smul]
      · rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hr_sq]
      · rw [sum_norm_sq_single, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star,
          inv_pow, hr_sq]
        rw [gramDiscriminantQuat_eq_norm_sq_add] at hD0
        have hw_sq : ‖w‖ ^ 2 = -4 * Real.cos A * (κ₁ * star κ₂).re := by linarith
        rw [hw_sq]
        field_simp [hcos_pos.ne']
        ring
    · let i₁ : Fin (n - 1) := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
      set D : ℝ := gramDiscriminantQuat κ₁ κ₂ A
      set u : ℝ := Real.sqrt (-D) / r
      refine ⟨Pi.single i₀ (r : ℍ[ℝ]),
        Pi.single i₀ (r⁻¹ • star w) + Pi.single i₁ (u : ℍ[ℝ]), ?_, ?_, ?_⟩
      · rw [dotProduct_single, Pi.star_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h01, add_zero, QuaternionAlgebra.star_smul, star_star,
          smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul, inv_mul_cancel₀ hr_pos.ne',
          one_smul]
      · rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hr_sq]
      · rw [sum_norm_sq_add_single h01, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star,
          Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by linarith),
          inv_pow, hr_sq]
        have hD_eq : D = ‖w‖ ^ 2 + 4 * Real.cos A * (κ₁ * star κ₂).re :=
          gramDiscriminantQuat_eq_norm_sq_add κ₁ κ₂ A
        field_simp [hcos_pos.ne']
        linarith

/-- Complete solvability equivalence for the underdetermined `(α, β)` system when `n ≥ 2`,
`A ∈ [0, π / 2]`, and `(κ₁ * star κ₂).re ≤ 0`. -/
theorem exists_alpha_beta_iff_gramDiscriminantQuat {n : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hn : 2 ≤ n) (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hre : (κ₁ * star κ₂).re ≤ 0) :
    (∃ α β : Fin (n - 1) → ℍ[ℝ],
      star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁ ∧
        (∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A) ∧
        (∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re)) ↔
      if n = 2 then gramDiscriminantQuat κ₁ κ₂ A = 0
      else gramDiscriminantQuat κ₁ κ₂ A ≤ 0 := by
  constructor
  · rintro ⟨α, β, hαβ, hα, hβ⟩
    split_ifs with hn2
    · subst hn2
      exact gramDiscriminantQuat_eq_zero_of_alpha_beta_fin_one hαβ hα hβ
    · exact gramDiscriminantQuat_nonpos_of_alpha_beta hαβ hα hβ
  · intro hD
    refine exists_alpha_beta_of_gramDiscriminantQuat hn hA hre ?_
    by_cases hn2 : n = 2
    · exact Or.inl ⟨hn2, by simpa [hn2] using hD⟩
    · exact Or.inr ⟨by omega, by simpa [hn2] using hD⟩

/-- Direct specialization of `exists_alpha_beta_of_gramDiscriminantQuat` to parameters satisfying
`quatModuliCond n κ₁ κ₂ A` for `n ≥ 2`. -/
theorem exists_alpha_beta_of_quatModuliCond {n : ℕ} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hn : 2 ≤ n) (hmod : quatModuliCond n κ₁ κ₂ A) :
    ∃ α β : Fin (n - 1) → ℍ[ℝ],
      star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁ ∧
        (∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A) ∧
        (∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :=
  (exists_alpha_beta_iff_gramDiscriminantQuat hn hmod.1 hmod.2.1).mpr hmod.2.2.2.2.2

end Papers.arxiv_1505_01240
