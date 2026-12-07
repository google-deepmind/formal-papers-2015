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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_1505_01240.QuaternionSimilarity

/-!
# Canonical Quaternion Normalizers and Right Complex Coordinate Embeddings

Canonical unit-quaternion normalizers $\nu$ (`quatNu`) and $\sigma$ (`quatSigma`), right complex
coordinate embeddings $c + d\mathbf{j}$ (`κOfComplex`) and $c_1 + t\mathbf{j}$ (`κ₁OfCoord`), unit
complex phase quaternions $e^{\mathbf{i}\theta}$ (`expIQuat`), and right complex coordinate
product formulas for Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic
spaces* (`arXiv:1505.01240v2`). All results rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.quatNu`, `quatNu_def`, `normSq_quatNu`, `norm_quatNu`,
  `quatNu_ne_zero`, `quatNu_mem_unitary`, `star_quatNu`, `quatNu_conj`,
  `quatNu_mul_j_conj_of_re_nonpos`: the unit-quaternion normalizer $\nu : \mathbb{H} \to \mathbb{H}$
  rotating any quaternion into $\mathbb{R} + \mathbb{R}_{\ge 0}\mathbf{i}$.
* `Papers.arxiv_1505_01240.quatSigma`, `quatSigma_def`, `imJ_quatSigma`, `imK_quatSigma`,
  `quatSigma_sq_left`, `quatSigma_sq_right`, `normSq_quatSigma`, `norm_quatSigma`,
  `quatSigma_ne_zero`, `quatSigma_mem_unitary`, `star_quatSigma`, `quatSigma_commutes_ofComplex`,
  `quatSigma_conj_left`, `quatSigma_conj_right`: the complex unit-quaternion normalizer
  $\sigma : \mathbb{H} \times \mathbb{H} \to \mathbb{H}$.
* `Papers.arxiv_1505_01240.re_mul_star_complexCoord`, `re_star_mul_mul_exp_i`,
  `re_mul_star_exp_i`: real-part product identities in right complex coordinates.
* `Papers.arxiv_1505_01240.κOfComplex`, `κOfComplex_def`, `normSq_κOfComplex`,
  `norm_sq_κOfComplex`, `κ₁OfCoord`, `κ₁OfCoord_def`, `normSq_κ₁OfCoord`, `norm_sq_κ₁OfCoord`,
  `expIQuat`, `expIQuat_def`: right complex coordinate embeddings, norm-squared formulas,
  uniqueness of decomposition, injectivity on $[0, \pi / 2]$, and continuity.
-/

public section

open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

/-! ### 1. Private norm helpers -/

private lemma norm_sq_eq_normSq_quat (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

private lemma normSq_eq_one_iff_norm_eq_one (q : ℍ[ℝ]) : Quaternion.normSq q = 1 ↔ ‖q‖ = 1 := by
  rw [← norm_sq_eq_normSq_quat]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg q], fun h ↦ by rw [h, one_pow]⟩

private lemma norm_sq_complex_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### 2. Canonical normalization functions `quatNu` ($\nu$) and `quatSigma` ($\sigma$) -/

/-- Canonical unit-quaternion normalizer $\nu : \mathbb{H} \to \mathbb{H}$: conjugates any
quaternion `a = a₀ + a₁ i + a₂ j + a₃ k` into `a₀ + √(a₁² + a₂² + a₃²) i`. -/
noncomputable def quatNu (a : ℍ[ℝ]) : ℍ[ℝ] :=
  if a.imJ ^ 2 + a.imK ^ 2 ≠ 0 then
    let r : ℝ := Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)
    (Real.sqrt (2 * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) + 2 * a.imI * r))⁻¹ •
      ⟨r + a.imI, 0, -a.imK, a.imJ⟩
  else if a.imI < 0 then ⟨0, 0, 1, 0⟩ else 1

/-- Defining formula for `quatNu`. -/
theorem quatNu_def (a : ℍ[ℝ]) : quatNu a =
    if a.imJ ^ 2 + a.imK ^ 2 ≠ 0 then
      let r : ℝ := Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)
      (Real.sqrt (2 * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) + 2 * a.imI * r))⁻¹ •
        ⟨r + a.imI, 0, -a.imK, a.imJ⟩
    else if a.imI < 0 then ⟨0, 0, 1, 0⟩ else 1 := by rfl

private lemma quatNu_denom_pos {a : ℍ[ℝ]} (h : a.imJ ^ 2 + a.imK ^ 2 ≠ 0) :
    0 < 2 * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) +
      2 * a.imI * Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) := by
  set s := a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2; set r := Real.sqrt s
  have hjk : 0 < a.imJ ^ 2 + a.imK ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  have hs_pos : 0 < s := by nlinarith [sq_nonneg a.imI]
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have h1 : |a.imI| ^ 2 < r ^ 2 := by rw [sq_abs]; linarith
  have habs : |a.imI| < r := by nlinarith [abs_nonneg a.imI]
  rw [show 2 * s + 2 * a.imI * r = 2 * r * (r + a.imI) by nlinarith]
  exact mul_pos (mul_pos zero_lt_two hr_pos) (by linarith [(abs_lt.mp habs).1])

/-- Reduced norm squared of `quatNu a` is `1`. -/
@[simp]
theorem normSq_quatNu (a : ℍ[ℝ]) : Quaternion.normSq (quatNu a) = 1 := by
  rw [quatNu_def]; split_ifs with hjk hi
  · set s := a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2; set r := Real.sqrt s
    have hr_sq : r ^ 2 = s := Real.sq_sqrt (by positivity)
    have hd_pos : 0 < 2 * s + 2 * a.imI * r := quatNu_denom_pos hjk
    rw [Quaternion.normSq_smul, inv_pow, Real.sq_sqrt hd_pos.le, Quaternion.normSq_def']
    simp only; rw [show (r + a.imI) ^ 2 + 0 ^ 2 + (-a.imK) ^ 2 + a.imJ ^ 2 =
      2 * s + 2 * a.imI * r by nlinarith, inv_mul_cancel₀ hd_pos.ne']
  · rw [Quaternion.normSq_def']; norm_num
  · simp

/-- Norm of `quatNu a` is `1`. -/
@[simp]
theorem norm_quatNu (a : ℍ[ℝ]) : ‖quatNu a‖ = 1 :=
  (normSq_eq_one_iff_norm_eq_one _).mp (normSq_quatNu a)

/-- `quatNu a` is never zero. -/
theorem quatNu_ne_zero (a : ℍ[ℝ]) : quatNu a ≠ 0 := fun h0 ↦ by
  have := norm_quatNu a; rw [h0, norm_zero] at this; norm_num at this

/-- `quatNu a` belongs to `unitary ℍ[ℝ]`. -/
theorem quatNu_mem_unitary (a : ℍ[ℝ]) : quatNu a ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (normSq_quatNu a)

/-- The conjugate `star (quatNu a)` equals `(quatNu a)⁻¹`. -/
theorem star_quatNu (a : ℍ[ℝ]) : star (quatNu a) = (quatNu a)⁻¹ := by
  rw [Quaternion.inv_def, normSq_quatNu, inv_one, one_smul]

/-- Conjugation property of `quatNu`: `(quatNu a)⁻¹ * a * quatNu a` equals
`⟨a.re, √(a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2), 0, 0⟩`. -/
theorem quatNu_conj (a : ℍ[ℝ]) :
    (quatNu a)⁻¹ * a * quatNu a =
      ⟨a.re, Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2), 0, 0⟩ := by
  rw [← star_quatNu, quatNu_def]
  split_ifs with hjk hi
  · set s := a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2; set r := Real.sqrt s
    have hr_sq : r ^ 2 = s := Real.sq_sqrt (by positivity)
    have hd_pos : 0 < 2 * s + 2 * a.imI * r := quatNu_denom_pos hjk
    set c : ℝ := (Real.sqrt (2 * s + 2 * a.imI * r))⁻¹
    set q : ℍ[ℝ] := ⟨r + a.imI, 0, -a.imK, a.imJ⟩
    change star (c • q) * a * (c • q) = ⟨a.re, r, 0, 0⟩
    rw [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq,
      show c ^ 2 = (2 * s + 2 * a.imI * r)⁻¹ by simp [c, Real.sq_sqrt hd_pos.le]]
    have hs_eq : s = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := rfl
    have hcoords : star q * a * q =
        ⟨a.re * (2 * s + 2 * a.imI * r), r * (2 * s + 2 * a.imI * r), 0, 0⟩ := by
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      · linear_combination a.re * hr_sq - a.re * hs_eq
      · linear_combination -a.imI * hr_sq + a.imI * hs_eq
      · linear_combination a.imJ * hr_sq - a.imJ * hs_eq
      · linear_combination a.imK * hr_sq - a.imK * hs_eq
    rw [hcoords]; ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, mul_zero] <;>
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
  · push Not at hjk
    have hj0 : a.imJ = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    have hk0 : a.imK = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    rw [hj0, hk0, show a.imI ^ 2 + 0 ^ 2 + 0 ^ 2 = a.imI ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_neg hi]; ext <;> simp [hj0, hk0]
  · push Not at hjk hi
    have hj0 : a.imJ = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    have hk0 : a.imK = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    rw [hj0, hk0, show a.imI ^ 2 + 0 ^ 2 + 0 ^ 2 = a.imI ^ 2 by ring, Real.sqrt_sq hi]
    ext <;> simp [hj0, hk0]

/-- For a unit quaternion `a` (`‖a‖ = 1`) with `a.re ≤ 0`, conjugating `a` by `quatNu a * j`
produces `-⟨cos θ, sin θ, 0, 0⟩` where `θ = arccos (-a.re) ∈ [0, π / 2]`. -/
theorem quatNu_mul_j_conj_of_re_nonpos {a : ℍ[ℝ]} (ha_re : a.re ≤ 0) (ha_norm : ‖a‖ = 1) :
    let q : ℍ[ℝ] := quatNu a * ⟨0, 0, 1, 0⟩
    q⁻¹ * a * q = -⟨Real.cos (Real.arccos (-a.re)), Real.sin (Real.arccos (-a.re)), 0, 0⟩ ∧
      Real.arccos (-a.re) ∈ Set.Icc 0 (Real.pi / 2) := by
  intro q; have hdef := Quaternion.normSq_def' a
  rw [(normSq_eq_one_iff_norm_eq_one a).mpr ha_norm] at hdef
  have hre_ge : -1 ≤ a.re := by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  have hsin : Real.sin (Real.arccos (-a.re)) = Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  refine ⟨?_, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by linarith)⟩⟩
  rw [show q⁻¹ * a * q = (⟨0, 0, -1, 0⟩ : ℍ[ℝ]) * ((quatNu a)⁻¹ * a * quatNu a) * ⟨0, 0, 1, 0⟩ by
    change (quatNu a * ⟨0, 0, 1, 0⟩)⁻¹ * a * (quatNu a * ⟨0, 0, 1, 0⟩) = _
    rw [mul_inv_rev, show (⟨0, 0, 1, 0⟩ : ℍ[ℝ])⁻¹ = ⟨0, 0, -1, 0⟩ by
      rw [Quaternion.inv_def, Quaternion.normSq_def']; ext <;> simp]; simp only [mul_assoc],
    quatNu_conj, Real.cos_arccos (by linarith) (by linarith), hsin]; ext <;> simp

private noncomputable def unitComplexSqrt (x y : ℝ) : ℂ :=
  Complex.exp (((Complex.arg (⟨x, y⟩ : ℂ) / 2 : ℝ) : ℂ) * Complex.I)

private lemma unitComplexSqrt_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    unitComplexSqrt x y ^ 2 = ((Real.sqrt (x ^ 2 + y ^ 2))⁻¹ : ℝ) • (⟨x, y⟩ : ℂ) := by
  set z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have hz_norm_ne : ‖z‖ ≠ 0 :=
    hz_norm ▸ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)).ne'
  have hexp : Complex.exp (Complex.arg z * Complex.I) = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
    calc Complex.exp (Complex.arg z * Complex.I)
        = ((‖z‖⁻¹ : ℝ) : ℂ) * ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hz_norm_ne,
              Complex.ofReal_one, one_mul]
      _ = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by rw [Complex.norm_mul_exp_arg_mul_I]
  rw [unitComplexSqrt, sq, ← Complex.exp_add,
    show ((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I + ((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I =
      (Complex.arg z : ℂ) * Complex.I by push_cast; ring, hexp, hz_norm, Complex.real_smul]

private lemma normSq_unitComplexSqrt (x y : ℝ) : Complex.normSq (unitComplexSqrt x y) = 1 := by
  rw [unitComplexSqrt, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma normSq_ofComplex_unitComplexSqrt (x y : ℝ) :
    Quaternion.normSq (Quaternion.ofComplex (unitComplexSqrt x y)) = 1 := by
  have h := normSq_unitComplexSqrt x y; rw [Complex.normSq_apply] at h; rw [Quaternion.normSq_def']
  simp only [Quaternion.coe_ofComplex, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]; linarith

/-- Canonical complex unit-quaternion normalizer $\sigma : \mathbb{H} \times \mathbb{H} \to
\mathbb{H}$: lies in $\mathbb{C} \subseteq \mathbb{H}$ and rotates the `(j, k)`-plane of `a`
(or of `b` when `a ∈ ℂ`) onto the nonnegative `j`-axis. -/
noncomputable def quatSigma (a b : ℍ[ℝ]) : ℍ[ℝ] :=
  if a.imJ ^ 2 + a.imK ^ 2 ≠ 0 then Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK)
  else if b.imJ ^ 2 + b.imK ^ 2 ≠ 0 then Quaternion.ofComplex (unitComplexSqrt b.imJ b.imK)
  else 1

/-- Defining formula for `quatSigma`. -/
theorem quatSigma_def (a b : ℍ[ℝ]) : quatSigma a b =
    if a.imJ ^ 2 + a.imK ^ 2 ≠ 0 then
      Quaternion.ofComplex (Complex.exp (((Complex.arg (⟨a.imJ, a.imK⟩ : ℂ) / 2 : ℝ) : ℂ) *
        Complex.I))
    else if b.imJ ^ 2 + b.imK ^ 2 ≠ 0 then
      Quaternion.ofComplex (Complex.exp (((Complex.arg (⟨b.imJ, b.imK⟩ : ℂ) / 2 : ℝ) : ℂ) *
        Complex.I))
    else 1 := by rfl

private lemma quatSigma_eq (a b : ℍ[ℝ]) : quatSigma a b =
    if a.imJ ^ 2 + a.imK ^ 2 ≠ 0 then Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK)
    else if b.imJ ^ 2 + b.imK ^ 2 ≠ 0 then Quaternion.ofComplex (unitComplexSqrt b.imJ b.imK)
    else 1 := by rfl

/-- The `j`-component of `quatSigma a b` vanishes. -/
@[simp]
theorem imJ_quatSigma (a b : ℍ[ℝ]) : (quatSigma a b).imJ = 0 := by
  rw [quatSigma_eq]; split_ifs <;> simp

/-- The `k`-component of `quatSigma a b` vanishes. -/
@[simp]
theorem imK_quatSigma (a b : ℍ[ℝ]) : (quatSigma a b).imK = 0 := by
  rw [quatSigma_eq]; split_ifs <;> simp

/-- Square of `quatSigma a b` in the primary branch `a.imJ ^ 2 + a.imK ^ 2 ≠ 0`. -/
theorem quatSigma_sq_left {a : ℍ[ℝ]} (b : ℍ[ℝ]) (ha : a.imJ ^ 2 + a.imK ^ 2 ≠ 0) :
    quatSigma a b ^ 2 =
      (Real.sqrt (a.imJ ^ 2 + a.imK ^ 2))⁻¹ • (⟨a.imJ, a.imK, 0, 0⟩ : ℍ[ℝ]) := by
  rw [show quatSigma a b = Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK) by
      simp [quatSigma_eq, ha], ← map_pow, unitComplexSqrt_sq ha]
  ext <;> simp [Complex.real_smul]

/-- Square of `quatSigma a b` in the secondary branch `a.imJ ^ 2 + a.imK ^ 2 = 0` and
`b.imJ ^ 2 + b.imK ^ 2 ≠ 0`. -/
theorem quatSigma_sq_right {a b : ℍ[ℝ]}
    (ha : a.imJ ^ 2 + a.imK ^ 2 = 0) (hb : b.imJ ^ 2 + b.imK ^ 2 ≠ 0) :
    quatSigma a b ^ 2 =
      (Real.sqrt (b.imJ ^ 2 + b.imK ^ 2))⁻¹ • (⟨b.imJ, b.imK, 0, 0⟩ : ℍ[ℝ]) := by
  rw [show quatSigma a b = Quaternion.ofComplex (unitComplexSqrt b.imJ b.imK) by
      simp [quatSigma_eq, ha, hb], ← map_pow, unitComplexSqrt_sq hb]
  ext <;> simp [Complex.real_smul]

/-- Reduced norm squared of `quatSigma a b` is `1`. -/
@[simp]
theorem normSq_quatSigma (a b : ℍ[ℝ]) : Quaternion.normSq (quatSigma a b) = 1 := by
  rw [quatSigma_eq]; split_ifs <;> [exact normSq_ofComplex_unitComplexSqrt _ _;
    exact normSq_ofComplex_unitComplexSqrt _ _; simp]

/-- Norm of `quatSigma a b` is `1`. -/
@[simp]
theorem norm_quatSigma (a b : ℍ[ℝ]) : ‖quatSigma a b‖ = 1 :=
  (normSq_eq_one_iff_norm_eq_one _).mp (normSq_quatSigma a b)

/-- `quatSigma a b` is never zero. -/
theorem quatSigma_ne_zero (a b : ℍ[ℝ]) : quatSigma a b ≠ 0 := fun h0 ↦ by
  have := norm_quatSigma a b; rw [h0, norm_zero] at this; norm_num at this

/-- `quatSigma a b` belongs to `unitary ℍ[ℝ]`. -/
theorem quatSigma_mem_unitary (a b : ℍ[ℝ]) : quatSigma a b ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (normSq_quatSigma a b)

/-- The conjugate `star (quatSigma a b)` equals `(quatSigma a b)⁻¹`. -/
theorem star_quatSigma (a b : ℍ[ℝ]) : star (quatSigma a b) = (quatSigma a b)⁻¹ := by
  rw [Quaternion.inv_def, normSq_quatSigma, inv_one, one_smul]

/-- `quatSigma a b` commutes with every embedded complex number `ofComplex z`. -/
theorem quatSigma_commutes_ofComplex (a b : ℍ[ℝ]) (z : ℂ) :
    quatSigma a b * Quaternion.ofComplex z = Quaternion.ofComplex z * quatSigma a b := by
  ext <;> simp <;> ring

private lemma conj_unitComplexSqrt_apply (a : ℍ[ℝ]) (h : a.imJ ^ 2 + a.imK ^ 2 ≠ 0) :
    (Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK))⁻¹ * a *
      Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK) =
      ⟨a.re, a.imI, Real.sqrt (a.imJ ^ 2 + a.imK ^ 2), 0⟩ := by
  set z : ℂ := unitComplexSqrt a.imJ a.imK
  rw [show (Quaternion.ofComplex z)⁻¹ = Quaternion.ofComplex (star z) by
    rw [Quaternion.inv_def, normSq_ofComplex_unitComplexSqrt, inv_one, one_smul]; ext <;> simp]
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, normSq_unitComplexSqrt, Complex.ofReal_one]
  have hconj_eq : Quaternion.ofComplex (star z) * a * Quaternion.ofComplex z =
      Quaternion.ofComplex (Quaternion.cFst a) +
        Quaternion.ofComplex (star z ^ 2 * Quaternion.cSnd a) * ⟨0, 0, 1, 0⟩ := by
    apply Quaternion.ext_cFst_cSnd <;> simp only [Quaternion.cFst_mul, Quaternion.cSnd_mul,
      Quaternion.cFst_add, Quaternion.cSnd_add, Quaternion.coe_ofComplex,
      Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex, Quaternion.cFst_j, Quaternion.cSnd_j,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, star_zero]
    · rw [mul_comm (star z), mul_assoc, hzz, mul_one]
    · rw [mul_comm (star z * Quaternion.cSnd a), ← mul_assoc, ← sq]
  have hr_pos : 0 < Real.sqrt (a.imJ ^ 2 + a.imK ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)
  have hsq : z ^ 2 = ((Real.sqrt (a.imJ ^ 2 + a.imK ^ 2))⁻¹ : ℝ) • Quaternion.cSnd a := by
    simpa [Quaternion.cSnd_def] using unitComplexSqrt_sq h
  have hstar_sq : star z ^ 2 * Quaternion.cSnd a =
      ((Real.sqrt (a.imJ ^ 2 + a.imK ^ 2) : ℝ) : ℂ) := by
    rw [← star_pow, hsq, star_smul, star_trivial, smul_mul_assoc, Complex.star_def,
      mul_comm (starRingEnd ℂ (Quaternion.cSnd a)), Complex.mul_conj, Complex.normSq_apply,
      Complex.real_smul]
    simp only [Quaternion.cSnd_re, Quaternion.cSnd_im, ← Complex.ofReal_mul]; congr 1
    rw [show a.imJ * a.imJ + a.imK * a.imK = Real.sqrt (a.imJ ^ 2 + a.imK ^ 2) ^ 2 by
      rw [Real.sq_sqrt (by positivity)]; ring]; field_simp [hr_pos.ne']
  rw [hconj_eq, hstar_sq]; ext <;> simp

/-- Left conjugation property of `quatSigma`: when `a.imJ ^ 2 + a.imK ^ 2 ≠ 0`,
`(quatSigma a b)⁻¹ * a * quatSigma a b = ⟨a.re, a.imI, √(a.imJ ^ 2 + a.imK ^ 2), 0⟩`. -/
theorem quatSigma_conj_left {a : ℍ[ℝ]} (b : ℍ[ℝ]) (ha : a.imJ ^ 2 + a.imK ^ 2 ≠ 0) :
    (quatSigma a b)⁻¹ * a * quatSigma a b =
      ⟨a.re, a.imI, Real.sqrt (a.imJ ^ 2 + a.imK ^ 2), 0⟩ := by
  rw [show quatSigma a b = Quaternion.ofComplex (unitComplexSqrt a.imJ a.imK) by
    simp [quatSigma_eq, ha]]; exact conj_unitComplexSqrt_apply a ha

/-- Right conjugation property of `quatSigma`: when `a.imJ ^ 2 + a.imK ^ 2 = 0` and
`b.imJ ^ 2 + b.imK ^ 2 ≠ 0`,
`(quatSigma a b)⁻¹ * b * quatSigma a b = ⟨b.re, b.imI, √(b.imJ ^ 2 + b.imK ^ 2), 0⟩`. -/
theorem quatSigma_conj_right {a b : ℍ[ℝ]}
    (ha : a.imJ ^ 2 + a.imK ^ 2 = 0) (hb : b.imJ ^ 2 + b.imK ^ 2 ≠ 0) :
    (quatSigma a b)⁻¹ * b * quatSigma a b =
      ⟨b.re, b.imI, Real.sqrt (b.imJ ^ 2 + b.imK ^ 2), 0⟩ := by
  rw [show quatSigma a b = Quaternion.ofComplex (unitComplexSqrt b.imJ b.imK) by
    simp [quatSigma_eq, ha, hb]]; exact conj_unitComplexSqrt_apply b hb

/-! ### 3. Right complex coordinate product identities -/

/-- Complex coordinate formula for `(κ₁ * star κ₂).re` when `κ₁ = c₁ + t j` and `κ₂ = c₂ + c₃ j`. -/
theorem re_mul_star_complexCoord (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    let κ₁ : ℍ[ℝ] := Quaternion.ofComplex c₁ + (t : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩
    let κ₂ : ℍ[ℝ] := Quaternion.ofComplex c₂ + Quaternion.ofComplex c₃ * ⟨0, 0, 1, 0⟩
    (κ₁ * star κ₂).re = (c₁ * star c₂).re + t * c₃.re := by
  intro κ₁ κ₂; rw [← Quaternion.cFst_re]
  simp only [κ₁, κ₂, Quaternion.cFst_mul, Quaternion.cSnd_mul, Quaternion.cFst_add,
    Quaternion.cSnd_add, Quaternion.cFst_star, Quaternion.cSnd_star, Quaternion.coe_ofComplex,
    Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex, Quaternion.cFst_coe,
    Quaternion.cSnd_coe, Quaternion.cFst_j, Quaternion.cSnd_j, mul_zero, zero_mul, add_zero,
    zero_add, mul_one, star_zero, sub_zero, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]; ring

private lemma ofComplex_exp_mul_I (θ : ℝ) :
    (⟨Real.cos θ, Real.sin θ, 0, 0⟩ : ℍ[ℝ]) =
      Quaternion.ofComplex (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Complex coordinate formula for `(star κ₁ * κ₂ * e^{iθ}).re` when `κ₁ = c₁ + t j`,
`κ₂ = c₂ + c₃ j`, and `e^{iθ} = ⟨cos θ, sin θ, 0, 0⟩`. -/
theorem re_star_mul_mul_exp_i (c₁ c₂ c₃ : ℂ) (t θ : ℝ) :
    let κ₁ : ℍ[ℝ] := Quaternion.ofComplex c₁ + (t : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩
    let κ₂ : ℍ[ℝ] := Quaternion.ofComplex c₂ + Quaternion.ofComplex c₃ * ⟨0, 0, 1, 0⟩
    let eθ : ℍ[ℝ] := ⟨Real.cos θ, Real.sin θ, 0, 0⟩
    (star κ₁ * κ₂ * eθ).re =
      ((star c₁ * c₂ + (t : ℂ) * star c₃) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
  intro κ₁ κ₂ eθ; rw [show eθ = _ from ofComplex_exp_mul_I θ, ← Quaternion.cFst_re]
  simp only [κ₁, κ₂, Quaternion.cFst_mul, Quaternion.cSnd_mul, Quaternion.cFst_add,
    Quaternion.cSnd_add, Quaternion.cFst_star, Quaternion.cSnd_star, Quaternion.coe_ofComplex,
    Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex, Quaternion.cFst_coe,
    Quaternion.cSnd_coe, Quaternion.cFst_j, Quaternion.cSnd_j, mul_zero, zero_mul, add_zero,
    zero_add, mul_one, star_zero, sub_zero, neg_mul, sub_neg_eq_add]

/-- Complex coordinate formula for `(κ₂ * star e^{iθ}).re` when `κ₂ = c₂ + c₃ j` and
`e^{iθ} = ⟨cos θ, sin θ, 0, 0⟩`. -/
theorem re_mul_star_exp_i (c₂ c₃ : ℂ) (θ : ℝ) :
    let κ₂ : ℍ[ℝ] := Quaternion.ofComplex c₂ + Quaternion.ofComplex c₃ * ⟨0, 0, 1, 0⟩
    let eθ : ℍ[ℝ] := ⟨Real.cos θ, Real.sin θ, 0, 0⟩
    (κ₂ * star eθ).re = (c₂ * Complex.exp (-((θ : ℂ) * Complex.I))).re := by
  intro κ₂ eθ
  rw [show star eθ = Quaternion.ofComplex (Complex.exp (-((θ : ℂ) * Complex.I))) by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← ofComplex_exp_mul_I (-θ)]; ext <;> simp [eθ], ← Quaternion.cFst_re]
  simp only [κ₂, Quaternion.cFst_mul, Quaternion.cSnd_mul, Quaternion.cFst_add,
    Quaternion.cSnd_add, Quaternion.coe_ofComplex, Quaternion.cFst_coeComplex,
    Quaternion.cSnd_coeComplex, Quaternion.cFst_j, Quaternion.cSnd_j, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, star_zero, sub_zero]

/-! ### 4. Right complex coordinate embeddings `κOfComplex`, `κ₁OfCoord`, and `expIQuat` -/

/-- Right complex coordinate embedding sending `(c, d) ∈ ℂ × ℂ` to `c + d j ∈ ℍ[ℝ]`. -/
def κOfComplex (c d : ℂ) : ℍ[ℝ] :=
  Quaternion.ofComplex c + Quaternion.ofComplex d * ⟨0, 0, 1, 0⟩

/-- Defining formula for `κOfComplex`. -/
theorem κOfComplex_def (c d : ℂ) :
    κOfComplex c d = Quaternion.ofComplex c + Quaternion.ofComplex d * ⟨0, 0, 1, 0⟩ := by
  rfl

/-- Real part of `κOfComplex c d`. -/
@[simp]
theorem re_κOfComplex (c d : ℂ) : (κOfComplex c d).re = c.re := by simp [κOfComplex_def]

/-- `i`-component of `κOfComplex c d`. -/
@[simp]
theorem imI_κOfComplex (c d : ℂ) : (κOfComplex c d).imI = c.im := by simp [κOfComplex_def]

/-- `j`-component of `κOfComplex c d`. -/
@[simp]
theorem imJ_κOfComplex (c d : ℂ) : (κOfComplex c d).imJ = d.re := by simp [κOfComplex_def]

/-- `k`-component of `κOfComplex c d`. -/
@[simp]
theorem imK_κOfComplex (c d : ℂ) : (κOfComplex c d).imK = d.im := by simp [κOfComplex_def]

/-- First right complex coordinate `cFst (κOfComplex c d)` equals `c`. -/
@[simp]
theorem cFst_κOfComplex (c d : ℂ) : Quaternion.cFst (κOfComplex c d) = c := by
  apply Complex.ext <;> simp

/-- Second right complex coordinate `cSnd (κOfComplex c d)` equals `d`. -/
@[simp]
theorem cSnd_κOfComplex (c d : ℂ) : Quaternion.cSnd (κOfComplex c d) = d := by
  apply Complex.ext <;> simp

/-- Reconstructing any quaternion from `(cFst q, cSnd q)` via `κOfComplex`. -/
@[simp]
theorem κOfComplex_cFst_cSnd (q : ℍ[ℝ]) :
    κOfComplex (Quaternion.cFst q) (Quaternion.cSnd q) = q :=
  Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j q

/-- `κOfComplex 0 0` is zero. -/
@[simp]
theorem κOfComplex_zero_zero : κOfComplex 0 0 = 0 := by ext <;> simp

/-- Injectivity equivalence for `κOfComplex`. -/
@[simp]
theorem κOfComplex_inj {c d c' d' : ℂ} :
    κOfComplex c d = κOfComplex c' d' ↔ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hc, hd⟩ ↦ by rw [hc, hd]⟩
  · simpa using congrArg Quaternion.cFst h
  · simpa using congrArg Quaternion.cSnd h

/-- `κOfComplex c d = 0` holds if and only if `c = 0` and `d = 0`. -/
@[simp]
theorem κOfComplex_eq_zero_iff {c d : ℂ} : κOfComplex c d = 0 ↔ c = 0 ∧ d = 0 := by
  rw [← κOfComplex_zero_zero, κOfComplex_inj]

/-- Reduced norm squared of `κOfComplex c d` equals `‖c‖ ^ 2 + ‖d‖ ^ 2`. -/
theorem normSq_κOfComplex (c d : ℂ) :
    Quaternion.normSq (κOfComplex c d) = ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [Quaternion.normSq_def', norm_sq_complex_coords, norm_sq_complex_coords]
  simp only [re_κOfComplex, imI_κOfComplex, imJ_κOfComplex, imK_κOfComplex]; ring

/-- Norm squared of `κOfComplex c d` equals `‖c‖ ^ 2 + ‖d‖ ^ 2`. -/
theorem norm_sq_κOfComplex (c d : ℂ) : ‖κOfComplex c d‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [norm_sq_eq_normSq_quat, normSq_κOfComplex]

/-- `κOfComplex c d ≠ 0` holds if and only if `‖c‖ ^ 2 + ‖d‖ ^ 2 ≠ 0`. -/
theorem κOfComplex_ne_zero_iff {c d : ℂ} :
    κOfComplex c d ≠ 0 ↔ ‖c‖ ^ 2 + ‖d‖ ^ 2 ≠ 0 := by
  rw [← norm_ne_zero_iff]
  refine ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h ?_⟩
  · have hsq := norm_sq_κOfComplex c d; nlinarith [norm_nonneg (κOfComplex c d)]
  · rw [← norm_sq_κOfComplex, h0, zero_pow two_ne_zero]

/-- Every real quaternion decomposes uniquely as `κOfComplex c d` for `(c, d) ∈ ℂ × ℂ`. -/
theorem existsUnique_κOfComplex (q : ℍ[ℝ]) : ∃! p : ℂ × ℂ, κOfComplex p.1 p.2 = q := by
  refine ⟨(Quaternion.cFst q, Quaternion.cSnd q), κOfComplex_cFst_cSnd q, ?_⟩
  rintro ⟨c, d⟩ hcd; rw [← hcd, cFst_κOfComplex, cSnd_κOfComplex]

/-- Continuity of `p ↦ κOfComplex p.1 p.2` on `ℂ × ℂ`. -/
theorem continuous_κOfComplex : Continuous fun p : ℂ × ℂ ↦ κOfComplex p.1 p.2 := by
  have hcont : Continuous Quaternion.ofComplex :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  exact (hcont.comp continuous_fst).add ((hcont.comp continuous_snd).mul continuous_const)

/-- First normalized off-diagonal quaternion coordinate sending `(c₁, t) ∈ ℂ × ℝ` to
`c₁ + t j ∈ ℍ[ℝ]`. -/
def κ₁OfCoord (c₁ : ℂ) (t : ℝ) : ℍ[ℝ] :=
  Quaternion.ofComplex c₁ + (t : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩

/-- Defining formula for `κ₁OfCoord`. -/
theorem κ₁OfCoord_def (c₁ : ℂ) (t : ℝ) :
    κ₁OfCoord c₁ t = Quaternion.ofComplex c₁ + (t : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ := by
  rfl

/-- `κ₁OfCoord c₁ t` agrees with `κOfComplex c₁ t`. -/
theorem κ₁OfCoord_eq_κOfComplex (c₁ : ℂ) (t : ℝ) :
    κ₁OfCoord c₁ t = κOfComplex c₁ (t : ℂ) := by
  ext <;> simp [κ₁OfCoord_def, κOfComplex_def]

/-- Real part of `κ₁OfCoord c₁ t`. -/
@[simp]
theorem re_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : (κ₁OfCoord c₁ t).re = c₁.re := by simp [κ₁OfCoord_def]

/-- `i`-component of `κ₁OfCoord c₁ t`. -/
@[simp]
theorem imI_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : (κ₁OfCoord c₁ t).imI = c₁.im := by simp [κ₁OfCoord_def]

/-- `j`-component of `κ₁OfCoord c₁ t`. -/
@[simp]
theorem imJ_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : (κ₁OfCoord c₁ t).imJ = t := by simp [κ₁OfCoord_def]

/-- `k`-component of `κ₁OfCoord c₁ t` vanishes. -/
@[simp]
theorem imK_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : (κ₁OfCoord c₁ t).imK = 0 := by simp [κ₁OfCoord_def]

/-- First right complex coordinate `cFst (κ₁OfCoord c₁ t)` equals `c₁`. -/
@[simp]
theorem cFst_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : Quaternion.cFst (κ₁OfCoord c₁ t) = c₁ := by
  apply Complex.ext <;> simp

/-- Second right complex coordinate `cSnd (κ₁OfCoord c₁ t)` equals `(t : ℂ)`. -/
@[simp]
theorem cSnd_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : Quaternion.cSnd (κ₁OfCoord c₁ t) = (t : ℂ) := by
  apply Complex.ext <;> simp

/-- `κ₁OfCoord 0 0` is zero. -/
@[simp]
theorem κ₁OfCoord_zero_zero : κ₁OfCoord 0 0 = 0 := by ext <;> simp

/-- Injectivity equivalence for `κ₁OfCoord`. -/
@[simp]
theorem κ₁OfCoord_inj {c₁ c₁' : ℂ} {t t' : ℝ} :
    κ₁OfCoord c₁ t = κ₁OfCoord c₁' t' ↔ c₁ = c₁' ∧ t = t' := by
  rw [κ₁OfCoord_eq_κOfComplex, κ₁OfCoord_eq_κOfComplex, κOfComplex_inj, Complex.ofReal_inj]

/-- `κ₁OfCoord c₁ t = 0` holds if and only if `c₁ = 0` and `t = 0`. -/
@[simp]
theorem κ₁OfCoord_eq_zero_iff {c₁ : ℂ} {t : ℝ} :
    κ₁OfCoord c₁ t = 0 ↔ c₁ = 0 ∧ t = 0 := by
  rw [← κ₁OfCoord_zero_zero, κ₁OfCoord_inj]

/-- Reduced norm squared of `κ₁OfCoord c₁ t` equals `‖c₁‖ ^ 2 + t ^ 2`. -/
theorem normSq_κ₁OfCoord (c₁ : ℂ) (t : ℝ) :
    Quaternion.normSq (κ₁OfCoord c₁ t) = ‖c₁‖ ^ 2 + t ^ 2 := by
  rw [κ₁OfCoord_eq_κOfComplex, normSq_κOfComplex, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Norm squared of `κ₁OfCoord c₁ t` equals `‖c₁‖ ^ 2 + t ^ 2`. -/
theorem norm_sq_κ₁OfCoord (c₁ : ℂ) (t : ℝ) : ‖κ₁OfCoord c₁ t‖ ^ 2 = ‖c₁‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_normSq_quat, normSq_κ₁OfCoord]

/-- `κ₁OfCoord c₁ t ≠ 0` holds if and only if `‖c₁‖ ^ 2 + t ^ 2 ≠ 0`. -/
theorem κ₁OfCoord_ne_zero_iff {c₁ : ℂ} {t : ℝ} :
    κ₁OfCoord c₁ t ≠ 0 ↔ ‖c₁‖ ^ 2 + t ^ 2 ≠ 0 := by
  rw [← norm_ne_zero_iff]
  refine ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h ?_⟩
  · have hsq := norm_sq_κ₁OfCoord c₁ t; nlinarith [norm_nonneg (κ₁OfCoord c₁ t)]
  · rw [← norm_sq_κ₁OfCoord, h0, zero_pow two_ne_zero]

/-- Any quaternion `q` with `q.imK = 0` equals `κ₁OfCoord (Quaternion.cFst q) q.imJ`. -/
theorem κ₁OfCoord_cFst_imJ {q : ℍ[ℝ]} (hK : q.imK = 0) :
    κ₁OfCoord (Quaternion.cFst q) q.imJ = q := by
  ext <;> simp [hK]

/-- A quaternion `q` has the form `κ₁OfCoord c₁ t` with `0 ≤ t` if and only if `q.imK = 0` and
`0 ≤ q.imJ`. -/
theorem exists_κ₁OfCoord_iff (q : ℍ[ℝ]) :
    (∃ c₁ : ℂ, ∃ t : ℝ, 0 ≤ t ∧ q = κ₁OfCoord c₁ t) ↔ q.imK = 0 ∧ 0 ≤ q.imJ := by
  refine ⟨?_, fun ⟨hK, hJ⟩ ↦ ⟨Quaternion.cFst q, q.imJ, hJ, (κ₁OfCoord_cFst_imJ hK).symm⟩⟩
  rintro ⟨c₁, t, ht, rfl⟩
  exact ⟨imK_κ₁OfCoord c₁ t, by simpa using ht⟩

/-- Every quaternion `q` satisfying `q.imK = 0` and `0 ≤ q.imJ` decomposes uniquely as
`κ₁OfCoord c₁ t` with `0 ≤ t`. -/
theorem existsUnique_κ₁OfCoord {q : ℍ[ℝ]} (hK : q.imK = 0) (hJ : 0 ≤ q.imJ) :
    ∃! p : ℂ × ℝ, 0 ≤ p.2 ∧ κ₁OfCoord p.1 p.2 = q := by
  refine ⟨(Quaternion.cFst q, q.imJ), ⟨hJ, κ₁OfCoord_cFst_imJ hK⟩, ?_⟩
  rintro ⟨c₁, t⟩ ⟨_, hq⟩
  have hc₁ : c₁ = Quaternion.cFst q := by simpa using congrArg Quaternion.cFst hq
  have ht : t = q.imJ := by simpa using congrArg QuaternionAlgebra.imJ hq
  exact Prod.ext hc₁ ht

/-- Continuity of `p ↦ κ₁OfCoord p.1 p.2` on `ℂ × ℝ`. -/
theorem continuous_κ₁OfCoord : Continuous fun p : ℂ × ℝ ↦ κ₁OfCoord p.1 p.2 := by
  simp only [κ₁OfCoord_eq_κOfComplex]
  exact continuous_κOfComplex.comp
    (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))

/-- Unit complex phase quaternion `e^{iθ} = ⟨cos θ, sin θ, 0, 0⟩ ∈ ℍ[ℝ]`. -/
noncomputable def expIQuat (θ : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos θ, Real.sin θ, 0, 0⟩

/-- Defining formula for `expIQuat`. -/
theorem expIQuat_def (θ : ℝ) : expIQuat θ = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := by rfl

/-- Real part of `expIQuat θ` is `cos θ`. -/
@[simp]
theorem re_expIQuat (θ : ℝ) : (expIQuat θ).re = Real.cos θ := by rfl

/-- `i`-component of `expIQuat θ` is `sin θ`. -/
@[simp]
theorem imI_expIQuat (θ : ℝ) : (expIQuat θ).imI = Real.sin θ := by rfl

/-- `j`-component of `expIQuat θ` vanishes. -/
@[simp]
theorem imJ_expIQuat (θ : ℝ) : (expIQuat θ).imJ = 0 := by rfl

/-- `k`-component of `expIQuat θ` vanishes. -/
@[simp]
theorem imK_expIQuat (θ : ℝ) : (expIQuat θ).imK = 0 := by rfl

/-- `expIQuat θ` agrees with `Quaternion.ofComplex (Complex.exp (θ * I))`. -/
theorem expIQuat_eq_ofComplex_exp (θ : ℝ) :
    expIQuat θ = Quaternion.ofComplex (Complex.exp ((θ : ℂ) * Complex.I)) :=
  ofComplex_exp_mul_I θ

/-- First right complex coordinate `cFst (expIQuat θ)` is `Complex.exp (θ * I)`. -/
@[simp]
theorem cFst_expIQuat (θ : ℝ) :
    Quaternion.cFst (expIQuat θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [expIQuat_eq_ofComplex_exp, Quaternion.coe_ofComplex, Quaternion.cFst_coeComplex]

/-- Second right complex coordinate `cSnd (expIQuat θ)` vanishes. -/
@[simp]
theorem cSnd_expIQuat (θ : ℝ) : Quaternion.cSnd (expIQuat θ) = 0 := by
  apply Complex.ext <;> simp

/-- `expIQuat 0` equals `1`. -/
@[simp]
theorem expIQuat_zero : expIQuat 0 = 1 := by ext <;> simp [expIQuat_def]

/-- Conjugate of `expIQuat θ` is `expIQuat (-θ)`. -/
@[simp]
theorem star_expIQuat (θ : ℝ) : star (expIQuat θ) = expIQuat (-θ) := by
  ext <;> simp [expIQuat_def]

/-- Reduced norm squared of `expIQuat θ` is `1`. -/
@[simp]
theorem normSq_expIQuat (θ : ℝ) : Quaternion.normSq (expIQuat θ) = 1 := by
  rw [Quaternion.normSq_def']
  simp only [re_expIQuat, imI_expIQuat, imJ_expIQuat, imK_expIQuat, zero_pow two_ne_zero, add_zero]
  exact Real.cos_sq_add_sin_sq θ

/-- Norm of `expIQuat θ` is `1`. -/
@[simp]
theorem norm_expIQuat (θ : ℝ) : ‖expIQuat θ‖ = 1 :=
  (normSq_eq_one_iff_norm_eq_one _).mp (normSq_expIQuat θ)

/-- `expIQuat θ` is never zero. -/
theorem expIQuat_ne_zero (θ : ℝ) : expIQuat θ ≠ 0 := fun h0 ↦ by
  have h := norm_expIQuat θ; rw [h0, norm_zero] at h; norm_num at h

/-- Inverse of `expIQuat θ` is `expIQuat (-θ)`. -/
@[simp]
theorem inv_expIQuat (θ : ℝ) : (expIQuat θ)⁻¹ = expIQuat (-θ) := by
  rw [Quaternion.inv_def, normSq_expIQuat, inv_one, one_smul, star_expIQuat]

/-- Addition law `expIQuat (θ₁ + θ₂) = expIQuat θ₁ * expIQuat θ₂`. -/
theorem expIQuat_add (θ₁ θ₂ : ℝ) : expIQuat (θ₁ + θ₂) = expIQuat θ₁ * expIQuat θ₂ := by
  ext <;> simp [expIQuat_def, Real.cos_add, Real.sin_add] <;> ring

/-- `quatSigma a b` commutes with `expIQuat θ` for every angle `θ`. -/
theorem quatSigma_commutes_expIQuat (a b : ℍ[ℝ]) (θ : ℝ) :
    quatSigma a b * expIQuat θ = expIQuat θ * quatSigma a b := by
  rw [expIQuat_eq_ofComplex_exp, quatSigma_commutes_ofComplex]

/-- `expIQuat` is injective on `[0, π]`. -/
theorem expIQuat_injOn_Icc : Set.InjOn expIQuat (Set.Icc 0 Real.pi) :=
  fun _ h₁ _ h₂ h ↦ Real.injOn_cos h₁ h₂ (congrArg QuaternionAlgebra.re h)

/-- On `[0, π / 2]`, `expIQuat A = expIQuat A'` holds if and only if `A = A'`. -/
theorem expIQuat_eq_iff_of_mem_Icc {A A' : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2)) :
    expIQuat A = expIQuat A' ↔ A = A' := by
  have hsub : Set.Icc 0 (Real.pi / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
  exact ⟨fun h ↦ expIQuat_injOn_Icc (hsub hA) (hsub hA') h, fun h ↦ h ▸ rfl⟩

/-- Continuity of `expIQuat : ℝ → ℍ[ℝ]`. -/
theorem continuous_expIQuat : Continuous expIQuat := by
  have hcont : Continuous Quaternion.ofComplex :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  have hexp : Continuous fun θ : ℝ ↦ expIQuat θ := by
    simp only [expIQuat_eq_ofComplex_exp]
    exact hcont.comp (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))
  exact hexp

end Papers.arxiv_1505_01240
