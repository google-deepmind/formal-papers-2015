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

public import Papers.arxiv_1505_01240.QuaternionNormalizers

/-!
# Normalized Model Gram Matrix and Sharp Gauge Normalization

The candidate $4 \times 4$ Hermitian normalized model Gram matrix `modelGramMatrix`, diagonal
congruence characterization, residual unitary gauge normalization predicates `sigmaNormCond` and
`sharpModuliCond`, existence of sharp gauge-normalized coordinates via
`exists_unitary_conj_sharpModuliCond`, and uniqueness under diagonal congruence for Wensheng Cao,
*Congruence classes of points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`). All
results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.modelGramMatrix`, `modelGramMatrix_def`,
  `modelGramMatrix_conjTranspose`, `isHermitian_modelGramMatrix`, `modelGramMatrix_eq_iff`,
  `continuous_modelGramMatrix`: the candidate $4 \times 4$ Hermitian normalized Gram matrix,
  entry simplifications, parameter injectivity on $[0, \pi / 2]$, and continuity.
* `Papers.arxiv_1505_01240.sigmaNormCond`, `sharpModuliCond`: secondary $\sigma$-branch
  normalization and full transversal gauge condition across $[0, \pi / 2]$.
* `Papers.arxiv_1505_01240.exists_quatSigma_conj_κ₁OfCoord_κOfComplex`,
  `exists_unitary_conj_sharpModuliCond`, `exists_diag_conj_modelGramMatrix_sharpModuliCond`:
  existence of unit-quaternion and diagonal-congruence gauge normalizations achieving
  `sharpModuliCond`.
* `Papers.arxiv_1505_01240.unitary_comm_expIQuat_of_mem_Ioc`,
  `eq_of_unitary_complex_conj_sigmaNormCond`, `exists_diag_conj_modelGramMatrix_iff`,
  `eq_of_diag_conj_modelGramMatrix_of_pos`,
  `eq_of_diag_conj_modelGramMatrix_sharpModuliCond`: characterization of diagonal congruence and
  uniqueness of normalized parameters.
-/

public section

open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

/-! ### 1. Private quaternion, complex, and `Fin 4` helpers -/

private lemma norm_sq_eq_normSq_quat (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

private lemma norm_sq_complex_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma star_coe_mul_self_unitary (u : unitary ℍ[ℝ]) :
    star (u : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 :=
  (Unitary.mem_iff.mp u.2).1

private lemma coe_mul_star_self_unitary (u : unitary ℍ[ℝ]) :
    (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 :=
  (Unitary.mem_iff.mp u.2).2

private lemma star_quatSigma_conj_expIQuat (a b : ℍ[ℝ]) (A : ℝ) :
    star (quatSigma a b) * expIQuat A * quatSigma a b = expIQuat A := by
  rw [star_quatSigma, mul_assoc, ← quatSigma_commutes_expIQuat, ← mul_assoc,
    inv_mul_cancel₀ (quatSigma_ne_zero a b), one_mul]

private lemma star_unitary_conj_mul (u₁ u₂ : unitary ℍ[ℝ]) (x : ℍ[ℝ]) :
    star ((u₁ * u₂ : unitary ℍ[ℝ]) : ℍ[ℝ]) * x * ((u₁ * u₂ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      star (u₂ : ℍ[ℝ]) * (star (u₁ : ℍ[ℝ]) * x * (u₁ : ℍ[ℝ])) * (u₂ : ℍ[ℝ]) := by
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-! ### 2. Candidate `4 × 4` normalized model Gram matrix -/

/-- Candidate `4 × 4` Hermitian normalized Gram matrix with off-diagonal parameters `κ₁, κ₂ ∈ ℍ[ℝ]`
and angular parameter `A ∈ ℝ`. -/
noncomputable def modelGramMatrix (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of
    ![![0, 1, -expIQuat A, κ₁],
      ![1, 0, 1, κ₂],
      ![-expIQuat (-A), 1, 0, 1],
      ![star κ₁, star κ₂, 1, 0]]

/-- Defining formula for `modelGramMatrix`. -/
theorem modelGramMatrix_def (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A =
      Matrix.of
        ![![0, 1, -expIQuat A, κ₁],
          ![1, 0, 1, κ₂],
          ![-expIQuat (-A), 1, 0, 1],
          ![star κ₁, star κ₂, 1, 0]] := by
  rfl

/-- Diagonal entries of `modelGramMatrix κ₁ κ₂ A` vanish. -/
@[simp]
theorem modelGramMatrix_diag (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (i : Fin 4) :
    modelGramMatrix κ₁ κ₂ A i i = 0 := by
  revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> simp [modelGramMatrix_def]

/-- `(0, 1)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_zero_one (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 0 1 = 1 := by simp [modelGramMatrix_def]

/-- `(0, 2)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_zero_two (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 0 2 = -expIQuat A := by simp [modelGramMatrix_def]

/-- `(0, 3)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_zero_three (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 0 3 = κ₁ := by simp [modelGramMatrix_def]

/-- `(1, 0)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_one_zero (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 1 0 = 1 := by simp [modelGramMatrix_def]

/-- `(1, 2)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_one_two (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 1 2 = 1 := by simp [modelGramMatrix_def]

/-- `(1, 3)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_one_three (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 1 3 = κ₂ := by simp [modelGramMatrix_def]

/-- `(2, 0)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_two_zero (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 2 0 = -expIQuat (-A) := by simp [modelGramMatrix_def]

/-- `(2, 1)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_two_one (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 2 1 = 1 := by simp [modelGramMatrix_def]

/-- `(2, 3)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_two_three (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 2 3 = 1 := by simp [modelGramMatrix_def]

/-- `(3, 0)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_three_zero (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 3 0 = star κ₁ := by simp [modelGramMatrix_def]

/-- `(3, 1)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_three_one (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 3 1 = star κ₂ := by simp [modelGramMatrix_def]

/-- `(3, 2)` entry of `modelGramMatrix`. -/
@[simp]
theorem modelGramMatrix_three_two (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    modelGramMatrix κ₁ κ₂ A 3 2 = 1 := by simp [modelGramMatrix_def]

/-- Every `modelGramMatrix κ₁ κ₂ A` equals its conjugate transpose. -/
@[simp]
theorem modelGramMatrix_conjTranspose (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    (modelGramMatrix κ₁ κ₂ A)ᴴ = modelGramMatrix κ₁ κ₂ A := by
  refine Matrix.ext (fin4_forall ?_ ?_ ?_ ?_) <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
    simp [Matrix.conjTranspose_apply]

/-- `modelGramMatrix κ₁ κ₂ A` is Hermitian. -/
theorem isHermitian_modelGramMatrix (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) :
    (modelGramMatrix κ₁ κ₂ A).IsHermitian :=
  modelGramMatrix_conjTranspose κ₁ κ₂ A

/-- Parameter injectivity of `modelGramMatrix` for `A, A' ∈ [0, π / 2]`. -/
theorem modelGramMatrix_eq_iff {κ₁ κ₂ κ₁' κ₂' : ℍ[ℝ]} {A A' : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2)) :
    modelGramMatrix κ₁ κ₂ A = modelGramMatrix κ₁' κ₂' A' ↔
      κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ A = A' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : κ₁ = κ₁' := by simpa using congr_fun₂ h 0 3
    have h2 : κ₂ = κ₂' := by simpa using congr_fun₂ h 1 3
    have h3 : expIQuat A = expIQuat A' :=
      neg_inj.mp (by simpa using congr_fun₂ h 0 2)
    exact ⟨h1, h2, (expIQuat_eq_iff_of_mem_Icc hA hA').mp h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Continuity of `(κ₁, κ₂, A) ↦ modelGramMatrix κ₁ κ₂ A`. -/
theorem continuous_modelGramMatrix :
    Continuous fun p : ℍ[ℝ] × ℍ[ℝ] × ℝ ↦ modelGramMatrix p.1 p.2.1 p.2.2 := by
  have hexp : ∀ {f : ℍ[ℝ] × ℍ[ℝ] × ℝ → ℝ}, Continuous f →
      Continuous fun p ↦ -expIQuat (f p) :=
    fun hf ↦ (continuous_expIQuat.comp hf).neg
  refine continuous_matrix (fin4_forall ?_ ?_ ?_ ?_) <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
    simp only [modelGramMatrix_diag, modelGramMatrix_zero_one, modelGramMatrix_zero_two,
      modelGramMatrix_zero_three, modelGramMatrix_one_zero, modelGramMatrix_one_two,
      modelGramMatrix_one_three, modelGramMatrix_two_zero, modelGramMatrix_two_one,
      modelGramMatrix_two_three, modelGramMatrix_three_zero, modelGramMatrix_three_one,
      modelGramMatrix_three_two]
  all_goals fun_prop

/-! ### 3. Gauge normalization conditions and existence of normalized coordinates -/

/-- Secondary `σ`-branch normalization condition `t = 0 → c₃.im = 0 ∧ 0 ≤ c₃.re` (meaning `c₃` is
real and nonnegative whenever `t = 0`). -/
def sigmaNormCond (c₃ : ℂ) (t : ℝ) : Prop :=
  t = 0 → c₃.im = 0 ∧ 0 ≤ c₃.re

/-- Defining equivalence for `sigmaNormCond`. -/
theorem sigmaNormCond_def (c₃ : ℂ) (t : ℝ) :
    sigmaNormCond c₃ t ↔ (t = 0 → c₃.im = 0 ∧ 0 ≤ c₃.re) :=
  Iff.rfl

/-- Sharp transversal condition under all residual unit-quaternion symmetries of `modelGramMatrix`,
combining `sigmaNormCond` with the `A = 0` real-phase `SO(3)` gauge normalization. -/
def sharpModuliCond (c₁ c₂ c₃ : ℂ) (t A : ℝ) : Prop :=
  sigmaNormCond c₃ t ∧
    (A = 0 → t = 0 ∧ 0 ≤ c₁.im ∧ (c₁.im = 0 → c₃ = 0 ∧ 0 ≤ c₂.im))

/-- Defining equivalence for `sharpModuliCond`. -/
theorem sharpModuliCond_def (c₁ c₂ c₃ : ℂ) (t A : ℝ) :
    sharpModuliCond c₁ c₂ c₃ t A ↔
      sigmaNormCond c₃ t ∧
        (A = 0 → t = 0 ∧ 0 ≤ c₁.im ∧ (c₁.im = 0 → c₃ = 0 ∧ 0 ≤ c₂.im)) :=
  Iff.rfl

/-- Conjugating any pair `(a, b) ∈ ℍ[ℝ] × ℍ[ℝ]` by `quatSigma a b` produces coordinates
`(c₁, c₂, c₃, t)` with `0 ≤ t` satisfying `sigmaNormCond c₃ t`. -/
theorem exists_quatSigma_conj_κ₁OfCoord_κOfComplex (a b : ℍ[ℝ]) :
    ∃ (c₁ c₂ c₃ : ℂ) (t : ℝ), 0 ≤ t ∧ sigmaNormCond c₃ t ∧
      (quatSigma a b)⁻¹ * a * quatSigma a b = κ₁OfCoord c₁ t ∧
      (quatSigma a b)⁻¹ * b * quatSigma a b = κOfComplex c₂ c₃ := by
  by_cases ha : a.imJ ^ 2 + a.imK ^ 2 ≠ 0
  · set b' := (quatSigma a b)⁻¹ * b * quatSigma a b
    set t := Real.sqrt (a.imJ ^ 2 + a.imK ^ 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha.symm)
    refine ⟨Quaternion.cFst a, Quaternion.cFst b', Quaternion.cSnd b', t, ht_pos.le,
      fun ht0 ↦ absurd ht0 ht_pos.ne', ?_, (κOfComplex_cFst_cSnd b').symm⟩
    rw [quatSigma_conj_left b ha]
    ext <;> simp [t]
  · push Not at ha
    have haJ : a.imJ = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    have haK : a.imK = 0 := by nlinarith [sq_nonneg a.imJ, sq_nonneg a.imK]
    have ha_eq : a = Quaternion.ofComplex (Quaternion.cFst a) := by ext <;> simp [haJ, haK]
    have ha_conj : (quatSigma a b)⁻¹ * a * quatSigma a b = κ₁OfCoord (Quaternion.cFst a) 0 := by
      calc (quatSigma a b)⁻¹ * a * quatSigma a b
          = (quatSigma a b)⁻¹ * (Quaternion.ofComplex (Quaternion.cFst a) * quatSigma a b) := by
              rw [← ha_eq, mul_assoc]
        _ = (quatSigma a b)⁻¹ * (quatSigma a b * Quaternion.ofComplex (Quaternion.cFst a)) := by
              rw [quatSigma_commutes_ofComplex]
        _ = Quaternion.ofComplex (Quaternion.cFst a) := by
              rw [← mul_assoc, inv_mul_cancel₀ (quatSigma_ne_zero a b), one_mul]
        _ = κ₁OfCoord (Quaternion.cFst a) 0 := by ext <;> simp
    by_cases hb : b.imJ ^ 2 + b.imK ^ 2 ≠ 0
    · set r := Real.sqrt (b.imJ ^ 2 + b.imK ^ 2)
      refine ⟨Quaternion.cFst a, Quaternion.cFst b, (r : ℂ), 0, le_rfl,
        fun _ ↦ ⟨Complex.ofReal_im r, by simp [r, Real.sqrt_nonneg]⟩, ha_conj, ?_⟩
      rw [quatSigma_conj_right ha hb]
      ext <;> simp [r]
    · push Not at hb
      have hbJ : b.imJ = 0 := by nlinarith [sq_nonneg b.imJ, sq_nonneg b.imK]
      have hbK : b.imK = 0 := by nlinarith [sq_nonneg b.imJ, sq_nonneg b.imK]
      have hb_eq : b = Quaternion.ofComplex (Quaternion.cFst b) := by ext <;> simp [hbJ, hbK]
      refine ⟨Quaternion.cFst a, Quaternion.cFst b, 0, 0, le_rfl, fun _ ↦ ⟨by simp, by simp⟩,
        ha_conj, ?_⟩
      calc (quatSigma a b)⁻¹ * b * quatSigma a b
          = (quatSigma a b)⁻¹ * (Quaternion.ofComplex (Quaternion.cFst b) * quatSigma a b) := by
              rw [← hb_eq, mul_assoc]
        _ = (quatSigma a b)⁻¹ * (quatSigma a b * Quaternion.ofComplex (Quaternion.cFst b)) := by
              rw [quatSigma_commutes_ofComplex]
        _ = Quaternion.ofComplex (Quaternion.cFst b) := by
              rw [← mul_assoc, inv_mul_cancel₀ (quatSigma_ne_zero a b), one_mul]
        _ = κOfComplex (Quaternion.cFst b) 0 := by ext <;> simp

/-- **Existence of sharp unit-quaternion gauge normalization**: for any `(a, b) ∈ ℍ[ℝ] × ℍ[ℝ]` and
angle `A : ℝ`, there exist `u : unitary ℍ[ℝ]` and coordinates `(c₁, c₂, c₃, t)` with `0 ≤ t` and
`sharpModuliCond c₁ c₂ c₃ t A` such that conjugation by `u` fixes `expIQuat A` and sends `(a, b)`
to `(κ₁OfCoord c₁ t, κOfComplex c₂ c₃)`. -/
theorem exists_unitary_conj_sharpModuliCond (a b : ℍ[ℝ]) (A : ℝ) :
    ∃ (u : unitary ℍ[ℝ]) (c₁ c₂ c₃ : ℂ) (t : ℝ),
      0 ≤ t ∧ sharpModuliCond c₁ c₂ c₃ t A ∧
      star (u : ℍ[ℝ]) * expIQuat A * (u : ℍ[ℝ]) = expIQuat A ∧
      star (u : ℍ[ℝ]) * a * (u : ℍ[ℝ]) = κ₁OfCoord c₁ t ∧
      star (u : ℍ[ℝ]) * b * (u : ℍ[ℝ]) = κOfComplex c₂ c₃ := by
  by_cases hA0 : A = 0
  · subst hA0
    by_cases ha_im : a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 0
    · have haI : a.imI = 0 := by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
      have haJ : a.imJ = 0 := by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
      have haK : a.imK = 0 := by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
      have ha_eq : a = (a.re : ℍ[ℝ]) := by ext <;> simp [haI, haJ, haK]
      let u : unitary ℍ[ℝ] := ⟨quatNu b, quatNu_mem_unitary b⟩
      set rb : ℝ := Real.sqrt (b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2)
      refine ⟨u, (a.re : ℂ), ⟨b.re, rb⟩, 0, 0, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [sharpModuliCond_def, sigmaNormCond_def]
        exact ⟨fun _ ↦ ⟨by simp, by simp⟩,
          fun _ ↦ ⟨rfl, by simp, fun _ ↦ ⟨rfl, Real.sqrt_nonneg _⟩⟩⟩
      · rw [expIQuat_zero, mul_one, star_coe_mul_self_unitary]
      · rw [ha_eq, Quaternion.mul_coe_eq_smul, smul_mul_assoc, star_coe_mul_self_unitary]
        ext <;> simp
      · change star (quatNu b) * b * quatNu b = κOfComplex ⟨b.re, rb⟩ 0
        rw [star_quatNu, quatNu_conj]
        ext <;> simp [rb]
    · let u₁ : unitary ℍ[ℝ] := ⟨quatNu a, quatNu_mem_unitary a⟩
      set ra : ℝ := Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)
      have hra_pos : 0 < ra :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm ha_im))
      set a₁ : ℍ[ℝ] := star (u₁ : ℍ[ℝ]) * a * (u₁ : ℍ[ℝ])
      set b₁ : ℍ[ℝ] := star (u₁ : ℍ[ℝ]) * b * (u₁ : ℍ[ℝ])
      have ha₁_eq : a₁ = Quaternion.ofComplex ⟨a.re, ra⟩ := by
        change star (quatNu a) * a * quatNu a = _
        rw [star_quatNu, quatNu_conj]
        ext <;> simp [ra]
      let u₂ : unitary ℍ[ℝ] := ⟨quatSigma a₁ b₁, quatSigma_mem_unitary a₁ b₁⟩
      obtain ⟨c₁, c₂, c₃, t, ht, hσ, ha₂, hb₂⟩ :=
        exists_quatSigma_conj_κ₁OfCoord_κOfComplex a₁ b₁
      have ha₂_eq : (quatSigma a₁ b₁)⁻¹ * a₁ * quatSigma a₁ b₁ = κ₁OfCoord ⟨a.re, ra⟩ 0 := by
        calc (quatSigma a₁ b₁)⁻¹ * a₁ * quatSigma a₁ b₁
            = (quatSigma a₁ b₁)⁻¹ * (Quaternion.ofComplex ⟨a.re, ra⟩ * quatSigma a₁ b₁) := by
                rw [← ha₁_eq, mul_assoc]
          _ = (quatSigma a₁ b₁)⁻¹ * (quatSigma a₁ b₁ * Quaternion.ofComplex ⟨a.re, ra⟩) := by
                rw [quatSigma_commutes_ofComplex]
          _ = Quaternion.ofComplex ⟨a.re, ra⟩ := by
                rw [← mul_assoc, inv_mul_cancel₀ (quatSigma_ne_zero a₁ b₁), one_mul]
          _ = κ₁OfCoord ⟨a.re, ra⟩ 0 := by ext <;> simp
      obtain ⟨hc₁, ht0⟩ := κ₁OfCoord_inj.mp (ha₂.symm.trans ha₂_eq)
      subst hc₁; subst ht0
      refine ⟨u₁ * u₂, ⟨a.re, ra⟩, c₂, c₃, 0, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [sharpModuliCond_def]
        exact ⟨hσ, fun _ ↦ ⟨rfl, hra_pos.le, fun h ↦ absurd h hra_pos.ne'⟩⟩
      · rw [expIQuat_zero, mul_one, star_coe_mul_self_unitary]
      · rw [star_unitary_conj_mul]
        change star (quatSigma a₁ b₁) * a₁ * quatSigma a₁ b₁ = _
        rw [star_quatSigma, ha₂_eq]
      · rw [star_unitary_conj_mul]
        change star (quatSigma a₁ b₁) * b₁ * quatSigma a₁ b₁ = _
        rw [star_quatSigma, hb₂]
  · let u : unitary ℍ[ℝ] := ⟨quatSigma a b, quatSigma_mem_unitary a b⟩
    obtain ⟨c₁, c₂, c₃, t, ht, hσ, ha_conj, hb_conj⟩ :=
      exists_quatSigma_conj_κ₁OfCoord_κOfComplex a b
    refine ⟨u, c₁, c₂, c₃, t, ht,
      (sharpModuliCond_def _ _ _ _ _).mpr ⟨hσ, fun h ↦ absurd h hA0⟩, ?_, ?_, ?_⟩
    · exact star_quatSigma_conj_expIQuat a b A
    · change star (quatSigma a b) * a * quatSigma a b = _
      rw [star_quatSigma, ha_conj]
    · change star (quatSigma a b) * b * quatSigma a b = _
      rw [star_quatSigma, hb_conj]

/-! ### 4. Diagonal congruence and uniqueness of normalized parameters -/

/-- For `A ∈ (0, π / 2]`, any unit quaternion commuting with `expIQuat A` lies in `ℂ ⊆ ℍ[ℝ]`. -/
theorem unitary_comm_expIQuat_of_mem_Ioc {A : ℝ} (hA : A ∈ Set.Ioc 0 (Real.pi / 2))
    {u : unitary ℍ[ℝ]} (hu : star (u : ℍ[ℝ]) * expIQuat A * (u : ℍ[ℝ]) = expIQuat A) :
    (u : ℍ[ℝ]).imJ = 0 ∧ (u : ℍ[ℝ]).imK = 0 := by
  have hsin : Real.sin A ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hA.1 (by linarith [hA.2, Real.pi_pos])).ne'
  have hmul : expIQuat A * (u : ℍ[ℝ]) = (u : ℍ[ℝ]) * expIQuat A := by
    calc expIQuat A * (u : ℍ[ℝ])
        = ((u : ℍ[ℝ]) * star (u : ℍ[ℝ])) * expIQuat A * (u : ℍ[ℝ]) := by
            rw [coe_mul_star_self_unitary u, one_mul]
      _ = (u : ℍ[ℝ]) * (star (u : ℍ[ℝ]) * expIQuat A * (u : ℍ[ℝ])) := by simp only [mul_assoc]
      _ = (u : ℍ[ℝ]) * expIQuat A := by rw [hu]
  have hJ := congrArg QuaternionAlgebra.imJ hmul
  have hK := congrArg QuaternionAlgebra.imK hmul
  simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, re_expIQuat, imI_expIQuat,
    imJ_expIQuat, imK_expIQuat, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at hJ hK
  exact ⟨mul_eq_zero.mp (by linarith : Real.sin A * (u : ℍ[ℝ]).imK = 0) |>.resolve_left hsin
    |> fun hk ↦ mul_eq_zero.mp (by linarith : Real.sin A * (u : ℍ[ℝ]).imJ = 0) |>.resolve_left hsin,
    mul_eq_zero.mp (by linarith : Real.sin A * (u : ℍ[ℝ]).imK = 0) |>.resolve_left hsin⟩

/-- Uniqueness of `(c₁, c₂, c₃, t)` under unit-complex conjugation when `0 ≤ t` and
`sigmaNormCond c₃ t` hold. -/
theorem eq_of_unitary_complex_conj_sigmaNormCond {c₁ c₂ c₃ c₁' c₂' c₃' : ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hσ : sigmaNormCond c₃ t) (hσ' : sigmaNormCond c₃' t')
    {u : unitary ℍ[ℝ]} (huJ : (u : ℍ[ℝ]).imJ = 0) (huK : (u : ℍ[ℝ]).imK = 0)
    (h₁ : star (u : ℍ[ℝ]) * κ₁OfCoord c₁ t * (u : ℍ[ℝ]) = κ₁OfCoord c₁' t')
    (h₂ : star (u : ℍ[ℝ]) * κOfComplex c₂ c₃ * (u : ℍ[ℝ]) = κOfComplex c₂' c₃') :
    c₁ = c₁' ∧ c₂ = c₂' ∧ c₃ = c₃' ∧ t = t' := by
  set z : ℂ := Quaternion.cFst (u : ℍ[ℝ])
  have hu_cSnd : Quaternion.cSnd (u : ℍ[ℝ]) = 0 := by apply Complex.ext <;> simp [huJ, huK]
  have hz_unit : (starRingEnd ℂ) (u : ℍ[ℝ]).cFst * (u : ℍ[ℝ]).cFst = 1 := by
    have h1 := congrArg Quaternion.cFst (star_coe_mul_self_unitary u)
    rw [Quaternion.cFst_mul, Quaternion.cFst_star, Quaternion.cFst_one, hu_cSnd] at h1
    simpa using h1
  have hconj : ∀ c d : ℂ, star (u : ℍ[ℝ]) * κOfComplex c d * (u : ℍ[ℝ]) =
      κOfComplex c (star z ^ 2 * d) := fun c d ↦ by
    apply Quaternion.ext_cFst_cSnd <;> simp [z, hu_cSnd]
    · linear_combination c * hz_unit
    · ring
  rw [κ₁OfCoord_eq_κOfComplex, κ₁OfCoord_eq_κOfComplex, hconj, κOfComplex_inj] at h₁
  rw [hconj, κOfComplex_inj] at h₂
  obtain ⟨rfl, ht_eq⟩ := h₁
  obtain ⟨rfl, hc₃_eq⟩ := h₂
  have hnorm_z : ‖z‖ = 1 := by
    have hnsq := (Quaternion.mem_unitary_iff_normSq_eq_one (u : ℍ[ℝ])).mp u.2
    rw [Quaternion.normSq_eq_normSq_cFst_add_normSq_cSnd, hu_cSnd, map_zero, add_zero,
      ← Complex.sq_norm] at hnsq
    nlinarith [norm_nonneg z]
  have ht_abs : |t| = |t'| := by
    have hn := congrArg norm ht_eq
    simpa [norm_mul, norm_pow, hnorm_z, Complex.norm_real] using hn
  have hteq : t = t' := by rwa [abs_of_nonneg ht, abs_of_nonneg ht'] at ht_abs
  subst hteq
  refine ⟨rfl, rfl, ?_, rfl⟩
  by_cases ht0 : t = 0
  · obtain ⟨him, hre⟩ := hσ ht0
    obtain ⟨him', hre'⟩ := hσ' ht0
    have hc3 : c₃ = (c₃.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hc3' : c₃' = (c₃'.re : ℂ) := by apply Complex.ext <;> simp [him']
    have hn := congrArg norm hc₃_eq
    rw [hc3, hc3'] at hn ⊢
    simp only [norm_mul, norm_pow, norm_star, hnorm_z, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hre, abs_of_nonneg hre'] at hn
    rw [hn]
  · have hzs : star z ^ 2 = 1 :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ht0) (by simpa using ht_eq)
    rw [hzs, one_mul] at hc₃_eq
    exact hc₃_eq

/-- Diagonal congruence between two `modelGramMatrix`es with angles in `[0, π / 2]` holds if and
only if their angles agree and their entries are simultaneously conjugate by a unit quaternion. -/
theorem exists_diag_conj_modelGramMatrix_iff {κ₁ κ₂ κ₁' κ₂' : ℍ[ℝ]} {A A' : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2)) :
    (∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
      ∀ i j, star (d j) * modelGramMatrix κ₁ κ₂ A i j * d i =
        modelGramMatrix κ₁' κ₂' A' i j) ↔
      A = A' ∧ ∃ u : unitary ℍ[ℝ],
        star (u : ℍ[ℝ]) * expIQuat A * (u : ℍ[ℝ]) = expIQuat A ∧
        star (u : ℍ[ℝ]) * κ₁ * (u : ℍ[ℝ]) = κ₁' ∧
        star (u : ℍ[ℝ]) * κ₂ * (u : ℍ[ℝ]) = κ₂' := by
  constructor
  · rintro ⟨d, hd, hEq⟩
    have h01 : star (d 1) * d 0 = 1 := by simpa using hEq 0 1
    have h12 : star (d 2) * d 1 = 1 := by simpa using hEq 1 2
    have h23 : star (d 3) * d 2 = 1 := by simpa using hEq 2 3
    have h02 : star (d 2) * expIQuat A * d 0 = expIQuat A' :=
      neg_inj.mp (by simpa using hEq 0 2)
    have hd2_eq : d 2 = d 0 := by
      have h_star_d1 : star (d 1) = (d 0)⁻¹ := by
        calc star (d 1) = star (d 1) * d 0 * (d 0)⁻¹ := by rw [mul_inv_cancel_right₀ (hd 0)]
          _ = (d 0)⁻¹ := by rw [h01, one_mul]
      have h12' : star (d 1) * d 2 = 1 := by simpa using congrArg star h12
      rw [h_star_d1] at h12'
      calc d 2 = d 0 * ((d 0)⁻¹ * d 2) := by rw [← mul_assoc, mul_inv_cancel₀ (hd 0), one_mul]
        _ = d 0 := by rw [h12', mul_one]
    rw [hd2_eq] at h02 h23
    have hd0_norm : ‖d 0‖ = 1 := by
      have hn := congrArg norm h02
      simp only [norm_mul, norm_star, norm_expIQuat, mul_one] at hn
      nlinarith [norm_nonneg (d 0)]
    have hu_mem : d 0 ∈ unitary ℍ[ℝ] := by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, ← norm_sq_eq_normSq_quat, hd0_norm, one_pow]
    set u : unitary ℍ[ℝ] := ⟨d 0, hu_mem⟩
    have hd0_unit : d 0 * star (d 0) = 1 := coe_mul_star_self_unitary u
    have hd1_eq : d 1 = d 0 := by
      have h : star (d 1) = star (d 0) := by
        calc star (d 1) = star (d 1) * (d 0 * star (d 0)) := by rw [hd0_unit, mul_one]
          _ = (star (d 1) * d 0) * star (d 0) := by rw [← mul_assoc]
          _ = star (d 0) := by rw [h01, one_mul]
      simpa using congrArg star h
    have hd3_eq : d 3 = d 0 := by
      have h : star (d 3) = star (d 0) := by
        calc star (d 3) = star (d 3) * (d 0 * star (d 0)) := by rw [hd0_unit, mul_one]
          _ = (star (d 3) * d 0) * star (d 0) := by rw [← mul_assoc]
          _ = star (d 0) := by rw [h23, one_mul]
      simpa using congrArg star h
    have hsim : IsSimilar (expIQuat A) (expIQuat A') :=
      isSimilar_iff_exists_unitary.mpr ⟨star u, by simpa [u] using h02.symm⟩
    have hcos : Real.cos A = Real.cos A' := by simpa using (isSimilar_iff.mp hsim).1
    have hsub : Set.Icc 0 (Real.pi / 2) ⊆ Set.Icc 0 Real.pi :=
      Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
    have hAA' : A = A' := Real.injOn_cos (hsub hA) (hsub hA') hcos
    subst hAA'
    refine ⟨rfl, u, h02, ?_, ?_⟩
    · have h03 := hEq 0 3; rw [hd3_eq] at h03; simpa [u] using h03
    · have h13 := hEq 1 3; rw [hd1_eq, hd3_eq] at h13; simpa [u] using h13
  · rintro ⟨rfl, u, huA, hu1, hu2⟩
    refine ⟨fun _ ↦ (u : ℍ[ℝ]), fun _ (h0 : (u : ℍ[ℝ]) = 0) ↦ ?_, ?_⟩
    · have h := coe_mul_star_self_unitary u; rw [h0, zero_mul] at h; exact zero_ne_one h
    · have hu_unit : star (u : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 := star_coe_mul_self_unitary u
      have huA_neg : star (u : ℍ[ℝ]) * expIQuat (-A) * (u : ℍ[ℝ]) = expIQuat (-A) := by
        simpa [mul_assoc] using congrArg star huA
      have hu1_star : star (u : ℍ[ℝ]) * star κ₁ * (u : ℍ[ℝ]) = star κ₁' := by
        simpa [mul_assoc] using congrArg star hu1
      have hu2_star : star (u : ℍ[ℝ]) * star κ₂ * (u : ℍ[ℝ]) = star κ₂' := by
        simpa [mul_assoc] using congrArg star hu2
      refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
        simp [hu_unit, huA, huA_neg, hu1, hu2, hu1_star, hu2_star]

/-- Every `modelGramMatrix a b A` with `A ∈ [0, π / 2]` is diagonally congruent to a sharp
gauge-normalized `modelGramMatrix (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A` satisfying `0 ≤ t` and
`sharpModuliCond c₁ c₂ c₃ t A`. -/
theorem exists_diag_conj_modelGramMatrix_sharpModuliCond (a b : ℍ[ℝ]) {A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) :
    ∃ (c₁ c₂ c₃ : ℂ) (t : ℝ),
      0 ≤ t ∧ sharpModuliCond c₁ c₂ c₃ t A ∧
      ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
        ∀ i j, star (d j) * modelGramMatrix a b A i j * d i =
          modelGramMatrix (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A i j := by
  obtain ⟨u, c₁, c₂, c₃, t, ht, hs, huA, hua, hub⟩ := exists_unitary_conj_sharpModuliCond a b A
  exact ⟨c₁, c₂, c₃, t, ht, hs,
    (exists_diag_conj_modelGramMatrix_iff hA hA).mpr ⟨rfl, u, huA, hua, hub⟩⟩

/-- On the strictly positive angular interval `(0, π / 2]`, `sigmaNormCond` alone makes the
normalized model Gram matrix unique in its diagonal congruence class. -/
theorem eq_of_diag_conj_modelGramMatrix_of_pos {c₁ c₂ c₃ c₁' c₂' c₃' : ℂ} {t t' A A' : ℝ}
    (hA : A ∈ Set.Ioc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2))
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hσ : sigmaNormCond c₃ t) (hσ' : sigmaNormCond c₃' t')
    (hconj : ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
      ∀ i j, star (d j) * modelGramMatrix (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A i j * d i =
        modelGramMatrix (κ₁OfCoord c₁' t') (κOfComplex c₂' c₃') A' i j) :
    (c₁, c₂, c₃, t, A) = (c₁', c₂', c₃', t', A') := by
  obtain ⟨rfl, u, huA, hu1, hu2⟩ :=
    (exists_diag_conj_modelGramMatrix_iff ⟨hA.1.le, hA.2⟩ hA').mp hconj
  obtain ⟨huJ, huK⟩ := unitary_comm_expIQuat_of_mem_Ioc hA huA
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    eq_of_unitary_complex_conj_sigmaNormCond ht ht' hσ hσ' huJ huK hu1 hu2
  rfl

/-- Across the entire angular interval `[0, π / 2]`, `sharpModuliCond` makes the normalized model
Gram matrix unique in its diagonal congruence class. -/
theorem eq_of_diag_conj_modelGramMatrix_sharpModuliCond
    {c₁ c₂ c₃ c₁' c₂' c₃' : ℂ} {t t' A A' : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2))
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hs : sharpModuliCond c₁ c₂ c₃ t A) (hs' : sharpModuliCond c₁' c₂' c₃' t' A')
    (hconj : ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
      ∀ i j, star (d j) * modelGramMatrix (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A i j * d i =
        modelGramMatrix (κ₁OfCoord c₁' t') (κOfComplex c₂' c₃') A' i j) :
    (c₁, c₂, c₃, t, A) = (c₁', c₂', c₃', t', A') := by
  by_cases hA0 : A = 0
  · obtain ⟨hAA', u, _, hu1, hu2⟩ := (exists_diag_conj_modelGramMatrix_iff hA hA').mp hconj
    subst hAA'; subst hA0
    obtain ⟨ht0, hc₁_im, hc₁_zero⟩ := hs.2 rfl
    obtain ⟨ht0', hc₁'_im, hc₁'_zero⟩ := hs'.2 rfl
    subst ht0; subst ht0'
    have hsim₁ : IsSimilar (κ₁OfCoord c₁ 0) (κ₁OfCoord c₁' 0) :=
      isSimilar_iff_exists_unitary.mpr ⟨star u, by simpa using hu1.symm⟩
    obtain ⟨hre₁, hnorm₁⟩ := isSimilar_iff.mp hsim₁
    simp only [re_κ₁OfCoord] at hre₁
    have hnsq₁ : ‖c₁‖ ^ 2 = ‖c₁'‖ ^ 2 := by
      have h := congrArg (· ^ 2) hnorm₁
      simpa [norm_sq_κ₁OfCoord] using h
    rw [norm_sq_complex_coords, norm_sq_complex_coords, hre₁] at hnsq₁
    have him₁_eq : c₁.im = c₁'.im := by nlinarith
    have hc₁_eq : c₁ = c₁' := Complex.ext hre₁ him₁_eq
    subst hc₁_eq
    by_cases him0 : c₁.im = 0
    · obtain ⟨hc₃0, hc₂_im⟩ := hc₁_zero him0
      obtain ⟨hc₃'0, hc₂'_im⟩ := hc₁'_zero him0
      subst hc₃0; subst hc₃'0
      have hsim₂ : IsSimilar (κOfComplex c₂ 0) (κOfComplex c₂' 0) :=
        isSimilar_iff_exists_unitary.mpr ⟨star u, by simpa using hu2.symm⟩
      obtain ⟨hre₂, hnorm₂⟩ := isSimilar_iff.mp hsim₂
      simp only [re_κOfComplex] at hre₂
      have hnsq₂ : ‖c₂‖ ^ 2 = ‖c₂'‖ ^ 2 := by
        have h := congrArg (· ^ 2) hnorm₂
        simpa [norm_sq_κOfComplex] using h
      rw [norm_sq_complex_coords, norm_sq_complex_coords, hre₂] at hnsq₂
      have him₂_eq : c₂.im = c₂'.im := by nlinarith
      rw [Complex.ext hre₂ him₂_eq]
    · have hcomm : κ₁OfCoord c₁ 0 * (u : ℍ[ℝ]) = (u : ℍ[ℝ]) * κ₁OfCoord c₁ 0 := by
        calc κ₁OfCoord c₁ 0 * (u : ℍ[ℝ])
            = ((u : ℍ[ℝ]) * star (u : ℍ[ℝ])) * κ₁OfCoord c₁ 0 * (u : ℍ[ℝ]) := by
                rw [coe_mul_star_self_unitary u, one_mul]
          _ = (u : ℍ[ℝ]) * (star (u : ℍ[ℝ]) * κ₁OfCoord c₁ 0 * (u : ℍ[ℝ])) := by
                simp only [mul_assoc]
          _ = (u : ℍ[ℝ]) * κ₁OfCoord c₁ 0 := by rw [hu1]
      have hJ := congrArg QuaternionAlgebra.imJ hcomm
      have hK := congrArg QuaternionAlgebra.imK hcomm
      simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, re_κ₁OfCoord,
        imI_κ₁OfCoord, imJ_κ₁OfCoord, imK_κ₁OfCoord, mul_zero, zero_mul, add_zero, sub_zero,
        zero_add] at hJ hK
      have huK : (u : ℍ[ℝ]).imK = 0 :=
        (mul_eq_zero.mp (by linarith : c₁.im * (u : ℍ[ℝ]).imK = 0)).resolve_left him0
      have huJ : (u : ℍ[ℝ]).imJ = 0 :=
        (mul_eq_zero.mp (by linarith : c₁.im * (u : ℍ[ℝ]).imJ = 0)).resolve_left him0
      obtain ⟨_, rfl, rfl, _⟩ :=
        eq_of_unitary_complex_conj_sigmaNormCond le_rfl le_rfl hs.1 hs'.1 huJ huK hu1 hu2
      rfl
  · exact eq_of_diag_conj_modelGramMatrix_of_pos
      ⟨lt_of_le_of_ne hA.1 (Ne.symm hA0), hA.2⟩ hA' ht ht' hs.1 hs'.1 hconj

end Papers.arxiv_1505_01240
