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
public import Papers.arxiv_1505_01240.BasicInvariants
public import Papers.arxiv_1505_01240.GramDiscriminant
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
/-!
# Normalized Gram Matrices and Boundary Quadruple Gauge Normalization

Quaternionic Gram matrices, diagonal rescaling equivalence, null-lift congruence under
$\mathrm{Sp}(n, 1)$, the three-step normalization algorithm, normalized Gram matrix uniqueness,
and cross-ratio/angular relations in Wensheng Cao, *Congruence classes of points in quaternionic
hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean axioms:
- `\label{flam2-4}`–`\label{findrep}`, `\label{normprocess}`: `gramMatrix`,
  `IsGramEquiv`, `stepOneLambda₁`, `stepOneLambda₂` (`stepOneLambda₂_def`),
  `stepOneLambda₃` (`stepOneLambda₃_def`), `stepOneLambda₄` (`stepOneLambda₄_def`),
  `stepTwoMu`, `normNu`, `normLift`, `tauSharp`,
  `normalizedGramMatrix` (`main.tex:800` vs `806` and `\label{flam1}` sign analyzed in
  `exists_hermitian_isGramEquiv_not_conjTranspose_mul_diagonal` and
  `exists_stepOne_printed_lambda1_sign_mismatch`).
- `\label{somerelations}`, `\label{sect5-prop}`: `somerelations_i`–`v`,
  `negreal_i`–`iv`, `quadruple_congruent_psp_iff_isGramEquiv`,
  `quadruple_congruent_psp_iff_normalizedGramMatrix_eq`.
-/
public section
open Matrix QuaternionicHyperbolic Real
open scoped Matrix Quaternion
namespace Papers.arxiv_1505_01240
local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "HQuad[" m "]" => Fin 4 → Fin (m + 1) → ℍ[ℝ]
local notation "HMat4" => Matrix (Fin 4) (Fin 4) ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "hF" => hermForm
local notation "vSc" => vecScale
local notation "mGM" => modelGramMatrix
local notation "cA" => cartanAngle
local notation "lCA" => liftCartanAngle
local notation "lCR" => liftCrossRatio
local notation "lCR₁" => liftCrossRatio₁
local notation "lCR₂" => liftCrossRatio₂
local notation "lCR₃" => liftCrossRatio₃
private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨_ + 4, h⟩ => absurd h (by omega)
private lemma fin_cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0) (hl : P (Fin.last n))
    (hm : ∀ k : Fin (n - 1), P (midIdx k)) (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0; · exact hi0 ▸ h0
  by_cases hil : i = Fin.last n; · exact hil ▸ hl
  have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have hl' : i.1 ≠ n := fun h ↦ hil (Fin.ext (by simp [h]))
  exact (Fin.ext (by simp [val_midIdx]; omega) : i = midIdx ⟨i.1 - 1, by omega⟩) ▸ hm _
private lemma qext {a b : ℍ[ℝ]} (h1 : a.re = b.re) (h2 : a.imI = b.imI) (h3 : a.imJ = b.imJ)
    (h4 : a.imK = b.imK) : a = b := QuaternionAlgebra.ext h1 h2 h3 h4
private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
private lemma q_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring
private lemma hermForm_originLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (originLift n) = z 0 := by
  have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [hermForm_eq_fin hn, originLift_last, originLift_of_ne_last h0l,
    Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]]; simp
private lemma hermForm_inftyLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (inftyLift n) = -z (Fin.last n) := by
  have hl0 : Fin.last n ≠ (0 : Fin (n + 1)) := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [hermForm_eq_fin hn, inftyLift_zero,
    Finset.sum_eq_zero fun k _ ↦ by simp [inftyLift_of_ne_zero (midIdx_ne_zero k)],
    inftyLift_of_ne_zero hl0]; simp
private lemma isLift_mkBoundary_coe {n : ℕ} (z : HVec[n]) (hz : IsNull z) :
    IsLift (cB (mkBoundary z hz)) z := isLift_iff.mpr ⟨hz.ne_zero, by simp⟩
private lemma conjTranspose_diagonal_mul_diagonal (d : Fin 4 → ℍ[ℝ]) (M : HMat4) (i j : Fin 4) :
    ((Matrix.diagonal d)ᴴ * M * Matrix.diagonal d) i j = star (d i) * M i j * d j := by
  have hd : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun k ↦ star (d k)) :=
    Matrix.ext fun a b ↦ by by_cases h : a = b <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
  calc ((Matrix.diagonal d)ᴴ * M * Matrix.diagonal d) i j
      = (Matrix.diagonal (fun k ↦ star (d k)) * M * Matrix.diagonal d) i j := by rw [hd]
    _ = star (d i) * M i j * d j := by simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
/-- The `4 × 4` quaternionic Hermitian Gram matrix `G(p) = (⟨p_i, p_j⟩)` of four vectors. -/
def gramMatrix {n : ℕ} (p : HQuad[n]) : HMat4 := Matrix.of fun i j ↦ hF (p i) (p j)
/-- Defining formula for `gramMatrix`. -/
theorem gramMatrix_def {n : ℕ} (p : HQuad[n]) : gramMatrix p = Matrix.of fun i j ↦ hF (p i) (p j)
    := by rfl
/-- Entrywise evaluation of `gramMatrix`. -/
@[simp] theorem gramMatrix_apply {n : ℕ} (p : HQuad[n]) (i j : Fin 4) :
    gramMatrix p i j = hF (p i) (p j) := by rfl
/-- Conjugate-transpose symmetry `(gramMatrix p)ᴴ = gramMatrix p`. -/
@[simp] theorem gramMatrix_conjTranspose {n : ℕ} (p : HQuad[n]) :
    (gramMatrix p)ᴴ = gramMatrix p := Matrix.ext fun i j ↦ by
  rw [Matrix.conjTranspose_apply, gramMatrix_apply, gramMatrix_apply, hermForm_conj_symm,
    star_star]
/-- Every `gramMatrix` is Hermitian. -/
theorem isHermitian_gramMatrix {n : ℕ} (p : HQuad[n]) : (gramMatrix p).IsHermitian :=
  gramMatrix_conjTranspose p
/-- `Sp n`-invariance of `gramMatrix`. -/
@[simp] theorem gramMatrix_mulVec {n : ℕ} (g : Sp n) (p : HQuad[n]) :
    gramMatrix (fun i ↦ g.val *ᵥ p i) = gramMatrix p :=
  Matrix.ext fun _ _ ↦ by simp [hermForm_mulVec]
/-- Right rescaling `p_k ↦ p_k d_k` transforms `(i, j)` entries of `gramMatrix`. -/
theorem gramMatrix_vecScale {n : ℕ} (p : HQuad[n]) (d : Fin 4 → ℍ[ℝ]) (i j : Fin 4) :
    gramMatrix (fun k ↦ vSc (p k) (d k)) i j = star (d j) * gramMatrix p i j * d i := by
  rw [gramMatrix_apply, gramMatrix_apply, hermForm_vecScale_right, hermForm_vecScale_left,
    mul_assoc]
/-- Diagonal lift-rescaling equivalence of `4 × 4` quaternionic matrices. -/
def IsGramEquiv (H H' : HMat4) : Prop :=
  ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧ ∀ i j, star (d j) * H i j * d i = H' i j
/-- Defining formula for `IsGramEquiv`. -/
theorem isGramEquiv_def (H H' : HMat4) : IsGramEquiv H H' ↔
    ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧ ∀ i j, star (d j) * H i j * d i = H' i j := Iff.rfl
/-- Reflexivity of `IsGramEquiv`. -/
theorem isGramEquiv_refl (H : HMat4) : IsGramEquiv H H :=
  ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ _ ↦ by simp⟩
/-- Symmetry of `IsGramEquiv`. -/
theorem isGramEquiv_symm {H H' : HMat4} (h : IsGramEquiv H H') : IsGramEquiv H' H := by
  obtain ⟨d, hd, hEq⟩ := h; refine ⟨fun i ↦ (d i)⁻¹, fun i ↦ inv_ne_zero (hd i), fun i j ↦ ?_⟩
  rw [← hEq i j]; simp only [star_inv₀, mul_assoc, inv_mul_cancel_left₀ (star_ne_zero.mpr (hd j)),
    mul_inv_cancel₀ (hd i), mul_one]
/-- Transitivity of `IsGramEquiv`. -/
theorem isGramEquiv_trans {H₁ H₂ H₃ : HMat4} (h₁₂ : IsGramEquiv H₁ H₂) (h₂₃ : IsGramEquiv H₂ H₃) :
    IsGramEquiv H₁ H₃ := by
  obtain ⟨d₁, hd₁, hEq₁⟩ := h₁₂; obtain ⟨d₂, hd₂, hEq₂⟩ := h₂₃
  refine ⟨fun i ↦ d₁ i * d₂ i, fun i ↦ mul_ne_zero (hd₁ i) (hd₂ i), fun i j ↦ ?_⟩
  calc star (d₁ j * d₂ j) * H₁ i j * (d₁ i * d₂ i)
      = star (d₂ j) * (star (d₁ j) * H₁ i j * d₁ i) * d₂ i := by simp only [star_mul, mul_assoc]
    _ = H₃ i j := by rw [hEq₁, hEq₂]
/-- `IsGramEquiv` is an equivalence relation on `4 × 4` quaternionic matrices. -/
theorem isEquivalence_isGramEquiv : Equivalence IsGramEquiv :=
  ⟨isGramEquiv_refl, isGramEquiv_symm, isGramEquiv_trans⟩
/-- Transpose matrix-product form `H'ᵀ = (Matrix.diagonal d)ᴴ * Hᵀ * Matrix.diagonal d`. -/
theorem isGramEquiv_iff_transpose_eq_conjTranspose_mul_diagonal (H H' : HMat4) :
    IsGramEquiv H H' ↔
      ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧ H'ᵀ = (Matrix.diagonal d)ᴴ * Hᵀ * Matrix.diagonal d := by
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_; rw [← Matrix.ext_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rw [Matrix.transpose_apply, conjTranspose_diagonal_mul_diagonal, Matrix.transpose_apply, h j i]
  · have hji := (h j i).symm
    rwa [Matrix.transpose_apply, conjTranspose_diagonal_mul_diagonal, Matrix.transpose_apply]
      at hji
/-- Entrywise-conjugate matrix-product form for Hermitian matrices. -/
theorem isGramEquiv_iff_map_star_eq_conjTranspose_mul_diagonal {H H' : HMat4}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) : IsGramEquiv H H' ↔
      ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
        H'.map star = (Matrix.diagonal d)ᴴ * H.map star * Matrix.diagonal d := by
  have hHT : H.map star = Hᵀ := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.transpose_apply, ← Matrix.conjTranspose_apply, hH.eq]
  have hH'T : H'.map star = H'ᵀ := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.transpose_apply, ← Matrix.conjTranspose_apply, hH'.eq]
  rw [hHT, hH'T, isGramEquiv_iff_transpose_eq_conjTranspose_mul_diagonal]
/-- On `modelGramMatrix` (`A, A' ∈ [0, π / 2]`), `IsGramEquiv` coincides with
`H' = (Matrix.diagonal d)ᴴ * H * Matrix.diagonal d`. -/
theorem isGramEquiv_modelGramMatrix_iff_conjTranspose_mul_diagonal {κ₁ κ₂ κ₁' κ₂' : ℍ[ℝ]}
    {A A' : ℝ} (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2)) :
    IsGramEquiv (mGM κ₁ κ₂ A) (mGM κ₁' κ₂' A') ↔ ∃ d : Fin 4 → ℍ[ℝ], (∀ i, d i ≠ 0) ∧
      mGM κ₁' κ₂' A' = (Matrix.diagonal d)ᴴ * mGM κ₁ κ₂ A * Matrix.diagonal d := by
  constructor
  · intro hEq
    obtain ⟨rfl, u, huA, hu1, hu2⟩ := (exists_diag_conj_modelGramMatrix_iff hA hA').mp hEq
    have hu_ne : (u : ℍ[ℝ]) ≠ 0 := fun h0 ↦ by
      have h1 := (Unitary.mem_iff.mp u.2).2; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    refine ⟨fun _ ↦ (u : ℍ[ℝ]), fun _ ↦ hu_ne, Matrix.ext fun i j ↦ ?_⟩
    rw [conjTranspose_diagonal_mul_diagonal]
    have hu_u : star (u : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 := (Unitary.mem_iff.mp u.2).1
    have huAn : star (u : ℍ[ℝ]) * expIQuat (-A) * (u : ℍ[ℝ]) = expIQuat (-A) := by
      simpa [mul_assoc] using congrArg star huA
    have hu1s : star (u : ℍ[ℝ]) * star κ₁ * (u : ℍ[ℝ]) = star κ₁' := by
      simpa [mul_assoc] using congrArg star hu1
    have hu2s : star (u : ℍ[ℝ]) * star κ₂ * (u : ℍ[ℝ]) = star κ₂' := by
      simpa [mul_assoc] using congrArg star hu2
    revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [hu_u, huA, huAn, hu1, hu2, hu1s, hu2s]
  · rintro ⟨d, hd, hMat⟩
    have hEq : ∀ i j, star (d i) * mGM κ₁ κ₂ A i j * d j = mGM κ₁' κ₂' A' i j := fun i j ↦ by
      have hij := (congrFun (congrFun hMat i) j).symm
      rwa [conjTranspose_diagonal_mul_diagonal] at hij
    have h10 : star (d 1) * d 0 = 1 := by simpa using hEq 1 0
    have h21 : star (d 2) * d 1 = 1 := by simpa using hEq 2 1
    have h32 : star (d 3) * d 2 = 1 := by simpa using hEq 3 2
    have h02 : star (d 0) * expIQuat A * d 2 = expIQuat A' := neg_inj.mp (by simpa using hEq 0 2)
    have hd2 : d 2 = d 0 := by
      have hs1 : star (d 1) = (d 0)⁻¹ := by
        rw [← one_mul (d 0)⁻¹, ← h10, mul_inv_cancel_right₀ (hd 0)]
      have h12 : star (d 1) * d 2 = 1 := by simpa using congrArg star h21
      rw [hs1] at h12; rw [← one_mul (d 2), ← mul_inv_cancel₀ (hd 0), mul_assoc, h12, mul_one]
    rw [hd2] at h02 h32
    have hd0_norm : ‖d 0‖ = 1 := by
      have hn := congrArg norm h02; simp only [norm_mul, _root_.norm_star, norm_expIQuat,
        mul_one] at hn; nlinarith [norm_nonneg (d 0)]
    have hd0_u : d 0 * star (d 0) = 1 := by
      rw [q_self_mul_star, hd0_norm, one_pow, Quaternion.coe_one]
    have hd1 : d 1 = d 0 := star_injective (by
      rw [← mul_one (star (d 1)), ← hd0_u, ← mul_assoc, h10, one_mul])
    have hd3 : d 3 = d 0 := star_injective (by
      rw [← mul_one (star (d 3)), ← hd0_u, ← mul_assoc, h32, one_mul])
    have hd_fun : d = fun _ ↦ d 0 := funext (fin4_cases rfl hd1 hd2 hd3)
    rw [hd_fun] at hd hEq; exact ⟨fun _ ↦ d 0, hd, hEq⟩
/-- Over `ℍ[ℝ]`, general Hermitian matrices `H, H'` can satisfy `IsGramEquiv H H'` without
satisfying `H' = (Matrix.diagonal δ)ᴴ * H * Matrix.diagonal δ`. -/
theorem exists_hermitian_isGramEquiv_not_conjTranspose_mul_diagonal :
    ∃ H H' : HMat4, H.IsHermitian ∧ H'.IsHermitian ∧ IsGramEquiv H H' ∧
      ¬ ∃ δ : Fin 4 → ℍ[ℝ], H' = (Matrix.diagonal δ)ᴴ * H * Matrix.diagonal δ := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; let qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let H : HMat4 := Matrix.of ![![1, qi, qj, 0], ![-qi, 1, qk, 0], ![-qj, -qk, 1, 0], ![0, 0, 0, 0]]
  let d : Fin 4 → ℍ[ℝ] := ![qi, 1, 1, 1]
  let H' : HMat4 := Matrix.of fun a b ↦ star (d b) * H a b * d a
  have hH : H.IsHermitian := Matrix.ext fun a b ↦ by
    revert a b; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      · simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        exact qext (by simp [qi, qj, qk]) (by simp [qi, qj, qk]) (by simp [qi, qj, qk])
          (by simp [qi, qj, qk])
  have hd : ∀ a, d a ≠ 0 := fin4_cases
    (fun h ↦ by have := congrArg QuaternionAlgebra.imI h; simp [d, qi] at this)
    one_ne_zero one_ne_zero one_ne_zero
  have hH' : H'.IsHermitian := Matrix.ext fun a b ↦ by
    simp only [H', Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star, mul_assoc]
    have hab := congrFun (congrFun hH.eq a) b; rw [Matrix.conjTranspose_apply] at hab; rw [hab]
  refine ⟨H, H', hH, hH', ⟨d, hd, fun _ _ ↦ rfl⟩, fun ⟨δ, hδ⟩ ↦ ?_⟩
  have hEnt : ∀ a b, H' a b = star (δ a) * H a b * δ b := fun a b ↦ by
    have hab := congrFun (congrFun hδ a) b; rwa [conjTranspose_diagonal_mul_diagonal] at hab
  have h00 : star (δ 0) * δ 0 = 1 := by
    have hL : H' 0 0 = 1 := qext (by simp [H', d, H, qi]) (by simp [H', d, H, qi])
      (by simp [H', d, H, qi]) (by simp [H', d, H, qi])
    simpa [H, hL] using (hEnt 0 0).symm
  have h11 : star (δ 1) * δ 1 = 1 := by
    have hL : H' 1 1 = 1 := qext (by simp [H', d, H]) (by simp [H', d, H]) (by simp [H', d, H])
      (by simp [H', d, H])
    simpa [H, hL] using (hEnt 1 1).symm
  have h01 : star (δ 0) * qi * δ 1 = -1 := by
    have hL : H' 0 1 = -1 := qext (by simp [H', d, H, qi]) (by simp [H', d, H, qi])
      (by simp [H', d, H, qi]) (by simp [H', d, H, qi])
    simpa [H, hL] using (hEnt 0 1).symm
  have h12 : star (δ 1) * qk * δ 2 = qk := by
    have hL : H' 1 2 = qk := qext (by simp [H', d, H, qk]) (by simp [H', d, H, qk])
      (by simp [H', d, H, qk]) (by simp [H', d, H, qk])
    simpa [H, hL] using (hEnt 1 2).symm
  have h02 : star (δ 0) * qj * δ 2 = -qk := by
    have hL : H' 0 2 = -qk := qext (by simp [H', d, H, qi, qj, qk])
      (by simp [H', d, H, qi, qj, qk]) (by simp [H', d, H, qi, qj, qk])
      (by simp [H', d, H, qi, qj, qk])
    simpa [H, hL] using (hEnt 0 2).symm
  have hunit : ∀ k, star (δ k) * δ k = 1 → δ k * star (δ k) = 1 := fun k hk ↦ by
    rw [q_star_mul_self] at hk
    have hn : ‖δ k‖ ^ 2 = 1 := by
      simpa only [Quaternion.re_coe, QuaternionAlgebra.re_one] using
        congrArg QuaternionAlgebra.re hk
    rw [q_self_mul_star, hn, Quaternion.coe_one]
  have hs0 : star (δ 0) = star (δ 1) * qi := by
    have h1 : qi * δ 1 = -δ 0 := by
      rw [← one_mul (qi * δ 1), ← hunit 0 h00]; simp only [mul_assoc]
      rw [← mul_assoc (star (δ 0)), h01, mul_neg, mul_one]
    have h2 := congrArg star h1
    have hqi_s : star qi = -qi := qext (by simp [qi]) (by simp [qi]) (by simp [qi]) (by simp [qi])
    rw [star_mul, hqi_s, mul_neg, star_neg] at h2; exact neg_inj.mp h2.symm
  have hd2 : δ 2 = -qk * δ 1 * qk := by
    have hqk_sq : (-qk) * qk = 1 := qext (by simp [qk]) (by simp [qk]) (by simp [qk]) (by simp [qk])
    calc δ 2 = ((-qk) * (δ 1 * star (δ 1)) * qk) * δ 2 := by
            rw [hunit 1 h11, mul_one, hqk_sq, one_mul]
      _ = (-qk) * δ 1 * (star (δ 1) * qk * δ 2) := by simp only [mul_assoc]
      _ = -qk * δ 1 * qk := by rw [h12, neg_mul]
  have hij_qk : qi * qj * (-qk) = 1 := qext (by simp [qi, qj, qk]) (by simp [qi, qj, qk])
    (by simp [qi, qj, qk]) (by simp [qi, qj, qk])
  have hcalc : star (δ 0) * qj * δ 2 = qk := by
    rw [hs0, hd2]
    calc star (δ 1) * qi * qj * (-qk * δ 1 * qk)
        = star (δ 1) * (qi * qj * (-qk)) * δ 1 * qk := by simp only [mul_assoc, neg_mul]
      _ = qk := by rw [hij_qk, mul_one, h11, one_mul]
  have himK := congrArg QuaternionAlgebra.imK (hcalc.symm.trans h02)
  simp [qk] at himK; norm_num at himK
/-- Any two homogeneous lifts of the same quadruple have `IsGramEquiv` Gram matrices. -/
theorem isGramEquiv_gramMatrix_of_isLift {n : ℕ} (p : Fin 4 → ClosedSpace n)
    {u v : HQuad[n]} (hu : ∀ i, IsLift (p i) (u i)) (hv : ∀ i, IsLift (p i) (v i)) :
    IsGramEquiv (gramMatrix u) (gramMatrix v) := by
  choose d hd hveq using fun i ↦ (hu i).eq_vecScale (hv i)
  exact ⟨d, hd, fun i j ↦ by rw [funext hveq, gramMatrix_vecScale]⟩
/-- Rescaling a lift realizes every matrix in the `IsGramEquiv` equivalence class. -/
theorem exists_isLift_gramMatrix_eq_of_isGramEquiv {n : ℕ} (p : Fin 4 → ClosedSpace n)
    {u : HQuad[n]} (hu : ∀ i, IsLift (p i) (u i)) {H : HMat4} (hEq : IsGramEquiv (gramMatrix u) H) :
    ∃ v : HQuad[n], (∀ i, IsLift (p i) (v i)) ∧ gramMatrix v = H := by
  obtain ⟨d, hd, hdH⟩ := hEq
  exact ⟨fun i ↦ vSc (u i) (d i), fun i ↦ (hu i).vecScale (hd i),
    Matrix.ext fun i j ↦ by rw [gramMatrix_vecScale, hdH]⟩
/-- Any pair of non-orthogonal null vectors `(u₀, u₁)` can be mapped by `Sp n` (`1 ≤ n`) so that
`u₀ ↦ originLift n` and `u₁ ↦ vecScale (inftyLift n) (-star (hermForm u₀ u₁))`. -/
theorem exists_sp_mulVec_align_zero_one {n : ℕ} (hn : 1 ≤ n) {u₀ u₁ : HVec[n]}
    (hu₀ : IsNull u₀) (hu₁ : IsNull u₁) (h01 : hF u₀ u₁ ≠ 0) :
    ∃ g : Sp n, g.val *ᵥ u₀ = originLift n ∧
      g.val *ᵥ u₁ = vSc (inftyLift n) (-star (hF u₀ u₁)) := by
  let b₀ : Boundary n := mkBoundary u₀ hu₀; let b₁ : Boundary n := mkBoundary u₁ hu₁
  have hb01 : b₀ ≠ b₁ := fun h ↦ by
    obtain ⟨c, _, rfl⟩ := (isLift_mkBoundary_coe u₀ hu₀).eq_vecScale
      (congrArg cB h ▸ isLift_mkBoundary_coe u₁ hu₁)
    rw [hermForm_vecScale_right, hermForm_self_eq_coe, hu₀.hermQuad_eq_zero,
      Quaternion.coe_zero, mul_zero] at h01; exact h01 rfl
  obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_sp_smul_eq_pair_boundary hn hb01
  have hl0 : IsLift (cB (originPoint hn)) (g₁.val *ᵥ u₀) := by
    rw [← hg₁0, coeBoundary_smul]; exact (isLift_mkBoundary_coe u₀ hu₀).smul g₁
  have hl1 : IsLift (cB (inftyPoint hn)) (g₁.val *ᵥ u₁) := by
    rw [← hg₁1, coeBoundary_smul]; exact (isLift_mkBoundary_coe u₁ hu₁).smul g₁
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := (stdLift_origin hn ▸ isLift_stdLift hn _).eq_vecScale hl0
  obtain ⟨c₁, _, hc₁_eq⟩ := (stdLift_infty hn ▸ isLift_stdLift hn _).eq_vecScale hl1
  let g₂ : Sp n := diagSp hn (star c₀) (star_ne_zero.mpr hc₀) 1; let g : Sp n := g₂ * g₁
  have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hg0 : g.val *ᵥ u₀ = originLift n := by
    change (g₂.val * g₁.val) *ᵥ u₀ = originLift n; rw [← Matrix.mulVec_mulVec, hc₀_eq]
    refine funext (fin_cases_zlm (by simp [g₂, diagSp_mulVec_zero hn, originLift_of_ne_last h0l])
      (by simp [g₂, diagSp_mulVec_last hn, inv_mul_cancel₀ hc₀]) fun k ↦ ?_)
    have hz0 : (fun j ↦ vSc (originLift n) c₀ (midIdx j)) = 0 :=
      funext fun j ↦ by simp [originLift_of_ne_last (midIdx_ne_last j)]
    rw [diagSp_mulVec_midIdx hn, hz0]; simp [originLift_of_ne_last (midIdx_ne_last k)]
  have hg1 : g.val *ᵥ u₁ = vSc (inftyLift n) (star c₀ * c₁) := by
    change (g₂.val * g₁.val) *ᵥ u₁ = vSc (inftyLift n) (star c₀ * c₁)
    rw [← Matrix.mulVec_mulVec, hc₁_eq]
    refine funext (fin_cases_zlm (by simp [g₂, diagSp_mulVec_zero hn])
      (by simp [g₂, diagSp_mulVec_last hn, inftyLift_of_ne_zero h0l.symm]) fun k ↦ ?_)
    have hz0 : (fun j ↦ vSc (inftyLift n) c₁ (midIdx j)) = 0 :=
      funext fun j ↦ by simp [inftyLift_of_ne_zero (midIdx_ne_zero j)]
    rw [diagSp_mulVec_midIdx hn, hz0]; simp [inftyLift_of_ne_zero (midIdx_ne_zero k)]
  have hc_eq : star c₀ * c₁ = -star (hF u₀ u₁) := by
    have hf : hF (g.val *ᵥ u₀) (g.val *ᵥ u₁) = hF u₀ u₁ := hermForm_mulVec g u₀ u₁
    rw [hg0, hg1, hermForm_vecScale_right, hermForm_originLift_inftyLift hn, mul_neg,
      mul_one] at hf
    have hs := congrArg star hf; simp only [star_neg, star_star] at hs
    exact neg_eq_iff_eq_neg.mp hs
  exact ⟨g, hg0, hc_eq ▸ hg1⟩
/-- **Fundamental Gram-lift congruence theorem**: for `1 ≤ n` and null quadruples `p, q` with
`hermForm (p 0) (p 1) ≠ 0`, an `Sp n` element maps `p` to `q` iff `gramMatrix p = gramMatrix q`. -/
theorem exists_sp_mulVec_eq_iff_gramMatrix_eq {n : ℕ} (hn : 1 ≤ n) {p q : HQuad[n]}
    (hp : ∀ i, IsNull (p i)) (hq : ∀ i, IsNull (q i)) (hp01 : hF (p 0) (p 1) ≠ 0) :
    (∃ h : Sp n, ∀ i, h.val *ᵥ p i = q i) ↔ gramMatrix p = gramMatrix q := by
  refine ⟨fun ⟨h, hh⟩ ↦ by
    rw [show q = fun i ↦ h.val *ᵥ p i from funext fun i ↦ (hh i).symm, gramMatrix_mulVec],
    fun hG ↦ ?_⟩
  have h01_eq : hF (p 0) (p 1) = hF (q 0) (q 1) := congrFun (congrFun hG 0) 1
  obtain ⟨gp, hgp0, hgp1⟩ := exists_sp_mulVec_align_zero_one hn (hp 0) (hp 1) hp01
  obtain ⟨gq, hgq0, hgq1⟩ := exists_sp_mulVec_align_zero_one hn (hq 0) (hq 1) (h01_eq ▸ hp01)
  set p' : HQuad[n] := fun i ↦ gp.val *ᵥ p i; set q' : HQuad[n] := fun i ↦ gq.val *ᵥ q i
  have hG' : gramMatrix p' = gramMatrix q' := by simp only [p', q', gramMatrix_mulVec, hG]
  set c : ℍ[ℝ] := -star (hF (p 0) (p 1))
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hp01)
  have hp'1 : p' 1 = vSc (inftyLift n) c := hgp1
  have hq'1 : q' 1 = vSc (inftyLift n) c := by simpa [c, h01_eq] using hgq1
  have h_zero : ∀ i : Fin 4, p' i 0 = q' i 0 := fun i ↦ by
    have hi0 := congrFun (congrFun hG' i) 0; simp only [gramMatrix_apply] at hi0
    change hF (p' i) (gp.val *ᵥ p 0) = hF (q' i) (gq.val *ᵥ q 0) at hi0
    rwa [hgp0, hgq0, hermForm_originLift_right_eq hn, hermForm_originLift_right_eq hn] at hi0
  have h_last : ∀ i : Fin 4, p' i (Fin.last n) = q' i (Fin.last n) := fun i ↦ by
    have hi1 := congrFun (congrFun hG' i) 1; simp only [gramMatrix_apply] at hi1
    rw [hp'1, hq'1, hermForm_vecScale_right, hermForm_vecScale_right,
      hermForm_inftyLift_right_eq hn, hermForm_inftyLift_right_eq hn, mul_neg, mul_neg,
      neg_inj] at hi1
    exact mul_left_cancel₀ (star_ne_zero.mpr hc_ne) hi1
  have h_mid : ∀ i j : Fin 4,
      star (fun k ↦ p' j (midIdx k)) ⬝ᵥ (fun k ↦ p' i (midIdx k)) =
        star (fun k ↦ q' j (midIdx k)) ⬝ᵥ (fun k ↦ q' i (midIdx k)) := fun i j ↦ by
    have hij := congrFun (congrFun hG' i) j
    simp only [gramMatrix_apply, hermForm_eq_fin hn, h_zero, h_last] at hij
    exact add_left_cancel (add_right_cancel hij)
  obtain ⟨A, hA, hA2, hA3⟩ := exists_unitary_mulVec_pair_eq (h_mid 2 2) (h_mid 3 3) (h_mid 2 3)
  let kSp : Sp n := diagSp hn 1 one_ne_zero ⟨A, hA⟩
  have hm : ∀ i : Fin 4, A *ᵥ (fun k ↦ p' i (midIdx k)) = fun k ↦ q' i (midIdx k) := by
    refine fin4_cases ?_ ?_ hA2 hA3
    · have hz1 : (fun k ↦ p' 0 (midIdx k)) = 0 := funext fun k ↦ by
        change (gp.val *ᵥ p 0) (midIdx k) = 0; rw [hgp0, originLift_of_ne_last (midIdx_ne_last k)]
      have hz2 : (fun k ↦ q' 0 (midIdx k)) = 0 := funext fun k ↦ by
        change (gq.val *ᵥ q 0) (midIdx k) = 0; rw [hgq0, originLift_of_ne_last (midIdx_ne_last k)]
      rw [hz1, hz2, Matrix.mulVec_zero]
    · have hz1 : (fun k ↦ p' 1 (midIdx k)) = 0 := funext fun k ↦ by
        rw [Pi.zero_apply, hp'1, vecScale_apply, inftyLift_of_ne_zero (midIdx_ne_zero k), zero_mul]
      have hz2 : (fun k ↦ q' 1 (midIdx k)) = 0 := funext fun k ↦ by
        rw [Pi.zero_apply, hq'1, vecScale_apply, inftyLift_of_ne_zero (midIdx_ne_zero k), zero_mul]
      rw [hz1, hz2, Matrix.mulVec_zero]
  have hk : ∀ i : Fin 4, kSp.val *ᵥ p' i = q' i := fun i ↦
    funext (fin_cases_zlm (by simp [kSp, diagSp_mulVec_zero hn, h_zero i])
      (by simp [kSp, diagSp_mulVec_last hn, h_last i])
      fun k ↦ by rw [diagSp_mulVec_midIdx hn]; exact congrFun (hm i) k)
  refine ⟨gq⁻¹ * kSp * gp, fun i ↦ ?_⟩
  calc (gq⁻¹ * kSp * gp).val *ᵥ p i
      = gq⁻¹.val *ᵥ (kSp.val *ᵥ p' i) := by
          change (gq⁻¹.val * kSp.val * gp.val) *ᵥ p i = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = q i := by
          rw [hk i, Matrix.mulVec_mulVec, show gq⁻¹.val * gq.val = 1 from
            congrArg Sp.val (inv_mul_cancel gq), Matrix.one_mulVec]
/-- Two boundary quadruples (`p 0 ≠ p 1`, `1 ≤ n`) are congruent in `Sp n` iff their lifts have
`IsGramEquiv` Gram matrices. -/
theorem quadruple_congruent_sp_iff_isGramEquiv {n : ℕ} (hn : 1 ≤ n) {p q : Fin 4 → Boundary n}
    (hp01 : p 0 ≠ p 1) {pVec qVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (p i)) (pVec i))
    (hqLift : ∀ i, IsLift (cB (q i)) (qVec i)) :
    (∃ g : Sp n, ∀ i, g • p i = q i) ↔ IsGramEquiv (gramMatrix pVec) (gramMatrix qVec) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have hglift : ∀ i, IsLift (cB (q i)) (g.val *ᵥ pVec i) := fun i ↦ by
      rw [← hg i, coeBoundary_smul]; exact (hpLift i).smul g
    simpa [gramMatrix_mulVec] using
      isGramEquiv_gramMatrix_of_isLift (fun i ↦ cB (q i)) hglift hqLift
  · obtain ⟨v, hvLift, hvG⟩ :=
      exists_isLift_gramMatrix_eq_of_isGramEquiv (fun i ↦ cB (p i)) hpLift hEq
    have hv01 := hermForm_ne_zero_of_ne hn (fun h ↦ hp01 (coeBoundary_injective n h))
      (hvLift 0) (hvLift 1)
    obtain ⟨g, hg⟩ := (exists_sp_mulVec_eq_iff_gramMatrix_eq hn
      (fun i ↦ (hvLift i).isNull_of_boundary)
      (fun i ↦ (hqLift i).isNull_of_boundary) hv01).mpr hvG
    refine ⟨g, fun i ↦ coeBoundary_injective n ?_⟩
    have hl1 : IsLift (cB (g • p i)) (g.val *ᵥ v i) := by
      rw [coeBoundary_smul]; exact (hvLift i).smul g
    rw [hg i] at hl1; exact hl1.eq_point (hqLift i)
/-- Two pairwise distinct quadruples in `Boundary n` (`1 ≤ n`) are congruent in `PSp n` iff their
associated Gram matrices are `IsGramEquiv`. -/
theorem quadruple_congruent_psp_iff_isGramEquiv {n : ℕ} (hn : 1 ≤ n) {p q : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (_hq : Pairwise fun i j ↦ q i ≠ q j) {pVec qVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) (hqLift : ∀ i, IsLift (cB (q i)) (qVec i)) :
    (∃ f : PSp n, ∀ i, f • p i = q i) ↔ IsGramEquiv (gramMatrix pVec) (gramMatrix qVec) := by
  rw [← quadruple_congruent_sp_iff_isGramEquiv hn (hp (by decide)) hpLift hqLift]
  exact ⟨fun ⟨f, hf⟩ ↦ QuotientGroup.induction_on f (fun g hg ↦
      ⟨g, fun i ↦ by simpa [quotient_mk_smul_boundary] using hg i⟩) hf,
    fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, fun i ↦ by rw [quotient_mk_smul_boundary, hg i]⟩⟩
/-- Step 1 scaling factor `λ₂ = ⟨p₂, p₁⟩⁻¹`. -/
noncomputable def stepOneLambda₂ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] := (hF (pVec 1) (pVec 0))⁻¹
/-- Defining formula for `stepOneLambda₂`. -/
theorem stepOneLambda₂_def {n : ℕ} (pVec : HQuad[n]) :
    stepOneLambda₂ pVec = (hF (pVec 1) (pVec 0))⁻¹ := by rfl
/-- Step 1 scaling factor `λ₃ = ⟨p₃, p₂⟩⁻¹ ⟨p₁, p₂⟩`. -/
noncomputable def stepOneLambda₃ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  (hF (pVec 2) (pVec 1))⁻¹ * hF (pVec 0) (pVec 1)
/-- Defining formula for `stepOneLambda₃`. -/
theorem stepOneLambda₃_def {n : ℕ} (pVec : HQuad[n]) :
    stepOneLambda₃ pVec = (hF (pVec 2) (pVec 1))⁻¹ * hF (pVec 0) (pVec 1) := by rfl
/-- Step 1 scaling factor `λ₄ = ⟨p₄, p₃⟩⁻¹ ⟨p₂, p₃⟩ ⟨p₂, p₁⟩⁻¹`. -/
noncomputable def stepOneLambda₄ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  (hF (pVec 3) (pVec 2))⁻¹ * hF (pVec 1) (pVec 2) * (hF (pVec 1) (pVec 0))⁻¹
/-- Defining formula for `stepOneLambda₄`. -/
theorem stepOneLambda₄_def {n : ℕ} (pVec : HQuad[n]) : stepOneLambda₄ pVec =
    (hF (pVec 3) (pVec 2))⁻¹ * hF (pVec 1) (pVec 2) * (hF (pVec 1) (pVec 0))⁻¹ := by rfl
/-- Step 1 scaling factor `λ₁ = (quatNu ⟨p₁, p₃ λ₃⟩ * j) / √‖⟨p₁, p₃ λ₃⟩‖`. -/
noncomputable def stepOneLambda₁ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  let w := hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))
  (Real.sqrt ‖w‖)⁻¹ • (quatNu w * ⟨0, 0, 1, 0⟩)
/-- Defining formula for `stepOneLambda₁`. -/
theorem stepOneLambda₁_def {n : ℕ} (pVec : HQuad[n]) : stepOneLambda₁ pVec =
    let w := hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))
    (Real.sqrt ‖w‖)⁻¹ • (quatNu w * ⟨0, 0, 1, 0⟩) := by rfl
/-- Without the right factor `j`, `quatNu w / √‖w‖` conjugates `w` (`-w.re / ‖w‖ = cos A`,
`A ∈ (0, π / 2)`) to `-expIQuat (-A) ≠ -expIQuat A`. -/
theorem exists_stepOne_printed_lambda1_sign_mismatch {A : ℝ} (hA : A ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ w : ℍ[ℝ], w ≠ 0 ∧ -w.re / ‖w‖ = Real.cos A ∧
      let lamPrinted : ℍ[ℝ] := (Real.sqrt ‖w‖)⁻¹ • quatNu w
      star lamPrinted * w * lamPrinted = -expIQuat (-A) ∧
        star lamPrinted * w * lamPrinted ≠ -expIQuat A := by
  let w : ℍ[ℝ] := -expIQuat A
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_expIQuat]
  have hsin : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA.1 (by linarith [Real.pi_pos, hA.2])
  refine ⟨w, by simp [w, expIQuat_ne_zero], by simp [w, hw_norm, re_expIQuat], ?_⟩
  intro lamPrinted
  have hconj : star lamPrinted * w * lamPrinted = -expIQuat (-A) := by
    rw [show lamPrinted = quatNu w by simp [lamPrinted, hw_norm], star_quatNu, quatNu_conj]
    have hsq : Real.sqrt (w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2) = Real.sin A := by
      simp only [w, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg,
        QuaternionAlgebra.imK_neg, imI_expIQuat, imJ_expIQuat, imK_expIQuat]
      rw [show (-Real.sin A) ^ 2 + (-0) ^ 2 + (-0) ^ 2 = Real.sin A ^ 2 by ring,
        Real.sqrt_sq hsin.le]
    rw [hsq]; exact qext (by simp [w, expIQuat_def, Real.cos_neg])
      (by simp [expIQuat_def, Real.sin_neg]) (by simp [expIQuat_def]) (by simp [expIQuat_def])
  refine ⟨hconj, fun heq ↦ ?_⟩
  have himI := congrArg QuaternionAlgebra.imI (neg_inj.mp (hconj.symm.trans heq))
  simp only [imI_expIQuat, Real.sin_neg] at himI; linarith
private noncomputable def stepOneVec {n : ℕ} (pVec : HQuad[n]) : HQuad[n] :=
  let l₁ := stepOneLambda₁ pVec
  ![vSc (pVec 0) l₁, vSc (pVec 1) (stepOneLambda₂ pVec * (star l₁)⁻¹),
    vSc (pVec 2) (stepOneLambda₃ pVec * l₁), vSc (pVec 3) (stepOneLambda₄ pVec * (star l₁)⁻¹)]
/-- Step 2 unit complex quaternion `μ = quatSigma ⟨p₁ λ₁, p₄ λ₄ (star λ₁)⁻¹⟩ ⟨...⟩`. -/
noncomputable def stepTwoMu {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  let s := stepOneVec pVec; quatSigma (hF (s 0) (s 3)) (hF (s 1) (s 3))
/-- Defining formula for `stepTwoMu`. -/
theorem stepTwoMu_def {n : ℕ} (pVec : HQuad[n]) : stepTwoMu pVec =
    let l₁ := stepOneLambda₁ pVec
    quatSigma (hF (vSc (pVec 0) l₁) (vSc (pVec 3) (stepOneLambda₄ pVec * (star l₁)⁻¹)))
      (hF (vSc (pVec 1) (stepOneLambda₂ pVec * (star l₁)⁻¹))
        (vSc (pVec 3) (stepOneLambda₄ pVec * (star l₁)⁻¹))) := by rfl
/-- Combined three-step scaling factors `(ν₁, ν₂, ν₃, ν₄)`. -/
noncomputable def normNu {n : ℕ} (pVec : HQuad[n]) : Fin 4 → ℍ[ℝ] :=
  let l₁ := stepOneLambda₁ pVec; let μ := stepTwoMu pVec
  ![l₁ * μ, stepOneLambda₂ pVec * (star l₁)⁻¹ * μ, stepOneLambda₃ pVec * l₁ * μ,
    stepOneLambda₄ pVec * (star l₁)⁻¹ * μ]
/-- Defining formula for `normNu`. -/
theorem normNu_def {n : ℕ} (pVec : HQuad[n]) : normNu pVec =
    let l₁ := stepOneLambda₁ pVec; let μ := stepTwoMu pVec
    ![l₁ * μ, stepOneLambda₂ pVec * (star l₁)⁻¹ * μ, stepOneLambda₃ pVec * l₁ * μ,
      stepOneLambda₄ pVec * (star l₁)⁻¹ * μ] := by rfl
/-- Normalized lift `n_i = vecScale (p_i) (normNu pVec i)` produced by Steps 1–3. -/
noncomputable def normLift {n : ℕ} (pVec : HQuad[n]) : HQuad[n] :=
  fun i ↦ vSc (pVec i) (normNu pVec i)
/-- Defining formula for `normLift`. -/
theorem normLift_def {n : ℕ} (pVec : HQuad[n]) :
    normLift pVec = fun i ↦ vSc (pVec i) (normNu pVec i) := by rfl
/-- Evaluation of `normLift` on index `i`. -/
@[simp] theorem normLift_apply {n : ℕ} (pVec : HQuad[n]) (i : Fin 4) :
    normLift pVec i = vSc (pVec i) (normNu pVec i) := by rfl
/-- Step 3 complex coordinate `c₁` of `g₁₄ = c₁ + t j`. -/
noncomputable def stepThreeC₁ {n : ℕ} (pVec : HQuad[n]) : ℂ :=
  Quaternion.cFst (hF (normLift pVec 0) (normLift pVec 3))
/-- Defining formula for `stepThreeC₁`. -/
theorem stepThreeC₁_def {n : ℕ} (pVec : HQuad[n]) :
    stepThreeC₁ pVec = Quaternion.cFst (hF (normLift pVec 0) (normLift pVec 3)) := by rfl
/-- Step 3 real coordinate `t ≥ 0` of `g₁₄ = c₁ + t j`. -/
noncomputable def stepThreeT {n : ℕ} (pVec : HQuad[n]) : ℝ :=
  (hF (normLift pVec 0) (normLift pVec 3)).imJ
/-- Defining formula for `stepThreeT`. -/
theorem stepThreeT_def {n : ℕ} (pVec : HQuad[n]) :
    stepThreeT pVec = (hF (normLift pVec 0) (normLift pVec 3)).imJ := by rfl
/-- Step 3 complex coordinate `c₂` of `g₂₄ = c₂ + c₃ j`. -/
noncomputable def stepThreeC₂ {n : ℕ} (pVec : HQuad[n]) : ℂ :=
  Quaternion.cFst (hF (normLift pVec 1) (normLift pVec 3))
/-- Defining formula for `stepThreeC₂`. -/
theorem stepThreeC₂_def {n : ℕ} (pVec : HQuad[n]) :
    stepThreeC₂ pVec = Quaternion.cFst (hF (normLift pVec 1) (normLift pVec 3)) := by rfl
/-- Step 3 complex coordinate `c₃` of `g₂₄ = c₂ + c₃ j`. -/
noncomputable def stepThreeC₃ {n : ℕ} (pVec : HQuad[n]) : ℂ :=
  Quaternion.cSnd (hF (normLift pVec 1) (normLift pVec 3))
/-- Defining formula for `stepThreeC₃`. -/
theorem stepThreeC₃_def {n : ℕ} (pVec : HQuad[n]) :
    stepThreeC₃ pVec = Quaternion.cSnd (hF (normLift pVec 1) (normLift pVec 3)) := by rfl
private lemma stepOne_gramMatrix_eq {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    let s := stepOneVec pVec; let A := cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))
    (∀ i, normNu pVec i ≠ 0) ∧ gramMatrix s = mGM (hF (s 0) (s 3)) (hF (s 1) (s 3)) A := by
  intro s A
  have hne : ∀ i j : Fin 4, i ≠ j → hF (pVec i) (pVec j) ≠ 0 := fun i j hij ↦
    hermForm_ne_zero_of_ne hn (fun h ↦ hp hij (coeBoundary_injective n h)) (hpLift i) (hpLift j)
  set g₀₁ := hF (pVec 0) (pVec 1); set g₁₂ := hF (pVec 1) (pVec 2); set g₂₃ := hF (pVec 2) (pVec 3)
  have hg₀₁ : g₀₁ ≠ 0 := hne 0 1 (by decide); have hg₁₂ : g₁₂ ≠ 0 := hne 1 2 (by decide)
  have hg₂₃ : g₂₃ ≠ 0 := hne 2 3 (by decide)
  have hs₁₀ : hF (pVec 1) (pVec 0) = star g₀₁ := hermForm_conj_symm _ _
  have hs₂₁ : hF (pVec 2) (pVec 1) = star g₁₂ := hermForm_conj_symm _ _
  have hs₃₂ : hF (pVec 3) (pVec 2) = star g₂₃ := hermForm_conj_symm _ _
  have hl₂_eq : stepOneLambda₂ pVec = (star g₀₁)⁻¹ := by rw [stepOneLambda₂_def, hs₁₀]
  have hl₃_eq : stepOneLambda₃ pVec = (star g₁₂)⁻¹ * g₀₁ := by rw [stepOneLambda₃_def, hs₂₁]
  have hl₄_eq : stepOneLambda₄ pVec = (star g₂₃)⁻¹ * g₁₂ * (star g₀₁)⁻¹ := by
    rw [stepOneLambda₄_def, hs₃₂, hs₁₀]
  have hl₂_ne : stepOneLambda₂ pVec ≠ 0 := hl₂_eq ▸ inv_ne_zero (star_ne_zero.mpr hg₀₁)
  have hl₃_ne : stepOneLambda₃ pVec ≠ 0 :=
    hl₃_eq ▸ mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₁₂)) hg₀₁
  have hl₄_ne : stepOneLambda₄ pVec ≠ 0 := hl₄_eq ▸ mul_ne_zero
    (mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₂₃)) hg₁₂) (inv_ne_zero (star_ne_zero.mpr hg₀₁))
  set w : ℍ[ℝ] := hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))
  have hw_eq : w = (‖g₁₂‖ ^ 2)⁻¹ • hermTriple (pVec 0) (pVec 1) (pVec 2) := by
    have hinv : g₁₂⁻¹ = (‖g₁₂‖ ^ 2)⁻¹ • star g₁₂ := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq]
    change hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec)) = _
    rw [hermForm_vecScale_right, hl₃_eq, star_mul, star_inv₀, star_star, hinv, hermTriple_def,
      hs₁₀, hs₂₁]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hT_ne := hermTriple_ne_zero hn (fun h ↦ hp (by decide) (coeBoundary_injective n h))
    (fun h ↦ hp (by decide) (coeBoundary_injective n h))
    (fun h ↦ hp (by decide) (coeBoundary_injective n h)) (hpLift 0) (hpLift 1) (hpLift 2)
  have hc_pos : 0 < (‖g₁₂‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg₁₂))
  have hw_ne : w ≠ 0 := by rw [hw_eq]; exact smul_ne_zero hc_pos.ne' hT_ne
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hqj_ne : quatNu w * qj ≠ 0 := mul_ne_zero (quatNu_ne_zero w)
    (fun h ↦ by have := congrArg QuaternionAlgebra.imJ h; simp [qj] at this)
  have hl₁_ne : stepOneLambda₁ pVec ≠ 0 := by
    rw [stepOneLambda₁_def]
    exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw_ne)).ne') hqj_ne
  have hμ_ne : stepTwoMu pVec ≠ 0 := quatSigma_ne_zero _ _
  have hnu_ne : ∀ i, normNu pVec i ≠ 0 := fin4_cases (mul_ne_zero hl₁_ne hμ_ne)
    (mul_ne_zero (mul_ne_zero hl₂_ne (inv_ne_zero (star_ne_zero.mpr hl₁_ne))) hμ_ne)
    (mul_ne_zero (mul_ne_zero hl₃_ne hl₁_ne) hμ_ne)
    (mul_ne_zero (mul_ne_zero hl₄_ne (inv_ne_zero (star_ne_zero.mpr hl₁_ne))) hμ_ne)
  have hNull : ∀ i, hF (s i) (s i) = 0 := fun i ↦ by
    have hsL : IsNull (s i) := fin4_cases (P := fun k ↦ IsNull (s k))
      ((hpLift 0).isNull_of_boundary.vecScale hl₁_ne)
      ((hpLift 1).isNull_of_boundary.vecScale
        (mul_ne_zero hl₂_ne (inv_ne_zero (star_ne_zero.mpr hl₁_ne))))
      ((hpLift 2).isNull_of_boundary.vecScale (mul_ne_zero hl₃_ne hl₁_ne))
      ((hpLift 3).isNull_of_boundary.vecScale
        (mul_ne_zero hl₄_ne (inv_ne_zero (star_ne_zero.mpr hl₁_ne)))) i
    rw [hermForm_self_eq_coe, hsL.hermQuad_eq_zero, Quaternion.coe_zero]
  have hs01 : hF (s 0) (s 1) = 1 := by
    change hF (vSc (pVec 0) (stepOneLambda₁ pVec))
      (vSc (pVec 1) (stepOneLambda₂ pVec * (star (stepOneLambda₁ pVec))⁻¹)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₂_eq, show hF (pVec 0) (pVec 1) = g₀₁
      from rfl]; simp only [star_mul, star_inv₀, star_star, mul_assoc, inv_mul_cancel_left₀ hg₀₁,
      inv_mul_cancel₀ hl₁_ne]
  have hs12 : hF (s 1) (s 2) = 1 := by
    change hF (vSc (pVec 1) (stepOneLambda₂ pVec * (star (stepOneLambda₁ pVec))⁻¹))
      (vSc (pVec 2) (stepOneLambda₃ pVec * stepOneLambda₁ pVec)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₂_eq, hl₃_eq,
      show hF (pVec 1) (pVec 2) = g₁₂ from rfl]
    simp only [star_mul, star_inv₀, star_star, mul_assoc, inv_mul_cancel_left₀ hg₁₂,
      mul_inv_cancel_left₀ (star_ne_zero.mpr hg₀₁), mul_inv_cancel₀ (star_ne_zero.mpr hl₁_ne)]
  have hs23 : hF (s 2) (s 3) = 1 := by
    change hF (vSc (pVec 2) (stepOneLambda₃ pVec * stepOneLambda₁ pVec))
      (vSc (pVec 3) (stepOneLambda₄ pVec * (star (stepOneLambda₁ pVec))⁻¹)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₃_eq, hl₄_eq,
      show hF (pVec 2) (pVec 3) = g₂₃ from rfl]
    simp only [star_mul, star_inv₀, star_star, mul_assoc, inv_mul_cancel_left₀ hg₂₃,
      mul_inv_cancel_left₀ (star_ne_zero.mpr hg₁₂), inv_mul_cancel_left₀ hg₀₁,
      inv_mul_cancel₀ hl₁_ne]
  have hs02 : hF (s 0) (s 2) = -expIQuat A := by
    have hqj_star : star (quatNu w * qj) = -qj * (quatNu w)⁻¹ := by
      have hj_s : star qj = -qj := qext (by simp [qj]) (by simp [qj]) (by simp [qj]) (by simp [qj])
      rw [star_mul, hj_s, star_quatNu]
    have hconj_w : star (quatNu w * qj) * w * (quatNu w * qj) =
        ⟨w.re, -Real.sqrt (w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2), 0, 0⟩ := by
      rw [hqj_star, show -qj * (quatNu w)⁻¹ * w * (quatNu w * qj) =
        -qj * ((quatNu w)⁻¹ * w * quatNu w) * qj by simp only [mul_assoc], quatNu_conj]
      exact qext (by simp [qj]) (by simp [qj]) (by simp [qj]) (by simp [qj])
    have hw_re : w.re / ‖w‖ = -Real.cos A := by
      have hcosA := cos_cartanAngle hn (hpLift 0) (hpLift 1) (hpLift 2)
      rw [hw_eq, QuaternionAlgebra.re_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc_pos, mul_div_mul_left _ _ hc_pos.ne']
      change _ = -Real.cos (cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))); rw [hcosA]; ring
    have hA_mem := cartanAngle_mem_Icc hn (cB (p 0)) (cB (p 1)) (cB (p 2))
    have hsin_nn : 0 ≤ Real.sin A :=
      Real.sin_nonneg_of_nonneg_of_le_pi hA_mem.1 (by linarith [Real.pi_pos, hA_mem.2])
    have hw_im : Real.sqrt (w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2) / ‖w‖ = Real.sin A := by
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hnsq : w.re ^ 2 + (w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2) = ‖w‖ ^ 2 := by
        rw [sq ‖w‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; ring
      have wre_eq : w.re = -Real.cos A * ‖w‖ := (div_eq_iff hwn.ne').mp hw_re
      have him_sq : w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = (Real.sin A * ‖w‖) ^ 2 := by
        linear_combination hnsq - (-Real.cos A * ‖w‖ + w.re) * wre_eq -
          ‖w‖ ^ 2 * Real.sin_sq_add_cos_sq A
      rw [him_sq, Real.sqrt_sq (mul_nonneg hsin_nn hwn.le), mul_div_cancel_right₀ _ hwn.ne']
    change hF (vSc (pVec 0) (stepOneLambda₁ pVec))
      (vSc (pVec 2) (stepOneLambda₃ pVec * stepOneLambda₁ pVec)) = -expIQuat A
    rw [← vecScale_mul (pVec 2), hermForm_vecScale_right, hermForm_vecScale_left, ← mul_assoc]
    change star (stepOneLambda₁ pVec) * w * stepOneLambda₁ pVec = -expIQuat A
    rw [stepOneLambda₁_def, QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_smul, ← sq, inv_pow, Real.sq_sqrt (norm_nonneg w), hconj_w]
    exact qext (by simp [expIQuat_def, div_eq_inv_mul] at hw_re ⊢; linarith)
      (by simp [expIQuat_def, div_eq_inv_mul] at hw_im ⊢; linarith)
      (by simp [expIQuat_def]) (by simp [expIQuat_def])
  have hs10 : hF (s 1) (s 0) = 1 := by rw [hermForm_conj_symm, hs01, star_one]
  have hs21 : hF (s 2) (s 1) = 1 := by rw [hermForm_conj_symm, hs12, star_one]
  have hs32 : hF (s 3) (s 2) = 1 := by rw [hermForm_conj_symm, hs23, star_one]
  have hs20 : hF (s 2) (s 0) = -expIQuat (-A) := by
    rw [hermForm_conj_symm, hs02, star_neg, star_expIQuat]
  have hs30 : hF (s 3) (s 0) = star (hF (s 0) (s 3)) := hermForm_conj_symm _ _
  have hs31 : hF (s 3) (s 1) = star (hF (s 1) (s 3)) := hermForm_conj_symm _ _
  refine ⟨hnu_ne, Matrix.ext fun i j ↦ ?_⟩
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [gramMatrix_apply, hNull, hs01, hs10, hs12, hs21, hs23, hs32, hs02, hs20, hs30, hs31]
/-- **Three-step normalization theorem**: on any lift `pVec` of pairwise distinct
`p : Fin 4 → Boundary n` (`1 ≤ n`), `normLift pVec` rescales `pVec` to `modelGramMatrix` with
`0 ≤ t` and `sigmaNormCond c₃ t`. -/
theorem exists_normprocess_sigmaNormCond {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    (∀ i, normNu pVec i ≠ 0) ∧ (∀ i, IsLift (cB (p i)) (normLift pVec i)) ∧
      0 ≤ stepThreeT pVec ∧ sigmaNormCond (stepThreeC₃ pVec) (stepThreeT pVec) ∧
      gramMatrix (normLift pVec) =
        mGM (κ₁OfCoord (stepThreeC₁ pVec) (stepThreeT pVec))
          (κOfComplex (stepThreeC₂ pVec) (stepThreeC₃ pVec))
          (cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))) := by
  obtain ⟨hnu_ne, hsG⟩ := stepOne_gramMatrix_eq hn hp hpLift
  let s := stepOneVec pVec; let a := hF (s 0) (s 3)
  let b := hF (s 1) (s 3); let μ := stepTwoMu pVec
  have hnorm_eq : normLift pVec = fun i ↦ vSc (s i) μ :=
    funext (fin4_cases (by simp [normNu_def, s, stepOneVec, μ, stepTwoMu, vecScale_mul])
      (by simp [normNu_def, s, stepOneVec, μ, stepTwoMu, vecScale_mul])
      (by simp [normNu_def, s, stepOneVec, μ, stepTwoMu, vecScale_mul])
      (by simp [normNu_def, s, stepOneVec, μ, stepTwoMu, vecScale_mul]))
  obtain ⟨c₁, c₂, c₃, t, ht, hσ, hκ₁, hκ₂⟩ := exists_quatSigma_conj_κ₁OfCoord_κOfComplex a b
  have hκ₁' : star μ * a * μ = κ₁OfCoord c₁ t := by
    change star (quatSigma a b) * a * quatSigma a b = _; rw [star_quatSigma, hκ₁]
  have hκ₂' : star μ * b * μ = κOfComplex c₂ c₃ := by
    change star (quatSigma a b) * b * quatSigma a b = _; rw [star_quatSigma, hκ₂]
  have h03 : hF (normLift pVec 0) (normLift pVec 3) = κ₁OfCoord c₁ t := by
    rw [hnorm_eq, hermForm_vecScale_right, hermForm_vecScale_left, ← mul_assoc]; exact hκ₁'
  have h13 : hF (normLift pVec 1) (normLift pVec 3) = κOfComplex c₂ c₃ := by
    rw [hnorm_eq, hermForm_vecScale_right, hermForm_vecScale_left, ← mul_assoc]; exact hκ₂'
  have hc₁ : stepThreeC₁ pVec = c₁ := by rw [stepThreeC₁_def, h03, cFst_κ₁OfCoord]
  have ht_eq : stepThreeT pVec = t := by rw [stepThreeT_def, h03, imJ_κ₁OfCoord]
  have hc₂ : stepThreeC₂ pVec = c₂ := by rw [stepThreeC₂_def, h13, cFst_κOfComplex]
  have hc₃ : stepThreeC₃ pVec = c₃ := by rw [stepThreeC₃_def, h13, cSnd_κOfComplex]
  refine ⟨hnu_ne, fun i ↦ (hpLift i).vecScale (hnu_ne i), ht_eq ▸ ht, hc₃ ▸ ht_eq ▸ hσ, ?_⟩
  rw [hc₁, ht_eq, hc₂, hc₃, hnorm_eq]
  have hμ_unit : star μ * μ = 1 := by
    change star (quatSigma a b) * quatSigma a b = 1
    rw [star_quatSigma, inv_mul_cancel₀ (quatSigma_ne_zero a b)]
  have hμ_exp : ∀ θ : ℝ, star μ * expIQuat θ * μ = expIQuat θ := fun θ ↦ by
    change star (quatSigma a b) * expIQuat θ * quatSigma a b = expIQuat θ
    rw [star_quatSigma, mul_assoc, ← quatSigma_commutes_expIQuat, ← mul_assoc,
      inv_mul_cancel₀ (quatSigma_ne_zero a b), one_mul]
  have hκ₁_s : star μ * star a * μ = star (κ₁OfCoord c₁ t) := by
    simpa [mul_assoc] using congrArg star hκ₁'
  have hκ₂_s : star μ * star b * μ = star (κOfComplex c₂ c₃) := by
    simpa [mul_assoc] using congrArg star hκ₂'
  refine Matrix.ext fun i j ↦ ?_; rw [gramMatrix_vecScale, hsG]
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_
  exacts [by simp, by simp [hμ_unit], by simp [hμ_exp], by simpa using hκ₁',
    by simp [hμ_unit], by simp, by simp [hμ_unit], by simpa using hκ₂',
    by simp [hμ_exp], by simp [hμ_unit], by simp, by simp [hμ_unit],
    by simpa using hκ₁_s, by simpa using hκ₂_s, by simp [hμ_unit], by simp]
/-- When `0 < cartanAngle hn (coeBoundary (p 0)) (coeBoundary (p 1)) (coeBoundary (p 2))`,
`sigmaNormCond` alone uniquely determines `(c₁, c₂, c₃, t, A)` in the `IsGramEquiv` class. -/
theorem unique_normprocess_of_cartanAngle_pos {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hpos : 0 < cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) {c₁ c₂ c₃ c₁' c₂' c₃' : ℂ} {t t' A A' : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hA' : A' ∈ Set.Icc 0 (Real.pi / 2))
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hσ : sigmaNormCond c₃ t) (hσ' : sigmaNormCond c₃' t')
    (hG : IsGramEquiv (gramMatrix pVec) (mGM (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A))
    (hG' : IsGramEquiv (gramMatrix pVec) (mGM (κ₁OfCoord c₁' t') (κOfComplex c₂' c₃') A')) :
    (c₁, c₂, c₃, t, A) = (c₁', c₂', c₃', t', A') := by
  have hA_eq : A = cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)) := by
    obtain ⟨nVec, hnLift, hnG⟩ :=
      exists_isLift_gramMatrix_eq_of_isGramEquiv (fun i ↦ cB (p i)) hpLift hG
    have hT : hermTriple (nVec 0) (nVec 1) (nVec 2) = -expIQuat A := by
      have h10 : hF (nVec 1) (nVec 0) = 1 := by simpa using congrFun (congrFun hnG 1) 0
      have h21 : hF (nVec 2) (nVec 1) = 1 := by simpa using congrFun (congrFun hnG 2) 1
      have h02 : hF (nVec 0) (nVec 2) = -expIQuat A := by simpa using congrFun (congrFun hnG 0) 2
      rw [hermTriple_def, h10, h21, h02, one_mul, one_mul]
    rw [cartanAngle_eq_liftCartanAngle hn (hnLift 0) (hnLift 1) (hnLift 2), liftCartanAngle_def,
      hT]
    simp only [QuaternionAlgebra.re_neg, neg_neg, norm_neg, norm_expIQuat, div_one, re_expIQuat]
    exact (Real.arccos_cos hA.1 (by linarith [Real.pi_pos, hA.2])).symm
  exact eq_of_diag_conj_modelGramMatrix_of_pos ⟨hA_eq ▸ hpos, hA.2⟩ hA' ht ht' hσ hσ'
    (isGramEquiv_trans (isGramEquiv_symm hG) hG')
/-- Across `[0, π / 2]`, every pairwise distinct boundary quadruple `p : Fin 4 → Boundary n`
(`1 ≤ n`) admits a unique sharp gauge-normalized parameter tuple `(c₁, c₂, c₃, t, A)`. -/
theorem existsUnique_normprocess_sharpModuliCond {n : ℕ} (hn : 1 ≤ n)
    (p : Fin 4 → Boundary n) (hp : Pairwise fun i j ↦ p i ≠ p j) :
    ∃! q : ℂ × ℂ × ℂ × ℝ × ℝ,
      q.2.2.2.2 ∈ Set.Icc 0 (Real.pi / 2) ∧ 0 ≤ q.2.2.2.1 ∧
      sharpModuliCond q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      IsGramEquiv (gramMatrix (fun i ↦ stdLift hn (cB (p i))))
        (mGM (κ₁OfCoord q.1 q.2.2.2.1) (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2) := by
  let pStd : HQuad[n] := fun i ↦ stdLift hn (cB (p i))
  obtain ⟨hnu, _, _, _, hGstep⟩ :=
    exists_normprocess_sigmaNormCond hn hp (fun i ↦ isLift_stdLift hn (cB (p i)))
  set A := cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))
  have hA_mem : A ∈ Set.Icc 0 (Real.pi / 2) :=
    cartanAngle_mem_Icc hn (cB (p 0)) (cB (p 1)) (cB (p 2))
  have hEqStep : IsGramEquiv (gramMatrix pStd)
      (mGM (κ₁OfCoord (stepThreeC₁ pStd) (stepThreeT pStd))
        (κOfComplex (stepThreeC₂ pStd) (stepThreeC₃ pStd)) A) :=
    ⟨normNu pStd, hnu, fun i j ↦ by rw [← gramMatrix_vecScale, ← normLift_def, hGstep]⟩
  obtain ⟨c₁, c₂, c₃, t, ht, hs, hDiag⟩ := exists_diag_conj_modelGramMatrix_sharpModuliCond
    (κ₁OfCoord (stepThreeC₁ pStd) (stepThreeT pStd))
    (κOfComplex (stepThreeC₂ pStd) (stepThreeC₃ pStd)) hA_mem
  refine ⟨(c₁, c₂, c₃, t, A), ⟨hA_mem, ht, hs, isGramEquiv_trans hEqStep hDiag⟩, ?_⟩
  rintro ⟨c₁', c₂', c₃', t', A'⟩ ⟨hA', ht', hs', hEq'⟩
  exact (eq_of_diag_conj_modelGramMatrix_sharpModuliCond hA_mem hA' ht ht' hs hs'
    (isGramEquiv_trans (isGramEquiv_symm (isGramEquiv_trans hEqStep hDiag)) hEq')).symm
/-- Canonical sharp moduli parameter tuple `τ♯(p) = (c₁, c₂, c₃, t, A) ∈ ℂ³ × ℝ × ℝ`. -/
noncomputable def tauSharp {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) : ℂ × ℂ × ℂ × ℝ × ℝ :=
  (existsUnique_normprocess_sharpModuliCond hn p hp).choose
/-- Defining formula for `tauSharp`. -/
theorem tauSharp_def {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) :
    tauSharp hn p hp = (existsUnique_normprocess_sharpModuliCond hn p hp).choose := by rfl
/-- Canonical `4 × 4` normalized Gram matrix `G(p)` of a pairwise distinct boundary quadruple. -/
noncomputable def normalizedGramMatrix {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) : HMat4 :=
  let q := tauSharp hn p hp; mGM (κ₁OfCoord q.1 q.2.2.2.1) (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2
/-- Defining formula for `normalizedGramMatrix`. -/
theorem normalizedGramMatrix_def {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) : normalizedGramMatrix hn p hp =
      let q := tauSharp hn p hp
      mGM (κ₁OfCoord q.1 q.2.2.2.1) (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2 := by rfl
/-- Defining properties of `tauSharp` and `normalizedGramMatrix`. -/
theorem tauSharp_spec {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) :
    let q := tauSharp hn p hp
    q.2.2.2.2 ∈ Set.Icc 0 (Real.pi / 2) ∧ 0 ≤ q.2.2.2.1 ∧
      sharpModuliCond q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      IsGramEquiv (gramMatrix (fun i ↦ stdLift hn (cB (p i)))) (normalizedGramMatrix hn p hp) :=
  (existsUnique_normprocess_sharpModuliCond hn p hp).choose_spec.1
/-- Every lift `pVec` of `p` has Gram matrix `IsGramEquiv` to `normalizedGramMatrix hn p hp`. -/
theorem isGramEquiv_gramMatrix_normalizedGramMatrix {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    IsGramEquiv (gramMatrix pVec) (normalizedGramMatrix hn p hp) :=
  isGramEquiv_trans
    (isGramEquiv_gramMatrix_of_isLift (fun i ↦ cB (p i)) hpLift (fun _ ↦ isLift_stdLift hn _))
    (tauSharp_spec hn p hp).2.2.2
/-- Every pairwise distinct boundary quadruple `p` admits a lift with Gram matrix
`normalizedGramMatrix hn p hp`. -/
theorem exists_isLift_gramMatrix_eq_normalizedGramMatrix {n : ℕ} (hn : 1 ≤ n)
    (p : Fin 4 → Boundary n) (hp : Pairwise fun i j ↦ p i ≠ p j) :
    ∃ nVec : HQuad[n], (∀ i, IsLift (cB (p i)) (nVec i)) ∧
      gramMatrix nVec = normalizedGramMatrix hn p hp :=
  exists_isLift_gramMatrix_eq_of_isGramEquiv (fun i ↦ cB (p i))
    (fun _ ↦ isLift_stdLift hn _) (tauSharp_spec hn p hp).2.2.2
/-- Characterization of `tauSharp` by `sharpModuliCond` and `IsGramEquiv` on any lift. -/
theorem eq_tauSharp_of_sharpModuliCond {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) {c₁ c₂ c₃ : ℂ} {t A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (ht : 0 ≤ t) (hs : sharpModuliCond c₁ c₂ c₃ t A)
    (hG : IsGramEquiv (gramMatrix pVec) (mGM (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A)) :
    (c₁, c₂, c₃, t, A) = tauSharp hn p hp :=
  (existsUnique_normprocess_sharpModuliCond hn p hp).choose_spec.2 (c₁, c₂, c₃, t, A)
    ⟨hA, ht, hs, isGramEquiv_trans
      (isGramEquiv_gramMatrix_of_isLift (fun i ↦ cB (p i))
        (fun _ ↦ isLift_stdLift hn _) hpLift) hG⟩
/-- Whenever `0 < cartanAngle hn (coeBoundary (p 0)) (coeBoundary (p 1)) (coeBoundary (p 2))`,
`tauSharp hn p hp` coincides with the explicit Step 1–3 output on any lift `pVec` of `p`. -/
theorem tauSharp_eq_stepThree_of_cartanAngle_pos {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hpos : 0 < cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)))
    {pVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    tauSharp hn p hp = (stepThreeC₁ pVec, stepThreeC₂ pVec, stepThreeC₃ pVec, stepThreeT pVec,
      cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))) := by
  obtain ⟨hnu, _, ht, hσ, hG⟩ := exists_normprocess_sigmaNormCond hn hp hpLift
  have hA := cartanAngle_mem_Icc hn (cB (p 0)) (cB (p 1)) (cB (p 2))
  have hs : sharpModuliCond (stepThreeC₁ pVec) (stepThreeC₂ pVec) (stepThreeC₃ pVec)
      (stepThreeT pVec) (cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))) :=
    (sharpModuliCond_def _ _ _ _ _).mpr ⟨hσ, fun h0 ↦ absurd h0 hpos.ne'⟩
  have hEq : IsGramEquiv (gramMatrix pVec)
      (mGM (κ₁OfCoord (stepThreeC₁ pVec) (stepThreeT pVec))
        (κOfComplex (stepThreeC₂ pVec) (stepThreeC₃ pVec))
        (cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)))) :=
    ⟨normNu pVec, hnu, fun i j ↦ by rw [← gramMatrix_vecScale, ← normLift_def, hG]⟩
  exact (eq_tauSharp_of_sharpModuliCond hn hp hpLift hA ht hs hEq).symm
/-- Two pairwise distinct boundary quadruples are congruent in `PSp n` (`1 ≤ n`) iff their sharp
moduli tuples `tauSharp` agree. -/
theorem quadruple_congruent_psp_iff_tauSharp_eq {n : ℕ} (hn : 1 ≤ n) {p q : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hq : Pairwise fun i j ↦ q i ≠ q j) :
    (∃ f : PSp n, ∀ i, f • p i = q i) ↔ tauSharp hn p hp = tauSharp hn q hq := by
  rw [quadruple_congruent_psp_iff_isGramEquiv hn hp hq
    (fun _ ↦ isLift_stdLift hn _) (fun _ ↦ isLift_stdLift hn _)]
  obtain ⟨hAp, htp, hsp, hEqp⟩ := tauSharp_spec hn p hp
  obtain ⟨hAq, htq, hsq, hEqq⟩ := tauSharp_spec hn q hq
  refine ⟨fun hEq ↦ eq_of_diag_conj_modelGramMatrix_sharpModuliCond hAp hAq htp htq hsp hsq
    (isGramEquiv_trans (isGramEquiv_symm hEqp) (isGramEquiv_trans hEq hEqq)), fun htau ↦ ?_⟩
  have hnorm : normalizedGramMatrix hn p hp = normalizedGramMatrix hn q hq := by
    rw [normalizedGramMatrix_def, normalizedGramMatrix_def, htau]
  exact isGramEquiv_trans hEqp (hnorm ▸ isGramEquiv_symm hEqq)
/-- Two pairwise distinct boundary quadruples are congruent in `PSp n` (`1 ≤ n`) iff their
normalized Gram matrices `normalizedGramMatrix` agree. -/
theorem quadruple_congruent_psp_iff_normalizedGramMatrix_eq {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j)
    (hq : Pairwise fun i j ↦ q i ≠ q j) :
    (∃ f : PSp n, ∀ i, f • p i = q i) ↔
      normalizedGramMatrix hn p hp = normalizedGramMatrix hn q hq := by
  rw [quadruple_congruent_psp_iff_tauSharp_eq hn hp hq]
  refine ⟨fun h ↦ by rw [normalizedGramMatrix_def, normalizedGramMatrix_def, h], fun h ↦ ?_⟩
  obtain ⟨hAp, _, _, _⟩ := tauSharp_spec hn p hp; obtain ⟨hAq, _, _, _⟩ := tauSharp_spec hn q hq
  rw [normalizedGramMatrix_def, normalizedGramMatrix_def] at h
  obtain ⟨hκ₁, hκ₂, hA⟩ := (modelGramMatrix_eq_iff hAp hAq).mp h
  obtain ⟨hc₁, ht⟩ := κ₁OfCoord_inj.mp hκ₁; obtain ⟨hc₂, hc₃⟩ := κOfComplex_inj.mp hκ₂
  rcases hp_eq : tauSharp hn p hp with ⟨_, _, _, _, _⟩
  rcases hq_eq : tauSharp hn q hq with ⟨_, _, _, _, _⟩
  simp only [hp_eq, hq_eq] at hc₁ ht hc₂ hc₃ hA; rw [hc₁, hc₂, hc₃, ht, hA]
/-- Cross-ratios `𝕏₁(n), 𝕏₂(n)` and `𝔸_ℍ(n₁, n₂, n₃)` on a normalized lift. -/
theorem somerelations_i {n : ℕ} {nVec : HQuad[n]} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3) = -expIQuat (-A) * star κ₂ * (star κ₁)⁻¹ ∧
      lCR₂ (nVec 0) (nVec 1) (nVec 2) (nVec 3) = κ₁ ∧ lCA (nVec 0) (nVec 1) (nVec 2) = A := by
  have hE : ∀ i j, hF (nVec i) (nVec j) = mGM κ₁ κ₂ A i j := fun i j ↦ congrFun (congrFun hG i) j
  refine ⟨by rw [liftCrossRatio₁_def, liftCrossRatio_def, hE 2 0, hE 2 1, hE 3 1, hE 3 0]; simp,
    by rw [liftCrossRatio₂_def, liftCrossRatio_def, hE 2 1, hE 2 3, hE 0 3, hE 0 1]; simp, ?_⟩
  rw [liftCartanAngle_def, hermTriple_def, hE 1 0, hE 2 1, hE 0 2]
  simp only [modelGramMatrix_one_zero, modelGramMatrix_two_one, modelGramMatrix_zero_two,
    one_mul, QuaternionAlgebra.re_neg, neg_neg, norm_neg, norm_expIQuat, div_one, re_expIQuat]
  exact Real.arccos_cos hA.1 (by linarith [Real.pi_pos, hA.2])
/-- Recovery of `(κ₁, κ₂, A)` from `𝕏₁(n), 𝕏₂(n)` and `𝔸_ℍ(n₁, n₂, n₃)` when `κ₁ ≠ 0`. -/
theorem somerelations_ii {n : ℕ} {nVec : HQuad[n]} {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hκ₁ : κ₁ ≠ 0) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    κ₁ = lCR₂ (nVec 0) (nVec 1) (nVec 2) (nVec 3) ∧
      κ₂ = -lCR₂ (nVec 0) (nVec 1) (nVec 2) (nVec 3) *
        star (lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3)) * expIQuat (-A) ∧
      A = lCA (nVec 0) (nVec 1) (nVec 2) := by
  obtain ⟨hX₁, hX₂, hCA⟩ := somerelations_i hA hG; refine ⟨hX₂.symm, ?_, hCA.symm⟩
  have hexp : expIQuat A * expIQuat (-A) = 1 := by
    rw [← expIQuat_add, add_neg_cancel, expIQuat_zero]
  rw [hX₁, hX₂, star_mul, star_mul, star_inv₀, star_star, star_star, star_neg, star_expIQuat,
    neg_neg]
  simp only [mul_neg, neg_mul, neg_neg, mul_assoc, hexp, mul_one, mul_inv_cancel_left₀ hκ₁]
/-- Conjugation relations between `(𝕏₁(p), 𝕏₂(p))` and `(𝕏₁(n), 𝕏₂(n))` under `n_i = p_i ν_i`. -/
theorem somerelations_iii {n : ℕ} {pVec nVec : HQuad[n]} {ν : Fin 4 → ℍ[ℝ]} (hν : ∀ i, ν i ≠ 0)
    (hnVec : ∀ i, nVec i = vSc (pVec i) (ν i)) :
    lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3) =
        (star (ν 0))⁻¹ * lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3) * star (ν 0) ∧
      lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) =
        (star (ν 1))⁻¹ * lCR₂ (nVec 0) (nVec 1) (nVec 2) (nVec 3) * star (ν 1) ∧
      lCA (pVec 0) (pVec 1) (pVec 2) = lCA (nVec 0) (nVec 1) (nVec 2) := by
  have hp_eq : ∀ i, pVec i = vSc (nVec i) (ν i)⁻¹ := fun i ↦ by
    rw [hnVec i, vecScale_mul, mul_inv_cancel₀ (hν i), vecScale_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [liftCrossRatio₁_def, liftCrossRatio₁_def, hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3,
      liftCrossRatio_vecScale _ _ _ _ (inv_ne_zero (hν 0)) (inv_ne_zero (hν 1))
        (inv_ne_zero (hν 2)) (inv_ne_zero (hν 3)), star_inv₀, inv_inv]
  · rw [liftCrossRatio₂_def, liftCrossRatio₂_def, hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3,
      liftCrossRatio_vecScale _ _ _ _ (inv_ne_zero (hν 1)) (inv_ne_zero (hν 3))
        (inv_ne_zero (hν 2)) (inv_ne_zero (hν 0)), star_inv₀, inv_inv]
  · rw [hnVec 0, hnVec 1, hnVec 2, liftCartanAngle_vecScale _ _ _ (hν 0) (hν 1) (hν 2)]
/-- Expressions for `(κ₁, κ₂, A)` in terms of `𝕏₁(p), 𝕏₂(p), 𝔸_ℍ(p₁, p₂, p₃)` and `(ν₁, ν₂)`. -/
theorem somerelations_iv {n : ℕ} {pVec nVec : HQuad[n]} {ν : Fin 4 → ℍ[ℝ]} {κ₁ κ₂ : ℍ[ℝ]}
    {A : ℝ} (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hκ₁ : κ₁ ≠ 0) (hν : ∀ i, ν i ≠ 0)
    (hnVec : ∀ i, nVec i = vSc (pVec i) (ν i)) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    κ₁ = star (ν 1) * lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) * (star (ν 1))⁻¹ ∧
      κ₂ = -(star (ν 1) * lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) * (star (ν 1))⁻¹ *
        (ν 0)⁻¹ * star (lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3)) * ν 0 *
        expIQuat (-lCA (pVec 0) (pVec 1) (pVec 2))) ∧
      A = lCA (pVec 0) (pVec 1) (pVec 2) := by
  obtain ⟨hκ₁_n, hκ₂_n, hA_n⟩ := somerelations_ii hA hκ₁ hG
  obtain ⟨hX₁_p, hX₂_p, hCA_p⟩ := somerelations_iii hν hnVec
  have hX₂_n : lCR₂ (nVec 0) (nVec 1) (nVec 2) (nVec 3) =
      star (ν 1) * lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) * (star (ν 1))⁻¹ := by
    rw [hX₂_p]; simp only [mul_assoc, mul_inv_cancel_left₀ (star_ne_zero.mpr (hν 1)),
      mul_inv_cancel₀ (star_ne_zero.mpr (hν 1)), mul_one]
  have hX₁_star : star (lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3)) =
      (ν 0)⁻¹ * star (lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3)) * ν 0 := by
    have hX₁_n : lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3) =
        star (ν 0) * lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3) * (star (ν 0))⁻¹ := by
      rw [hX₁_p]; simp only [mul_assoc, mul_inv_cancel_left₀ (star_ne_zero.mpr (hν 0)),
        mul_inv_cancel₀ (star_ne_zero.mpr (hν 0)), mul_one]
    rw [hX₁_n, star_mul, star_mul, star_inv₀, star_star, mul_assoc]
  have hA_eq : A = lCA (pVec 0) (pVec 1) (pVec 2) := hA_n.trans hCA_p.symm
  refine ⟨hκ₁_n.trans hX₂_n, ?_, hA_eq⟩
  rw [hκ₂_n, hX₂_n, hX₁_star, hA_eq]; simp only [neg_mul, mul_assoc]
/-- Evaluation of `𝕏₃(n) = -expIQuat (-A) * κ₂` and conjugation relation with `𝕏₃(p)`. -/
theorem somerelations_v {n : ℕ} {pVec nVec : HQuad[n]} {ν : Fin 4 → ℍ[ℝ]} {κ₁ κ₂ : ℍ[ℝ]}
    {A : ℝ} (hν : ∀ i, ν i ≠ 0) (hnVec : ∀ i, nVec i = vSc (pVec i) (ν i))
    (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    lCR₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3) =
        (star (ν 0))⁻¹ * lCR₃ (nVec 0) (nVec 1) (nVec 2) (nVec 3) * star (ν 0) ∧
      lCR₃ (nVec 0) (nVec 1) (nVec 2) (nVec 3) = -expIQuat (-A) * κ₂ := by
  have hp_eq : ∀ i, pVec i = vSc (nVec i) (ν i)⁻¹ := fun i ↦ by
    rw [hnVec i, vecScale_mul, mul_inv_cancel₀ (hν i), vecScale_one]
  have hE : ∀ i j, hF (nVec i) (nVec j) = mGM κ₁ κ₂ A i j := fun i j ↦ congrFun (congrFun hG i) j
  refine ⟨?_, by rw [liftCrossRatio₃_def, liftCrossRatio_def, hE 2 0, hE 2 3, hE 1 3, hE 1 0]; simp⟩
  rw [liftCrossRatio₃_def, liftCrossRatio₃_def, hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3,
    liftCrossRatio_vecScale _ _ _ _ (inv_ne_zero (hν 0)) (inv_ne_zero (hν 3))
      (inv_ne_zero (hν 2)) (inv_ne_zero (hν 1)), star_inv₀, inv_inv]
/-- Nonvanishing of `κ₁, κ₂` and `κ₂.re = -‖κ₂‖ * cos (cartanAngle ... p₁ p₂ p₃) ≤ 0`. -/
theorem negreal_i {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {nVec : HQuad[n]}
    (hnLift : ∀ i, IsLift (cB (p i)) (nVec i)) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧
      κ₂.re = -‖κ₂‖ * Real.cos (cA hn (cB (p 1)) (cB (p 2)) (cB (p 3))) ∧ κ₂.re ≤ 0 := by
  have hκ₁_eq : κ₁ = hF (nVec 0) (nVec 3) := by simpa using (congrFun (congrFun hG 0) 3).symm
  have hκ₂_eq : κ₂ = hF (nVec 1) (nVec 3) := by simpa using (congrFun (congrFun hG 1) 3).symm
  have hκ₁_ne : κ₁ ≠ 0 := hκ₁_eq ▸ hermForm_ne_zero_of_ne hn
    (fun h ↦ hp (by decide) (coeBoundary_injective n h)) (hnLift 0) (hnLift 3)
  have hκ₂_ne : κ₂ ≠ 0 := hκ₂_eq ▸ hermForm_ne_zero_of_ne hn
    (fun h ↦ hp (by decide) (coeBoundary_injective n h)) (hnLift 1) (hnLift 3)
  have hT : hermTriple (nVec 1) (nVec 2) (nVec 3) = κ₂ := by
    have h21 : hF (nVec 2) (nVec 1) = 1 := by simpa using congrFun (congrFun hG 2) 1
    have h32 : hF (nVec 3) (nVec 2) = 1 := by simpa using congrFun (congrFun hG 3) 2
    rw [hermTriple_def, h21, h32, ← hκ₂_eq, one_mul, one_mul]
  have hcos := cos_cartanAngle hn (hnLift 1) (hnLift 2) (hnLift 3); rw [hT] at hcos
  have hre : κ₂.re = -‖κ₂‖ * Real.cos (cA hn (cB (p 1)) (cB (p 2)) (cB (p 3))) := by
    rw [hcos]; field_simp [norm_ne_zero_iff.mpr hκ₂_ne]
  have hmem := cartanAngle_mem_Icc hn (cB (p 1)) (cB (p 2)) (cB (p 3))
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
  exact ⟨hκ₁_ne, hκ₂_ne, hre, by rw [hre]; nlinarith [norm_nonneg κ₂]⟩
/-- Angular cosine relation `cos A = cos (cartanAngle hn (coeBoundary (p 0)) ...) ≥ 0`. -/
theorem negreal_ii {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n} {nVec : HQuad[n]}
    (hnLift : ∀ i, IsLift (cB (p i)) (nVec i)) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    Real.cos A = Real.cos (cA hn (cB (p 0)) (cB (p 1)) (cB (p 2))) ∧ 0 ≤ Real.cos A := by
  have hCA : cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)) = A := by
    rw [cartanAngle_eq_liftCartanAngle hn (hnLift 0) (hnLift 1) (hnLift 2)]
    exact (somerelations_i hA hG).2.2
  exact ⟨by rw [hCA], Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hA.1], hA.2⟩⟩
/-- Real-part inequality `(κ₁ * star κ₂).re = -‖κ₁‖ * ‖κ₂‖ * cos (cartanAngle ... p₀ p₁ p₃) ≤ 0`. -/
theorem negreal_iii {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {nVec : HQuad[n]}
    (hnLift : ∀ i, IsLift (cB (p i)) (nVec i)) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    (κ₁ * star κ₂).re = -‖κ₁‖ * ‖κ₂‖ * Real.cos (cA hn (cB (p 0)) (cB (p 1)) (cB (p 3))) ∧
      (κ₁ * star κ₂).re ≤ 0 := by
  obtain ⟨hκ₁_ne, hκ₂_ne, _, _⟩ := negreal_i hn hp hnLift hG
  have hT : hermTriple (nVec 0) (nVec 1) (nVec 3) = star κ₂ * κ₁ := by
    have h10 : hF (nVec 1) (nVec 0) = 1 := by simpa using congrFun (congrFun hG 1) 0
    have h31 : hF (nVec 3) (nVec 1) = star κ₂ := by simpa using congrFun (congrFun hG 3) 1
    have h03 : hF (nVec 0) (nVec 3) = κ₁ := by simpa using congrFun (congrFun hG 0) 3
    rw [hermTriple_def, h10, h31, h03, one_mul]
  have hcos := cos_cartanAngle hn (hnLift 0) (hnLift 1) (hnLift 3)
  rw [hT, q_re_mul_comm (star κ₂) κ₁, norm_mul, _root_.norm_star, mul_comm ‖κ₂‖ ‖κ₁‖] at hcos
  have hre : (κ₁ * star κ₂).re =
      -‖κ₁‖ * ‖κ₂‖ * Real.cos (cA hn (cB (p 0)) (cB (p 1)) (cB (p 3))) := by
    rw [hcos]; field_simp [norm_ne_zero_iff.mpr hκ₁_ne, norm_ne_zero_iff.mpr hκ₂_ne]
  have hmem := cartanAngle_mem_Icc hn (cB (p 0)) (cB (p 1)) (cB (p 3))
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
  have hprod_nn : 0 ≤ ‖κ₁‖ * ‖κ₂‖ * Real.cos (cA hn (cB (p 0)) (cB (p 1)) (cB (p 3))) := by
    positivity
  exact ⟨hre, by rw [hre]; linarith⟩
/-- Modulus formulas expressing `‖κ₁‖` and `‖κ₂‖` via cross-ratio norms and Hermitian pairings. -/
theorem negreal_iv {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec nVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) (hnLift : ∀ i, IsLift (cB (p i)) (nVec i))
    {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ} (hA : A ∈ Set.Icc 0 (Real.pi / 2))
    (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    ‖κ₁‖ = ‖lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ ∧
      ‖lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ =
        (‖hF (pVec 0) (pVec 3)‖ * ‖hF (pVec 1) (pVec 2)‖) /
          (‖hF (pVec 0) (pVec 1)‖ * ‖hF (pVec 2) (pVec 3)‖) ∧
      ‖κ₂‖ = ‖lCR₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ ∧
      ‖lCR₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ =
        ‖lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ * ‖lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ ∧
      ‖lCR₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ =
        (‖hF (pVec 0) (pVec 2)‖ * ‖hF (pVec 1) (pVec 3)‖) /
          (‖hF (pVec 0) (pVec 1)‖ * ‖hF (pVec 2) (pVec 3)‖) := by
  obtain ⟨hκ₁_ne, _, _, _⟩ := negreal_i hn hp hnLift hG
  choose ν hν hn_eq using fun i ↦ (hpLift i).eq_vecScale (hnLift i)
  obtain ⟨hX₁, hX₂, _⟩ := somerelations_i hA hG; obtain ⟨_, hX₃⟩ := somerelations_v hν hn_eq hG
  have hnorm₁ : ‖lCR₁ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ =
      ‖lCR₁ (nVec 0) (nVec 1) (nVec 2) (nVec 3)‖ := by
    rw [liftCrossRatio₁_def, liftCrossRatio₁_def,
      ← norm_crossRatio_eq_liftCrossRatio hn (hpLift 0) (hpLift 1) (hpLift 2) (hpLift 3),
      ← norm_crossRatio_eq_liftCrossRatio hn (hnLift 0) (hnLift 1) (hnLift 2) (hnLift 3)]
  have hnorm₂ : ‖lCR₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ = ‖κ₁‖ := by
    rw [liftCrossRatio₂_def,
      ← norm_crossRatio_eq_liftCrossRatio hn (hpLift 1) (hpLift 3) (hpLift 2) (hpLift 0),
      norm_crossRatio_eq_liftCrossRatio hn (hnLift 1) (hnLift 3) (hnLift 2) (hnLift 0),
      ← liftCrossRatio₂_def, hX₂]
  have hnorm₃ : ‖lCR₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3)‖ = ‖κ₂‖ := by
    rw [liftCrossRatio₃_def,
      ← norm_crossRatio_eq_liftCrossRatio hn (hpLift 0) (hpLift 3) (hpLift 2) (hpLift 1),
      norm_crossRatio_eq_liftCrossRatio hn (hnLift 0) (hnLift 3) (hnLift 2) (hnLift 1),
      ← liftCrossRatio₃_def, hX₃, norm_mul, norm_neg, norm_expIQuat, one_mul]
  refine ⟨hnorm₂.symm, ?_, hnorm₃.symm, ?_, ?_⟩
  · rw [liftCrossRatio₂_def, liftCrossRatio_def]
    simp only [norm_mul, norm_inv, norm_hermForm_comm (pVec 2) (pVec 1)]; ring
  · rw [hnorm₃, hnorm₂, hnorm₁, hX₁]
    simp only [norm_mul, norm_neg, norm_expIQuat, norm_inv, _root_.norm_star, one_mul]
    rw [inv_mul_cancel_right₀ (norm_ne_zero_iff.mpr hκ₁_ne)]
  · rw [liftCrossRatio₃_def, liftCrossRatio_def]
    simp only [norm_mul, norm_inv, norm_hermForm_comm (pVec 2) (pVec 0),
      norm_hermForm_comm (pVec 1) (pVec 0)]; ring
end Papers.arxiv_1505_01240
