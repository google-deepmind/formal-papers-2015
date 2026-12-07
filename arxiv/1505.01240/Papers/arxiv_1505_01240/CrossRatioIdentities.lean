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
public import Papers.arxiv_1505_01240.QuaternionSimilarity

/-!
# Quaternionic Cross-Ratio Identities, Geodesic Distance Formula, and Cyclic Products

Algebraic and geometric properties of the quaternionic cross-ratio and Cartan angular invariant
in Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*
(`arXiv:1505.01240v2`), proved under standard Lean axioms.

## Source correspondence

- Proposition 3.1 (`main.tex:447-454`): `isSimilar_crossRatio_liftCrossRatio`,
  `isSimilar_crossRatio_smul`, `isSimilar_crossRatio_smul_psp`.
- Proposition 3.2 (`main.tex:463-481`): `crossRatio_swap_three_four`,
  `isSimilar_crossRatio_swap_one_two_inv`, `isSimilar_crossRatio_swap_both`,
  `isSimilar_crossRatio_swap_pairs`, `isSimilar_crossRatio_rev`,
  `norm_mul_crossRatio_fixed_one_eq_one`, `norm_mul_crossRatio_fixed_two_eq_one`,
  `norm_mul_crossRatio_fixed_three_eq_one`, `norm_mul_crossRatio_fixed_four_eq_one`.
- Proposition 3.3 (`\label{prop-bdzw}`, `main.tex:491-497`):
  `exists_pos_real_crossRatio_sub_one_of_mem_geodesicRange`,
  `bergmanDist_eq_abs_log_re_crossRatio_sub_one_of_mem_geodesicRange`,
  `bergmanDist_eq_abs_log_norm_crossRatio_sub_one_of_mem_geodesicRange`,
  `exists_pos_real_crossRatio_geodesicEndpoints_sub_one`,
  `bergmanDist_eq_abs_log_re_crossRatio_geodesicEndpoints`,
  `bergmanDist_eq_abs_log_norm_crossRatio_geodesicEndpoints`.
- Proposition 3.8 (`main.tex:629-635`): `cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_comm`,
  `cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_complexSlice`.

## Formalization notes

- Proposition 3.2(iv), third equality (`main.tex:476`): prints middle factor `𝕏(p₄, p₂, p₃, p₁)`
  instead of `𝕏(p₂, p₄, p₃, p₁)`; refuted on `Boundary 2` by
  `exists_quadruple_norm_mul_crossRatio_printed_ne_one` (norm `1 / 16 ≠ 1`).
- Proposition 3.5 (`\label{lem-dist}`, `main.tex:553`): prints transposed `η(z, u, v)` instead of
  `η(u, v, z)`; refuted by `exists_prop_lem_dist_transposed_eta_false` (`5 / 2 ≠ 1`).
- Proposition 3.7(i) (`\label{prop-angdist}`, `main.tex:602-606`): when `r ∈ ∂H_ℍ^n` lies on
  `∂L_{zw}` (`r ≠ z, w`), `lineProjLift` is null (`∉ V_-`) and `cartanAngle = π / 2`; witnessed
  by `exists_boundary_mem_quatLine_cartanAngle_eq_pi_div_two`.
- Proposition 3.8 (`main.tex:629-635`): in non-commutative quaternionic configurations,
  `(𝕏(p₁,p₂,p₃,p₄) 𝕏(p₁,p₄,p₂,p₃) 𝕏(p₁,p₃,p₄,p₂)).re` need not equal
  `cos (2 * cartanAngle p₂ p₃ p₄)` (`exists_quadruple_re_cyclic_crossRatio_ne_cos_two_cartanAngle`),
  and even on the complex slice `exp (2 * cartanAngle • J)` requires unit normalization
  `‖Y.im‖⁻¹ • Y.im` (`exists_complexSlice_quadruple_cyclic_crossRatio_ne_exp_unnormalized`).
-/

public section

open Matrix QuaternionicHyperbolic Quaternion Real
open scoped Quaternion

namespace Papers.arxiv_1505_01240

local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "cI" => coeInterior
local notation "CSp" => ClosedSpace
local notation "hF" => hermForm
local notation "hQ" => hermQuad
local notation "iLS" => isLift_stdLift
local notation "cR" => crossRatio

private lemma q_norm_sq_coords (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def']

private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [self_mul_star, normSq_eq_norm_mul_self, sq]

private lemma q_coe_inv {r : ℝ} (hr : r ≠ 0) : ((r : ℍ[ℝ]))⁻¹ = ((r⁻¹ : ℝ) : ℍ[ℝ]) :=
  inv_eq_of_mul_eq_one_right (by rw [← coe_mul, mul_inv_cancel₀ hr]; rfl)

private lemma q_inv_eq_smul_star {q : ℍ[ℝ]} (hq : q ≠ 0) : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q :=
  inv_eq_of_mul_eq_one_right (by
    rw [mul_smul_comm, q_self_mul_star, ← coe_mul_eq_smul, ← coe_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)), coe_one])

private lemma q_mk_real (r : ℝ) : (⟨r, 0, 0, 0⟩ : ℍ[ℝ]) = (r : ℍ[ℝ]) := rfl

private lemma inv_mk_real {r : ℝ} (hr : r ≠ 0) : (⟨r, 0, 0, 0⟩ : ℍ[ℝ])⁻¹ = ⟨r⁻¹, 0, 0, 0⟩ :=
  inv_eq_of_mul_eq_one_right (by ext <;> simp [mul_inv_cancel₀ hr])

private lemma comm_mk_real (r : ℝ) (q : ℍ[ℝ]) :
    (⟨r, 0, 0, 0⟩ : ℍ[ℝ]) * q = q * ⟨r, 0, 0, 0⟩ := coe_commutes r q

private lemma originLift_two : originLift 2 = ![0, 0, 1] := by
  funext i; fin_cases i
  exacts [originLift_of_ne_last (by decide), originLift_of_ne_last (by decide), originLift_last 2]

private lemma inftyLift_two : inftyLift 2 = ![-1, 0, 0] := by
  funext i; fin_cases i
  exacts [inftyLift_zero 2, inftyLift_of_ne_zero (by decide), inftyLift_of_ne_zero (by decide)]

private lemma baseLift_two : baseLift 2 = ![-1, 0, 1] := by
  rw [baseLift_def, originLift_two, inftyLift_two]; funext i; fin_cases i <;> simp

private lemma hermForm_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℍ[ℝ]) :
    hF ![a₁, b₁, c₁] ![a₂, b₂, c₂] = star a₂ * c₁ + star b₂ * b₁ + star c₂ * a₁ := by
  have hm : midIdx (0 : Fin (2 - 1)) = (1 : Fin 3) := Fin.ext (by simp [val_midIdx])
  have hl : Fin.last 2 = (2 : Fin 3) := rfl
  rw [hermForm_eq_fin (by decide : 1 ≤ 2), Fin.sum_univ_one, hm, hl]; rfl

private lemma hermForm_real_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    hF ![(a₁ : ℍ[ℝ]), b₁, c₁] ![(a₂ : ℍ[ℝ]), b₂, c₂] =
      ((a₂ * c₁ + b₂ * b₁ + c₂ * a₁ : ℝ) : ℍ[ℝ]) := by rw [hermForm_vec3]; simp

private lemma hermQuad_vec3 (a b c : ℍ[ℝ]) :
    hQ ![a, b, c] = 2 * (star c * a).re + ‖b‖ ^ 2 := by
  have hre := congrArg QuaternionAlgebra.re (hermForm_self_eq_coe ![a, b, c])
  rw [hermForm_vec3] at hre; simp only [re_add, re_coe] at hre
  have hca : (star a * c).re = (star c * a).re := by
    rw [← re_star (star a * c), star_mul, star_star]
  have hbb : (star b * b).re = ‖b‖ ^ 2 := by
    rw [star_mul_self, normSq_eq_norm_mul_self, sq, re_coe]
  linarith

private lemma mkBoundary_vec3 (a b : ℍ[ℝ])
    (hq : 2 * a.re + (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2) = 0) :
    ∃ p : Boundary 2, IsNull ![a, b, 1] ∧ stdLift (by decide) (cB p) = ![a, b, 1] := by
  have hne : (![a, b, (1 : ℍ[ℝ])] : Fin 3 → ℍ[ℝ]) ≠ 0 :=
    fun h0 ↦ (one_ne_zero (α := ℍ[ℝ])) (by simpa using congrFun h0 2)
  have hnull : IsNull ![a, b, 1] := isNull_iff.mpr ⟨hne, by
    rw [hermQuad_vec3, star_one, one_mul, q_norm_sq_coords, hq]⟩
  have hlift : IsLift (cB (mkBoundary ![a, b, 1] hnull)) ![a, b, 1] :=
    isLift_iff.mpr ⟨hne, by rw [val_coeBoundary, val_mkBoundary]⟩
  exact ⟨mkBoundary ![a, b, 1] hnull, hnull,
    (eq_stdLift_of_isLift_of_last_eq_one (by decide) hlift rfl).symm⟩

private lemma boundary2_ne_of_stdLift {p q : Boundary 2} {i : Fin 3}
    (h : stdLift (by decide) (cB p) i ≠ stdLift (by decide) (cB q) i) : p ≠ q :=
  fun heq ↦ h (congrFun (congrArg (fun x ↦ stdLift (by decide) (cB x)) heq) i)

private lemma cB_ne {m : ℕ} {p q : Boundary m} (h : p ≠ q) : cB p ≠ cB q :=
  fun hc ↦ h (coeBoundary_injective m hc)

private lemma boundary2_distinct_origin_infty {p₃ p₄ : Boundary 2} {a₃ b₃ a₄ b₄ : ℍ[ℝ]}
    (hs₃ : stdLift (by decide) (cB p₃) = ![a₃, b₃, 1])
    (hs₄ : stdLift (by decide) (cB p₄) = ![a₄, b₄, 1])
    (ha₃ : a₃.re ≠ 0) (ha₄ : a₄.re ≠ 0) (ha₃₄ : a₃.re ≠ a₄.re) :
    let o := originPoint (by decide : 1 ≤ 2)
    let inf := inftyPoint (by decide : 1 ≤ 2)
    o ≠ inf ∧ o ≠ p₃ ∧ o ≠ p₄ ∧ inf ≠ p₃ ∧ inf ≠ p₄ ∧ p₃ ≠ p₄ := by
  have hn : 1 ≤ 2 := by decide
  have ho : stdLift hn (cB (originPoint hn)) = ![0, 0, 1] :=
    (stdLift_origin hn).trans originLift_two
  have hi : stdLift hn (cB (inftyPoint hn)) = ![-1, 0, 0] :=
    (stdLift_infty hn).trans inftyLift_two
  refine ⟨(inftyPoint_ne_originPoint hn).symm,
    boundary2_ne_of_stdLift (i := 0)
      (by rw [ho, hs₃]; intro h; exact ha₃ (congrArg QuaternionAlgebra.re h).symm),
    boundary2_ne_of_stdLift (i := 0)
      (by rw [ho, hs₄]; intro h; exact ha₄ (congrArg QuaternionAlgebra.re h).symm),
    boundary2_ne_of_stdLift (i := 2)
      (by rw [hi, hs₃]; intro h; simpa using congrArg QuaternionAlgebra.re h),
    boundary2_ne_of_stdLift (i := 2)
      (by rw [hi, hs₄]; intro h; simpa using congrArg QuaternionAlgebra.re h),
    boundary2_ne_of_stdLift (i := 0)
      (by rw [hs₃, hs₄]; intro h; exact ha₃₄ (congrArg QuaternionAlgebra.re h))⟩

variable {n : ℕ}

private lemma hf_std_ne (hn : 1 ≤ n) {p q : CSp n} (h : p ≠ q) :
    hF (stdLift hn p) (stdLift hn q) ≠ 0 :=
  hermForm_ne_zero_of_ne hn h (iLS hn _) (iLS hn _)

/-! ### 1. Similarity invariance and permutation identities for cross-ratios -/

/-- Quaternionic similarity between `crossRatio` and `liftCrossRatio` for arbitrary lifts. -/
theorem isSimilar_crossRatio_liftCrossRatio (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    {u₁ u₂ u₃ u₄ : HVec[n]} (hp₁ : IsLift p₁ u₁) (hp₂ : IsLift p₂ u₂)
    (hp₃ : IsLift p₃ u₃) (hp₄ : IsLift p₄ u₄) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (liftCrossRatio u₁ u₂ u₃ u₄) :=
  isSimilar_iff.mpr ⟨re_crossRatio_eq_liftCrossRatio hn hp₁ hp₂ hp₃ hp₄,
    norm_crossRatio_eq_liftCrossRatio hn hp₁ hp₂ hp₃ hp₄⟩

/-- `Sp(n, 1)`-invariance of the quaternionic cross-ratio up to similarity. -/
theorem isSimilar_crossRatio_smul (hn : 1 ≤ n) (h : Sp n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn (h • p₁) (h • p₂) (h • p₃) (h • p₄)) :=
  isSimilar_iff.mpr ⟨(re_crossRatio_smul hn h p₁ p₂ p₃ p₄).symm,
    (norm_crossRatio_smul hn h p₁ p₂ p₃ p₄).symm⟩

/-- `PSp(n, 1)`-invariance of the quaternionic cross-ratio up to similarity. -/
theorem isSimilar_crossRatio_smul_psp (hn : 1 ≤ n) (h : PSp n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn (h • p₁) (h • p₂) (h • p₃) (h • p₄)) :=
  isSimilar_iff.mpr ⟨(re_crossRatio_smul_psp hn h p₁ p₂ p₃ p₄).symm,
    (norm_crossRatio_smul_psp hn h p₁ p₂ p₃ p₄).symm⟩

/-- Swapping the third and fourth arguments inverts `liftCrossRatio`. -/
theorem liftCrossRatio_swap_three_four (u₁ u₂ u₃ u₄ : HVec[n]) :
    liftCrossRatio u₁ u₂ u₃ u₄ = (liftCrossRatio u₁ u₂ u₄ u₃)⁻¹ := by
  simp only [liftCrossRatio_def, _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Swapping the third and fourth arguments inverts `crossRatio`. -/
theorem crossRatio_swap_three_four (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) :
    cR hn p₁ p₂ p₃ p₄ = (cR hn p₁ p₂ p₄ p₃)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, liftCrossRatio_swap_three_four]

/-- Swapping the first and second arguments inverts `liftCrossRatio` up to similarity. -/
theorem isSimilar_liftCrossRatio_swap_one_two_inv (u₁ u₂ u₃ u₄ : HVec[n]) :
    IsSimilar (liftCrossRatio u₁ u₂ u₃ u₄) (liftCrossRatio u₂ u₁ u₃ u₄)⁻¹ := by
  have hinv : (liftCrossRatio u₂ u₁ u₃ u₄)⁻¹ =
      (hF u₄ u₂ * (hF u₄ u₁)⁻¹) * (hF u₃ u₁ * (hF u₃ u₂)⁻¹) := by
    simp only [liftCrossRatio_def, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [hinv, show liftCrossRatio u₁ u₂ u₃ u₄ =
      (hF u₃ u₁ * (hF u₃ u₂)⁻¹) * (hF u₄ u₂ * (hF u₄ u₁)⁻¹) by
    simp only [liftCrossRatio_def, mul_assoc]]
  exact isSimilar_mul_comm _ _

/-- Swapping the first and second arguments inverts `crossRatio` up to similarity. -/
theorem isSimilar_crossRatio_swap_one_two_inv (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn p₂ p₁ p₃ p₄)⁻¹ := by
  rw [crossRatio_def, crossRatio_def]; exact isSimilar_liftCrossRatio_swap_one_two_inv _ _ _ _

/-- Simultaneously swapping `(1, 2)` and `(3, 4)` preserves `crossRatio` up to similarity. -/
theorem isSimilar_crossRatio_swap_both (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn p₂ p₁ p₄ p₃) := by
  rw [crossRatio_swap_three_four hn p₂ p₁ p₄ p₃]
  exact isSimilar_crossRatio_swap_one_two_inv hn p₁ p₂ p₃ p₄

/-- Swapping the first pair `(p₁, p₂)` with `(p₃, p₄)` preserves `crossRatio` up to similarity. -/
theorem isSimilar_crossRatio_swap_pairs (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn p₃ p₄ p₁ p₂) := by
  rw [crossRatio_def, crossRatio_def]
  set s₁ := stdLift hn p₁; set s₂ := stdLift hn p₂
  set s₃ := stdLift hn p₃; set s₄ := stdLift hn p₄
  have hstar : star (liftCrossRatio s₁ s₂ s₃ s₄) =
      ((hF s₁ s₄)⁻¹ * hF s₂ s₄ * (hF s₂ s₃)⁻¹) * hF s₁ s₃ := by
    simp only [liftCrossRatio_def, star_mul, star_inv₀, ← hermForm_conj_symm, mul_assoc]
  have hrhs : liftCrossRatio s₃ s₄ s₁ s₂ =
      hF s₁ s₃ * ((hF s₁ s₄)⁻¹ * hF s₂ s₄ * (hF s₂ s₃)⁻¹) := by
    simp only [liftCrossRatio_def, mul_assoc]
  exact isSimilar_trans (isSimilar_star _) (hstar ▸ hrhs ▸ isSimilar_mul_comm _ _)

/-- Reversing `(p₁, p₂, p₃, p₄) ↦ (p₄, p₃, p₂, p₁)` preserves `crossRatio` up to similarity. -/
theorem isSimilar_crossRatio_rev (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) :
    IsSimilar (cR hn p₁ p₂ p₃ p₄) (cR hn p₄ p₃ p₂ p₁) :=
  isSimilar_trans (isSimilar_crossRatio_swap_pairs hn p₁ p₂ p₃ p₄)
    (isSimilar_crossRatio_swap_both hn p₃ p₄ p₁ p₂)

private lemma norm_crossRatio_eq_mul (hn : 1 ≤ n) (q₁ q₂ q₃ q₄ : CSp n) :
    ‖cR hn q₁ q₂ q₃ q₄‖ =
      ‖hF (stdLift hn q₃) (stdLift hn q₁)‖ * (‖hF (stdLift hn q₃) (stdLift hn q₂)‖)⁻¹ *
        ‖hF (stdLift hn q₄) (stdLift hn q₂)‖ * (‖hF (stdLift hn q₄) (stdLift hn q₁)‖)⁻¹ := by
  rw [crossRatio_def, liftCrossRatio_def]; simp only [norm_mul, norm_inv]

private lemma norm_mul_three_crossRatio_eq_one (hn : 1 ≤ n)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : CSp n}
    (ha₁ : a₃ ≠ a₂) (ha₂ : a₄ ≠ a₁) (hb₁ : b₃ ≠ b₂)
    (hb₂ : b₄ ≠ b₁) (hc₁ : c₃ ≠ c₂) (hc₂ : c₄ ≠ c₁)
    (hprod :
      ‖hF (stdLift hn a₃) (stdLift hn a₁)‖ * ‖hF (stdLift hn a₄) (stdLift hn a₂)‖ *
      ‖hF (stdLift hn b₃) (stdLift hn b₁)‖ * ‖hF (stdLift hn b₄) (stdLift hn b₂)‖ *
      ‖hF (stdLift hn c₃) (stdLift hn c₁)‖ * ‖hF (stdLift hn c₄) (stdLift hn c₂)‖ =
      ‖hF (stdLift hn a₃) (stdLift hn a₂)‖ * ‖hF (stdLift hn a₄) (stdLift hn a₁)‖ *
      ‖hF (stdLift hn b₃) (stdLift hn b₂)‖ * ‖hF (stdLift hn b₄) (stdLift hn b₁)‖ *
      ‖hF (stdLift hn c₃) (stdLift hn c₂)‖ * ‖hF (stdLift hn c₄) (stdLift hn c₁)‖) :
    ‖cR hn a₁ a₂ a₃ a₄ * cR hn b₁ b₂ b₃ b₄ * cR hn c₁ c₂ c₃ c₄‖ = 1 := by
  have := norm_ne_zero_iff.mpr (hf_std_ne hn ha₁); have := norm_ne_zero_iff.mpr (hf_std_ne hn ha₂)
  have := norm_ne_zero_iff.mpr (hf_std_ne hn hb₁); have := norm_ne_zero_iff.mpr (hf_std_ne hn hb₂)
  have := norm_ne_zero_iff.mpr (hf_std_ne hn hc₁); have := norm_ne_zero_iff.mpr (hf_std_ne hn hc₂)
  simp only [norm_mul, norm_crossRatio_eq_mul]; field_simp; linarith

/-- Unit-norm cyclic product of cross-ratios with `p₁` fixed in the first slot. -/
theorem norm_mul_crossRatio_fixed_one_eq_one (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ‖cR hn p₁ p₂ p₃ p₄ * cR hn p₁ p₄ p₂ p₃ * cR hn p₁ p₃ p₄ p₂‖ = 1 :=
  norm_mul_three_crossRatio_eq_one hn h₂₃.symm h₁₄.symm h₂₄ h₁₃.symm h₃₄.symm h₁₂.symm <| by
    rw [norm_hermForm_comm (stdLift hn p₄) (stdLift hn p₂),
      norm_hermForm_comm (stdLift hn p₃) (stdLift hn p₄),
      norm_hermForm_comm (stdLift hn p₂) (stdLift hn p₃)]; ring

/-- Unit-norm cyclic product of cross-ratios with `p₂` fixed in the second slot. -/
theorem norm_mul_crossRatio_fixed_two_eq_one (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ‖cR hn p₁ p₂ p₃ p₄ * cR hn p₄ p₂ p₁ p₃ * cR hn p₃ p₂ p₄ p₁‖ = 1 :=
  norm_mul_three_crossRatio_eq_one hn h₂₃.symm h₁₄.symm h₁₂ h₃₄ h₂₄.symm h₁₃ <| by
    rw [norm_hermForm_comm (stdLift hn p₃) (stdLift hn p₁),
      norm_hermForm_comm (stdLift hn p₄) (stdLift hn p₁),
      norm_hermForm_comm (stdLift hn p₃) (stdLift hn p₄)]; ring

/-- Unit-norm cyclic product of cross-ratios with `p₃` fixed in the third slot. -/
theorem norm_mul_crossRatio_fixed_three_eq_one (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ‖cR hn p₁ p₂ p₃ p₄ * cR hn p₂ p₄ p₃ p₁ * cR hn p₄ p₁ p₃ p₂‖ = 1 :=
  norm_mul_three_crossRatio_eq_one hn h₂₃.symm h₁₄.symm h₃₄ h₁₂ h₁₃.symm h₂₄ <| by
    rw [norm_hermForm_comm (stdLift hn p₄) (stdLift hn p₂),
      norm_hermForm_comm (stdLift hn p₄) (stdLift hn p₁),
      norm_hermForm_comm (stdLift hn p₂) (stdLift hn p₁)]; ring

/-- Unit-norm cyclic product of cross-ratios with `p₄` fixed in the fourth slot. -/
theorem norm_mul_crossRatio_fixed_four_eq_one (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ‖cR hn p₁ p₂ p₃ p₄ * cR hn p₂ p₃ p₁ p₄ * cR hn p₃ p₁ p₂ p₄‖ = 1 :=
  norm_mul_three_crossRatio_eq_one hn h₂₃.symm h₁₄.symm h₁₃ h₂₄.symm h₁₂.symm h₃₄.symm <| by
    rw [norm_hermForm_comm (stdLift hn p₃) (stdLift hn p₁),
      norm_hermForm_comm (stdLift hn p₃) (stdLift hn p₂),
      norm_hermForm_comm (stdLift hn p₂) (stdLift hn p₁)]; ring

/-- Counterexample on `Boundary 2` showing that the uncycled middle factor `𝕏(p₄, p₂, p₃, p₁)`
yields triple-product norm `1 / 16 ≠ 1`. -/
theorem exists_quadruple_norm_mul_crossRatio_printed_ne_one :
    ∃ p₁ p₂ p₃ p₄ : Boundary 2,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      ‖cR (by decide) (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
        cR (by decide) (cB p₄) (cB p₂) (cB p₃) (cB p₁) *
        cR (by decide) (cB p₄) (cB p₁) (cB p₃) (cB p₂)‖ = 1 / 16 ∧
      ‖cR (by decide) (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
        cR (by decide) (cB p₄) (cB p₂) (cB p₃) (cB p₁) *
        cR (by decide) (cB p₄) (cB p₁) (cB p₃) (cB p₂)‖ ≠ 1 := by
  have hn : 1 ≤ 2 := by decide
  let p₁ : Boundary 2 := originPoint hn; let p₂ : Boundary 2 := inftyPoint hn
  obtain ⟨p₃, _, hs₃⟩ := mkBoundary_vec3 ⟨-1 / 2, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (by norm_num)
  obtain ⟨p₄, _, hs₄⟩ := mkBoundary_vec3 ⟨-2, 0, 0, 0⟩ ⟨2, 0, 0, 0⟩ (by norm_num)
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := boundary2_distinct_origin_infty hs₃ hs₄
    (by norm_num) (by norm_num) (by norm_num)
  have hs₁ : stdLift hn (cB p₁) = ![((0 : ℝ) : ℍ[ℝ]), (0 : ℝ), (1 : ℝ)] := by
    rw [show p₁ = originPoint hn from rfl, stdLift_origin hn, originLift_two]
    funext i; fin_cases i <;> simp
  have hs₂ : stdLift hn (cB p₂) = ![((-1 : ℝ) : ℍ[ℝ]), (0 : ℝ), (0 : ℝ)] := by
    rw [show p₂ = inftyPoint hn from rfl, stdLift_infty hn, inftyLift_two]
    funext i; fin_cases i <;> simp
  have hs₃' : stdLift hn (cB p₃) = ![((-1 / 2 : ℝ) : ℍ[ℝ]), (1 : ℝ), (1 : ℝ)] := hs₃
  have hs₄' : stdLift hn (cB p₄) = ![((-2 : ℝ) : ℍ[ℝ]), (2 : ℝ), (1 : ℝ)] := hs₄
  have hval : ‖cR hn (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
      cR hn (cB p₄) (cB p₂) (cB p₃) (cB p₁) *
      cR hn (cB p₄) (cB p₁) (cB p₃) (cB p₂)‖ = 1 / 16 := by
    simp only [norm_mul, norm_crossRatio_eq_mul, hs₁, hs₂, hs₃', hs₄', hermForm_real_vec3,
      norm_coe, Real.norm_eq_abs]
    norm_num
  exact ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hval, by rw [hval]; norm_num⟩

/-! ### 2. Bergman distance along a geodesic via cross-ratios -/

private lemma crossRatio_eq_one_add_exp_of_geodesicOfLifts (hn : 1 ≤ n) {u v : Boundary n}
    {uVec vVec : HVec[n]} (hu : IsLift (cB u) uVec) (hv : IsLift (cB v) vVec)
    (hnorm : hF uVec vVec = -1) (t k : ℝ) :
    let z := geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t
    let w := geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm k
    cR hn (cI z) (cB u) (cI w) (cB v) = ((1 + exp (k - t) : ℝ) : ℍ[ℝ]) := by
  intro z w
  set zVec := geodesicLift uVec vVec t; set wVec := geodesicLift uVec vVec k
  have hz := isLift_geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t
  have hw := isLift_geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm k
  have hvu : hF vVec uVec = -1 := by rw [hermForm_conj_symm, hnorm, star_neg, star_one]
  have hf_wu : hF wVec uVec = -(exp (-k / 2) : ℍ[ℝ]) := by
    rw [show wVec = _ from geodesicLift_def uVec vVec k, hermForm_add_left,
      hermForm_vecScale_left, hermForm_vecScale_left,
      hermForm_self_eq_coe, hu.isNull_of_boundary.hermQuad_eq_zero]; simp [hvu]
  have hf_vz : hF vVec zVec = -(exp (t / 2) : ℍ[ℝ]) := by
    rw [show zVec = _ from geodesicLift_def uVec vVec t, hermForm_add_right,
      hermForm_vecScale_right, hermForm_vecScale_right,
      hermForm_self_eq_coe, hv.isNull_of_boundary.hermQuad_eq_zero]; simp [hvu]
  have hf_wz : hF wVec zVec = -((2 * cosh ((k - t) / 2) : ℝ) : ℍ[ℝ]) :=
    hermForm_geodesicLift hu.isNull_of_boundary hv.isNull_of_boundary hnorm k t
  have hlift_cr : liftCrossRatio zVec uVec wVec vVec = ((1 + exp (k - t) : ℝ) : ℍ[ℝ]) := by
    rw [liftCrossRatio_def, hf_wz, hf_wu, hvu, hf_vz, inv_neg, inv_neg,
      q_coe_inv (exp_pos _).ne', q_coe_inv (exp_pos _).ne']
    simp only [neg_mul, mul_neg, neg_neg, mul_one, ← coe_mul]; congr 1
    rw [cosh_eq, ← exp_neg, ← exp_neg]
    have h1 : exp ((k - t) / 2) * (exp (-(-k / 2)) * exp (-(t / 2))) = exp (k - t) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (-((k - t) / 2)) * (exp (-(-k / 2)) * exp (-(t / 2))) = 1 := by
      rw [← exp_add, ← exp_add, show -((k - t) / 2) + (-(-k / 2) + -(t / 2)) = 0 by ring, exp_zero]
    linear_combination h1 + h2
  obtain ⟨a₁, ha₁, hza⟩ := (iLS hn (cI z)).eq_vecScale hz
  obtain ⟨a₂, ha₂, hua⟩ := (iLS hn (cB u)).eq_vecScale hu
  obtain ⟨a₃, ha₃, hwa⟩ := (iLS hn (cI w)).eq_vecScale hw
  obtain ⟨a₄, ha₄, hva⟩ := (iLS hn (cB v)).eq_vecScale hv
  have hsc := liftCrossRatio_vecScale (stdLift hn (cI z)) (stdLift hn (cB u))
    (stdLift hn (cI w)) (stdLift hn (cB v)) ha₁ ha₂ ha₃ ha₄
  rw [← hza, ← hua, ← hwa, ← hva, hlift_cr, ← crossRatio_def] at hsc
  calc cR hn (cI z) (cB u) (cI w) (cB v)
      = (star a₁)⁻¹ * (star a₁ * cR hn (cI z) (cB u) (cI w) (cB v) * (star a₁)⁻¹) * star a₁ := by
        simp only [mul_assoc, inv_mul_cancel_left₀ (star_ne_zero.mpr ha₁),
          inv_mul_cancel₀ (star_ne_zero.mpr ha₁), mul_one]
    _ = (star a₁)⁻¹ * ((1 + exp (k - t) : ℝ) : ℍ[ℝ]) * star a₁ := by rw [← hsc]
    _ = ((1 + exp (k - t) : ℝ) : ℍ[ℝ]) := by
        rw [← coe_commutes, mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr ha₁), mul_one]

/-- For `z, w` on `γ_{uv}`, `crossRatio hn z u w v - 1` is a positive real scalar. -/
theorem exists_pos_real_crossRatio_sub_one_of_mem_geodesicRange (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z w : Space n}
    (hz : z ∈ geodesicRange hn u v huv) (hw : w ∈ geodesicRange hn u v huv) :
    ∃ r : ℝ, 0 < r ∧ cR hn (cI z) (cB u) (cI w) (cB v) - 1 = (r : ℍ[ℝ]) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  obtain ⟨t, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hz
  obtain ⟨k, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hw
  exact ⟨exp (k - t), exp_pos _, by
    rw [crossRatio_eq_one_add_exp_of_geodesicOfLifts hn hu hv hnorm t k, coe_add, coe_one,
      add_sub_cancel_left]⟩

/-- Bergman distance on `γ_{uv}` equals `|log ((crossRatio hn z u w v - 1).re)|`. -/
theorem bergmanDist_eq_abs_log_re_crossRatio_sub_one_of_mem_geodesicRange (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z w : Space n}
    (hz : z ∈ geodesicRange hn u v huv) (hw : w ∈ geodesicRange hn u v huv) :
    bergmanDist hn z w = |Real.log ((cR hn (cI z) (cB u) (cI w) (cB v) - 1).re)| := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  obtain ⟨t, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hz
  obtain ⟨k, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hw
  rw [crossRatio_eq_one_add_exp_of_geodesicOfLifts hn hu hv hnorm t k, coe_add, coe_one,
    add_sub_cancel_left, re_coe, Real.log_exp, bergmanDist_geodesicOfLifts, abs_sub_comm]

/-- Bergman distance on `γ_{uv}` equals `|log ‖crossRatio hn z u w v - 1‖|`. -/
theorem bergmanDist_eq_abs_log_norm_crossRatio_sub_one_of_mem_geodesicRange (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z w : Space n}
    (hz : z ∈ geodesicRange hn u v huv) (hw : w ∈ geodesicRange hn u v huv) :
    bergmanDist hn z w = |Real.log ‖cR hn (cI z) (cB u) (cI w) (cB v) - 1‖| := by
  obtain ⟨r, hr, hcr⟩ := exists_pos_real_crossRatio_sub_one_of_mem_geodesicRange hn huv hz hw
  rw [bergmanDist_eq_abs_log_re_crossRatio_sub_one_of_mem_geodesicRange hn huv hz hw, hcr,
    re_coe, norm_coe, Real.norm_eq_abs, abs_of_pos hr]

/-- For distinct `z, w : Space n` with geodesic endpoints `(u, v)`, `crossRatio hn z u w v - 1`
is a positive real scalar. -/
theorem exists_pos_real_crossRatio_geodesicEndpoints_sub_one (hn : 1 ≤ n)
    {z w : Space n} (hzw : z ≠ w) :
    ∃ r : ℝ, 0 < r ∧
      cR hn (cI z) (cB (geodesicEndpoints hn hzw).1)
        (cI w) (cB (geodesicEndpoints hn hzw).2) - 1 = (r : ℍ[ℝ]) :=
  exists_pos_real_crossRatio_sub_one_of_mem_geodesicRange hn (geodesicEndpoints_fst_ne_snd hn hzw)
    (left_mem_geodesicRange_geodesicEndpoints hn hzw)
    (right_mem_geodesicRange_geodesicEndpoints hn hzw)

/-- Bergman distance in terms of `(crossRatio hn z u w v - 1).re` for geodesic endpoints. -/
theorem bergmanDist_eq_abs_log_re_crossRatio_geodesicEndpoints (hn : 1 ≤ n)
    {z w : Space n} (hzw : z ≠ w) :
    bergmanDist hn z w =
      |Real.log ((cR hn (cI z) (cB (geodesicEndpoints hn hzw).1)
        (cI w) (cB (geodesicEndpoints hn hzw).2) - 1).re)| :=
  bergmanDist_eq_abs_log_re_crossRatio_sub_one_of_mem_geodesicRange hn
    (geodesicEndpoints_fst_ne_snd hn hzw)
    (left_mem_geodesicRange_geodesicEndpoints hn hzw)
    (right_mem_geodesicRange_geodesicEndpoints hn hzw)

/-- Bergman distance in terms of `‖crossRatio hn z u w v - 1‖` for geodesic endpoints. -/
theorem bergmanDist_eq_abs_log_norm_crossRatio_geodesicEndpoints (hn : 1 ≤ n)
    {z w : Space n} (hzw : z ≠ w) :
    bergmanDist hn z w =
      |Real.log ‖cR hn (cI z) (cB (geodesicEndpoints hn hzw).1)
        (cI w) (cB (geodesicEndpoints hn hzw).2) - 1‖| :=
  bergmanDist_eq_abs_log_norm_crossRatio_sub_one_of_mem_geodesicRange hn
    (geodesicEndpoints_fst_ne_snd hn hzw)
    (left_mem_geodesicRange_geodesicEndpoints hn hzw)
    (right_mem_geodesicRange_geodesicEndpoints hn hzw)

/-! ### 3. Counterexample and sharpness witnesses for distance and projection formulas -/

/-- Counterexample on `Space 2` / `Boundary 2` showing that substituting transposed `η(z, u, v)`
(`etaLift zVec uVec vVec`) into the line-distance formula gives `5 / 2 ≠ 1`. -/
theorem exists_prop_lem_dist_transposed_eta_false :
    ∃ (z : Space 2) (u : Boundary 2) (v : Space 2),
      let zVec := stdLift (by decide) (cI z)
      let uVec := stdLift (by decide) (cB u)
      let vVec := stdLift (by decide) (cI v)
      cosh (bergmanInfDist (by decide) (quatLineInterior (cB u) (cI v)) z / 2) ^ 2 = 1 ∧
      2 * (etaLift zVec uVec vVec).re -
        ‖hF uVec zVec‖ ^ 2 * hQ vVec / (‖hF uVec vVec‖ ^ 2 * hQ zVec) = 5 / 2 ∧
      cosh (bergmanInfDist (by decide) (quatLineInterior (cB u) (cI v)) z / 2) ^ 2 ≠
        2 * (etaLift zVec uVec vVec).re -
          ‖hF uVec zVec‖ ^ 2 * hQ vVec / (‖hF uVec vVec‖ ^ 2 * hQ zVec) := by
  have hn : 1 ≤ 2 := by decide
  let vRaw : Fin 3 → ℍ[ℝ] := ![((-2 : ℝ) : ℍ[ℝ]), (0 : ℝ), (1 : ℝ)]
  have hv_neg : IsNegative vRaw := isNegative_iff.mpr (by rw [hermQuad_vec3]; simp)
  let z : Space 2 := basePoint hn; let u : Boundary 2 := originPoint hn
  let v : Space 2 := mkSpace vRaw hv_neg
  have hv_lift : IsLift (cI v) vRaw :=
    isLift_iff.mpr ⟨hv_neg.ne_zero, by rw [val_coeInterior, val_mkSpace]⟩
  have hz_std : stdLift hn (cI z) = ![((-1 : ℝ) : ℍ[ℝ]), (0 : ℝ), (1 : ℝ)] := by
    rw [show z = basePoint hn from rfl, stdLift_base hn, baseLift_two]
    funext i; fin_cases i <;> simp
  have hu_std : stdLift hn (cB u) = ![((0 : ℝ) : ℍ[ℝ]), (0 : ℝ), (1 : ℝ)] := by
    rw [show u = originPoint hn from rfl, stdLift_origin hn, originLift_two]
    funext i; fin_cases i <;> simp
  have hv_std : stdLift hn (cI v) = vRaw :=
    (eq_stdLift_of_isLift_of_last_eq_one hn hv_lift (by simp [vRaw])).symm
  have hq_z : hQ ![((-1 : ℝ) : ℍ[ℝ]), (0 : ℝ), (1 : ℝ)] = -2 := by rw [hermQuad_vec3]; simp
  have hq_v : hQ vRaw = -4 := by rw [hermQuad_vec3]; simp; norm_num
  have htrue : cosh (bergmanInfDist hn (quatLineInterior (cB u) (cI v)) z / 2) ^ 2 = 1 := by
    rw [cosh_half_bergmanInfDist_quatLineInterior_boundary_interior_sq hn
      (hz_std ▸ iLS hn (cI z)) (hu_std ▸ iLS hn (cB u)) (hv_std ▸ iLS hn (cI v))]
    simp only [etaLift_def, vRaw, hermForm_real_vec3, hq_z, hq_v, norm_coe, Real.norm_eq_abs]
    norm_num [Quaternion.inv_def, Quaternion.normSq_def']
  have hfalse : 2 * (etaLift (stdLift hn (cI z)) (stdLift hn (cB u)) (stdLift hn (cI v))).re -
      ‖hF (stdLift hn (cB u)) (stdLift hn (cI z))‖ ^ 2 * hQ (stdLift hn (cI v)) /
        (‖hF (stdLift hn (cB u)) (stdLift hn (cI v))‖ ^ 2 * hQ (stdLift hn (cI z))) = 5 / 2 := by
    rw [hz_std, hu_std, hv_std]
    simp only [etaLift_def, vRaw, hermForm_real_vec3, hq_z, hq_v, norm_coe, Real.norm_eq_abs]
    norm_num [Quaternion.inv_def, Quaternion.normSq_def']
  exact ⟨z, u, v, htrue, hfalse, by rw [htrue, hfalse]; norm_num⟩

/-- Boundary witness on `∂L_{zw}` (`z = o`, `w = ∞`, `r = (i, 0, 1)^T` in `Boundary 2`) where
`r ≠ z`, `r ≠ w`, `lineProjLift` is null (not negative), and `cartanAngle = π / 2`. -/
theorem exists_boundary_mem_quatLine_cartanAngle_eq_pi_div_two :
    ∃ z w r : Boundary 2,
      z ≠ w ∧ r ≠ z ∧ r ≠ w ∧
      cB r ∈ quatLine (cB z) (cB w) ∧
      IsNull (lineProjLift (originLift 2) (inftyLift 2) (stdLift (by decide) (cB r))) ∧
      ¬ IsNegative (lineProjLift (originLift 2) (inftyLift 2) (stdLift (by decide) (cB r))) ∧
      cartanAngle (by decide) (cB z) (cB w) (cB r) = Real.pi / 2 := by
  have hn : 1 ≤ 2 := by decide
  let z : Boundary 2 := originPoint hn; let w : Boundary 2 := inftyPoint hn
  obtain ⟨r, hr_null, hr_std⟩ := mkBoundary_vec3 ⟨0, 1, 0, 0⟩ 0 (by simp)
  have hz_std : stdLift hn (cB z) = ![0, 0, 1] := (stdLift_origin hn).trans originLift_two
  have hw_std : stdLift hn (cB w) = ![-1, 0, 0] := (stdLift_infty hn).trans inftyLift_two
  have hzw : z ≠ w := (inftyPoint_ne_originPoint hn).symm
  have hrz : r ≠ z := boundary2_ne_of_stdLift (i := 0) (by
    rw [hr_std, hz_std]; intro h; simpa using congrArg QuaternionAlgebra.imI h)
  have hrw : r ≠ w := boundary2_ne_of_stdLift (i := 2) (by
    rw [hr_std, hw_std]; intro h; simpa using congrArg QuaternionAlgebra.re h)
  have hang : cartanAngle hn (cB z) (cB w) (cB r) = Real.pi / 2 := by
    rw [cartanAngle_def, liftCartanAngle_def, stdLift_origin hn, stdLift_infty hn,
      hermTriple_origin_infty_stdLift hn (cB_ne hrw), hr_std]; simp
  have hmem : cB r ∈ quatLine (cB z) (cB w) :=
    (coeBoundary_mem_quatLine_iff_cartanAngle_eq_pi_div_two hn hzw hrw.symm hrz.symm).mpr hang
  have hlpl : lineProjLift (originLift 2) (inftyLift 2) ![⟨0, 1, 0, 0⟩, 0, 1] =
      ![⟨0, 1, 0, 0⟩, 0, 1] := by
    rw [lineProjLift_def, originLift_two, inftyLift_two, hermForm_vec3, hermForm_vec3]
    funext k; fin_cases k <;> simp [vecScale_apply]
  refine ⟨z, w, r, hzw, hrz, hrw, hmem, ?_, ?_, hang⟩
  · rwa [hr_std, hlpl]
  · rw [hr_std, hlpl, isNegative_iff, hr_null.hermQuad_eq_zero]; exact lt_irrefl 0

/-! ### 4. Cyclic cross-ratio product and Cartan angular invariant -/

private lemma commute_star_right_quat {x y : ℍ[ℝ]} (h : Commute x y) : Commute x (star y) := by
  have hy : star y = ((2 * y.re : ℝ) : ℍ[ℝ]) - y := by ext <;> simp; ring
  change x * star y = star y * x
  rw [hy, mul_sub, sub_mul, ← coe_commutes (2 * y.re) x, h.eq]

private lemma cyclic_quat_reduce {a₂₁ a₃₁ a₄₁ a₃₂ a₄₃ a₂₄ : ℍ[ℝ]}
    (h21 : a₂₁ ≠ 0) (h31 : a₃₁ ≠ 0) (h41 : a₄₁ ≠ 0)
    (h32 : a₃₂ ≠ 0) (h24 : a₂₄ ≠ 0) (h43 : a₄₃ ≠ 0)
    (c31_32 : Commute a₃₁ a₃₂) (c31_24 : Commute a₃₁ a₂₄) (c31_41 : Commute a₃₁ a₄₁)
    (c31_21 : Commute a₃₁ a₂₁) (c31_43 : Commute a₃₁ a₄₃)
    (c21_24 : Commute a₂₁ a₂₄) (c21_43 : Commute a₂₁ a₄₃) (c21_41 : Commute a₂₁ a₄₁)
    (c21_32 : Commute a₂₁ a₃₂) (c41_24 : Commute a₄₁ a₂₄) (c41_43 : Commute a₄₁ a₄₃)
    (c24_32 : Commute a₂₄ a₃₂) (c43_32 : Commute a₄₃ a₃₂) (c43_24 : Commute a₄₃ a₂₄) :
    (a₃₁ * a₃₂⁻¹ * star a₂₄ * a₄₁⁻¹) * (a₂₁ * a₂₄⁻¹ * star a₄₃ * a₃₁⁻¹) *
      (a₄₁ * a₄₃⁻¹ * star a₃₂ * a₂₁⁻¹) =
      star (a₃₂ * a₄₃ * a₂₄) ^ 2 * ((‖a₃₂ * a₄₃ * a₂₄‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ := by
  have h1 : (a₃₁ * a₃₂⁻¹ * star a₂₄ * a₄₁⁻¹) * (a₂₁ * a₂₄⁻¹ * star a₄₃ * a₃₁⁻¹) *
      (a₄₁ * a₄₃⁻¹ * star a₃₂ * a₂₁⁻¹) =
      a₃₂⁻¹ * (star a₂₄ * (a₂₄⁻¹ * (star a₄₃ * (a₄₃⁻¹ * star a₃₂)))) := by
    simp only [mul_assoc]
    rw [(Commute.inv_right₀ c31_32).left_comm, (commute_star_right_quat c31_24).left_comm,
      (Commute.inv_right₀ c31_41).left_comm, c31_21.left_comm,
      (Commute.inv_right₀ c31_24).left_comm, (commute_star_right_quat c31_43).left_comm,
      mul_inv_cancel_left₀ h31, (Commute.inv_right₀ c21_24).left_comm,
      (commute_star_right_quat c21_43).left_comm, c21_41.left_comm,
      (Commute.inv_right₀ c21_43).left_comm, (commute_star_right_quat c21_32).left_comm,
      mul_inv_cancel₀ h21, mul_one,
      (Commute.inv_left₀ (Commute.inv_right₀ c41_24)).left_comm,
      (Commute.inv_left₀ (commute_star_right_quat c41_43)).left_comm,
      inv_mul_cancel_left₀ h41]
  have c_s32_s24 : Commute (star a₃₂) (star a₂₄) :=
    commute_star_right_quat (commute_star_right_quat c24_32).symm
  have c_s32_s43 : Commute (star a₃₂) (star a₄₃) :=
    commute_star_right_quat (commute_star_right_quat c43_32).symm
  have c_s24_s43 : Commute (star a₂₄) (star a₄₃) :=
    commute_star_right_quat (commute_star_right_quat c43_24).symm
  have hT_ne : a₃₂ * a₄₃ * a₂₄ ≠ 0 := mul_ne_zero (mul_ne_zero h32 h43) h24
  rw [h1, q_inv_eq_smul_star h32, q_inv_eq_smul_star h24, q_inv_eq_smul_star h43,
    q_coe_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hT_ne)),
    ← coe_commutes ((‖a₃₂ * a₄₃ * a₂₄‖ ^ 2)⁻¹), coe_mul_eq_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, norm_mul, mul_pow, _root_.mul_inv_rev]
  congr 1
  · ring
  · rw [star_mul, star_mul, sq]; simp only [mul_assoc]
    rw [c_s32_s24.left_comm, c_s32_s24.left_comm, c_s32_s43.left_comm, c_s32_s43.left_comm,
      c_s24_s43.left_comm, c_s32_s43.symm.left_comm, c_s32_s24.symm.left_comm]

/-- When the standard-lift inner products `⟨p̂ᵢ, p̂ⱼ⟩` pairwise commute, the cyclic cross-ratio
product `Y = 𝕏(p₁,p₂,p₃,p₄) 𝕏(p₁,p₄,p₂,p₃) 𝕏(p₁,p₃,p₄,p₂)` satisfies
`Y = (star T) ^ 2 * (‖T‖ ^ 2)⁻¹` for `T = hermTriple p̂₂ p̂₃ p̂₄`, `Y.re = cos (2 * cartanAngle)`,
and the normalized exponential formulas along `T.im` and `Y.im`. -/
theorem cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_comm (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (hcomm : ∀ u ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)), ∀ v ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)),
      ∀ x ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)), ∀ y ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)),
        Commute (hF (stdLift hn u) (stdLift hn v)) (hF (stdLift hn x) (stdLift hn y))) :
    let Y := cR hn p₁ p₂ p₃ p₄ * cR hn p₁ p₄ p₂ p₃ * cR hn p₁ p₃ p₄ p₂
    let T := hermTriple (stdLift hn p₂) (stdLift hn p₃) (stdLift hn p₄)
    let A := cartanAngle hn p₂ p₃ p₄
    Y = star T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ ∧
    IsSimilar Y (T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹) ∧
    Y.re = Real.cos (2 * A) ∧
    (T.im ≠ 0 → Y = NormedSpace.exp ((2 * A) • (‖T.im‖⁻¹ • T.im))) ∧
    (A ∈ Set.Ioo 0 (Real.pi / 2) →
      Y.im ≠ 0 ∧ Y = NormedSpace.exp ((2 * A) • (‖Y.im‖⁻¹ • Y.im))) := by
  intro Y T A
  have m1 : p₁ ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)) := Or.inl rfl
  have m2 : p₂ ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)) := Or.inr (Or.inl rfl)
  have m3 : p₃ ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)) := Or.inr (Or.inr (Or.inl rfl))
  have m4 : p₄ ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)) := Or.inr (Or.inr (Or.inr rfl))
  have hT_ne : T ≠ 0 := hermTriple_ne_zero hn h₂₃ h₃₄ h₂₄ (iLS hn _) (iLS hn _) (iLS hn _)
  have hT_norm_ne : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT_ne
  have hT_nsq_ne : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 hT_norm_ne
  have hY_eq : Y = star T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ := by
    dsimp only [Y]
    simp only [crossRatio_def, liftCrossRatio_def]
    rw [hermForm_conj_symm (stdLift hn p₂) (stdLift hn p₄),
      hermForm_conj_symm (stdLift hn p₄) (stdLift hn p₃),
      hermForm_conj_symm (stdLift hn p₃) (stdLift hn p₂)]
    dsimp only [T]
    rw [hermTriple_def]
    exact @cyclic_quat_reduce
      (hF (stdLift hn p₂) (stdLift hn p₁)) (hF (stdLift hn p₃) (stdLift hn p₁))
      (hF (stdLift hn p₄) (stdLift hn p₁)) (hF (stdLift hn p₃) (stdLift hn p₂))
      (hF (stdLift hn p₄) (stdLift hn p₃)) (hF (stdLift hn p₂) (stdLift hn p₄))
      (hf_std_ne hn h₁₂.symm) (hf_std_ne hn h₁₃.symm)
      (hf_std_ne hn h₁₄.symm) (hf_std_ne hn h₂₃.symm)
      (hf_std_ne hn h₂₄) (hf_std_ne hn h₃₄.symm)
      (hcomm p₃ m3 p₁ m1 p₃ m3 p₂ m2) (hcomm p₃ m3 p₁ m1 p₂ m2 p₄ m4)
      (hcomm p₃ m3 p₁ m1 p₄ m4 p₁ m1) (hcomm p₃ m3 p₁ m1 p₂ m2 p₁ m1)
      (hcomm p₃ m3 p₁ m1 p₄ m4 p₃ m3) (hcomm p₂ m2 p₁ m1 p₂ m2 p₄ m4)
      (hcomm p₂ m2 p₁ m1 p₄ m4 p₃ m3) (hcomm p₂ m2 p₁ m1 p₄ m4 p₁ m1)
      (hcomm p₂ m2 p₁ m1 p₃ m3 p₂ m2) (hcomm p₄ m4 p₁ m1 p₂ m2 p₄ m4)
      (hcomm p₄ m4 p₁ m1 p₄ m4 p₃ m3) (hcomm p₂ m2 p₄ m4 p₃ m3 p₂ m2)
      (hcomm p₄ m4 p₃ m3 p₃ m3 p₂ m2) (hcomm p₄ m4 p₃ m3 p₂ m2 p₄ m4)
  have hsim : IsSimilar Y (T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹) := by
    have hY_star_T : star Y = T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ := by
      rw [hY_eq, q_coe_inv hT_nsq_ne, ← coe_commutes ((‖T‖ ^ 2)⁻¹), star_mul, star_coe,
        star_pow, star_star]
    exact hY_star_T ▸ isSimilar_star Y
  have hcosA : Real.cos A = -T.re / ‖T‖ := cos_cartanAngle hn (iLS hn p₂) (iLS hn p₃) (iLS hn p₄)
  have hY_re : Y.re = Real.cos (2 * A) := by
    rw [hY_eq, q_coe_inv hT_nsq_ne, ← coe_commutes ((‖T‖ ^ 2)⁻¹), coe_mul_eq_smul,
      QuaternionAlgebra.re_smul, smul_eq_mul, sq (star T), re_mul, re_star, imI_star, imJ_star,
      imK_star, Real.cos_two_mul, hcosA]
    have hnsq := q_norm_sq_coords T; field_simp [hT_norm_ne]; linarith
  have hA_mem : A ∈ Set.Icc 0 (Real.pi / 2) := cartanAngle_mem_Icc hn p₂ p₃ p₄
  have hsinA : Real.sin A = ‖T.im‖ / ‖T‖ := by
    have hsin_nn : 0 ≤ Real.sin A := Real.sin_nonneg_of_mem_Icc
      ⟨hA_mem.1, hA_mem.2.trans (by linarith [Real.pi_pos])⟩
    have hsq1 : Real.sin A ^ 2 = 1 - Real.cos A ^ 2 := by linarith [Real.sin_sq_add_cos_sq A]
    have hsq2 : (‖T.im‖ / ‖T‖) ^ 2 = 1 - (-T.re / ‖T‖) ^ 2 := by
      have ht := q_norm_sq_coords T; have htim := q_norm_sq_coords T.im
      simp only [re_im, imI_im, imJ_im, imK_im, zero_pow two_ne_zero, zero_add] at htim
      field_simp [hT_norm_ne]; linarith
    rw [hcosA] at hsq1; nlinarith [div_nonneg (norm_nonneg T.im) (norm_nonneg T)]
  set I : ℍ[ℝ] := ‖T.im‖⁻¹ • T.im
  have hI_pure_of (hTim : T.im ≠ 0) : I.IsUnitPure := Quaternion.isUnitPure_iff.mpr ⟨by simp [I],
    by rw [Quaternion.normSq_smul, normSq_eq_norm_mul_self, ← sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hTim))]⟩
  have hexp_Tim : T.im ≠ 0 → Y = NormedSpace.exp ((2 * A) • I) := fun hTim ↦ by
    have hI_pure := hI_pure_of hTim; have hTim_norm_ne : ‖T.im‖ ≠ 0 := norm_ne_zero_iff.mpr hTim
    have hunit : ‖T‖⁻¹ • (-star T) = (Real.cos A : ℍ[ℝ]) + Real.sin A • I := by
      ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, re_neg, imI_neg, imJ_neg, imK_neg,
        re_star, imI_star, imJ_star, imK_star, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe,
        imJ_coe, imK_coe, I, re_im, imI_im, imJ_im, imK_im, smul_eq_mul, hcosA, hsinA]
      · ring
      · field_simp [hTim_norm_ne]; ring
      · field_simp [hTim_norm_ne]; ring
      · field_simp [hTim_norm_ne]; ring
    have hsq_unit : (‖T‖⁻¹ • (-star T)) ^ 2 = Y := by
      rw [hY_eq, q_coe_inv hT_nsq_ne, ← coe_commutes ((‖T‖ ^ 2)⁻¹), coe_mul_eq_smul,
        sq (‖T‖⁻¹ • (-star T)), smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
        neg_neg, ← sq (‖T‖⁻¹), inv_pow, ← sq (star T)]
    have hsq_trig : ∀ J : ℍ[ℝ], J.IsUnitPure →
        ((Real.cos A : ℍ[ℝ]) + Real.sin A • J) ^ 2 =
          (Real.cos (2 * A) : ℍ[ℝ]) + Real.sin (2 * A) • J := fun J hJ ↦ by
      obtain ⟨hJr, hJn⟩ := Quaternion.isUnitPure_iff.mp hJ
      rw [Quaternion.normSq_def', hJr] at hJn
      ext <;> simp only [sq, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imK_smul, re_coe, imI_coe, imJ_coe, imK_coe, smul_eq_mul,
        Real.cos_two_mul', Real.sin_two_mul, hJr]
      · linear_combination -(Real.sin A ^ 2) * hJn
      · ring
      · ring
      · ring
    rw [exp_smul_of_isUnitPure hI_pure (2 * A), ← hsq_trig I hI_pure, ← hunit, hsq_unit]
  refine ⟨hY_eq, hsim, hY_re, hexp_Tim, fun hA_ioo ↦ ?_⟩
  have hsinA_pos : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA_ioo.1
    (hA_ioo.2.trans (by linarith [Real.pi_pos]))
  have hTim : T.im ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_div] at hsinA; linarith
  have hY_exp := hexp_Tim hTim; have hI_pure := hI_pure_of hTim
  obtain ⟨hI_re, hI_nsq⟩ := Quaternion.isUnitPure_iff.mp hI_pure
  have hsin2A_pos : 0 < Real.sin (2 * A) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hA_ioo.1]) (by linarith [hA_ioo.2])
  have hYim : Y.im = Real.sin (2 * A) • I := by
    rw [hY_exp, exp_smul_of_isUnitPure hI_pure (2 * A)]; ext <;> simp [hI_re]
  have hInorm : ‖I‖ = 1 := by
    rw [normSq_eq_norm_mul_self, ← sq] at hI_nsq; nlinarith [norm_nonneg I]
  have hYim_norm : ‖Y.im‖ = Real.sin (2 * A) := by
    rw [hYim, norm_smul, hInorm, mul_one, Real.norm_eq_abs, abs_of_pos hsin2A_pos]
  refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hYim_norm; linarith, ?_⟩
  rw [show ‖Y.im‖⁻¹ • Y.im = I by
    rw [hYim_norm, hYim, smul_smul, inv_mul_cancel₀ hsin2A_pos.ne', one_smul], hY_exp]

/-- Complex-slice specialization: when all coordinates of `stdLift hn pᵢ` have `imJ = 0` and
`imK = 0`, the cyclic cross-ratio product satisfies the exponential Cartan-angle identity. -/
theorem cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_complexSlice (hn : 1 ≤ n)
    {p₁ p₂ p₃ p₄ : CSp n}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (hslice : ∀ q ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)), ∀ m : Fin (n + 1),
      (stdLift hn q m).imJ = 0 ∧ (stdLift hn q m).imK = 0) :
    let Y := cR hn p₁ p₂ p₃ p₄ * cR hn p₁ p₄ p₂ p₃ * cR hn p₁ p₃ p₄ p₂
    let T := hermTriple (stdLift hn p₂) (stdLift hn p₃) (stdLift hn p₄)
    let A := cartanAngle hn p₂ p₃ p₄
    Y = star T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹ ∧
    IsSimilar Y (T ^ 2 * ((‖T‖ ^ 2 : ℝ) : ℍ[ℝ])⁻¹) ∧
    Y.re = Real.cos (2 * A) ∧
    (T.im ≠ 0 → Y = NormedSpace.exp ((2 * A) • (‖T.im‖⁻¹ • T.im))) ∧
    (A ∈ Set.Ioo 0 (Real.pi / 2) →
      Y.im ≠ 0 ∧ Y = NormedSpace.exp ((2 * A) • (‖Y.im‖⁻¹ • Y.im))) := by
  have hmul : ∀ {x y : ℍ[ℝ]}, (x.imJ = 0 ∧ x.imK = 0) → (y.imJ = 0 ∧ y.imK = 0) →
      (star y * x).imJ = 0 ∧ (star y * x).imK = 0 := by
    rintro x y ⟨hxJ, hxK⟩ ⟨hyJ, hyK⟩; simp [hxJ, hxK, hyJ, hyK]
  have hadd : ∀ {x y : ℍ[ℝ]}, (x.imJ = 0 ∧ x.imK = 0) → (y.imJ = 0 ∧ y.imK = 0) →
      (x + y).imJ = 0 ∧ (x + y).imK = 0 := by
    rintro x y ⟨hxJ, hxK⟩ ⟨hyJ, hyK⟩; simp [hxJ, hxK, hyJ, hyK]
  have hJK : ∀ u ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)), ∀ v ∈ ({p₁, p₂, p₃, p₄} : Set (CSp n)),
      (hF (stdLift hn u) (stdLift hn v)).imJ = 0 ∧
      (hF (stdLift hn u) (stdLift hn v)).imK = 0 := by
    intro u hu v hv; rw [hermForm_eq_fin hn]
    refine hadd (hadd (hmul (hslice u hu (Fin.last n)) (hslice v hv 0)) ?_)
      (hmul (hslice u hu 0) (hslice v hv (Fin.last n)))
    exact Finset.sum_induction _ (fun q : ℍ[ℝ] ↦ q.imJ = 0 ∧ q.imK = 0)
      (fun _ _ ha hb ↦ hadd ha hb) ⟨rfl, rfl⟩
      fun k _ ↦ hmul (hslice u hu (midIdx k)) (hslice v hv (midIdx k))
  refine cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_comm hn h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
    fun u hu v hv x hx y hy ↦ ?_
  obtain ⟨h1J, h1K⟩ := hJK u hu v hv; obtain ⟨h2J, h2K⟩ := hJK x hx y hy
  change _ * _ = _ * _; ext <;> simp [h1J, h1K, h2J, h2K] <;> ring

/-- Non-commutative counterexample on `Boundary 2` where `cartanAngle(p₂, p₃, p₄) = 0` (`cos 0 = 1`)
yet `(𝕏(p₁,p₂,p₃,p₄) 𝕏(p₁,p₄,p₂,p₃) 𝕏(p₁,p₃,p₄,p₂)).re ≠ cos (2 * cartanAngle)`. -/
theorem exists_quadruple_re_cyclic_crossRatio_ne_cos_two_cartanAngle :
    ∃ p₁ p₂ p₃ p₄ : Boundary 2,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      (cR (by decide) (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
        cR (by decide) (cB p₁) (cB p₄) (cB p₂) (cB p₃) *
        cR (by decide) (cB p₁) (cB p₃) (cB p₄) (cB p₂)).re ≠
        Real.cos (2 * cartanAngle (by decide) (cB p₂) (cB p₃) (cB p₄)) := by
  have hn : 1 ≤ 2 := by decide
  obtain ⟨p₁, _, hs₁⟩ := mkBoundary_vec3 ⟨-1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ (by norm_num)
  let p₂ : Boundary 2 := originPoint hn; let p₃ : Boundary 2 := inftyPoint hn
  obtain ⟨p₄, _, hs₄⟩ := mkBoundary_vec3 ⟨-1 / 2, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (by norm_num)
  obtain ⟨h23, h21, h24, h31, h34, h14⟩ := boundary2_distinct_origin_infty hs₁ hs₄
    (by norm_num) (by norm_num) (by norm_num)
  have hs₂ : stdLift hn (cB p₂) = ![0, 0, 1] := (stdLift_origin hn).trans originLift_two
  have hs₃ : stdLift hn (cB p₃) = ![-1, 0, 0] := (stdLift_infty hn).trans inftyLift_two
  refine ⟨p₁, p₂, p₃, p₄, h21.symm, h31.symm, h14, h23, h24, h34, ?_⟩
  have hang : cartanAngle hn (cB p₂) (cB p₃) (cB p₄) = 0 := by
    rw [cartanAngle_def, liftCartanAngle_def, stdLift_origin hn, stdLift_infty hn,
      hermTriple_origin_infty_stdLift hn (cB_ne h34.symm), hs₄]
    simp only [Matrix.cons_val_zero, q_mk_real, star_coe, re_coe, norm_coe, Real.norm_eq_abs]
    norm_num
  rw [hang, mul_zero, Real.cos_zero]
  set Y := cR hn (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
    cR hn (cB p₁) (cB p₄) (cB p₂) (cB p₃) * cR hn (cB p₁) (cB p₃) (cB p₄) (cB p₂)
  have hY_norm : ‖Y‖ = 1 := norm_mul_crossRatio_fixed_one_eq_one hn (cB_ne h21.symm)
    (cB_ne h31.symm) (cB_ne h14) (cB_ne h23) (cB_ne h24) (cB_ne h34)
  let q₂₁ : ℍ[ℝ] := ⟨-1, -1, 0, 0⟩; let q₄₁ : ℍ[ℝ] := ⟨-3 / 2, -1, -1, -1⟩
  have hq₄₁_ne : q₄₁ ≠ 0 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; norm_num [q₄₁] at this
  have hq₂₁_ne : q₂₁ ≠ 0 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; norm_num [q₂₁] at this
  have hY_comm : Y = q₄₁⁻¹ * q₂₁ * q₄₁ * q₂₁⁻¹ := by
    dsimp only [Y]
    simp only [crossRatio_def, liftCrossRatio_def, hs₁, hs₂, hs₃, hs₄, hermForm_vec3]
    have hf21 : star (⟨-1, 1, 0, 0⟩ : ℍ[ℝ]) * 1 + star (⟨0, 0, 1, 1⟩ : ℍ[ℝ]) * 0 + star 1 * 0 =
        q₂₁ := by ext <;> simp [q₂₁]
    have hf41 : star (⟨-1, 1, 0, 0⟩ : ℍ[ℝ]) * 1 + star (⟨0, 0, 1, 1⟩ : ℍ[ℝ]) * ⟨1, 0, 0, 0⟩ +
        star 1 * ⟨-1 / 2, 0, 0, 0⟩ = q₄₁ := by ext <;> simp [q₄₁]; norm_num
    have hf42 : star (0 : ℍ[ℝ]) * 1 + star 0 * ⟨1, 0, 0, 0⟩ + star 1 * ⟨-1 / 2, 0, 0, 0⟩ =
        ⟨-1 / 2, 0, 0, 0⟩ := by ext <;> simp
    have hf24 : star (⟨-1 / 2, 0, 0, 0⟩ : ℍ[ℝ]) * 1 + star (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) * 0 +
        star 1 * 0 = ⟨-1 / 2, 0, 0, 0⟩ := by ext <;> simp
    rw [hf21, hf41, hf42, hf24, inv_mk_real (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    simp only [star_zero, star_one, star_neg, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one, inv_neg, inv_one, mul_neg, neg_neg]
    rw [mul_assoc (⟨-1 / 2, 0, 0, 0⟩ : ℍ[ℝ]) q₄₁⁻¹,
      ← mul_assoc q₄₁⁻¹ q₂₁ ⟨(-1 / 2 : ℝ)⁻¹, 0, 0, 0⟩, ← comm_mk_real _ (q₄₁⁻¹ * q₂₁),
      ← mul_assoc (⟨-1 / 2, 0, 0, 0⟩ : ℍ[ℝ]) ⟨(-1 / 2 : ℝ)⁻¹, 0, 0, 0⟩,
      show (⟨-1 / 2, 0, 0, 0⟩ : ℍ[ℝ]) * ⟨(-1 / 2 : ℝ)⁻¹, 0, 0, 0⟩ = 1 by ext <;> simp, one_mul]
    simp only [mul_assoc]
  intro hre1
  have hY_eq_one : Y = 1 := by
    have hnsq := q_norm_sq_coords Y; rw [hY_norm, hre1, one_pow] at hnsq
    ext
    · simpa using hre1
    · simp; nlinarith [sq_nonneg Y.imJ, sq_nonneg Y.imK]
    · simp; nlinarith [sq_nonneg Y.imI, sq_nonneg Y.imK]
    · simp; nlinarith [sq_nonneg Y.imI, sq_nonneg Y.imJ]
  rw [hY_comm] at hY_eq_one
  have hcomm_eq : q₂₁ * q₄₁ = q₄₁ * q₂₁ := by
    calc q₂₁ * q₄₁
        = (q₄₁ * q₄₁⁻¹) * q₂₁ * q₄₁ * (q₂₁⁻¹ * q₂₁) := by
          rw [mul_inv_cancel₀ hq₄₁_ne, inv_mul_cancel₀ hq₂₁_ne, one_mul, mul_one]
      _ = q₄₁ * (q₄₁⁻¹ * q₂₁ * q₄₁ * q₂₁⁻¹) * q₂₁ := by simp only [mul_assoc]
      _ = q₄₁ * q₂₁ := by rw [hY_eq_one, mul_one]
  have himJ := congrArg QuaternionAlgebra.imJ hcomm_eq
  simp only [q₂₁, q₄₁, imJ_mul] at himJ; norm_num at himJ

/-- Complex-slice counterexample on `Boundary 2` showing that when `0 < ‖Y.im‖ < 1`
(`‖Y.im‖ = 24 / 25`), `Y ≠ NormedSpace.exp ((2 * cartanAngle) • Y.im)` without normalizing `Y.im`.
-/
theorem exists_complexSlice_quadruple_cyclic_crossRatio_ne_exp_unnormalized :
    ∃ p₁ p₂ p₃ p₄ : Boundary 2,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      (∀ q ∈ ({cB p₁, cB p₂, cB p₃, cB p₄} : Set (CSp 2)), ∀ m : Fin 3,
        (stdLift (by decide) q m).imJ = 0 ∧ (stdLift (by decide) q m).imK = 0) ∧
      let Y := cR (by decide) (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
        cR (by decide) (cB p₁) (cB p₄) (cB p₂) (cB p₃) *
        cR (by decide) (cB p₁) (cB p₃) (cB p₄) (cB p₂)
      ‖Y.im‖ = 24 / 25 ∧
      Y ≠ NormedSpace.exp ((2 * cartanAngle (by decide) (cB p₂) (cB p₃) (cB p₄)) • Y.im) := by
  have hn : 1 ≤ 2 := by decide
  obtain ⟨p₁, _, hs₁⟩ := mkBoundary_vec3 ⟨-1 / 2, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (by norm_num)
  let p₂ : Boundary 2 := originPoint hn; let p₃ : Boundary 2 := inftyPoint hn
  obtain ⟨p₄, _, hs₄⟩ := mkBoundary_vec3 ⟨-2, 3 / 2, 0, 0⟩ ⟨2, 0, 0, 0⟩ (by norm_num)
  obtain ⟨h23, h21, h24, h31, h34, h14⟩ := boundary2_distinct_origin_infty hs₁ hs₄
    (by norm_num) (by norm_num) (by norm_num)
  have hs₂ : stdLift hn (cB p₂) = ![0, 0, 1] := (stdLift_origin hn).trans originLift_two
  have hs₃ : stdLift hn (cB p₃) = ![-1, 0, 0] := (stdLift_infty hn).trans inftyLift_two
  have hslice : ∀ q ∈ ({cB p₁, cB p₂, cB p₃, cB p₄} : Set (CSp 2)), ∀ m : Fin 3,
      (stdLift hn q m).imJ = 0 ∧ (stdLift hn q m).imK = 0 := by
    rintro q (rfl | rfl | rfl | rfl) m <;> fin_cases m <;> simp [hs₁, hs₂, hs₃, hs₄]
  obtain ⟨hY_eq, _, hY_re, _, _⟩ :=
    cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_complexSlice hn (cB_ne h21.symm)
      (cB_ne h31.symm) (cB_ne h14) (cB_ne h23) (cB_ne h24) (cB_ne h34) hslice
  set Y := cR hn (cB p₁) (cB p₂) (cB p₃) (cB p₄) *
    cR hn (cB p₁) (cB p₄) (cB p₂) (cB p₃) * cR hn (cB p₁) (cB p₃) (cB p₄) (cB p₂)
  set A := cartanAngle hn (cB p₂) (cB p₃) (cB p₄)
  have hT : hermTriple (stdLift hn (cB p₂)) (stdLift hn (cB p₃)) (stdLift hn (cB p₄)) =
      ⟨-2, -3 / 2, 0, 0⟩ := by
    rw [stdLift_origin hn, stdLift_infty hn,
      hermTriple_origin_infty_stdLift hn (cB_ne h34.symm), hs₄]; ext <;> simp; norm_num
  have hT_nsq : ‖(⟨-2, -3 / 2, 0, 0⟩ : ℍ[ℝ])‖ ^ 2 = 25 / 4 := by rw [q_norm_sq_coords]; norm_num
  have hinv25 : (((25 / 4 : ℝ) : ℍ[ℝ]))⁻¹ = ⟨4 / 25, 0, 0, 0⟩ := by
    rw [← q_mk_real, inv_mk_real (by norm_num)]; ext <;> simp
  have hY_val : Y = ⟨7 / 25, -24 / 25, 0, 0⟩ := by
    rw [hY_eq, hT, hT_nsq, hinv25]; ext <;> simp [sq] <;> norm_num
  have hYim : Y.im = (24 / 25 : ℝ) • (⟨0, -1, 0, 0⟩ : ℍ[ℝ]) := by
    rw [hY_val]; ext <;> simp; norm_num
  have hnegI_pure : Quaternion.IsUnitPure (⟨0, -1, 0, 0⟩ : ℍ[ℝ]) :=
    Quaternion.isUnitPure_iff.mpr ⟨rfl, by rw [normSq_def']; norm_num⟩
  have hnegI_norm : ‖(⟨0, -1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
    have hsq := q_norm_sq_coords (⟨0, -1, 0, 0⟩ : ℍ[ℝ]); norm_num at hsq
    rcases hsq with h | h; exacts [h, by linarith [norm_nonneg (⟨0, -1, 0, 0⟩ : ℍ[ℝ])]]
  have hYim_norm : ‖Y.im‖ = 24 / 25 := by
    rw [hYim, norm_smul, hnegI_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine ⟨p₁, p₂, p₃, p₄, h21.symm, h31.symm, h14, h23, h24, h34, hslice, hYim_norm, ?_⟩
  intro hEq
  have hre_eq := congrArg QuaternionAlgebra.re hEq
  rw [hY_re, hYim, smul_smul, exp_smul_of_isUnitPure hnegI_pure] at hre_eq
  simp only [re_add, re_coe, re_smul, smul_eq_mul, mul_zero, add_zero] at hre_eq
  have hA_mem := cartanAngle_mem_Icc hn (cB p₂) (cB p₃) (cB p₄)
  have h2A_pos : 0 < 2 * A := by
    by_contra hle; push Not at hle
    have hA0 : A = 0 := by linarith [hA_mem.1]
    rw [hA0, mul_zero, Real.cos_zero, hY_val] at hY_re; norm_num at hY_re
  have hcos_lt : Real.cos (2 * A) < Real.cos (2 * A * (24 / 25)) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith [hA_mem.2]⟩
      ⟨by linarith, by linarith [hA_mem.2]⟩ (by linarith)
  linarith

end Papers.arxiv_1505_01240
