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
public import PaperLib.Geometry.Hyperbolic.Quaternionic.Circles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.Perm.Basic
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Quaternion.UnitaryMatrix
/-!
# Quaternionic Cartan Angular Invariant, Cross-Ratios, and Projection Distance Identities

Invariants and distance formulas in Wensheng Cao, *Congruence classes of points in quaternionic
hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean axioms:
- `\label{prop-1.1}`–`\label{prop-1.2}`, `\label{angular}`: `hermTriple`, `cartanAngle`.
- `\label{Vcross}`, Prop. 3.1, `\label{cross1-2}`: `crossRatio`, `₁`–`₃`.
- `\label{d-geo}`, `\label{prop-angdist}`: `paperEta`,
  `boundaryLineProj`, distance/angle formulas (`\label{lem-dist}` prints $\mathrm{Re}(\eta(z,u,v))$
  with permuted arguments; `main.tex:510, 561, 737` use `etaLift uVec vVec zVec`).
-/
public section
open Matrix QuaternionicHyperbolic Quaternion Real
open scoped Quaternion
namespace Papers.arxiv_1505_01240
local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "cI" => coeInterior
local notation "oPt" => originPoint
local notation "oL" => originLift
local notation "iL" => inftyLift
local notation "bDist" => bergmanInfDist
local notation "qLineI" => quatLineInterior
local notation "CSp" => ClosedSpace
local notation "hF" => hermForm
local notation "hQ" => hermQuad
local notation "vSc" => vecScale
local notation "iLS" => isLift_stdLift
local notation "qLine" => quatLine
local notation "lPL" => lineProjLift
local notation "eL" => etaLift
private lemma q_norm_sq_coords (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
    := by rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [self_mul_star, normSq_eq_norm_mul_self, sq]
private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [star_mul_self, normSq_eq_norm_mul_self, sq]
private lemma q_re_coe_mul (r : ℝ) (q : ℍ[ℝ]) : ((r : ℍ[ℝ]) * q).re = r * q.re := by simp
private lemma q_coe_inv {r : ℝ} (hr : r ≠ 0) : ((r : ℍ[ℝ]))⁻¹ = ((r⁻¹ : ℝ) : ℍ[ℝ]) :=
  inv_eq_of_mul_eq_one_right (by rw [← coe_mul, mul_inv_cancel₀ hr]; rfl)
private lemma q_re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by simp only [re_mul]; ring
private lemma q_re_conj {p q : ℍ[ℝ]} (hq : q ≠ 0) : (q * p * q⁻¹).re = p.re := by
  rw [q_re_mul_comm (q * p) q⁻¹, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
private lemma q_re_star_conj (a x : ℍ[ℝ]) : (star a * x * a).re = ‖a‖ ^ 2 * x.re := by
  rw [q_re_mul_comm (star a * x) a, ← mul_assoc, q_self_mul_star, q_re_coe_mul]
private lemma q_abs_re_le_norm (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg q)]; exact sqrt_le_sqrt
    (by rw [q_norm_sq_coords]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
private lemma cosh_eq_two_cosh_half_sq (x : ℝ) : cosh x = 2 * cosh (x / 2) ^ 2 - 1 := by
  have h := cosh_two_mul (x / 2); rw [mul_div_cancel₀ x two_ne_zero] at h
  linear_combination h - cosh_sq_sub_sinh_sq (x / 2)
private lemma sinh_eq_two_sinh_half (x : ℝ) : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
  simpa [mul_div_cancel₀ x two_ne_zero] using sinh_two_mul (x / 2)
private lemma neg_re_div_norm_mem_Icc {q : ℍ[ℝ]} (hq : q.re ≤ 0) : -q.re / ‖q‖ ∈ Set.Icc (0 : ℝ) 1
    := by
  refine ⟨div_nonneg (by linarith) (norm_nonneg q), ?_⟩; rcases eq_or_ne ‖q‖ 0 with h0 | h0
  · rw [h0, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (norm_nonneg q) h0.symm)]
    exact (le_abs_self _).trans (by simpa [abs_neg] using q_abs_re_le_norm q)
variable {n : ℕ}
private lemma fin_zero_ne_last (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
private lemma fin_cases_zlm {P : Fin (n + 1) → Prop} (h0 : P 0) (hl : P (Fin.last n)) (hm : ∀ k :
    Fin (n - 1), P (midIdx k)) (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0; · exact hi0 ▸ h0
  by_cases hil : i = Fin.last n; · exact hil ▸ hl
  have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have hl' : i.1 ≠ n := fun h ↦ hil (Fin.ext (by simp [h]))
  exact (Fin.ext (by simp [val_midIdx]; omega) : i = midIdx ⟨i.1 - 1, by omega⟩) ▸ hm _
private lemma hermForm_inftyLift_right (hn : 1 ≤ n) (z : HVec[n]) : hF z (iL n) = -z (Fin.last n)
    :=
  by rw [hermForm_eq_fin hn, inftyLift_zero, Finset.sum_eq_zero fun k _ ↦ by
      simp [inftyLift_of_ne_zero (midIdx_ne_zero k)],
      inftyLift_of_ne_zero (fin_zero_ne_last hn).symm]; simp
private lemma hermForm_originLift_right (hn : 1 ≤ n) (z : HVec[n]) : hF z (oL n) = z 0 := by
  rw [hermForm_eq_fin hn, originLift_last, originLift_of_ne_last (fin_zero_ne_last hn),
    Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]]; simp
private lemma hermForm_baseLift_right (hn : 1 ≤ n) {z : HVec[n]} (hz : z (Fin.last n) = 1) : hF z
    (baseLift n) = z 0 - 1 := by
  rw [baseLift_def, hermForm_add_right, hermForm_inftyLift_right hn, hermForm_originLift_right hn,
    hz]; abel
private lemma stdLift_mid_le (hn : 1 ≤ n) {q : CSp n} (hq : q ≠ cB (inftyPoint hn)) : (∑ k : Fin (n
    - 1), ‖stdLift hn q (midIdx k)‖ ^ 2 ≤ -2 * (stdLift hn q 0).re) ∧ 0 ≤ -(stdLift hn q 0).re :=
    by
  have h := (iLS hn q).isNonPos.hermQuad_nonpos; rw [hermQuad_stdLift_eq hn hq] at h
  have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖stdLift hn q (midIdx k)‖
  exact ⟨by linarith, by linarith⟩
theorem exists_vecScale_or_hermForm_ne_zero (hn : 1 ≤ n) {z w : HVec[n]} (hz0 : z ≠ 0) (hw0 : w ≠
    0) (hz : (hF z z).re ≤ 0) (hw : (hF w w).re ≤ 0) : (∃ a : ℍ[ℝ], w = vSc z a) ∨ hF z w ≠ 0 :=
    (em _).imp_right (hermForm_ne_zero_of_isNonPos hn (isNonPos_iff.mpr ⟨hz0, hermQuad_def z ▸ hz⟩)
    (isNonPos_iff.mpr ⟨hw0, hermQuad_def w ▸ hw⟩))
theorem exists_vecScale_or_hermForm_ne_zero_of_isNonPos (hn : 1 ≤ n) {z w : HVec[n]} (hz : IsNonPos
    z) (hw : IsNonPos w) : (∃ a : ℍ[ℝ], w = vSc z a) ∨ hF z w ≠ 0 :=
    exists_vecScale_or_hermForm_ne_zero hn hz.ne_zero hw.ne_zero (hermQuad_def z ▸
    hz.hermQuad_nonpos) (hermQuad_def w ▸ hw.hermQuad_nonpos)
theorem hermForm_ne_zero_of_isLift_ne (hn : 1 ≤ n) {p q : CSp n} (hpq : p ≠ q) {z w : HVec[n]} (hz
    : IsLift p z) (hw : IsLift q w) : hF z w ≠ 0 := hermForm_ne_zero_of_ne hn hpq hz hw
/-- Quaternionic Hermitian triple product `⟨p₁, p₂, p₃⟩ = ⟨p₂, p₁⟩ ⟨p₃, p₂⟩ ⟨p₁, p₃⟩`. -/
def hermTriple (p₁ p₂ p₃ : HVec[n]) : ℍ[ℝ] := hF p₂ p₁ * hF p₃ p₂ * hF p₁ p₃
theorem hermTriple_def (p₁ p₂ p₃ : HVec[n]) : hermTriple p₁ p₂ p₃ = hF p₂ p₁ * hF p₃ p₂ * hF p₁ p₃
    := (rfl)
theorem hermTriple_vecScale (p₁ p₂ p₃ : HVec[n]) (a₁ a₂ a₃ : ℍ[ℝ]) : hermTriple (vSc p₁ a₁) (vSc p₂
    a₂) (vSc p₃ a₃) = (‖a₂ * a₃‖ ^ 2 : ℝ) • (star a₁ * hermTriple p₁ p₂ p₃ * a₁) := by
  have hsm (q : ℍ[ℝ]) : q * star q = (‖q‖ ^ 2 : ℝ) • (1 : ℍ[ℝ]) := by
    rw [q_self_mul_star, ← coe_mul_eq_smul, mul_one]
  simp only [hermTriple_def, hermForm_vecScale_left, hermForm_vecScale_right, mul_assoc]
  rw [← mul_assoc a₂, hsm a₂, ← mul_assoc a₃, hsm a₃]; simp only [smul_mul_assoc, mul_smul_comm,
    one_mul, smul_smul, mul_comm (‖a₃‖ ^ 2), ← mul_pow, ← norm_mul]
@[simp] theorem star_hermTriple (p₁ p₂ p₃ : HVec[n]) : star (hermTriple p₁ p₂ p₃) = hermTriple p₁
    p₃ p₂ := by simp only [hermTriple_def, star_mul, ← hermForm_conj_symm, mul_assoc]
theorem re_hermTriple_perm_cycle (p₁ p₂ p₃ : HVec[n]) : (hermTriple p₂ p₃ p₁).re = (hermTriple p₁
    p₂ p₃).re := by rw [hermTriple_def, hermTriple_def, mul_assoc (hF p₂ p₁), q_re_mul_comm]
theorem re_hermTriple_swap_two_three (p₁ p₂ p₃ : HVec[n]) : (hermTriple p₁ p₃ p₂).re = (hermTriple
    p₁ p₂ p₃).re := by rw [← star_hermTriple, re_star]
theorem re_hermTriple_swap_one_two (p₁ p₂ p₃ : HVec[n]) : (hermTriple p₂ p₁ p₃).re = (hermTriple p₁
    p₂ p₃).re := by rw [← re_hermTriple_perm_cycle, re_hermTriple_swap_two_three]
theorem norm_hermTriple_perm_cycle (p₁ p₂ p₃ : HVec[n]) : ‖hermTriple p₂ p₃ p₁‖ = ‖hermTriple p₁ p₂
    p₃‖ := by simp only [hermTriple_def, norm_mul]; ring
theorem norm_hermTriple_swap_two_three (p₁ p₂ p₃ : HVec[n]) : ‖hermTriple p₁ p₃ p₂‖ = ‖hermTriple
    p₁ p₂ p₃‖ := by rw [← star_hermTriple, norm_star]
theorem norm_hermTriple_swap_one_two (p₁ p₂ p₃ : HVec[n]) : ‖hermTriple p₂ p₁ p₃‖ = ‖hermTriple p₁
    p₂ p₃‖ := by rw [← norm_hermTriple_perm_cycle, norm_hermTriple_swap_two_three]
@[simp] theorem hermTriple_mulVec (g : Sp n) (p₁ p₂ p₃ : HVec[n]) : hermTriple (g.val *ᵥ p₁) (g.val
    *ᵥ p₂) (g.val *ᵥ p₃) = hermTriple p₁ p₂ p₃ := by simp only [hermTriple_def, hermForm_mulVec]
theorem hermTriple_ne_zero (hn : 1 ≤ n) {q₁ q₂ q₃ : CSp n} (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ :
    q₁ ≠ q₃) {p₁ p₂ p₃ : HVec[n]} (hp₁ : IsLift q₁ p₁) (hp₂ : IsLift q₂ p₂) (hp₃ : IsLift q₃ p₃) :
    hermTriple p₁ p₂ p₃ ≠ 0 := mul_ne_zero (mul_ne_zero (hermForm_ne_zero_of_ne hn h₁₂.symm hp₂
    hp₁) (hermForm_ne_zero_of_ne hn h₂₃.symm hp₃ hp₂)) (hermForm_ne_zero_of_ne hn h₁₃ hp₁ hp₃)
private lemma norm_mid_dot_le {s₂ s₃ : HVec[n]} (h₂ : ∑ k, ‖s₂ (midIdx k)‖ ^ 2 ≤ -2 * (s₂ 0).re)
    (h₃ : ∑ k, ‖s₃ (midIdx k)‖ ^ 2 ≤ -2 * (s₃ 0).re) : ‖∑ k, star (s₂ (midIdx k)) * s₃ (midIdx k)‖
    ≤ 2 * sqrt (-(s₂ 0).re) * sqrt (-(s₃ 0).re) := by
  refine ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
    rw [norm_mul, norm_star])).trans (((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul
    (sqrt_le_sqrt (by linarith : _ ≤ 2 * -(s₂ 0).re))
    (sqrt_le_sqrt (by linarith : _ ≤ 2 * -(s₃ 0).re)) (sqrt_nonneg _)
    (sqrt_nonneg _))).trans_eq ?_)
  rw [sqrt_mul zero_le_two, sqrt_mul zero_le_two]
  linear_combination sqrt (-(s₂ 0).re) * sqrt (-(s₃ 0).re) * mul_self_sqrt zero_le_two
private lemma re_hermTriple_infty_nonpos (hn : 1 ≤ n) (q₂ q₃ : CSp n) : (hermTriple (iL n) (stdLift
    hn q₂) (stdLift hn q₃)).re ≤ 0 := by
  have h0 := (isNull_inftyLift hn).hermQuad_eq_zero
  rcases eq_or_ne q₂ (cB (inftyPoint hn)) with rfl | hq₂
  · simp [stdLift_infty hn, hermTriple_def, hermForm_self_eq_coe, h0]
  rcases eq_or_ne q₃ (cB (inftyPoint hn)) with rfl | hq₃
  · simp [stdLift_infty hn, hermTriple_def, hermForm_self_eq_coe, h0]
  let s₂ := stdLift hn q₂; let s₃ := stdLift hn q₃
  have hs₂l : s₂ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq₂
  have hs₃l : s₃ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq₃
  have htrip : hermTriple (iL n) s₂ s₃ =
      star (s₂ 0) + (∑ k : Fin (n - 1), star (s₂ (midIdx k)) * s₃ (midIdx k)) + s₃ 0 := by
    rw [hermTriple_def, hermForm_inftyLift_right hn, show hF (iL n) s₃ = -1 by
      rw [hermForm_conj_symm, hermForm_inftyLift_right hn, hs₃l]; simp, hermForm_eq_fin hn,
      hs₂l, hs₃l]; simp
  obtain ⟨h₂, hu0⟩ := stdLift_mid_le hn hq₂; obtain ⟨h₃, hr0⟩ := stdLift_mid_le hn hq₃
  have hlam := (le_abs_self _).trans ((q_abs_re_le_norm _).trans (norm_mid_dot_le h₂ h₃))
  have hsq : 0 ≤ (sqrt (-(s₂ 0).re) - sqrt (-(s₃ 0).re)) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_sqrt hu0, sq_sqrt hr0] at hsq; change (hermTriple (iL n) s₂ s₃).re ≤ 0
  rw [htrip, re_add, re_add, re_star]; linarith
private lemma re_quat_cubic_base (u r : ℍ[ℝ]) : ((u - 1) * (r + star u) * (star r - 1)).re = -‖r -
    u‖ ^ 2 + ‖star r - 1‖ ^ 2 * u.re + ‖u - 1‖ ^ 2 * r.re := by simp [q_norm_sq_coords]; ring
private lemma re_hermTriple_basePoint_nonpos (hn : 1 ≤ n) (z₂ z₃ : Space n) : (hermTriple (baseLift
    n) (stdLift hn (cI z₂)) (stdLift hn (cI z₃))).re ≤ 0 := by
  let s₂ := stdLift hn (cI z₂); let s₃ := stdLift hn (cI z₃)
  let lam := ∑ k, star (s₂ (midIdx k)) * s₃ (midIdx k)
  have hs₂l : s₂ (Fin.last n) = 1 := stdLift_last_of_interior hn z₂
  have hs₃l : s₃ (Fin.last n) = 1 := stdLift_last_of_interior hn z₃
  have hf13 : hF (baseLift n) s₃ = star (s₃ 0) - 1 := by
    rw [hermForm_conj_symm, hermForm_baseLift_right hn hs₃l, star_sub, star_one]
  have hf32 : hF s₃ s₂ = s₃ 0 + star (s₂ 0) + lam := by
    rw [hermForm_eq_fin hn, hs₂l, hs₃l]; simp only [star_one, mul_one, one_mul]; abel
  obtain ⟨h₂, hu0⟩ := stdLift_mid_le hn (coeInterior_ne_coeBoundary z₂ _)
  obtain ⟨h₃, hr0⟩ := stdLift_mid_le hn (coeInterior_ne_coeBoundary z₃ _)
  have hlam_re : ((s₂ 0 - 1) * lam * (star (s₃ 0) - 1)).re ≤
      2 * sqrt (-(s₂ 0).re) * sqrt (-(s₃ 0).re) * (‖star (s₃ 0) - 1‖ * ‖s₂ 0 - 1‖) :=
    (le_abs_self _).trans ((q_abs_re_le_norm _).trans (by
      rw [norm_mul, norm_mul, show ‖s₂ 0 - 1‖ * ‖lam‖ * ‖star (s₃ 0) - 1‖ =
        ‖lam‖ * (‖star (s₃ 0) - 1‖ * ‖s₂ 0 - 1‖) by ring]
      exact mul_le_mul_of_nonneg_right (norm_mid_dot_le h₂ h₃) (by positivity)))
  change (hermTriple (baseLift n) s₂ s₃).re ≤ 0
  rw [show hermTriple (baseLift n) s₂ s₃ = (s₂ 0 - 1) * (s₃ 0 + star (s₂ 0)) * (star (s₃ 0) - 1) +
      (s₂ 0 - 1) * lam * (star (s₃ 0) - 1) by
        rw [hermTriple_def, hermForm_baseLift_right hn hs₂l, hf32, hf13, mul_add, add_mul],
    re_add, re_quat_cubic_base]
  have hsq := sq_nonneg (‖star (s₃ 0) - 1‖ * sqrt (-(s₂ 0).re) - ‖s₂ 0 - 1‖ * sqrt (-(s₃ 0).re))
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt hu0, sq_sqrt hr0] at hsq
  linarith [sq_nonneg ‖s₃ 0 - s₂ 0‖]
private lemma re_hermTriple_le_zero_of_isLift {r₁ r₂ r₃ : CSp n} {u₁ v₁ u₂ v₂ u₃ v₃ : HVec[n]} (hu₁
    : IsLift r₁ u₁) (hv₁ : IsLift r₁ v₁) (hu₂ : IsLift r₂ u₂) (hv₂ : IsLift r₂ v₂) (hu₃ : IsLift r₃
    u₃) (hv₃ : IsLift r₃ v₃) (hle : (hermTriple u₁ u₂ u₃).re ≤ 0) : (hermTriple v₁ v₂ v₃).re ≤ 0 :=
    by
  obtain ⟨a₁, _, rfl⟩ := hu₁.eq_vecScale hv₁; obtain ⟨a₂, _, rfl⟩ := hu₂.eq_vecScale hv₂
  obtain ⟨a₃, _, rfl⟩ := hu₃.eq_vecScale hv₃
  rw [hermTriple_vecScale, re_smul, smul_eq_mul, q_re_star_conj]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle)
theorem re_hermTriple_nonpos (hn : 1 ≤ n) {q₁ q₂ q₃ : CSp n} {p₁ p₂ p₃ : HVec[n]} (hp₁ : IsLift q₁
    p₁) (hp₂ : IsLift q₂ p₂) (hp₃ : IsLift q₃ p₃) : (hermTriple p₁ p₂ p₃).re ≤ 0 := by
  have h_bdy (b₁ : Boundary n) (r₂ r₃ : CSp n) :
      (hermTriple (stdLift hn (cB b₁)) (stdLift hn r₂) (stdLift hn r₃)).re ≤ 0 := by
    obtain ⟨g₀, hg₀⟩ := exists_sp_smul_eq_boundary hn b₁; let g := siegelJSp n * g₀⁻¹
    have hg : g • cB b₁ = cB (inftyPoint hn) := by
      rw [← coeBoundary_smul, mul_smul, inv_smul_eq_iff.mpr hg₀.symm, siegelJSp_smul_origin hn]
    rw [← hermTriple_mulVec g]; exact re_hermTriple_le_zero_of_isLift (stdLift_infty hn ▸ iLS hn _)
      (hg ▸ (iLS hn _).smul g) (iLS hn _) ((iLS hn _).smul g) (iLS hn _) ((iLS hn _).smul g)
      (re_hermTriple_infty_nonpos hn (g • r₂) (g • r₃))
  refine re_hermTriple_le_zero_of_isLift (iLS hn _) hp₁ (iLS hn _) hp₂ (iLS hn _) hp₃ ?_
  rcases eq_coeInterior_or_coeBoundary q₁ with ⟨z₁, rfl⟩ | ⟨b₁, rfl⟩
  · rcases eq_coeInterior_or_coeBoundary q₂ with ⟨z₂, rfl⟩ | ⟨b₂, rfl⟩
    · rcases eq_coeInterior_or_coeBoundary q₃ with ⟨z₃, rfl⟩ | ⟨b₃, rfl⟩
      · obtain ⟨g, hg⟩ := exists_sp_smul_eq_space hn z₁; rw [← hermTriple_mulVec g]
        exact re_hermTriple_le_zero_of_isLift (stdLift_base hn ▸ iLS hn _)
          (hg ▸ coeInterior_smul g z₁ ▸ (iLS hn _).smul g) (iLS hn _)
          (coeInterior_smul g z₂ ▸ (iLS hn _).smul g) (iLS hn _)
          (coeInterior_smul g z₃ ▸ (iLS hn _).smul g)
          (re_hermTriple_basePoint_nonpos hn (g • z₂) (g • z₃))
      · rw [← re_hermTriple_perm_cycle, ← re_hermTriple_perm_cycle]; exact h_bdy b₃ _ _
    · rw [← re_hermTriple_swap_one_two]; exact h_bdy b₂ _ _
  · exact h_bdy b₁ _ _
theorem hermTriple_origin_infty_stdLift (hn : 1 ≤ n) {r : CSp n} (hr : r ≠ cB (inftyPoint hn)) :
    hermTriple (oL n) (iL n) (stdLift hn r) = star (stdLift hn r 0) := by
  rw [hermTriple_def, hermForm_inftyLift_originLift hn, hermForm_inftyLift_right hn,
    stdLift_last_eq_one_of_ne_infty hn hr, hermForm_conj_symm (stdLift hn r) (oL n),
    hermForm_originLift_right hn, neg_one_mul, neg_neg, one_mul]
/-- Quaternionic Cartan angular invariant on homogeneous vectors. -/
noncomputable def liftCartanAngle (p₁ p₂ p₃ : HVec[n]) : ℝ := arccos (-(hermTriple p₁ p₂ p₃).re /
    ‖hermTriple p₁ p₂ p₃‖)
local notation "lCA" => liftCartanAngle
theorem liftCartanAngle_def (p₁ p₂ p₃ : HVec[n]) : lCA p₁ p₂ p₃ = arccos (-(hermTriple p₁ p₂ p₃).re
    / ‖hermTriple p₁ p₂ p₃‖) := (rfl)
/-- Quaternionic Cartan angular invariant on `ClosedSpace n`. -/
noncomputable def cartanAngle (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : ℝ := lCA (stdLift hn p₁) (stdLift
    hn p₂) (stdLift hn p₃)
theorem cartanAngle_def (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn p₁ p₂ p₃ = lCA (stdLift hn
    p₁) (stdLift hn p₂) (stdLift hn p₃) := (rfl)
theorem liftCartanAngle_vecScale (p₁ p₂ p₃ : HVec[n]) {a₁ a₂ a₃ : ℍ[ℝ]} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠
    0) (ha₃ : a₃ ≠ 0) : lCA (vSc p₁ a₁) (vSc p₂ a₂) (vSc p₃ a₃) = lCA p₁ p₂ p₃ := by
  rw [liftCartanAngle_def, liftCartanAngle_def, hermTriple_vecScale, re_smul, smul_eq_mul,
    q_re_star_conj, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [norm_mul, norm_star]; congr 1
  rcases eq_or_ne ‖hermTriple p₁ p₂ p₃‖ 0 with h0 | h0; · simp [h0]
  field_simp [norm_ne_zero_iff.mpr ha₁, norm_ne_zero_iff.mpr ha₂, norm_ne_zero_iff.mpr ha₃]
theorem cartanAngle_eq_liftCartanAngle (hn : 1 ≤ n) {p₁ p₂ p₃ : CSp n} {u₁ u₂ u₃ : HVec[n]} (hp₁ :
    IsLift p₁ u₁) (hp₂ : IsLift p₂ u₂) (hp₃ : IsLift p₃ u₃) : cartanAngle hn p₁ p₂ p₃ = lCA u₁ u₂
    u₃ := by
  obtain ⟨a₁, ha₁, rfl⟩ := (iLS hn p₁).eq_vecScale hp₁
  obtain ⟨a₂, ha₂, rfl⟩ := (iLS hn p₂).eq_vecScale hp₂
  obtain ⟨a₃, ha₃, rfl⟩ := (iLS hn p₃).eq_vecScale hp₃
  exact (liftCartanAngle_vecScale _ _ _ ha₁ ha₂ ha₃).symm
theorem liftCartanAngle_swap_one_two (p₁ p₂ p₃ : HVec[n]) : lCA p₂ p₁ p₃ = lCA p₁ p₂ p₃ := by
  rw [liftCartanAngle_def, liftCartanAngle_def, re_hermTriple_swap_one_two,
    norm_hermTriple_swap_one_two]
theorem liftCartanAngle_swap_two_three (p₁ p₂ p₃ : HVec[n]) : lCA p₁ p₃ p₂ = lCA p₁ p₂ p₃ := by
  rw [liftCartanAngle_def, liftCartanAngle_def, re_hermTriple_swap_two_three,
    norm_hermTriple_swap_two_three]
theorem liftCartanAngle_cycle (p₁ p₂ p₃ : HVec[n]) : lCA p₂ p₃ p₁ = lCA p₁ p₂ p₃ := by
  rw [liftCartanAngle_def, liftCartanAngle_def, re_hermTriple_perm_cycle,
    norm_hermTriple_perm_cycle]
theorem liftCartanAngle_perm (p : Fin 3 → HVec[n]) (σ : Equiv.Perm (Fin 3)) : lCA (p (σ 0)) (p (σ
    1)) (p (σ 2)) = lCA (p 0) (p 1) (p 2) := by
  have ⟨h01, h02, h12⟩ : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2 :=
    ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
  generalize σ 0 = i at h01 h02 ⊢; generalize σ 1 = j at h01 h12 ⊢; generalize σ 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  exacts [rfl, liftCartanAngle_swap_two_three _ _ _, liftCartanAngle_swap_one_two _ _ _,
    liftCartanAngle_cycle _ _ _, (liftCartanAngle_cycle _ _ _).trans (liftCartanAngle_cycle _ _ _),
    (liftCartanAngle_swap_one_two _ _ _).trans (liftCartanAngle_cycle _ _ _)]
theorem cartanAngle_swap_one_two (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn p₂ p₁ p₃ =
    cartanAngle hn p₁ p₂ p₃ := liftCartanAngle_swap_one_two _ _ _
theorem cartanAngle_swap_two_three (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn p₁ p₃ p₂ =
    cartanAngle hn p₁ p₂ p₃ := liftCartanAngle_swap_two_three _ _ _
theorem cartanAngle_cycle (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn p₂ p₃ p₁ = cartanAngle
    hn p₁ p₂ p₃ := liftCartanAngle_cycle _ _ _
theorem cartanAngle_perm (hn : 1 ≤ n) (p : Fin 3 → CSp n) (σ : Equiv.Perm (Fin 3)) : cartanAngle hn
    (p (σ 0)) (p (σ 1)) (p (σ 2)) = cartanAngle hn (p 0) (p 1) (p 2) := liftCartanAngle_perm (fun i
    ↦ stdLift hn (p i)) σ
@[simp] theorem liftCartanAngle_mulVec (g : Sp n) (p₁ p₂ p₃ : HVec[n]) : lCA (g.val *ᵥ p₁) (g.val
    *ᵥ p₂) (g.val *ᵥ p₃) = lCA p₁ p₂ p₃ := by simp only [liftCartanAngle_def, hermTriple_mulVec]
@[simp] theorem cartanAngle_smul (hn : 1 ≤ n) (g : Sp n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn (g •
    p₁) (g • p₂) (g • p₃) = cartanAngle hn p₁ p₂ p₃ := by
  rw [cartanAngle_eq_liftCartanAngle hn ((iLS hn p₁).smul g) ((iLS hn p₂).smul g) ((iLS hn p₃).smul
    g), liftCartanAngle_mulVec, cartanAngle_def]
@[simp] theorem cartanAngle_smul_psp (hn : 1 ≤ n) (g : PSp n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn
    (g • p₁) (g • p₂) (g • p₃) = cartanAngle hn p₁ p₂ p₃ :=
  QuotientGroup.induction_on g fun _ ↦ by simp [quotient_mk_smul_closedSpace]
theorem cartanAngle_mem_Icc (hn : 1 ≤ n) (p₁ p₂ p₃ : CSp n) : cartanAngle hn p₁ p₂ p₃ ∈ Set.Icc 0
    (Real.pi / 2) := by
  have hx := neg_re_div_norm_mem_Icc (re_hermTriple_nonpos hn (iLS hn p₁) (iLS hn p₂) (iLS hn p₃))
  rw [cartanAngle_def, liftCartanAngle_def]; exact ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr hx.1⟩
theorem cos_cartanAngle (hn : 1 ≤ n) {p₁ p₂ p₃ : CSp n} {u₁ u₂ u₃ : HVec[n]} (hp₁ : IsLift p₁ u₁)
    (hp₂ : IsLift p₂ u₂) (hp₃ : IsLift p₃ u₃) : cos (cartanAngle hn p₁ p₂ p₃) = -(hermTriple u₁ u₂
    u₃).re / ‖hermTriple u₁ u₂ u₃‖ := by
  have hx := neg_re_div_norm_mem_Icc (re_hermTriple_nonpos hn hp₁ hp₂ hp₃)
  rw [cartanAngle_eq_liftCartanAngle hn hp₁ hp₂ hp₃, liftCartanAngle_def]
  exact cos_arccos (by linarith [hx.1]) hx.2
/-- Quaternionic cross-ratio `𝕏(p₁, p₂, p₃, p₄) = ⟨p₃, p₁⟩ ⟨p₃, p₂⟩⁻¹ ⟨p₄, p₂⟩ ⟨p₄, p₁⟩⁻¹`. -/
noncomputable def liftCrossRatio (p₁ p₂ p₃ p₄ : HVec[n]) : ℍ[ℝ] := hF p₃ p₁ * (hF p₃ p₂)⁻¹ * hF p₄
    p₂ * (hF p₄ p₁)⁻¹
theorem liftCrossRatio_def (p₁ p₂ p₃ p₄ : HVec[n]) : liftCrossRatio p₁ p₂ p₃ p₄ = hF p₃ p₁ * (hF p₃
    p₂)⁻¹ * hF p₄ p₂ * (hF p₄ p₁)⁻¹ := (rfl)
/-- Quaternionic cross-ratio on `ClosedSpace n` evaluated via standard lifts. -/
noncomputable def crossRatio (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : ℍ[ℝ] := liftCrossRatio (stdLift
    hn p₁) (stdLift hn p₂) (stdLift hn p₃) (stdLift hn p₄)
local notation "cR" => crossRatio
theorem crossRatio_def (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : cR hn p₁ p₂ p₃ p₄ = liftCrossRatio
    (stdLift hn p₁) (stdLift hn p₂) (stdLift hn p₃) (stdLift hn p₄) := (rfl)
theorem liftCrossRatio_vecScale (p₁ p₂ p₃ p₄ : HVec[n]) {a₁ a₂ a₃ a₄ : ℍ[ℝ]} (ha₁ : a₁ ≠ 0) (ha₂ :
    a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0) : liftCrossRatio (vSc p₁ a₁) (vSc p₂ a₂) (vSc p₃ a₃) (vSc
    p₄ a₄) = star a₁ * liftCrossRatio p₁ p₂ p₃ p₄ * (star a₁)⁻¹ := by
  have _ := ha₁; simp only [liftCrossRatio_def, hermForm_vecScale_left, hermForm_vecScale_right,
    _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ ha₃, mul_inv_cancel_left₀ ha₄,
    inv_mul_cancel_left₀ (star_ne_zero.mpr ha₂)]
@[simp] theorem liftCrossRatio_mulVec (g : Sp n) (p₁ p₂ p₃ p₄ : HVec[n]) : liftCrossRatio (g.val *ᵥ
    p₁) (g.val *ᵥ p₂) (g.val *ᵥ p₃) (g.val *ᵥ p₄) = liftCrossRatio p₁ p₂ p₃ p₄ := by
  simp only [liftCrossRatio_def, hermForm_mulVec]
theorem liftCrossRatio_ne_zero (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n} (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (h₁₄ : p₁ ≠ p₄) (h₂₄ : p₂ ≠ p₄) {u₁ u₂ u₃ u₄ : HVec[n]} (hp₁ : IsLift p₁ u₁) (hp₂ : IsLift p₂
    u₂) (hp₃ : IsLift p₃ u₃) (hp₄ : IsLift p₄ u₄) : liftCrossRatio u₁ u₂ u₃ u₄ ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hermForm_ne_zero_of_ne hn h₁₃.symm hp₃ hp₁) (inv_ne_zero
    (hermForm_ne_zero_of_ne hn h₂₃.symm hp₃ hp₂))) (hermForm_ne_zero_of_ne hn h₂₄.symm hp₄ hp₂))
    (inv_ne_zero (hermForm_ne_zero_of_ne hn h₁₄.symm hp₄ hp₁))
theorem crossRatio_ne_zero (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n} (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (h₁₄
    : p₁ ≠ p₄) (h₂₄ : p₂ ≠ p₄) : cR hn p₁ p₂ p₃ p₄ ≠ 0 := liftCrossRatio_ne_zero hn h₁₃ h₂₃ h₁₄ h₂₄
    (iLS hn p₁) (iLS hn p₂) (iLS hn p₃) (iLS hn p₄)
private lemma exists_conj_crossRatio (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n} {u₁ u₂ u₃ u₄ : HVec[n]}
    (hp₁ : IsLift p₁ u₁) (hp₂ : IsLift p₂ u₂) (hp₃ : IsLift p₃ u₃) (hp₄ : IsLift p₄ u₄) : ∃ q :
    ℍ[ℝ], q ≠ 0 ∧ liftCrossRatio u₁ u₂ u₃ u₄ = q * cR hn p₁ p₂ p₃ p₄ * q⁻¹ := by
  obtain ⟨a₁, ha₁, rfl⟩ := (iLS hn p₁).eq_vecScale hp₁
  obtain ⟨a₂, ha₂, rfl⟩ := (iLS hn p₂).eq_vecScale hp₂
  obtain ⟨a₃, ha₃, rfl⟩ := (iLS hn p₃).eq_vecScale hp₃
  obtain ⟨a₄, ha₄, rfl⟩ := (iLS hn p₄).eq_vecScale hp₄
  exact ⟨star a₁, star_ne_zero.mpr ha₁, liftCrossRatio_vecScale _ _ _ _ ha₁ ha₂ ha₃ ha₄⟩
theorem re_crossRatio_eq_liftCrossRatio (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n} {u₁ u₂ u₃ u₄ : HVec[n]}
    (hp₁ : IsLift p₁ u₁) (hp₂ : IsLift p₂ u₂) (hp₃ : IsLift p₃ u₃) (hp₄ : IsLift p₄ u₄) : (cR hn p₁
    p₂ p₃ p₄).re = (liftCrossRatio u₁ u₂ u₃ u₄).re := by
  obtain ⟨q, hq, heq⟩ := exists_conj_crossRatio hn hp₁ hp₂ hp₃ hp₄; rw [heq, q_re_conj hq]
@[simp] theorem re_crossRatio_smul (hn : 1 ≤ n) (h : Sp n) (p₁ p₂ p₃ p₄ : CSp n) : (cR hn (h • p₁)
    (h • p₂) (h • p₃) (h • p₄)).re = (cR hn p₁ p₂ p₃ p₄).re := by
  rw [re_crossRatio_eq_liftCrossRatio hn ((iLS hn p₁).smul h) ((iLS hn p₂).smul h) ((iLS hn
    p₃).smul h) ((iLS hn p₄).smul h), liftCrossRatio_mulVec, crossRatio_def]
@[simp] theorem re_crossRatio_smul_psp (hn : 1 ≤ n) (h : PSp n) (p₁ p₂ p₃ p₄ : CSp n) : (cR hn (h •
    p₁) (h • p₂) (h • p₃) (h • p₄)).re = (cR hn p₁ p₂ p₃ p₄).re :=
  QuotientGroup.induction_on h fun _ ↦ by simp [quotient_mk_smul_closedSpace]
theorem norm_crossRatio_eq_liftCrossRatio (hn : 1 ≤ n) {p₁ p₂ p₃ p₄ : CSp n} {u₁ u₂ u₃ u₄ :
    HVec[n]} (hp₁ : IsLift p₁ u₁) (hp₂ : IsLift p₂ u₂) (hp₃ : IsLift p₃ u₃) (hp₄ : IsLift p₄ u₄) :
    ‖cR hn p₁ p₂ p₃ p₄‖ = ‖liftCrossRatio u₁ u₂ u₃ u₄‖ := by
  obtain ⟨q, hq, heq⟩ := exists_conj_crossRatio hn hp₁ hp₂ hp₃ hp₄
  rw [heq, norm_mul, norm_mul, norm_inv, mul_comm ‖q‖, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr
    hq)]
@[simp] theorem norm_crossRatio_smul (hn : 1 ≤ n) (h : Sp n) (p₁ p₂ p₃ p₄ : CSp n) : ‖cR hn (h •
    p₁) (h • p₂) (h • p₃) (h • p₄)‖ = ‖cR hn p₁ p₂ p₃ p₄‖ := by
  rw [norm_crossRatio_eq_liftCrossRatio hn ((iLS hn p₁).smul h) ((iLS hn p₂).smul h) ((iLS hn
    p₃).smul h) ((iLS hn p₄).smul h), liftCrossRatio_mulVec, crossRatio_def]
@[simp] theorem norm_crossRatio_smul_psp (hn : 1 ≤ n) (h : PSp n) (p₁ p₂ p₃ p₄ : CSp n) : ‖cR hn (h
    • p₁) (h • p₂) (h • p₃) (h • p₄)‖ = ‖cR hn p₁ p₂ p₃ p₄‖ :=
  QuotientGroup.induction_on h fun _ ↦ by simp [quotient_mk_smul_closedSpace]
/-- First canonical cross-ratio `𝕏₁(p) = 𝕏(p₁, p₂, p₃, p₄)` on lifts. -/
noncomputable def liftCrossRatio₁ (p₁ p₂ p₃ p₄ : HVec[n]) : ℍ[ℝ] := liftCrossRatio p₁ p₂ p₃ p₄
theorem liftCrossRatio₁_def (p₁ p₂ p₃ p₄ : HVec[n]) : liftCrossRatio₁ p₁ p₂ p₃ p₄ = liftCrossRatio
    p₁ p₂ p₃ p₄ := (rfl)
/-- Second canonical cross-ratio `𝕏₂(p) = 𝕏(p₂, p₄, p₃, p₁)` on lifts. -/
noncomputable def liftCrossRatio₂ (p₁ p₂ p₃ p₄ : HVec[n]) : ℍ[ℝ] := liftCrossRatio p₂ p₄ p₃ p₁
theorem liftCrossRatio₂_def (p₁ p₂ p₃ p₄ : HVec[n]) : liftCrossRatio₂ p₁ p₂ p₃ p₄ = liftCrossRatio
    p₂ p₄ p₃ p₁ := (rfl)
/-- Third canonical cross-ratio `𝕏₃(p) = 𝕏(p₁, p₄, p₃, p₂)` on lifts. -/
noncomputable def liftCrossRatio₃ (p₁ p₂ p₃ p₄ : HVec[n]) : ℍ[ℝ] := liftCrossRatio p₁ p₄ p₃ p₂
theorem liftCrossRatio₃_def (p₁ p₂ p₃ p₄ : HVec[n]) : liftCrossRatio₃ p₁ p₂ p₃ p₄ = liftCrossRatio
    p₁ p₄ p₃ p₂ := (rfl)
/-- First canonical cross-ratio `𝕏₁(p) = 𝕏(p₁, p₂, p₃, p₄)` on `ClosedSpace n`. -/
noncomputable def crossRatio₁ (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : ℍ[ℝ] := cR hn p₁ p₂ p₃ p₄
theorem crossRatio₁_def (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : crossRatio₁ hn p₁ p₂ p₃ p₄ = cR hn p₁
    p₂ p₃ p₄ := (rfl)
/-- Second canonical cross-ratio `𝕏₂(p) = 𝕏(p₂, p₄, p₃, p₁)` on `ClosedSpace n`. -/
noncomputable def crossRatio₂ (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : ℍ[ℝ] := cR hn p₂ p₄ p₃ p₁
theorem crossRatio₂_def (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : crossRatio₂ hn p₁ p₂ p₃ p₄ = cR hn p₂
    p₄ p₃ p₁ := (rfl)
/-- Third canonical cross-ratio `𝕏₃(p) = 𝕏(p₁, p₄, p₃, p₂)` on `ClosedSpace n`. -/
noncomputable def crossRatio₃ (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : ℍ[ℝ] := cR hn p₁ p₄ p₃ p₂
theorem crossRatio₃_def (hn : 1 ≤ n) (p₁ p₂ p₃ p₄ : CSp n) : crossRatio₃ hn p₁ p₂ p₃ p₄ = cR hn p₁
    p₄ p₃ p₂ := (rfl)
/-- Standard-lift invariant `η(u, v, z)` for boundary points `u, v` and interior point `z`. -/
noncomputable def paperEta (hn : 1 ≤ n) (u v : Boundary n) (z : Space n) : ℍ[ℝ] := eL (stdLift hn
    (cB u)) (stdLift hn (cB v)) (stdLift hn (cI z))
theorem paperEta_def (hn : 1 ≤ n) (u v : Boundary n) (z : Space n) : paperEta hn u v z = eL
    (stdLift hn (cB u)) (stdLift hn (cB v)) (stdLift hn (cI z)) := (rfl)
theorem paperEta_eq_liftCrossRatio (hn : 1 ≤ n) (u v : Boundary n) (z : Space n) : paperEta hn u v
    z = liftCrossRatio (stdLift hn (cI z)) (stdLift hn (cB v)) (stdLift hn (cB u)) (stdLift hn (cI
    z)) := by rw [paperEta_def, etaLift_def, liftCrossRatio_def]
theorem paperEta_eq_crossRatio (hn : 1 ≤ n) (u v : Boundary n) (z : Space n) : paperEta hn u v z =
    cR hn (cI z) (cB v) (cB u) (cI z) := by rw [paperEta_eq_liftCrossRatio, crossRatio_def]
theorem cosh_half_bergmanInfDist_geodesicRange_sq_paperEta (hn : 1 ≤ n) {u v : Boundary n} (huv : u
    ≠ v) (z : Space n) : cosh (bDist hn (geodesicRange hn u v huv) z / 2) ^ 2 = ‖paperEta hn u v z‖
    + (paperEta hn u v z).re := cosh_half_bergmanInfDist_geodesicRange_sq hn huv (iLS hn _) (iLS hn
    _) (iLS hn _)
theorem cosh_half_bergmanInfDist_quatLineInterior_sq_paperEta (hn : 1 ≤ n) {u v : Boundary n} (huv
    : u ≠ v) (z : Space n) : cosh (bDist hn (qLineI (cB u) (cB v)) z / 2) ^ 2 = 2 * (paperEta hn u
    v z).re := cosh_half_bergmanInfDist_quatLineInterior_sq hn huv (iLS hn _) (iLS hn _) (iLS hn _)
private lemma etaLift_geodesicEndpoint_eq (hn : 1 ≤ n) {z : Space n} {u : Boundary n} {v : Space n}
    {z₁ u₁ v₁ : HVec[n]} (hz : IsLift (cI z) z₁) (hu : IsLift (cB u) u₁) (hv : IsLift (cI v) v₁) :
    ∃ w₀ : HVec[n], IsLift (cB (geodesicEndpoint hn u v)) w₀ ∧ eL u₁ w₀ z₁ = eL u₁ v₁ z₁ - (((1 /
    2) * (‖hF u₁ z₁‖ ^ 2 * hQ v₁ / (‖hF u₁ v₁‖ ^ 2 * hQ z₁)) : ℝ) : ℍ[ℝ]) := by
  have huw := ne_geodesicEndpoint hn u v
  obtain ⟨u₀, w₀, hu₀, hw₀, hnorm₀⟩ := exists_normalized_lifts_boundary hn huw
  obtain ⟨t, hvt⟩ := (mem_geodesicRange_iff hn huw hu₀ hw₀ hnorm₀).mp
    (mem_geodesicRange_geodesicEndpoint hn u v)
  have hv₀ : IsLift (cI v) (geodesicLift u₀ w₀ t) :=
    hvt ▸ isLift_geodesicOfLifts u₀ w₀ _ _ hnorm₀ t
  obtain ⟨a, ha, rfl⟩ := hu₀.eq_vecScale hu; obtain ⟨b, hb, rfl⟩ := hv₀.eq_vecScale hv
  refine ⟨w₀, hw₀, ?_⟩; set v₀ := geodesicLift u₀ w₀ t
  have hqz_ne : hQ z₁ ≠ 0 := (isNegative_iff.mp hz.isNegative_of_interior).ne
  have hsc (x : HVec[n]) {c : ℍ[ℝ]} (hc : c ≠ 0) : eL (vSc u₀ a) (vSc x c) z₁ =
      eL u₀ x z₁ := by simpa using etaLift_vecScale u₀ x z₁ ha hc one_ne_zero
  rw [← vecScale_one w₀, hsc w₀ one_ne_zero, hsc v₀ hb,
    show ‖hF (vSc u₀ a) z₁‖ ^ 2 * hQ (vSc v₀ b) / (‖hF (vSc u₀ a) (vSc v₀ b)‖ ^ 2 * hQ z₁) =
      ‖hF u₀ z₁‖ ^ 2 * hQ v₀ / (‖hF u₀ v₀‖ ^ 2 * hQ z₁) by
      simp only [hermForm_vecScale_left, hermForm_vecScale_right, hermQuad_vecScale, norm_mul,
        norm_star]; field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb, hqz_ne]]
  have hw₀_eq : w₀ = vSc v₀ (exp (t / 2)) - vSc u₀ (exp t) := funext fun i ↦ by
    simp only [v₀, Pi.sub_apply, vecScale_apply, geodesicLift_apply, add_mul, mul_assoc, ← coe_mul,
      ← exp_add]
    rw [show t / 2 + t / 2 = t by ring, show -t / 2 + t / 2 = 0 by ring, exp_zero,
      coe_one, mul_one, add_sub_cancel_left]
  have hf_uv : hF u₀ v₀ = -(exp (-t / 2) : ℍ[ℝ]) := by
    rw [show v₀ = _ from geodesicLift_def u₀ w₀ t, hermForm_add_right, hermForm_vecScale_right,
      hermForm_vecScale_right, hermForm_self_eq_coe, hu₀.isNull_of_boundary.hermQuad_eq_zero]
    simp [hnorm₀]
  have hexp_half : (exp (t / 2) : ℍ[ℝ]) = -(hF u₀ v₀)⁻¹ := by
    rw [hf_uv, inv_neg, neg_neg, q_coe_inv (exp_pos _).ne', ← exp_neg, neg_div, neg_neg]
  have hf_uv_nsq : ‖hF u₀ v₀‖ ^ 2 = exp (-t) := by
    rw [hf_uv, norm_neg, norm_coe, Real.norm_eq_abs, sq_abs, ← exp_nat_mul]; congr 1; ring
  have hf_zw : hF z₁ w₀ = -(hF u₀ v₀)⁻¹ * hF z₁ v₀ - (exp t : ℍ[ℝ]) * hF z₁ u₀ := by
    conv_lhs => rw [hw₀_eq]; rw [hermForm_sub_right, hermForm_vecScale_right,
      hermForm_vecScale_right, star_coe, star_coe, hexp_half]
  rw [etaLift_def, etaLift_def, hnorm₀, inv_neg, inv_one, mul_neg_one, hf_zw, mul_sub, sub_mul]
  congr 1; · simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  rw [hermForm_self_eq_coe, q_coe_inv hqz_ne, show -hF u₀ z₁ * ((exp t : ℍ[ℝ]) * hF z₁ u₀) =
      -((exp t : ℍ[ℝ]) * (hF u₀ z₁ * hF z₁ u₀)) by
        simp only [neg_mul, ← mul_assoc, (coe_commutes (exp t) (hF u₀ z₁)).symm],
    hermForm_conj_symm u₀ z₁, q_self_mul_star, neg_mul, ← coe_mul,
    ← coe_mul, hermQuad_geodesicLift hu₀.isNull_of_boundary hw₀.isNull_of_boundary
      hnorm₀ t, hf_uv_nsq, ← coe_neg]; congr 1
  have hmul1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  field_simp [hqz_ne, (exp_pos (-t)).ne']; linear_combination -‖hF u₀ z₁‖ ^ 2 * hmul1
theorem cosh_half_bergmanInfDist_quatLineInterior_boundary_interior_sq (hn : 1 ≤ n) {z : Space n}
    {u : Boundary n} {v : Space n} {z₁ u₁ v₁ : HVec[n]} (hz : IsLift (cI z) z₁) (hu : IsLift (cB u)
    u₁) (hv : IsLift (cI v) v₁) : cosh (bDist hn (qLineI (cB u) (cI v)) z / 2) ^ 2 = 2 * (eL u₁ v₁
    z₁).re - ‖hF u₁ z₁‖ ^ 2 * hQ v₁ / (‖hF u₁ v₁‖ ^ 2 * hQ z₁) := by
  obtain ⟨w₀, hw₀, heq⟩ := etaLift_geodesicEndpoint_eq hn hz hu hv
  rw [show qLineI (cB u) (cI v) = qLineI (cB u) (cB (geodesicEndpoint hn u v)) by
      rw [quatLineInterior_def, quatLineInterior_def, quatLine_geodesicEndpoint hn u v],
    cosh_half_bergmanInfDist_quatLineInterior_sq hn (ne_geodesicEndpoint hn u v) hu hw₀ hz, heq,
    re_sub, re_coe]; ring
theorem cosh_half_bergmanInfDist_geodesicEndpoint_sq (hn : 1 ≤ n) {z : Space n} {u : Boundary n} {v
    : Space n} {z₁ u₁ v₁ : HVec[n]} (hz : IsLift (cI z) z₁) (hu : IsLift (cB u) u₁) (hv : IsLift
    (cI v) v₁) : cosh (bDist hn (geodesicRange hn u (geodesicEndpoint hn u v) (ne_geodesicEndpoint
    hn u v)) z / 2) ^ 2 = ‖liftCrossRatio z₁ v₁ u₁ z₁ - (((1 / 2) * (‖hF u₁ z₁‖ ^ 2 * hQ v₁ / (‖hF
    u₁ v₁‖ ^ 2 * hQ z₁)) : ℝ) : ℍ[ℝ])‖ + (eL u₁ v₁ z₁).re - (1 / 2) * (‖hF u₁ z₁‖ ^ 2 * hQ v₁ /
    (‖hF u₁ v₁‖ ^ 2 * hQ z₁)) := by
  obtain ⟨w₀, hw₀, heq⟩ := etaLift_geodesicEndpoint_eq hn hz hu hv
  rw [cosh_half_bergmanInfDist_geodesicRange_sq hn (ne_geodesicEndpoint hn u v) hu hw₀ hz, heq,
    re_sub, re_coe, etaLift_def u₁ v₁ z₁, ← liftCrossRatio_def]; ring
theorem cosh_half_bergmanInfDist_quatLineInterior_origin_basePoint_sq (hn : 1 ≤ n) (r : Space n) :
    cosh (bDist hn (qLineI (cB (oPt hn)) (cI r)) (basePoint hn) / 2) ^ 2 = 1 + (∑ j : Fin (n - 1),
    ‖stdLift hn (cI r) (midIdx j)‖ ^ 2) / (2 * ‖stdLift hn (cI r) 0‖ ^ 2) := by
  set rVec := stdLift hn (cI r); have hr_lift : IsLift (cI r) rVec := iLS hn (cI r)
  rw [cosh_half_bergmanInfDist_quatLineInterior_boundary_interior_sq hn (stdLift_base hn ▸ iLS hn
    _) (stdLift_origin hn ▸ iLS hn _) hr_lift]
  have hr0_lt : (rVec 0).re < 0 := by
    have hq := hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary r _)
    linarith [isNegative_iff.mp hr_lift.isNegative_of_interior,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖rVec (midIdx j)‖]
  have hr0_ne : rVec 0 ≠ 0 := fun h ↦ hr0_lt.ne (by simp [h])
  have hr0_nsq_ne : ‖rVec 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0_ne)
  have hf_ob : hF (oL n) (baseLift n) = -1 := by
    rw [hermForm_baseLift_right hn (originLift_last n), originLift_of_ne_last (fin_zero_ne_last
      hn), zero_sub]
  have hf_or : hF (oL n) rVec = star (rVec 0) := by
    rw [hermForm_conj_symm, hermForm_originLift_right hn]
  have hf_br : hF (baseLift n) rVec = star (rVec 0) - 1 := by
    rw [hermForm_conj_symm, hermForm_baseLift_right hn (stdLift_last_of_interior hn r), star_sub,
      star_one]
  have hstar_inv : (star (rVec 0))⁻¹ = (((‖rVec 0‖ ^ 2)⁻¹ : ℝ) : ℍ[ℝ]) * rVec 0 :=
    inv_eq_of_mul_eq_one_right (by
      rw [← mul_assoc, ← coe_commutes, mul_assoc, q_star_mul_self, ← coe_mul, inv_mul_cancel₀
        hr0_nsq_ne, coe_one])
  have heta_re : (eL (oL n) rVec (baseLift n)).re = (1 - (rVec 0).re / ‖rVec 0‖ ^ 2) / 2 := by
    rw [etaLift_def, hf_ob, hf_or, hf_br, hermForm_self_eq_coe, hermQuad_baseLift hn,
      q_coe_inv (by norm_num), neg_one_mul, neg_mul, mul_sub, mul_one,
      inv_mul_cancel₀ (star_ne_zero.mpr hr0_ne), neg_sub, sub_mul, one_mul, hstar_inv,
      ← coe_commutes ((-2 : ℝ)⁻¹), ← mul_assoc, ← coe_mul, re_sub,
      re_coe, q_re_coe_mul]; field_simp [hr0_nsq_ne]; ring
  rw [heta_re, hf_ob, hf_or, norm_neg, norm_one, norm_star, hermQuad_baseLift hn, show hQ rVec = _
    from hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary r _)]
  field_simp [hr0_nsq_ne]; ring
private lemma mid_eq_zero_of_sum {v : HVec[n]} (h : ∑ k : Fin (n - 1), ‖v (midIdx k)‖ ^ 2 = 0) (k :
    Fin (n - 1)) : v (midIdx k) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h k (Finset.mem_univ k)))
private lemma castSucc_eq_midIdx {hn : 1 ≤ n} {i : Fin n} (hi : i ≠ ⟨0, hn⟩) : i.castSucc = midIdx
    ⟨i.1 - 1, by omega⟩ :=
  Fin.ext (by have := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h); simp [val_midIdx]; omega)
private lemma boundary_triple_norm (hn : 1 ≤ n) {p₁ p₂ p₃ : Boundary n} (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠
    p₃) (h₁₃ : p₁ ≠ p₃) : ∃ g : Sp n, g • p₁ = oPt hn ∧ g • p₂ = inftyPoint hn ∧ cB (g • p₃) ≠ cB
    (inftyPoint hn) ∧ stdLift hn (cB (g • p₃)) 0 ≠ 0 ∧ 2 * (stdLift hn (cB (g • p₃)) 0).re + ∑ k,
    ‖stdLift hn (cB (g • p₃)) (midIdx k)‖ ^ 2 = 0 ∧ cartanAngle hn (cB p₁) (cB p₂) (cB p₃) = arccos
    (-(stdLift hn (cB (g • p₃)) 0).re / ‖stdLift hn (cB (g • p₃)) 0‖) := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_sp_smul_eq_pair_boundary hn h₁₂; set q := g • p₃
  have hqo : q ≠ oPt hn := fun h ↦ h₁₃ (MulAction.injective g (hg₁.trans h.symm))
  have hqi : q ≠ inftyPoint hn := fun h ↦ h₂₃ (MulAction.injective g (hg₂.trans h.symm))
  have hqic : cB q ≠ cB (inftyPoint hn) := fun h ↦ hqi (coeBoundary_injective n h)
  have hquad := hermQuad_stdLift_eq hn hqic ▸ (iLS hn (cB q)).isNull_of_boundary.hermQuad_eq_zero
  have hr0 : stdLift hn (cB q) 0 ≠ 0 := fun hr0 ↦ hqo (coeBoundary_injective n
    (eq_of_siegelCoord_eq hn hqic (fun h ↦ inftyPoint_ne_originPoint hn
      (coeBoundary_injective n h.symm)) (funext fun i ↦ by
        have hq0 : ∑ k, ‖stdLift hn (cB q) (midIdx k)‖ ^ 2 = 0 := by simpa [hr0] using hquad
        rw [siegelCoord_apply, siegelCoord_apply, stdLift_origin hn, originLift_of_ne_last
          (Fin.castSucc_ne_last i)]
        by_cases hi0 : i = ⟨0, hn⟩; · exact hi0 ▸ hr0
        rw [castSucc_eq_midIdx hi0]; exact mid_eq_zero_of_sum hq0 _)))
  refine ⟨g, hg₁, hg₂, hqic, hr0, hquad, ?_⟩
  rw [← cartanAngle_smul hn g, ← coeBoundary_smul, ← coeBoundary_smul, ← coeBoundary_smul, hg₁,
    hg₂, cartanAngle_def, liftCartanAngle_def, stdLift_origin hn, stdLift_infty hn,
    hermTriple_origin_infty_stdLift hn hqic, re_star, norm_star]
theorem exists_isRCircle_mem_iff_cartanAngle_eq_zero (hn : 2 ≤ n) {p₁ p₂ p₃ : Boundary n} (h₁₂ : p₁
    ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃) : (∃ C : Set (Boundary n), IsRCircle C ∧ p₁ ∈ C ∧ p₂ ∈ C
    ∧ p₃ ∈ C) ↔ cartanAngle (by omega) (cB p₁) (cB p₂) (cB p₃) = 0 := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨C, hC, hp₁, hp₂, hp₃⟩
    obtain ⟨W, hW, rfl⟩ := (isRCircle_def C).mp hC
    obtain ⟨hreal, _⟩ := (isTotallyReal21Subspace_def W).mp hW
    obtain ⟨z₁, hz₁W, hz₁⟩ := hp₁; obtain ⟨z₂, hz₂W, hz₂⟩ := hp₂; obtain ⟨z₃, hz₃W, hz₃⟩ := hp₃
    let t : ℝ := (hF z₂ z₁).re * (hF z₃ z₂).re * (hF z₁ z₃).re
    have htrip_coe : hermTriple z₁ z₂ z₃ = (t : ℍ[ℝ]) := by
      rw [hermTriple_def, hreal z₂ hz₂W z₁ hz₁W, hreal z₃ hz₃W z₂ hz₂W, hreal z₁ hz₁W z₃ hz₃W]
      simp [t]
    have ht_ne : t ≠ 0 := fun h0 ↦ hermTriple_ne_zero hn1
      (fun h ↦ h₁₂ (coeBoundary_injective n h)) (fun h ↦ h₂₃ (coeBoundary_injective n h))
      (fun h ↦ h₁₃ (coeBoundary_injective n h)) hz₁ hz₂ hz₃ (by rw [htrip_coe, h0]; simp)
    have ht_neg : t < 0 := lt_of_le_of_ne
      (by simpa [htrip_coe] using re_hermTriple_nonpos hn1 hz₁ hz₂ hz₃) ht_ne
    rw [cartanAngle_eq_liftCartanAngle hn1 hz₁ hz₂ hz₃, liftCartanAngle_def, htrip_coe, re_coe,
      norm_coe, Real.norm_eq_abs, abs_of_neg ht_neg, div_self (neg_ne_zero.mpr ht_ne), arccos_one]
  · intro hang
    obtain ⟨g, hg₁, hg₂, hq₃_ic, hr0_ne, hquad, hang_eq⟩ := boundary_triple_norm hn1 h₁₂ h₂₃ h₁₃
    set q₃ := g • p₃; set rVec := stdLift hn1 (cB q₃)
    rw [hang, eq_comm, arccos_eq_zero] at hang_eq
    have hr0_re_eq : (rVec 0).re = -‖rVec 0‖ := by
      linarith [(le_div_iff₀ (norm_pos_iff.mpr hr0_ne)).mp hang_eq,
        (le_abs_self (-(rVec 0).re)).trans (by simpa [abs_neg] using q_abs_re_le_norm (rVec 0))]
    have hsq : (rVec 0).imI ^ 2 + (rVec 0).imJ ^ 2 + (rVec 0).imK ^ 2 = 0 := by
      linarith [q_norm_sq_coords (rVec 0),
        show ‖rVec 0‖ ^ 2 = (rVec 0).re ^ 2 by rw [hr0_re_eq]; ring]
    have hr0_coe : rVec 0 = ((rVec 0).re : ℍ[ℝ]) := QuaternionAlgebra.ext rfl
      (by simp; nlinarith) (by simp; nlinarith) (by simp; nlinarith)
    let wMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ rVec (midIdx k)
    let wLp : PiLp 2 (fun _ : Fin (n - 1) ↦ ℍ[ℝ]) := WithLp.toLp 2 wMid; let x : ℝ := ‖wLp‖
    have hx_sq : x ^ 2 = -2 * (rVec 0).re := by rw [PiLp.norm_sq_eq_of_L2]; linarith
    have hx_pos : 0 < x := (by nlinarith [norm_nonneg wLp, hr0_re_eq, norm_pos_iff.mpr hr0_ne])
    have hu_norm : ‖(x⁻¹ : ℝ) • wLp‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨U₀, hU₀⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq
      (⟨0, by omega⟩ : Fin (n - 1)) hu_norm
    let A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ]) := U₀⁻¹
    have hAw : A.1 *ᵥ wMid = Pi.single ⟨0, by omega⟩ (x : ℍ[ℝ]) := by
      have h1 := congrArg (fun v ↦ x • (A.1 *ᵥ WithLp.ofLp v)) hU₀
      rw [TauCeti.quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, show A.1
        * U₀.1 = 1 from congrArg Subtype.val (inv_mul_cancel U₀), Matrix.one_mulVec,
        WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀
        hx_pos.ne', one_smul] at h1
      rw [← h1]; funext k; simp [Pi.single_apply, ← coe_mul_eq_smul]
    let d := diagSp hn1 1 one_ne_zero A
    have hdq_mem : d • q₃ ∈ canonicalRCircle hn := by
      rw [mem_canonicalRCircle_iff hn]; right; refine ⟨x, ?_⟩
      rw [coeBoundary_smul, stdLift_diagSp_smul hn1 1 one_ne_zero A hq₃_ic, star_one, vecScale_one]
      change (d.val *ᵥ rVec) = _; refine funext (fin_cases_zlm ?_ ?_ fun k ↦ ?_)
      · rw [diagSp_mulVec_zero, one_mul, hr0_coe, show (rVec 0).re = -(x ^ 2 / 2) by linarith]
        simp [Pi.single_eq_of_ne (midIdx_ne_zero (⟨0, by omega⟩ : Fin (n - 1))).symm,
          fin_zero_ne_last hn1]
      · rw [diagSp_mulVec_last, show rVec (Fin.last n) = 1 from stdLift_last_eq_one_of_ne_infty hn1
          hq₃_ic]
        simp [(fin_zero_ne_last hn1).symm,
          Pi.single_eq_of_ne (midIdx_ne_last (⟨0, by omega⟩ : Fin (n - 1))).symm]
      · rw [diagSp_mulVec_midIdx]; change (A.1 *ᵥ wMid) k = _; rw [hAw]
        simp [midIdx_ne_zero k, originLift_of_ne_last (midIdx_ne_last k), Pi.single_apply,
          (midIdx_injective n).eq_iff]
    exact ⟨((d * g)⁻¹ • ·) '' canonicalRCircle hn, (isRCircle_canonicalRCircle hn).smul (d * g)⁻¹,
      ⟨oPt hn1, (mem_canonicalRCircle_iff hn).mpr (Or.inr ⟨0, by simp [stdLift_origin hn1]⟩), by
        simp only [d, _root_.mul_inv_rev, mul_smul, inv_smul_eq_iff, hg₁, diagSp_smul_origin]⟩,
      ⟨inftyPoint hn1, (mem_canonicalRCircle_iff hn).mpr (Or.inl rfl), by
        simp only [d, _root_.mul_inv_rev, mul_smul, inv_smul_eq_iff, hg₂, diagSp_smul_infty]⟩,
      ⟨d • q₃, hdq_mem, by dsimp only [q₃]; rw [← mul_smul d g p₃, inv_smul_smul]⟩⟩
theorem coeBoundary_mem_quatLine_iff_cartanAngle_eq_pi_div_two (hn : 1 ≤ n) {p₁ p₂ p₃ : Boundary n}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃) : cB p₃ ∈ qLine (cB p₁) (cB p₂) ↔ cartanAngle
    hn (cB p₁) (cB p₂) (cB p₃) = Real.pi / 2 := by
  obtain ⟨g, hg₁, hg₂, hq₃_ic, hr0_ne, hquad, hang_eq⟩ := boundary_triple_norm hn h₁₂ h₂₃ h₁₃
  set q₃ := g • p₃; set rVec := stdLift hn (cB q₃)
  have hlhs : cB p₃ ∈ qLine (cB p₁) (cB p₂) ↔ cB q₃ ∈ qLine (cB (oPt hn)) (cB (inftyPoint hn)) := by
    rw [← hg₁, ← hg₂, coeBoundary_smul, coeBoundary_smul, ← smul_quatLine]
    exact ⟨fun h ↦ ⟨cB p₃, h, (coeBoundary_smul g p₃).symm⟩,
      fun ⟨x, hx, hgx⟩ ↦ by rwa [← MulAction.injective g (hgx.trans (coeBoundary_smul g p₃))]⟩
  rw [hlhs, hang_eq, mem_quatLine_origin_infty_iff hn, arccos_eq_pi_div_two, div_eq_zero_iff,
    or_iff_left (norm_ne_zero_iff.mpr hr0_ne), neg_eq_zero]
  constructor
  · rintro (h | ⟨_, x, _, hsc⟩); · exact absurd h hq₃_ic
    have hmid0 (k : Fin (n - 1)) : rVec (midIdx k) = 0 := by
      have hk := congrFun hsc ⟨k.1 + 1, by omega⟩
      simpa [siegelCoord_apply, rVec, midIdx_def, Pi.single_eq_of_ne
        (fun h : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨0, hn⟩ ↦ by simpa using congrArg Fin.val h)]
        using hk
    linarith [show ∑ k, ‖rVec (midIdx k)‖ ^ 2 = 0 from
      Finset.sum_eq_zero fun k _ ↦ by simp [hmid0 k]]
  · intro hre0; refine Or.inr ⟨hq₃_ic, rVec 0, by linarith, funext fun i ↦ ?_⟩
    rw [siegelCoord_apply]; by_cases hi0 : i = ⟨0, hn⟩; · subst hi0; simp [rVec]
    rw [castSucc_eq_midIdx hi0, Pi.single_eq_of_ne hi0]; exact mid_eq_zero_of_sum (by linarith) _
theorem exists_quatLine_mem_iff_cartanAngle_eq_pi_div_two (hn : 1 ≤ n) {p₁ p₂ p₃ : Boundary n} (h₁₂
    : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃) : (∃ u v : CSp n, u ≠ v ∧ cB p₁ ∈ qLine u v ∧ cB p₂
    ∈ qLine u v ∧ cB p₃ ∈ qLine u v) ↔ cartanAngle hn (cB p₁) (cB p₂) (cB p₃) = Real.pi / 2 := by
  rw [← coeBoundary_mem_quatLine_iff_cartanAngle_eq_pi_div_two hn h₁₂ h₂₃ h₁₃]
  exact ⟨fun ⟨u, v, _, hp₁, hp₂, hp₃⟩ ↦ by
      rwa [quatLine_eq_of_mem hp₁ hp₂ (fun h ↦ h₁₂ (coeBoundary_injective n h))],
    fun hp₃ ↦ ⟨cB p₁, cB p₂, fun h ↦ h₁₂ (coeBoundary_injective n h),
      left_mem_quatLine _ _, right_mem_quatLine _ _, hp₃⟩⟩
theorem geodesicProj_comp_lineProj (hn : 1 ≤ n) {z w : Boundary n} (hzw : z ≠ w) (r : Space n) :
    geodesicProj hn z w hzw (lineProj hn z w hzw r) = geodesicProj hn z w hzw r :=
    geodesicProj_lineProj hn hzw r
private lemma tan_arccos_eq_sinh_infDist_single (hn : 1 ≤ n) {p : Space n} {r₀ : ℍ[ℝ]} (hp : IsLift
    (cI p) (Pi.single 0 r₀ + oL n)) : tan (arccos (-r₀.re / ‖r₀‖)) = sinh (bDist hn (geodesicRange
    hn (oPt hn) (inftyPoint hn) (inftyPoint_ne_originPoint hn).symm) p) := by
  have hoi := (inftyPoint_ne_originPoint hn).symm
  have hp_std : stdLift hn (cI p) = Pi.single 0 r₀ + oL n :=
    (eq_stdLift_of_isLift_of_last_eq_one hn hp (by simp [(fin_zero_ne_last hn).symm])).symm
  have hquad : hQ (stdLift hn (cI p)) = 2 * r₀.re := by
    rw [hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary p _), hp_std]
    simp [originLift_of_ne_last (fin_zero_ne_last hn), midIdx_ne_zero, originLift_of_ne_last
      (midIdx_ne_last _)]
  have hr₀ : r₀.re < 0 := by linarith [isNegative_iff.mp (iLS hn (cI p)).isNegative_of_interior]
  have hr₀_npos : 0 < ‖r₀‖ := norm_pos_iff.mpr fun h ↦ hr₀.ne (by simp [h])
  have hx := neg_re_div_norm_mem_Icc hr₀.le; set θ := arccos (-r₀.re / ‖r₀‖)
  have htan_nn : 0 ≤ tan θ := by rw [tan_arccos]; exact div_nonneg (sqrt_nonneg _) hx.1
  have htan_sq : tan θ ^ 2 = (‖r₀‖ ^ 2 - r₀.re ^ 2) / r₀.re ^ 2 := by
    rw [tan_arccos, div_pow, sq_sqrt (by nlinarith [hx.1, hx.2])]
    field_simp [hr₀_npos.ne', hr₀.ne]
  set d := bDist hn (geodesicRange hn (oPt hn) (inftyPoint hn) hoi) p
  have heta_p : eL (oL n) (iL n) (stdLift hn (cI p)) = (((2 * r₀.re)⁻¹ : ℝ) : ℍ[ℝ]) * star r₀ := by
    rw [etaLift_def, show hF (oL n) (stdLift hn (cI p)) = star r₀ by
        rw [hermForm_conj_symm, hermForm_originLift_right hn, hp_std]; simp [fin_zero_ne_last hn],
      hermForm_originLift_inftyLift hn, hermForm_inftyLift_right hn, stdLift_last_of_interior hn p,
      hermForm_self_eq_coe, hquad, q_coe_inv (by linarith), inv_neg, inv_one, mul_neg_one,
      mul_neg_one, neg_neg, coe_commutes]
  have hcosh_d : cosh d = -‖r₀‖ / r₀.re := by
    rw [cosh_eq_two_cosh_half_sq, cosh_half_bergmanInfDist_geodesicRange_sq hn hoi
      (stdLift_origin hn ▸ iLS hn _) (stdLift_infty hn ▸ iLS hn _) (iLS hn (cI p)), heta_p,
      norm_mul, norm_coe, Real.norm_eq_abs, abs_inv,
      abs_of_neg (by linarith : 2 * r₀.re < 0), norm_star, q_re_coe_mul, re_star]
    field_simp [hr₀.ne]; ring
  have hsinh_sq : sinh d ^ 2 = (‖r₀‖ ^ 2 - r₀.re ^ 2) / r₀.re ^ 2 := by
    have hc := cosh_sq_sub_sinh_sq d; rw [hcosh_d, div_pow, neg_sq] at hc
    linarith [show ‖r₀‖ ^ 2 / r₀.re ^ 2 - 1 = (‖r₀‖ ^ 2 - r₀.re ^ 2) / r₀.re ^ 2 by
      field_simp [hr₀.ne]]
  have hsinh_nn : 0 ≤ sinh d := sinh_nonneg_iff.mpr (bergmanInfDist_nonneg hn _ p)
  nlinarith [htan_sq, hsinh_sq, htan_nn, hsinh_nn, sq_nonneg (tan θ - sinh d)]
theorem tan_cartanAngle_eq_sinh_bergmanInfDist_lineProj (hn : 1 ≤ n) {z w : Boundary n} (hzw : z ≠
    w) (r : Space n) : tan (cartanAngle hn (cB z) (cB w) (cI r)) = sinh (bDist hn (geodesicRange hn
    z w hzw) (lineProj hn z w hzw r)) := by
  obtain ⟨g, hgz, hgw⟩ := exists_sp_smul_eq_pair_boundary hn hzw
  have hoi := (inftyPoint_ne_originPoint hn).symm
  rw [← cartanAngle_smul hn g, ← coeBoundary_smul, ← coeBoundary_smul, ← coeInterior_smul, hgz,
    hgw, cartanAngle_def, liftCartanAngle_def, stdLift_origin hn, stdLift_infty hn,
    hermTriple_origin_infty_stdLift hn (coeInterior_ne_coeBoundary (g • r) _), re_star, norm_star,
    ← bergmanInfDist_smul hn g, smul_geodesicRange hn g hzw, smul_lineProj hn g hzw r]
  convert tan_arccos_eq_sinh_infDist_single hn (stdLift_lineProj_origin_infty hn (g • r) ▸
    iLS hn (cI (lineProj hn (oPt hn) (inftyPoint hn) hoi (g • r)))) using 2
  congr 1 <;> simp [hgz, hgw]
theorem isNegative_lineProjLift_of_boundary_not_mem_quatLine (hn : 1 ≤ n) {z w r : Boundary n} {u₁
    v₁ r₁ : HVec[n]} (hu : IsLift (cB z) u₁) (hv : IsLift (cB w) v₁) (hnorm : hF u₁ v₁ = -1) (hr :
    IsLift (cB r) r₁) (hr_line : cB r ∉ qLine (cB z) (cB w)) : IsNegative (lPL u₁ v₁ r₁) := by
  have hzw : z ≠ w := fun h ↦ by
    obtain ⟨a, _, rfl⟩ := hu.eq_vecScale (h ▸ hv)
    exact absurd hnorm (by simp [hermForm_vecScale_right, hermForm_self_eq_coe,
      hu.isNull_of_boundary.hermQuad_eq_zero])
  have hquad : hQ (lPL u₁ v₁ r₁) = 2 * (hermTriple u₁ v₁ r₁).re := by
    rw [lineProjLift_def, sub_eq_add_neg, ← vecScale_neg_right, ← vecScale_neg_right, hermQuad_add,
      hermQuad_vecScale, hu.isNull_of_boundary.hermQuad_eq_zero, hermQuad_vecScale,
      hv.isNull_of_boundary.hermQuad_eq_zero, hermForm_vecScale_left, hermForm_vecScale_right,
      hnorm, hermTriple_def, show hF v₁ u₁ = -1 by
        rw [hermForm_conj_symm, hnorm, star_neg, star_one]]
    simp only [mul_zero, zero_add, add_zero, neg_neg, star_neg, ← hermForm_conj_symm, neg_mul,
      mul_neg, one_mul, mul_one, re_neg]; rw [q_re_mul_comm (hF r₁ v₁) (hF u₁ r₁)]
  exact isNegative_iff.mpr (hquad ▸ mul_neg_of_pos_of_neg zero_lt_two
    (lt_of_le_of_ne (re_hermTriple_nonpos hn hu hv hr) fun h0 ↦ hr_line
      ((coeBoundary_mem_quatLine_iff_cartanAngle_eq_pi_div_two hn hzw
        (fun h ↦ hr_line (h ▸ right_mem_quatLine _ _))
        (fun h ↦ hr_line (h ▸ left_mem_quatLine _ _))).mpr
        (by rw [cartanAngle_eq_liftCartanAngle hn hu hv hr, liftCartanAngle_def, h0]; simp))))
/-- Interior `ℍ`-line projection `Π_{zw}(r) : Space n` of a boundary point `r ∉ L_{zw}`. -/
noncomputable def boundaryLineProj (hn : 1 ≤ n) (z w : Boundary n) (hzw : z ≠ w) (r : Boundary n)
    (hr : cB r ∉ qLine (cB z) (cB w)) : Space n :=
  let h := exists_normalized_lifts_boundary hn hzw
  mkSpace (lPL h.choose h.choose_spec.choose (stdLift hn (cB r)))
    (isNegative_lineProjLift_of_boundary_not_mem_quatLine hn h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2 (iLS hn (cB r)) hr)
theorem boundaryLineProj_def (hn : 1 ≤ n) (z w : Boundary n) (hzw : z ≠ w) (r : Boundary n)
    (hr : cB r ∉ qLine (cB z) (cB w)) : boundaryLineProj hn z w hzw r hr =
      let h := exists_normalized_lifts_boundary hn hzw
      mkSpace (lPL h.choose h.choose_spec.choose (stdLift hn (cB r)))
        (isNegative_lineProjLift_of_boundary_not_mem_quatLine hn h.choose_spec.choose_spec.1
          h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2 (iLS hn (cB r)) hr) := (rfl)
theorem tan_cartanAngle_boundary_eq_sinh_bergmanInfDist (hn : 1 ≤ n) {z w r : Boundary n} (hzw : z
    ≠ w) (hr : cB r ∉ qLine (cB z) (cB w)) : tan (cartanAngle hn (cB z) (cB w) (cB r)) = sinh
    (bDist hn (geodesicRange hn z w hzw) (boundaryLineProj hn z w hzw r hr)) := by
  obtain ⟨g, hgz, hgw⟩ := exists_sp_smul_eq_pair_boundary hn hzw
  set h := exists_normalized_lifts_boundary hn hzw
  let u₀ := h.choose; let v₀ := h.choose_spec.choose
  obtain ⟨hu₀, hv₀, hnorm₀⟩ := h.choose_spec.choose_spec
  set p := g • boundaryLineProj hn z w hzw r hr; set q := g • r
  have hq_ic : cB q ≠ cB (inftyPoint hn) := fun hqi ↦ hr (by
    rw [MulAction.injective g (coeBoundary_injective n (hqi.trans (congrArg cB hgw.symm)))]
    exact right_mem_quatLine _ _)
  have hl1 : IsLift (cI p) (lPL (g.val *ᵥ u₀) (g.val *ᵥ v₀) (g.val *ᵥ stdLift hn (cB r))) := by
    have hl0 : IsLift (cI (boundaryLineProj hn z w hzw r hr)) (lPL u₀ v₀ (stdLift hn (cB r))) :=
      isLift_iff.mpr ⟨(isNegative_lineProjLift_of_boundary_not_mem_quatLine hn hu₀ hv₀ hnorm₀
        (iLS hn (cB r)) hr).ne_zero, by rw [boundaryLineProj_def, val_coeInterior, val_mkSpace]⟩
    simpa only [lineProjLift_def, Matrix.mulVec_sub, Matrix.mulVec_neg, mulVec_vecScale,
      hermForm_mulVec, ← coeInterior_smul] using hl0.smul g
  obtain ⟨lam, hlam, hu_eq, hv_eq⟩ := eq_vecScale_of_normalized_lifts_boundary
    (stdLift_origin hn ▸ iLS hn _) (stdLift_infty hn ▸ iLS hn _)
    (hermForm_originLift_inftyLift hn) (hgz ▸ coeBoundary_smul g z ▸ hu₀.smul g)
    (hgw ▸ coeBoundary_smul g w ▸ hv₀.smul g) (by rw [hermForm_mulVec, hnorm₀])
  obtain ⟨c, hc, hr_eq⟩ := (iLS hn (cB q)).eq_vecScale
    (coeBoundary_smul g r ▸ (iLS hn (cB r)).smul g)
  have hsc : lPL (vSc (oL n) lam) (vSc (iL n) (star lam)⁻¹) (vSc (stdLift hn (cB q)) c) =
      vSc (lPL (oL n) (iL n) (stdLift hn (cB q))) c := by
    simp only [lineProjLift_def, sub_eq_add_neg, vecScale_add_left, vecScale_neg_left,
      vecScale_mul, hermForm_vecScale_left, hermForm_vecScale_right, star_inv₀, star_star, ←
      mul_assoc]
    rw [mul_inv_cancel₀ hlam, inv_mul_cancel₀ (star_ne_zero.mpr hlam), one_mul, one_mul]
  rw [hu_eq, hv_eq, hr_eq, hsc] at hl1
  have hp_lift : IsLift (cI p) (Pi.single 0 (stdLift hn (cB q) 0) + oL n) := by
    have hp0 := hl1.vecScale (inv_ne_zero hc)
    rw [vecScale_mul, mul_inv_cancel₀ hc, vecScale_one, lineProjLift_def, hermForm_inftyLift_right
      hn, stdLift_last_eq_one_of_ne_infty hn hq_ic, hermForm_originLift_right hn] at hp0
    convert hp0 using 1; funext i; by_cases hi0 : i = 0
    · subst hi0; simp [originLift_of_ne_last (fin_zero_ne_last hn)]
    · simp [Pi.single_eq_of_ne hi0, inftyLift_of_ne_zero hi0]
  rw [← cartanAngle_smul hn g, ← coeBoundary_smul, ← coeBoundary_smul, ← coeBoundary_smul, hgz,
    hgw, cartanAngle_def, liftCartanAngle_def, stdLift_origin hn, stdLift_infty hn,
    hermTriple_origin_infty_stdLift hn hq_ic, re_star, norm_star, ← bergmanInfDist_smul hn g,
    smul_geodesicRange hn g hzw]
  convert tan_arccos_eq_sinh_infDist_single hn hp_lift using 2; congr 1; simp [hgz, hgw]
theorem cosh_half_bergmanInfDist_geodesicRange_eq_mul (hn : 1 ≤ n) {z w : Boundary n} (hzw : z ≠ w)
    (r : Space n) : cosh (bDist hn (geodesicRange hn z w hzw) r / 2) = cosh (bDist hn (qLineI (cB
    z) (cB w)) r / 2) * cosh (bDist hn (geodesicRange hn z w hzw) (lineProj hn z w hzw r) / 2) :=
    cosh_half_bergmanInfDist_geodesicRange hn hzw r
theorem tan_cartanAngle_eq_cosh_bergmanInfDist (hn : 1 ≤ n) {z w : Boundary n} (hzw : z ≠ w) (r :
    Space n) : tan (cartanAngle hn (cB z) (cB w) (cI r)) = 2 * sqrt 2 * cosh (bDist hn
    (geodesicRange hn z w hzw) r / 2) * sqrt (cosh (bDist hn (geodesicRange hn z w hzw) r) - cosh
    (bDist hn (qLineI (cB z) (cB w)) r)) / (1 + cosh (bDist hn (qLineI (cB z) (cB w)) r)) := by
  rw [tan_cartanAngle_eq_sinh_bergmanInfDist_lineProj hn hzw r]
  set dG := bDist hn (geodesicRange hn z w hzw) r; set dL := bDist hn (qLineI (cB z) (cB w)) r
  set dP := bDist hn (geodesicRange hn z w hzw) (lineProj hn z w hzw r)
  have hmul : cosh (dG / 2) = cosh (dL / 2) * cosh (dP / 2) :=
    cosh_half_bergmanInfDist_geodesicRange hn hzw r
  have hsP_nn : 0 ≤ sinh (dP / 2) :=
    sinh_nonneg_iff.mpr (div_nonneg (bergmanInfDist_nonneg hn _ _) zero_le_two)
  have hdiff : cosh dG - cosh dL = 2 * (cosh (dL / 2) * sinh (dP / 2)) ^ 2 := by
    rw [cosh_eq_two_cosh_half_sq dG, cosh_eq_two_cosh_half_sq dL, hmul]
    linear_combination 2 * cosh (dL / 2) ^ 2 * cosh_sq_sub_sinh_sq (dP / 2)
  rw [show 1 + cosh dL = 2 * cosh (dL / 2) ^ 2 by linarith [cosh_eq_two_cosh_half_sq dL], hdiff,
    sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg (cosh_pos _).le hsP_nn), hmul,
    sinh_eq_two_sinh_half dP]
  field_simp [(cosh_pos (dL / 2)).ne']; rw [sq_sqrt zero_le_two]; ring
end Papers.arxiv_1505_01240
