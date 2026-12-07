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
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
import TauCeti.Analysis.Quaternion.UnitaryMatrix
/-!
# Congruence Classes of Triples of Points in Quaternionic Hyperbolic Space

Characterizations of $\mathrm{Sp}(n,1)$-congruence classes of triples of pairwise distinct points in
$\overline{\mathbf{H}_{\mathbb{H}}^n}$ from Wensheng Cao, *Congruence classes of points in
quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean axioms.

## Source correspondence
- `\label{lem-map}`, `\label{condme}` (Lemma 4.1): `fixing_verticalGeodesic_iff`,
  `exists_stabilizer_origin_infty_smul_eq_iff`, `exists_fixing_verticalGeodesic_smul_eq_iff`.
- `\label{thm-triple}` (Theorem 1.1): `exists_sp_smul_triple_boundary_iff` (i),
  `exists_sp_smul_triple_two_boundary_one_interior_iff` (ii), `horosphericalRatio`,
  `exists_sp_smul_triple_one_boundary_two_interior_of_not_mem_iff`,
  `exists_sp_smul_triple_one_boundary_two_interior_iff`,
  `exists_triple_case_iii_distances_eq_not_congruent` (iii),
  `exists_sp_smul_triple_interior_iff` (iv), `exists_sp_smul_triple_closedSpace_iff`.
- Remarks 4.1–4.3 (`main.tex:721, 745-746, 782-785`):
  `exists_sp_smul_triple_two_boundary_one_interior_geodesicDist_iff`,
  `exists_two_boundary_closedSpace_cartanAngle_eq_not_congruent`,
  `exists_two_boundary_one_interior_cartanAngle_eq_not_congruent`,
  `exists_remark_4_2_counterexample`, `exists_sp_smul_triple_interior_lineDist_iff`,
  `exists_sp_smul_triple_interior_lineDist_swap_iff`.

## Formalization notes
1. **Theorem 1.1(iii) (`main.tex:153, 739-740`)**: When $p_3 \in L_{p_1 p_2}$ ($R' = 0$),
   `(\ref{cc2})` collapses to $0 = 0$ and the three distances do not distinguish opposite sides of
   $p_2$ along $\gamma_{p_1 p_2}$ (`exists_triple_case_iii_distances_eq_not_congruent`). Cao's
   three conditions hold off $L_{p_1 p_2}$
   (`exists_sp_smul_triple_one_boundary_two_interior_of_not_mem_iff`), and adjoining
   `horosphericalRatio` from Prop. 3.3 makes Case (iii) unconditional
   (`exists_sp_smul_triple_one_boundary_two_interior_iff`).
2. **Theorem 1.1 (`main.tex:147-155`)**: The four ordered product types assume boundary points
   precede interior points up to a simultaneous index permutation $\sigma \in S_3$.
3. **Case (iv) proof (`main.tex:771`)**: `(\ref{c4A3})` does not follow from
   `(\ref{c4A2})` alone, whereas `(\ref{c4A1})` and `(\ref{c4d})`–`(\ref{c4d2})` yield
   Theorem 1.1(iv) via $2 A_r + B_r^2 + C_r^2 = (e^t - 1)^2$.
4. **Remark 4.1 (`main.tex:721`)**: Cao's witness pairs $p_3 \in \mathbf{H}_{\mathbb{C}}^2$ with
   $q_3 \in \partial\mathbf{H}_{\mathbb{C}}^2$; we formalize both that pair and an interior pair.
-/
public section
open Filter Matrix QuaternionicHyperbolic Quaternion Real Topology
open scoped Quaternion
namespace Papers.arxiv_1505_01240
local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "cI" => coeInterior
local notation "oPt" => originPoint
local notation "iPt" => inftyPoint
local notation "bPt" => basePoint
local notation "oL" => originLift
local notation "iL" => inftyLift
local notation "bL" => baseLift
local notation "bDist" => bergmanInfDist
local notation "qLineI" => quatLineInterior
local notation "CSp" => ClosedSpace
local notation "hF" => hermForm
local notation "hQ" => hermQuad
local notation "vSc" => vecScale
local notation "iLS" => isLift_stdLift
variable {n : ℕ}
private lemma q_norm_sq_coords (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [self_mul_star, normSq_eq_norm_mul_self, sq]
private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [star_mul_self, normSq_eq_norm_mul_self, sq]
private lemma q_re_coe_mul (r : ℝ) (q : ℍ[ℝ]) : ((r : ℍ[ℝ]) * q).re = r * q.re := by simp
private lemma q_coe_inv {r : ℝ} (hr : r ≠ 0) : ((r : ℍ[ℝ]))⁻¹ = ((r⁻¹ : ℝ) : ℍ[ℝ]) :=
  inv_eq_of_mul_eq_one_right (by rw [← coe_mul, mul_inv_cancel₀ hr]; rfl)
private lemma q_re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by simp only [re_mul]; ring
private lemma q_norm_unitary (u : unitary ℍ[ℝ]) : ‖(u : ℍ[ℝ])‖ = 1 := by
  have h := (Quaternion.mem_unitary_iff_normSq_eq_one (u : ℍ[ℝ])).mp u.2
  rw [normSq_eq_norm_mul_self] at h; nlinarith [norm_nonneg (u : ℍ[ℝ])]
private lemma q_norm_sub_coe_sq (q : ℍ[ℝ]) (c : ℝ) :
    ‖q - (c : ℍ[ℝ])‖ ^ 2 = ‖q‖ ^ 2 - 2 * c * q.re + c ^ 2 := by
  rw [q_norm_sq_coords, q_norm_sq_coords]
  simp only [re_sub, re_coe, imI_sub, imI_coe, sub_zero, imJ_sub, imJ_coe, imK_sub, imK_coe]; ring
private lemma fin_zero_ne_last (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
private lemma fin_cases_zlm {P : Fin (n + 1) → Prop} (h0 : P 0) (hl : P (Fin.last n))
    (hm : ∀ k : Fin (n - 1), P (midIdx k)) (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0; · exact hi0 ▸ h0
  by_cases hil : i = Fin.last n; · exact hil ▸ hl
  have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have hl' : i.1 ≠ n := fun h ↦ hil (Fin.ext (by simp [h]))
  exact (Fin.ext (by simp [val_midIdx]; omega) : i = midIdx ⟨i.1 - 1, by omega⟩) ▸ hm _
private lemma siegelCoord_zero_eq (hn : 1 ≤ n) (p : CSp n) :
    siegelCoord hn p ⟨0, hn⟩ = stdLift hn p 0 := by rw [siegelCoord_apply]; rfl
private lemma siegelCoord_mid_eq (hn : 1 ≤ n) (p : CSp n) (j : Fin (n - 1)) :
    siegelCoord hn p ⟨j.1 + 1, by omega⟩ = stdLift hn p (midIdx j) := by
  rw [siegelCoord_apply, midIdx_def]; rfl
private lemma sum_siegelCoord_mid_sq (hn : 1 ≤ n) (p : CSp n) :
    (∑ j : Fin (n - 1), ‖siegelCoord hn p ⟨j.1 + 1, by omega⟩‖ ^ 2) =
      ∑ j : Fin (n - 1), ‖stdLift hn p (midIdx j)‖ ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by rw [siegelCoord_mid_eq]
private lemma hermForm_inftyLift_right (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (iL n) = -z (Fin.last n) := by
  rw [hermForm_eq_fin hn, inftyLift_zero, Finset.sum_eq_zero fun k _ ↦ by
      simp [inftyLift_of_ne_zero (midIdx_ne_zero k)],
      inftyLift_of_ne_zero (fin_zero_ne_last hn).symm]; simp
private lemma hermForm_originLift_right (hn : 1 ≤ n) (z : HVec[n]) : hF z (oL n) = z 0 := by
  rw [hermForm_eq_fin hn, originLift_last, originLift_of_ne_last (fin_zero_ne_last hn),
    Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]]; simp
private lemma verticalGeodesicLift_eq_vecScale_add (t : ℝ) :
    verticalGeodesicLift n t = vSc (iL n) (exp t : ℍ[ℝ]) + oL n := funext fun i ↦ by
  rw [verticalGeodesicLift_def, Pi.add_apply, Pi.add_apply, vecScale_apply, inftyLift_def]
  by_cases hi : i = 0; · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]
private lemma verticalGeodesic_zero (hn : 1 ≤ n) : verticalGeodesic hn 0 = bPt hn := by
  apply coeInterior_injective n
  have hL : verticalGeodesicLift n 0 = bL n := by
    rw [verticalGeodesicLift_eq_vecScale_add, exp_zero, coe_one, vecScale_one, baseLift_def]
  exact (isLift_verticalGeodesic hn 0).eq_point (hL ▸ stdLift_base hn ▸ iLS hn _)
private lemma star_dotProduct_self_eq_coe_sum {m : ℕ} (v : Fin m → ℍ[ℝ]) :
    star v ⬝ᵥ v = ((∑ j : Fin m, ‖v j‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [TauCeti.star_dotProduct_self_quaternion]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [normSq_eq_norm_mul_self, sq]
private lemma star_mulVec_dotProduct_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])) (x y : Fin m → ℍ[ℝ]) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, hA.1, Matrix.vecMul_one]
private lemma cosh_half_sq_inj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : cosh (a / 2) ^ 2 = cosh (b / 2) ^ 2) : a = b := by
  have hc : cosh (a / 2) = cosh (b / 2) := by nlinarith [cosh_pos (a / 2), cosh_pos (b / 2)]
  linarith [Real.cosh_injOn (div_nonneg ha zero_le_two) (div_nonneg hb zero_le_two) hc]
private lemma exists_diagSp_norm_smul_eq_iff (hn : 1 ≤ n) {z w : CSp n}
    (hz : z ≠ cB (iPt hn)) (hw : w ≠ cB (iPt hn)) {κ : ℝ} (hκ : 0 < κ) :
    (∃ (μ : ℍ[ℝ]) (hμ : μ ≠ 0) (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])),
      ‖μ‖ = κ ∧ diagSp hn μ hμ A • z = w) ↔
    (siegelCoord hn w ⟨0, hn⟩).re = κ ^ 2 * (siegelCoord hn z ⟨0, hn⟩).re ∧
      ‖siegelCoord hn w ⟨0, hn⟩‖ = κ ^ 2 * ‖siegelCoord hn z ⟨0, hn⟩‖ ∧
      (∑ j : Fin (n - 1), ‖siegelCoord hn w ⟨j.1 + 1, by omega⟩‖ ^ 2) =
        κ ^ 2 * (∑ j : Fin (n - 1), ‖siegelCoord hn z ⟨j.1 + 1, by omega⟩‖ ^ 2) := by
  rw [siegelCoord_zero_eq, siegelCoord_zero_eq, sum_siegelCoord_mid_sq, sum_siegelCoord_mid_sq]
  constructor
  · rintro ⟨μ, hμ, A, hnorm, rfl⟩
    have hL := stdLift_diagSp_smul hn μ hμ A hz
    have h0 : stdLift hn (diagSp hn μ hμ A • z) 0 = μ * stdLift hn z 0 * star μ := by
      rw [hL, vecScale_apply, diagSp_mulVec_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, q_re_mul_comm (μ * stdLift hn z 0) (star μ), ← mul_assoc, q_star_mul_self, hnorm,
        q_re_coe_mul]
    · rw [h0, norm_mul, norm_mul, _root_.norm_star, hnorm]; ring
    · have hmid : ∀ j : Fin (n - 1), ‖stdLift hn (diagSp hn μ hμ A • z) (midIdx j)‖ ^ 2 =
          κ ^ 2 * ‖(A.1 *ᵥ fun k ↦ stdLift hn z (midIdx k)) j‖ ^ 2 := fun j ↦ by
        rw [hL, vecScale_apply, diagSp_mulVec_midIdx, norm_mul, _root_.norm_star, hnorm]; ring
      simp_rw [hmid, ← Finset.mul_sum]; congr 1
      have hdot := star_mulVec_dotProduct_mulVec A.2 (fun k ↦ stdLift hn z (midIdx k))
        (fun k ↦ stdLift hn z (midIdx k))
      rw [star_dotProduct_self_eq_coe_sum, star_dotProduct_self_eq_coe_sum] at hdot
      exact Quaternion.coe_inj.mp hdot
  · rintro ⟨hre, hnm, hmid⟩
    obtain ⟨u, hu⟩ := isSimilar_iff_exists_unitary.mp <| isSimilar_iff
      (a := ((κ ^ 2 : ℝ) : ℍ[ℝ]) * stdLift hn z 0) (b := stdLift hn w 0) |>.mpr
      ⟨by rw [q_re_coe_mul, hre], by
        rw [norm_mul, norm_coe, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hκ), hnm]⟩
    set μ : ℍ[ℝ] := (κ : ℍ[ℝ]) * (u : ℍ[ℝ])
    have hμ_norm : ‖μ‖ = κ := by
      rw [norm_mul, norm_coe, Real.norm_eq_abs, abs_of_pos hκ, q_norm_unitary u, mul_one]
    have hμ : μ ≠ 0 := norm_ne_zero_iff.mp (hμ_norm.symm ▸ hκ.ne')
    have h0 : μ * stdLift hn z 0 * star μ = stdLift hn w 0 := by
      refine (?_ : μ * stdLift hn z 0 * star μ =
        (u : ℍ[ℝ]) * (((κ ^ 2 : ℝ) : ℍ[ℝ]) * stdLift hn z 0) * star (u : ℍ[ℝ])).trans hu.symm
      dsimp only [μ]; ext <;> simp [sq] <;> ring
    set zMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ stdLift hn z (midIdx k)
    set wMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ stdLift hn w (midIdx k) * (star μ)⁻¹
    have hw_sum : star zMid ⬝ᵥ zMid = star wMid ⬝ᵥ wMid := by
      rw [star_dotProduct_self_eq_coe_sum, star_dotProduct_self_eq_coe_sum]; congr 1
      have hk : ∀ k : Fin (n - 1), ‖wMid k‖ ^ 2 = ‖stdLift hn w (midIdx k)‖ ^ 2 / κ ^ 2 :=
        fun k ↦ by
          dsimp only [wMid]; rw [norm_mul, norm_inv, _root_.norm_star, hμ_norm]
          field_simp [hκ.ne']
      simp_rw [hk, ← Finset.sum_div, hmid, mul_div_cancel_left₀ _ (pow_ne_zero 2 hκ.ne')]
      rfl
    obtain ⟨A, hA, hAz⟩ := exists_unitary_mulVec_eq hw_sum
    refine ⟨μ, hμ, ⟨A, hA⟩, hμ_norm, ?_⟩
    have hstd : stdLift hn (diagSp hn μ hμ ⟨A, hA⟩ • z) = stdLift hn w := by
      rw [stdLift_diagSp_smul hn μ hμ ⟨A, hA⟩ hz]
      refine funext (fin_cases_zlm (by rw [vecScale_apply, diagSp_mulVec_zero, h0]) ?_ ?_)
      · rw [vecScale_apply, diagSp_mulVec_last, stdLift_last_eq_one_of_ne_infty hn hz,
          stdLift_last_eq_one_of_ne_infty hn hw, mul_one, inv_mul_cancel₀ (star_ne_zero.mpr hμ)]
      · intro k; rw [vecScale_apply, diagSp_mulVec_midIdx]
        change (A *ᵥ zMid) k * star μ = _; rw [hAz]
        simp only [wMid, mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hμ), mul_one]
    exact (hstd ▸ iLS hn (diagSp hn μ hμ ⟨A, hA⟩ • z)).eq_point (iLS hn w)

/-- An isometry `h : Sp n` fixes `verticalGeodesic hn` pointwise iff it fixes `o`, `∞`, and
`basePoint`. -/
theorem fixing_verticalGeodesic_iff (hn : 1 ≤ n) (h : Sp n) :
    (∀ t : ℝ, h • verticalGeodesic hn t = verticalGeodesic hn t) ↔
      h • oPt hn = oPt hn ∧ h • iPt hn = iPt hn ∧ h • bPt hn = bPt hn := by
  constructor
  · intro hfix
    have hb : h • bPt hn = bPt hn := by rw [← verticalGeodesic_zero hn, hfix 0]
    have hcurve : ∀ t : ℝ, cI (verticalGeodesic hn t) =
        cI (geodesicOfLifts (iL n) (oL n) (isNull_inftyLift hn) (isNull_originLift hn)
          (hermForm_inftyLift_originLift hn) t) := fun t ↦ by rw [geodesicOfLifts_infty_origin hn t]
    have htop := (tendsto_geodesicOfLifts_atTop (iL n) (oL n) (stdLift_infty hn ▸ iLS hn _)
      (isNull_originLift hn) (hermForm_inftyLift_originLift hn)).congr fun t ↦ (hcurve t).symm
    have hbot := (tendsto_geodesicOfLifts_atBot (iL n) (oL n) (isNull_inftyLift hn)
      (stdLift_origin hn ▸ iLS hn _) (hermForm_inftyLift_originLift hn)).congr
      fun t ↦ (hcurve t).symm
    have hcont : Continuous (fun p : CSp n ↦ h • p) := continuous_const_smul h
    have htop' : Tendsto (fun t ↦ cI (verticalGeodesic hn t)) atTop (𝓝 (cB (h • iPt hn))) := by
      rw [coeBoundary_smul]; exact (hcont.continuousAt.tendsto.comp htop).congr fun t ↦ by
        simp [Function.comp_apply, ← coeInterior_smul, hfix t]
    have hbot' : Tendsto (fun t ↦ cI (verticalGeodesic hn t)) atBot (𝓝 (cB (h • oPt hn))) := by
      rw [coeBoundary_smul]; exact (hcont.continuousAt.tendsto.comp hbot).congr fun t ↦ by
        simp [Function.comp_apply, ← coeInterior_smul, hfix t]
    exact ⟨coeBoundary_injective n (tendsto_nhds_unique hbot' hbot),
      coeBoundary_injective n (tendsto_nhds_unique htop' htop), hb⟩
  · intro hstab t
    obtain ⟨μ, hμ1, A, rfl⟩ := (mem_stabilizer_origin_infty_base_iff hn h).mp hstab
    exact rotationSp_smul_verticalGeodesic hn μ hμ1 A t

/-- Siegel-coordinate criterion for `z, w : ClosedSpace n` (`≠ ∞`) to lie in the same orbit of the
origin–infinity stabilizer in `Sp n`. -/
theorem exists_stabilizer_origin_infty_smul_eq_iff (hn : 1 ≤ n) {z w : CSp n}
    (hz : z ≠ cB (iPt hn)) (hw : w ≠ cB (iPt hn)) :
    (∃ h : Sp n, h • oPt hn = oPt hn ∧ h • iPt hn = iPt hn ∧ h • z = w) ↔
      ∃ κ : ℝ, 0 < κ ∧
        (siegelCoord hn w ⟨0, hn⟩).re = κ ^ 2 * (siegelCoord hn z ⟨0, hn⟩).re ∧
        ‖siegelCoord hn w ⟨0, hn⟩‖ = κ ^ 2 * ‖siegelCoord hn z ⟨0, hn⟩‖ ∧
        (∑ j : Fin (n - 1), ‖siegelCoord hn w ⟨j.1 + 1, by omega⟩‖ ^ 2) =
          κ ^ 2 * (∑ j : Fin (n - 1), ‖siegelCoord hn z ⟨j.1 + 1, by omega⟩‖ ^ 2) := by
  refine ⟨fun ⟨h, ho, hi, hzw⟩ ↦ ?_, fun ⟨κ, hκ, hcond⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ, A, rfl⟩ := (mem_stabilizer_origin_infty_iff hn h).mp ⟨ho, hi⟩
    exact ⟨‖μ‖, norm_pos_iff.mpr hμ,
      (exists_diagSp_norm_smul_eq_iff hn hz hw (norm_pos_iff.mpr hμ)).mp ⟨μ, hμ, A, rfl, hzw⟩⟩
  · obtain ⟨μ, hμ, A, _, hzw⟩ := (exists_diagSp_norm_smul_eq_iff hn hz hw hκ).mpr hcond
    exact ⟨diagSp hn μ hμ A, diagSp_smul_origin hn μ hμ A, diagSp_smul_infty hn μ hμ A, hzw⟩

/-- Siegel-coordinate criterion for `z, w : ClosedSpace n` (`≠ ∞`) to lie in the same orbit of
pointwise stabilizers of `verticalGeodesic hn` in `Sp n`. -/
theorem exists_fixing_verticalGeodesic_smul_eq_iff (hn : 1 ≤ n) {z w : CSp n}
    (hz : z ≠ cB (iPt hn)) (hw : w ≠ cB (iPt hn)) :
    (∃ h : Sp n, (∀ t : ℝ, h • verticalGeodesic hn t = verticalGeodesic hn t) ∧ h • z = w) ↔
      (siegelCoord hn w ⟨0, hn⟩).re = (siegelCoord hn z ⟨0, hn⟩).re ∧
      ‖siegelCoord hn w ⟨0, hn⟩‖ = ‖siegelCoord hn z ⟨0, hn⟩‖ ∧
      (∑ j : Fin (n - 1), ‖siegelCoord hn w ⟨j.1 + 1, by omega⟩‖ ^ 2) =
        ∑ j : Fin (n - 1), ‖siegelCoord hn z ⟨j.1 + 1, by omega⟩‖ ^ 2 := by
  refine ⟨fun ⟨h, hfix, hzw⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · obtain ⟨μ, hμ1, A, rfl⟩ :=
      (mem_stabilizer_origin_infty_base_iff hn h).mp ((fixing_verticalGeodesic_iff hn h).mp hfix)
    rw [rotationSp_def] at hzw
    simpa using (exists_diagSp_norm_smul_eq_iff hn hz hw zero_lt_one).mp ⟨μ, _, A, hμ1, hzw⟩
  · obtain ⟨μ, hμ, A, hμ1, hzw⟩ :=
      (exists_diagSp_norm_smul_eq_iff hn hz hw zero_lt_one).mpr (by simpa using hcond)
    have hrot : diagSp hn μ hμ A = rotationSp hn μ hμ1 A := (rotationSp_def hn μ hμ1 A).symm
    exact ⟨rotationSp hn μ hμ1 A, rotationSp_smul_verticalGeodesic hn μ hμ1 A, hrot ▸ hzw⟩

private lemma exists_fixing_interior_smul (hn : 1 ≤ n) {r z : Space n}
    (hre : (stdLift hn (cI z) 0).re = (stdLift hn (cI r) 0).re)
    (hnm : ‖stdLift hn (cI z) 0‖ = ‖stdLift hn (cI r) 0‖)
    (hq : hQ (stdLift hn (cI z)) = hQ (stdLift hn (cI r))) :
    ∃ k : Sp n, (∀ t : ℝ, k • verticalGeodesic hn t = verticalGeodesic hn t) ∧ k • r = z := by
  have hri : cI r ≠ cB (iPt hn) := coeInterior_ne_coeBoundary r (iPt hn)
  have hzi : cI z ≠ cB (iPt hn) := coeInterior_ne_coeBoundary z (iPt hn)
  have hmid : (∑ j : Fin (n - 1), ‖stdLift hn (cI z) (midIdx j)‖ ^ 2) =
      ∑ j : Fin (n - 1), ‖stdLift hn (cI r) (midIdx j)‖ ^ 2 := by
    linarith [hermQuad_stdLift_eq hn hri, hermQuad_stdLift_eq hn hzi, hq, hre]
  obtain ⟨k, hfix, hkrz⟩ := (exists_fixing_verticalGeodesic_smul_eq_iff hn hri hzi).mpr
    ⟨by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hre],
      by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hnm],
      by rw [sum_siegelCoord_mid_sq, sum_siegelCoord_mid_sq, hmid]⟩
  exact ⟨k, hfix, coeInterior_injective n (by rw [coeInterior_smul, hkrz])⟩

/-- Lift-independent $\mathrm{Sp}(n,1)$-invariant horospherical cocycle ratio
`(‖⟨u, y⟩‖² ⟨x, x⟩) / (‖⟨u, x⟩‖² ⟨y, y⟩)` on `Boundary n × Space n × Space n`. -/
noncomputable def horosphericalRatio (hn : 1 ≤ n) (u : Boundary n) (x y : Space n) : ℝ :=
  (‖hF (stdLift hn (cB u)) (stdLift hn (cI y))‖ ^ 2 * hQ (stdLift hn (cI x))) /
    (‖hF (stdLift hn (cB u)) (stdLift hn (cI x))‖ ^ 2 * hQ (stdLift hn (cI y)))

theorem horosphericalRatio_def (hn : 1 ≤ n) (u : Boundary n) (x y : Space n) :
    horosphericalRatio hn u x y =
      (‖hF (stdLift hn (cB u)) (stdLift hn (cI y))‖ ^ 2 * hQ (stdLift hn (cI x))) /
        (‖hF (stdLift hn (cB u)) (stdLift hn (cI x))‖ ^ 2 * hQ (stdLift hn (cI y))) := (rfl)

/-- `horosphericalRatio` is independent of the homogeneous lifts of `u`, `x`, and `y`. -/
theorem horosphericalRatio_eq_of_isLift (hn : 1 ≤ n) {u : Boundary n} {x y : Space n}
    {uVec xVec yVec : HVec[n]} (hu : IsLift (cB u) uVec) (hx : IsLift (cI x) xVec)
    (hy : IsLift (cI y) yVec) :
    horosphericalRatio hn u x y =
      (‖hF uVec yVec‖ ^ 2 * hQ xVec) / (‖hF uVec xVec‖ ^ 2 * hQ yVec) := by
  obtain ⟨a, ha, rfl⟩ := (iLS hn (cB u)).eq_vecScale hu
  obtain ⟨b, hb, rfl⟩ := (iLS hn (cI x)).eq_vecScale hx
  obtain ⟨c, hc, rfl⟩ := (iLS hn (cI y)).eq_vecScale hy
  have hux : ‖hF (stdLift hn (cB u)) (stdLift hn (cI x))‖ ≠ 0 := norm_ne_zero_iff.mpr
    (hermForm_ne_zero_of_ne hn (coeInterior_ne_coeBoundary x u).symm (iLS hn _) (iLS hn _))
  have hqy : hQ (stdLift hn (cI y)) ≠ 0 :=
    (isNegative_iff.mp (iLS hn (cI y)).isNegative_of_interior).ne
  rw [horosphericalRatio_def]
  simp only [hermForm_vecScale_left, hermForm_vecScale_right, hermQuad_vecScale, norm_mul,
    _root_.norm_star]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp [ha', hb', hc', hux, hqy]

/-- `horosphericalRatio` is invariant under the diagonal `Sp n` action. -/
@[simp] theorem horosphericalRatio_smul (hn : 1 ≤ n) (g : Sp n) (u : Boundary n) (x y : Space n) :
    horosphericalRatio hn (g • u) (g • x) (g • y) = horosphericalRatio hn u x y := by
  rw [horosphericalRatio_eq_of_isLift hn (coeBoundary_smul g u ▸ (iLS hn _).smul g)
    (coeInterior_smul g x ▸ (iLS hn _).smul g) (coeInterior_smul g y ▸ (iLS hn _).smul g),
    hermForm_mulVec, hermForm_mulVec, hermQuad_mulVec, hermQuad_mulVec, horosphericalRatio_def]

private lemma interior_stdLift_zero_props (hn : 1 ≤ n) (r : Space n) :
    hQ (stdLift hn (cI r)) < 0 ∧ (stdLift hn (cI r) 0).re < 0 ∧ 0 < ‖stdLift hn (cI r) 0‖ := by
  have hq : hQ (stdLift hn (cI r)) < 0 := isNegative_iff.mp (iLS hn (cI r)).isNegative_of_interior
  have hqe := hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary r (iPt hn))
  have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
    sq_nonneg ‖stdLift hn (cI r) (midIdx k)‖
  have hre : (stdLift hn (cI r) 0).re < 0 := by linarith
  exact ⟨hq, hre, norm_pos_iff.mpr fun h ↦ hre.ne (by simp [h])⟩
private lemma boundary_stdLift_zero_ne_zero (hn : 1 ≤ n) {r : Boundary n}
    (hro : r ≠ oPt hn) (hri : r ≠ iPt hn) : stdLift hn (cB r) 0 ≠ 0 := by
  intro h0; have hri' : cB r ≠ cB (iPt hn) := fun h ↦ hri (coeBoundary_injective n h)
  have hq : hQ (stdLift hn (cB r)) = 0 := (iLS hn (cB r)).isNull_of_boundary.hermQuad_eq_zero
  rw [hermQuad_stdLift_eq hn hri', h0, re_zero, mul_zero, zero_add] at hq
  have hmid : ∀ k : Fin (n - 1), stdLift hn (cB r) (midIdx k) = 0 := fun k ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg ‖stdLift hn (cB r) (midIdx j)‖).mp hq k (Finset.mem_univ k)))
  have heq : stdLift hn (cB r) = oL n := funext (fin_cases_zlm
    (by rw [h0, originLift_of_ne_last (fin_zero_ne_last hn)])
    (by rw [stdLift_last_eq_one_of_ne_infty hn hri', originLift_last])
    fun k ↦ by rw [hmid k, originLift_of_ne_last (midIdx_ne_last k)])
  exact hro (coeBoundary_injective n ((heq ▸ iLS hn (cB r)).eq_point
    (stdLift_origin hn ▸ iLS hn _)))
private lemma cos_cartanAngle_origin_infty (hn : 1 ≤ n) {r : CSp n} (hr : r ≠ cB (iPt hn)) :
    cos (cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) r) =
      -(stdLift hn r 0).re / ‖stdLift hn r 0‖ := by
  rw [cos_cartanAngle hn (stdLift_origin hn ▸ iLS hn _) (stdLift_infty hn ▸ iLS hn _) (iLS hn r),
    hermTriple_origin_infty_stdLift hn hr, re_star, _root_.norm_star]
private lemma re_paperEta_origin_infty (hn : 1 ≤ n) (r : Space n) :
    (paperEta hn (oPt hn) (iPt hn) r).re =
      (stdLift hn (cI r) 0).re / hQ (stdLift hn (cI r)) := by
  have hq : hQ (stdLift hn (cI r)) ≠ 0 := (interior_stdLift_zero_props hn r).1.ne
  have hor : hF (oL n) (stdLift hn (cI r)) = star (stdLift hn (cI r) 0) := by
    rw [hermForm_conj_symm, hermForm_originLift_right hn]
  have he : paperEta hn (oPt hn) (iPt hn) r =
      star (stdLift hn (cI r) 0) * (((hQ (stdLift hn (cI r)))⁻¹ : ℝ) : ℍ[ℝ]) := by
    rw [paperEta_def, stdLift_origin, stdLift_infty, etaLift_def, hermForm_originLift_inftyLift hn,
      hor, hermForm_inftyLift_right hn, stdLift_last_of_interior hn r, hermForm_self_eq_coe,
      q_coe_inv hq]; simp
  rw [he, ← coe_commutes, q_re_coe_mul, re_star]; ring
private lemma hermForm_originLift_baseLift (hn : 1 ≤ n) : hF (oL n) (bL n) = -1 := by
  rw [hermForm_conj_symm, baseLift_def, hermForm_add_left, hermForm_inftyLift_originLift hn,
    hermForm_self_eq_coe, (isNull_originLift hn).hermQuad_eq_zero]; simp
private lemma horosphericalRatio_origin_basePoint (hn : 1 ≤ n) (r : Space n) :
    horosphericalRatio hn (oPt hn) (bPt hn) r =
      -2 * ‖stdLift hn (cI r) 0‖ ^ 2 / hQ (stdLift hn (cI r)) := by
  have hor : hF (oL n) (stdLift hn (cI r)) = star (stdLift hn (cI r) 0) := by
    rw [hermForm_conj_symm, hermForm_originLift_right hn]
  rw [horosphericalRatio_eq_of_isLift hn (stdLift_origin hn ▸ iLS hn _)
    (stdLift_base hn ▸ iLS hn _) (iLS hn (cI r)), hermForm_originLift_baseLift hn, hor,
    hermQuad_baseLift hn, norm_neg, norm_one, _root_.norm_star]; ring
private lemma horosphericalRatio_origin_basePoint_verticalGeodesic (hn : 1 ≤ n) (t : ℝ) :
    horosphericalRatio hn (oPt hn) (bPt hn) (verticalGeodesic hn t) = exp t := by
  have hov : hF (oL n) (verticalGeodesicLift n t) = -(exp t : ℍ[ℝ]) := by
    rw [hermForm_conj_symm, verticalGeodesicLift_eq_vecScale_add, hermForm_add_left,
      hermForm_vecScale_left, hermForm_inftyLift_originLift hn, hermForm_self_eq_coe,
      (isNull_originLift hn).hermQuad_eq_zero]; simp
  rw [horosphericalRatio_eq_of_isLift hn (stdLift_origin hn ▸ iLS hn _)
    (stdLift_base hn ▸ iLS hn _) (isLift_verticalGeodesic hn t),
    hermForm_originLift_baseLift hn, hov, hermQuad_baseLift hn, hermQuad_verticalGeodesicLift hn t]
  simp only [norm_neg, norm_one, norm_coe, Real.norm_eq_abs, abs_of_pos (exp_pos t)]
  field_simp [(exp_pos t).ne']
private lemma cosh_half_bergmanDist_verticalGeodesic_sq (hn : 1 ≤ n) (t : ℝ) (r : Space n) :
    cosh (bergmanDist hn (verticalGeodesic hn t) r / 2) ^ 2 =
      ‖stdLift hn (cI r) 0 - (exp t : ℍ[ℝ])‖ ^ 2 / (-2 * exp t * hQ (stdLift hn (cI r))) := by
  rw [cosh_half_bergmanDist_sq hn (isLift_verticalGeodesic hn t) (iLS hn (cI r)),
    hermQuad_verticalGeodesicLift hn t]
  have hvr : hF (verticalGeodesicLift n t) (stdLift hn (cI r)) =
      star (stdLift hn (cI r) 0 - (exp t : ℍ[ℝ])) := by
    rw [hermForm_conj_symm, verticalGeodesicLift_eq_vecScale_add, hermForm_add_right,
      hermForm_vecScale_right, hermForm_inftyLift_right hn, stdLift_last_of_interior hn r,
      hermForm_originLift_right hn]; simp [sub_eq_add_neg, add_comm]
  rw [hvr, _root_.norm_star]
private lemma verticalGeodesic_mem_quatLineInterior (hn : 1 ≤ n) (t : ℝ) :
    verticalGeodesic hn t ∈ qLineI (cB (oPt hn)) (cB (iPt hn)) :=
  geodesicRange_subset_quatLineInterior hn (oPt hn) (iPt hn) (inftyPoint_ne_originPoint hn).symm
    (by rw [geodesicRange_origin_infty hn]; exact ⟨t, rfl⟩)
private lemma quatLineInterior_origin_basePoint (hn : 1 ≤ n) :
    qLineI (cB (oPt hn)) (cI (bPt hn)) = qLineI (cB (oPt hn)) (cB (iPt hn)) := by
  have hb : bPt hn ∈ qLineI (cB (oPt hn)) (cB (iPt hn)) := by
    rw [← verticalGeodesic_zero hn]; exact verticalGeodesic_mem_quatLineInterior hn 0
  rw [quatLineInterior_def, quatLineInterior_def,
    quatLine_eq_of_mem (left_mem_quatLine _ _) (mem_quatLineInterior_iff.mp hb)
      (coeInterior_ne_coeBoundary _ _).symm]
private lemma quatLineInterior_basePoint_verticalGeodesic (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    qLineI (cI (bPt hn)) (cI (verticalGeodesic hn t)) = qLineI (cB (oPt hn)) (cB (iPt hn)) := by
  have hb : bPt hn ∈ qLineI (cB (oPt hn)) (cB (iPt hn)) := by
    rw [← verticalGeodesic_zero hn]; exact verticalGeodesic_mem_quatLineInterior hn 0
  have hv := verticalGeodesic_mem_quatLineInterior hn t
  have hne : cI (bPt hn) ≠ cI (verticalGeodesic hn t) := fun h ↦ ht <| by
    have hd := bergmanDist_geodesic_points hn t
    rw [coeInterior_injective n h, bergmanDist_self] at hd; exact abs_eq_zero.mp hd.symm
  rw [quatLineInterior_def, quatLineInterior_def,
    quatLine_eq_of_mem (mem_quatLineInterior_iff.mp hb) (mem_quatLineInterior_iff.mp hv) hne]
private lemma bergmanInfDist_quatLineInterior_smul (hn : 1 ≤ n) (g : Sp n) (u v : CSp n)
    (z : Space n) : bDist hn (qLineI (g • u) (g • v)) (g • z) = bDist hn (qLineI u v) z := by
  rw [← smul_quatLineInterior g u v, bergmanInfDist_smul]
private lemma origin_infty_lineDist_eq_imp (hn : 1 ≤ n) {r z : Space n}
    (hd : bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) r =
      bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) z) :
    (stdLift hn (cI r) 0).re * hQ (stdLift hn (cI z)) =
      (stdLift hn (cI z) 0).re * hQ (stdLift hn (cI r)) := by
  have heta := congrArg (fun d ↦ cosh (d / 2) ^ 2) hd
  rw [cosh_half_bergmanInfDist_quatLineInterior_sq_paperEta hn (inftyPoint_ne_originPoint hn).symm,
    cosh_half_bergmanInfDist_quatLineInterior_sq_paperEta hn (inftyPoint_ne_originPoint hn).symm,
    re_paperEta_origin_infty hn r, re_paperEta_origin_infty hn z] at heta
  field_simp [(interior_stdLift_zero_props hn r).1.ne, (interior_stdLift_zero_props hn z).1.ne]
    at heta
  linarith
private lemma verticalGeodesic_dist_eq_imp (hn : 1 ≤ n) (t : ℝ) {r z : Space n}
    (hd : bergmanDist hn (verticalGeodesic hn t) r = bergmanDist hn (verticalGeodesic hn t) z) :
    (‖stdLift hn (cI r) 0‖ ^ 2 - 2 * exp t * (stdLift hn (cI r) 0).re + exp t ^ 2) *
      hQ (stdLift hn (cI z)) =
    (‖stdLift hn (cI z) 0‖ ^ 2 - 2 * exp t * (stdLift hn (cI z) 0).re + exp t ^ 2) *
      hQ (stdLift hn (cI r)) := by
  have hbd := congrArg (fun d ↦ cosh (d / 2) ^ 2) hd
  rw [cosh_half_bergmanDist_verticalGeodesic_sq hn t r,
    cosh_half_bergmanDist_verticalGeodesic_sq hn t z,
    q_norm_sub_coe_sq _ (exp t), q_norm_sub_coe_sq _ (exp t)] at hbd
  field_simp [(exp_pos t).ne', (interior_stdLift_zero_props hn r).1.ne,
    (interior_stdLift_zero_props hn z).1.ne] at hbd
  linarith

/-- Two triples of pairwise distinct boundary points in `Boundary n` are `Sp n`-congruent if and
only if their Cartan angular invariants agree. -/
theorem exists_sp_smul_triple_boundary_iff (hn : 1 ≤ n) {p₁ p₂ p₃ q₁ q₂ q₃ : Boundary n}
    (hp₁₂ : p₁ ≠ p₂) (hp₂₃ : p₂ ≠ p₃) (hp₁₃ : p₁ ≠ p₃)
    (hq₁₂ : q₁ ≠ q₂) (hq₂₃ : q₂ ≠ q₃) (hq₁₃ : q₁ ≠ q₃) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      cartanAngle hn (cB p₁) (cB p₂) (cB p₃) = cartanAngle hn (cB q₁) (cB q₂) (cB q₃) := by
  refine ⟨fun ⟨h, hp₁, hp₂, hp₃⟩ ↦ by subst hp₁ hp₂ hp₃; simp [coeBoundary_smul, cartanAngle_smul],
    fun hang ↦ ?_⟩
  obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_pair_boundary hn hp₁₂
  obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_pair_boundary hn hq₁₂
  set r := f • p₃; set z := g • q₃
  have hro : r ≠ oPt hn := fun h ↦ hp₁₃ (MulAction.injective f (hfp₁.trans h.symm))
  have hri : r ≠ iPt hn := fun h ↦ hp₂₃ (MulAction.injective f (hfp₂.trans h.symm))
  have hzo : z ≠ oPt hn := fun h ↦ hq₁₃ (MulAction.injective g (hgq₁.trans h.symm))
  have hzi : z ≠ iPt hn := fun h ↦ hq₂₃ (MulAction.injective g (hgq₂.trans h.symm))
  have hri' : cB r ≠ cB (iPt hn) := fun h ↦ hri (coeBoundary_injective n h)
  have hzi' : cB z ≠ cB (iPt hn) := fun h ↦ hzi (coeBoundary_injective n h)
  have hr0 : 0 < ‖stdLift hn (cB r) 0‖ :=
    norm_pos_iff.mpr (boundary_stdLift_zero_ne_zero hn hro hri)
  have hz0 : 0 < ‖stdLift hn (cB z) 0‖ :=
    norm_pos_iff.mpr (boundary_stdLift_zero_ne_zero hn hzo hzi)
  have hcos := congrArg Real.cos <|
    calc cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cB r)
      _ = cartanAngle hn (f • cB p₁) (f • cB p₂) (f • cB p₃) := by
          rw [← hfp₁, ← hfp₂, coeBoundary_smul, coeBoundary_smul, coeBoundary_smul]
      _ = cartanAngle hn (g • cB q₁) (g • cB q₂) (g • cB q₃) := by
          rw [cartanAngle_smul, hang, cartanAngle_smul]
      _ = cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cB z) := by
          rw [← coeBoundary_smul, ← coeBoundary_smul, ← coeBoundary_smul, hgq₁, hgq₂]
  rw [cos_cartanAngle_origin_infty hn hri', cos_cartanAngle_origin_infty hn hzi'] at hcos
  set κ := Real.sqrt (‖stdLift hn (cB z) 0‖ / ‖stdLift hn (cB r) 0‖)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (div_pos hz0 hr0)
  have hκ_sq : κ ^ 2 = ‖stdLift hn (cB z) 0‖ / ‖stdLift hn (cB r) 0‖ :=
    Real.sq_sqrt (div_nonneg hz0.le hr0.le)
  have hre_eq : (stdLift hn (cB z) 0).re = κ ^ 2 * (stdLift hn (cB r) 0).re := by
    rw [hκ_sq]; field_simp [hr0.ne', hz0.ne'] at hcos ⊢; linarith
  have hnm_eq : ‖stdLift hn (cB z) 0‖ = κ ^ 2 * ‖stdLift hn (cB r) 0‖ := by
    rw [hκ_sq, div_mul_cancel₀ _ hr0.ne']
  have hqr := (iLS hn (cB r)).isNull_of_boundary.hermQuad_eq_zero ▸ hermQuad_stdLift_eq hn hri'
  have hqz := (iLS hn (cB z)).isNull_of_boundary.hermQuad_eq_zero ▸ hermQuad_stdLift_eq hn hzi'
  have hmid_eq : (∑ j : Fin (n - 1), ‖stdLift hn (cB z) (midIdx j)‖ ^ 2) =
      κ ^ 2 * ∑ j : Fin (n - 1), ‖stdLift hn (cB r) (midIdx j)‖ ^ 2 := by
    linear_combination -hqz + κ ^ 2 * hqr - 2 * hre_eq
  obtain ⟨k, hko, hki, hkrz⟩ := (exists_stabilizer_origin_infty_smul_eq_iff hn hri' hzi').mpr
    ⟨κ, hκ, by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hre_eq],
      by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hnm_eq],
      by rw [sum_siegelCoord_mid_sq, sum_siegelCoord_mid_sq, hmid_eq]⟩
  have hkr : k • r = z := coeBoundary_injective n (by rw [coeBoundary_smul, hkrz])
  exact ⟨g⁻¹ * k * f, by rw [mul_smul, mul_smul, hfp₁, hko, ← hgq₁, inv_smul_smul],
    by rw [mul_smul, mul_smul, hfp₂, hki, ← hgq₂, inv_smul_smul],
    by rw [mul_smul, mul_smul, show f • p₃ = r from rfl, hkr, inv_smul_smul]⟩

/-- For distinct `p₁ ≠ p₂`, `q₁ ≠ q₂ : Boundary n` and `p₃, q₃ : Space n`, `(p₁, p₂, p₃)` and
`(q₁, q₂, q₃)` are `Sp n`-congruent iff their Cartan angular invariants and $\mathbb{H}$-line
distances agree. -/
theorem exists_sp_smul_triple_two_boundary_one_interior_iff (hn : 1 ≤ n)
    {p₁ p₂ q₁ q₂ : Boundary n} (hp₁₂ : p₁ ≠ p₂) (hq₁₂ : q₁ ≠ q₂) (p₃ q₃ : Space n) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      cartanAngle hn (cB p₁) (cB p₂) (cI p₃) = cartanAngle hn (cB q₁) (cB q₂) (cI q₃) ∧
      bDist hn (qLineI (cB p₁) (cB p₂)) p₃ = bDist hn (qLineI (cB q₁) (cB q₂)) q₃ := by
  constructor
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨by simp only [coeBoundary_smul, coeInterior_smul, cartanAngle_smul],
      by simp only [coeBoundary_smul, bergmanInfDist_quatLineInterior_smul]⟩
  · rintro ⟨hang, hdist⟩
    obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_pair_boundary hn hp₁₂
    obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_pair_boundary hn hq₁₂
    set r := f • p₃; set z := g • q₃
    obtain ⟨_, hrr_lt, hr0⟩ := interior_stdLift_zero_props hn r
    obtain ⟨_, _, hz0⟩ := interior_stdLift_zero_props hn z
    have hri' : cI r ≠ cB (iPt hn) := coeInterior_ne_coeBoundary r (iPt hn)
    have hzi' : cI z ≠ cB (iPt hn) := coeInterior_ne_coeBoundary z (iPt hn)
    have hcos := congrArg Real.cos <|
      calc cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cI r)
        _ = cartanAngle hn (f • cB p₁) (f • cB p₂) (f • cI p₃) := by
            rw [← hfp₁, ← hfp₂, coeBoundary_smul, coeBoundary_smul, coeInterior_smul]
        _ = cartanAngle hn (g • cB q₁) (g • cB q₂) (g • cI q₃) := by
            rw [cartanAngle_smul, hang, cartanAngle_smul]
        _ = cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cI z) := by
            rw [← coeBoundary_smul, ← coeBoundary_smul, ← coeInterior_smul, hgq₁, hgq₂]
    rw [cos_cartanAngle_origin_infty hn hri', cos_cartanAngle_origin_infty hn hzi'] at hcos
    have h1 := origin_infty_lineDist_eq_imp hn <|
      calc bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) r
        _ = bDist hn (qLineI (f • cB p₁) (f • cB p₂)) (f • p₃) := by
            rw [← hfp₁, ← hfp₂, coeBoundary_smul, coeBoundary_smul]
        _ = bDist hn (qLineI (g • cB q₁) (g • cB q₂)) (g • q₃) := by
            rw [bergmanInfDist_quatLineInterior_smul, hdist, bergmanInfDist_quatLineInterior_smul]
        _ = bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) z := by
            rw [← coeBoundary_smul, ← coeBoundary_smul, hgq₁, hgq₂]
    set κ := Real.sqrt (‖stdLift hn (cI z) 0‖ / ‖stdLift hn (cI r) 0‖)
    have hκ : 0 < κ := Real.sqrt_pos.mpr (div_pos hz0 hr0)
    have hκ_sq : κ ^ 2 = ‖stdLift hn (cI z) 0‖ / ‖stdLift hn (cI r) 0‖ :=
      Real.sq_sqrt (div_nonneg hz0.le hr0.le)
    have hre_eq : (stdLift hn (cI z) 0).re = κ ^ 2 * (stdLift hn (cI r) 0).re := by
      rw [hκ_sq]; field_simp [hr0.ne', hz0.ne'] at hcos ⊢; linarith
    have hnm_eq : ‖stdLift hn (cI z) 0‖ = κ ^ 2 * ‖stdLift hn (cI r) 0‖ := by
      rw [hκ_sq, div_mul_cancel₀ _ hr0.ne']
    have hq_eq : hQ (stdLift hn (cI z)) = κ ^ 2 * hQ (stdLift hn (cI r)) := by
      rw [hre_eq] at h1; nlinarith [hrr_lt]
    have hmid_eq : (∑ j : Fin (n - 1), ‖stdLift hn (cI z) (midIdx j)‖ ^ 2) =
        κ ^ 2 * ∑ j : Fin (n - 1), ‖stdLift hn (cI r) (midIdx j)‖ ^ 2 := by
      linear_combination -(hermQuad_stdLift_eq hn hzi') + κ ^ 2 * (hermQuad_stdLift_eq hn hri') +
        hq_eq - 2 * hre_eq
    obtain ⟨k, hko, hki, hkrz⟩ := (exists_stabilizer_origin_infty_smul_eq_iff hn hri' hzi').mpr
      ⟨κ, hκ, by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hre_eq],
        by rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hnm_eq],
        by rw [sum_siegelCoord_mid_sq, sum_siegelCoord_mid_sq, hmid_eq]⟩
    have hkr : k • r = z := coeInterior_injective n (by rw [coeInterior_smul, hkrz])
    exact ⟨g⁻¹ * k * f, by rw [mul_smul, mul_smul, hfp₁, hko, ← hgq₁, inv_smul_smul],
      by rw [mul_smul, mul_smul, hfp₂, hki, ← hgq₂, inv_smul_smul],
      by rw [mul_smul, mul_smul, show f • p₃ = r from rfl, hkr, inv_smul_smul]⟩

/-- Unconditional `Sp n`-congruence criterion for `p₁, q₁ : Boundary n` and `p₂, p₃, q₂, q₃ :
Space n`, characterized by the two $\mathbb{H}$-line distances, the Bergman distance
`bergmanDist hn p₂ p₃`, and `horosphericalRatio`. -/
theorem exists_sp_smul_triple_one_boundary_two_interior_iff (hn : 1 ≤ n)
    {p₁ q₁ : Boundary n} {p₂ p₃ q₂ q₃ : Space n} :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      bDist hn (qLineI (cB p₁) (cI p₂)) p₃ = bDist hn (qLineI (cB q₁) (cI q₂)) q₃ ∧
      bDist hn (qLineI (cB p₁) (cI p₃)) p₂ = bDist hn (qLineI (cB q₁) (cI q₃)) q₂ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ ∧
      horosphericalRatio hn p₁ p₂ p₃ = horosphericalRatio hn q₁ q₂ q₃ := by
  constructor
  · rintro ⟨h, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, (bergmanDist_smul hn h p₂ p₃).symm,
      (horosphericalRatio_smul hn h p₁ p₂ p₃).symm⟩ <;>
      simp only [coeBoundary_smul, coeInterior_smul, bergmanInfDist_quatLineInterior_smul]
  · rintro ⟨hdL₁, _, hd₂₃, hhoro⟩
    obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_boundary_space hn p₁ p₂
    obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_boundary_space hn q₁ q₂
    set r := f • p₃; set z := g • q₃
    obtain ⟨hqr_lt, _, _⟩ := interior_stdLift_zero_props hn r
    obtain ⟨hqz_lt, _, _⟩ := interior_stdLift_zero_props hn z
    have h1 := origin_infty_lineDist_eq_imp hn <|
      calc bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) r
        _ = bDist hn (qLineI (f • cB p₁) (f • cI p₂)) (f • p₃) := by
            rw [← quatLineInterior_origin_basePoint hn, ← hfp₁, ← hfp₂, coeBoundary_smul,
              coeInterior_smul]
        _ = bDist hn (qLineI (g • cB q₁) (g • cI q₂)) (g • q₃) := by
            rw [bergmanInfDist_quatLineInterior_smul, hdL₁, bergmanInfDist_quatLineInterior_smul]
        _ = bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) z := by
            rw [← coeBoundary_smul, ← coeInterior_smul, hgq₁, hgq₂,
              quatLineInterior_origin_basePoint hn]
    have h3 := verticalGeodesic_dist_eq_imp hn 0 <|
      calc bergmanDist hn (verticalGeodesic hn 0) r
        _ = bergmanDist hn (f • p₂) (f • p₃) := by rw [verticalGeodesic_zero hn, ← hfp₂]
        _ = bergmanDist hn (verticalGeodesic hn 0) z := by
            rw [bergmanDist_smul, hd₂₃, ← bergmanDist_smul hn g, hgq₂, verticalGeodesic_zero hn]
    rw [exp_zero] at h3
    have hhoro_norm :=
      calc horosphericalRatio hn (oPt hn) (bPt hn) r
        _ = horosphericalRatio hn (f • p₁) (f • p₂) (f • p₃) := by rw [← hfp₁, ← hfp₂]
        _ = horosphericalRatio hn (g • q₁) (g • q₂) (g • q₃) := by
            rw [horosphericalRatio_smul, hhoro, horosphericalRatio_smul]
        _ = horosphericalRatio hn (oPt hn) (bPt hn) z := by rw [hgq₁, hgq₂]
    rw [horosphericalRatio_origin_basePoint hn r,
      horosphericalRatio_origin_basePoint hn z] at hhoro_norm
    have h2 : ‖stdLift hn (cI r) 0‖ ^ 2 * hQ (stdLift hn (cI z)) =
        ‖stdLift hn (cI z) 0‖ ^ 2 * hQ (stdLift hn (cI r)) := by
      field_simp [hqr_lt.ne, hqz_lt.ne] at hhoro_norm; linarith
    have hqz_eq : hQ (stdLift hn (cI z)) = hQ (stdLift hn (cI r)) := by
      linear_combination h3 - h2 + 2 * h1
    have hre_eq : (stdLift hn (cI z) 0).re = (stdLift hn (cI r) 0).re := by
      rw [hqz_eq] at h1; nlinarith [hqr_lt]
    have hsq_eq : ‖stdLift hn (cI z) 0‖ ^ 2 = ‖stdLift hn (cI r) 0‖ ^ 2 :=
      mul_right_cancel₀ hqr_lt.ne (hqz_eq ▸ h2).symm
    have hnm_eq : ‖stdLift hn (cI z) 0‖ = ‖stdLift hn (cI r) 0‖ := by
      nlinarith [norm_nonneg (stdLift hn (cI z) 0), norm_nonneg (stdLift hn (cI r) 0), hsq_eq]
    obtain ⟨k, hfix, hkr⟩ := exists_fixing_interior_smul hn hre_eq hnm_eq hqz_eq
    obtain ⟨hko, _, hkb⟩ := (fixing_verticalGeodesic_iff hn k).mp hfix
    exact ⟨g⁻¹ * k * f, by rw [mul_smul, mul_smul, hfp₁, hko, ← hgq₁, inv_smul_smul],
      by rw [mul_smul, mul_smul, hfp₂, hkb, ← hgq₂, inv_smul_smul],
      by rw [mul_smul, mul_smul, show f • p₃ = r from rfl, hkr, inv_smul_smul]⟩

/-- Off-line `Sp n`-congruence criterion for `p₁, q₁ : Boundary n` and `p₂, p₃, q₂, q₃ : Space n`:
when `p₃ ∉ quatLineInterior (coeBoundary p₁) (coeInterior p₂)`, the three hyperbolic distances alone
are necessary and sufficient. -/
theorem exists_sp_smul_triple_one_boundary_two_interior_of_not_mem_iff (hn : 1 ≤ n)
    {p₁ q₁ : Boundary n} {p₂ p₃ q₂ q₃ : Space n}
    (hp₃_not : p₃ ∉ qLineI (cB p₁) (cI p₂)) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      bDist hn (qLineI (cB p₁) (cI p₂)) p₃ = bDist hn (qLineI (cB q₁) (cI q₂)) q₃ ∧
      bDist hn (qLineI (cB p₁) (cI p₃)) p₂ = bDist hn (qLineI (cB q₁) (cI q₃)) q₂ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ := by
  rw [exists_sp_smul_triple_one_boundary_two_interior_iff hn]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hdL₁, hdL₂, hd₂₃⟩ ↦ ⟨hdL₁, hdL₂, hd₂₃, ?_⟩⟩
  obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_boundary_space hn p₁ p₂
  obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_boundary_space hn q₁ q₂
  set r := f • p₃; set z := g • q₃
  obtain ⟨hqr_lt, hrr_lt, _⟩ := interior_stdLift_zero_props hn r
  obtain ⟨hqz_lt, _, _⟩ := interior_stdLift_zero_props hn z
  have hmid_r_ne : (∑ j : Fin (n - 1), ‖stdLift hn (cI r) (midIdx j)‖ ^ 2) ≠ 0 := fun h0 ↦ by
    apply hp₃_not
    have hr_mem : r ∈ qLineI (cB (oPt hn)) (cI (bPt hn)) := by
      rw [quatLineInterior_origin_basePoint hn, mem_quatLineInterior_iff,
        mem_quatLine_iff (stdLift_origin hn ▸ iLS hn _) (stdLift_infty hn ▸ iLS hn _)]
      refine ⟨1, -(stdLift hn (cI r) 0), ?_⟩
      have hv : vSc (oL n) 1 + vSc (iL n) (-(stdLift hn (cI r) 0)) = stdLift hn (cI r) :=
        funext (fin_cases_zlm
          (by simp [originLift_of_ne_last (fin_zero_ne_last hn), inftyLift_zero])
          (by simp [originLift_last, inftyLift_of_ne_zero (fin_zero_ne_last hn).symm,
            stdLift_last_of_interior hn r])
          fun k ↦ by
            have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
              sq_nonneg ‖stdLift hn (cI r) (midIdx j)‖).mp h0 k (Finset.mem_univ k)
            simp [originLift_of_ne_last (midIdx_ne_last k),
              inftyLift_of_ne_zero (midIdx_ne_zero k), norm_eq_zero.mp (sq_eq_zero_iff.mp hk)])
      rw [hv]; exact iLS hn (cI r)
    have := Set.mem_image_of_mem (f⁻¹ • ·) hr_mem
    rwa [smul_quatLineInterior, ← coeBoundary_smul, ← coeInterior_smul, ← hfp₁, ← hfp₂,
      inv_smul_smul, inv_smul_smul, inv_smul_smul] at this
  have h1 := origin_infty_lineDist_eq_imp hn <|
    calc bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) r
      _ = bDist hn (qLineI (f • cB p₁) (f • cI p₂)) (f • p₃) := by
          rw [← quatLineInterior_origin_basePoint hn, ← hfp₁, ← hfp₂, coeBoundary_smul,
            coeInterior_smul]
      _ = bDist hn (qLineI (g • cB q₁) (g • cI q₂)) (g • q₃) := by
          rw [bergmanInfDist_quatLineInterior_smul, hdL₁, bergmanInfDist_quatLineInterior_smul]
      _ = bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) z := by
          rw [← coeBoundary_smul, ← coeInterior_smul, hgq₁, hgq₂,
            quatLineInterior_origin_basePoint hn]
  have hcc2 := congrArg (fun d ↦ cosh (d / 2) ^ 2) <|
    calc bDist hn (qLineI (cB (oPt hn)) (cI r)) (bPt hn)
      _ = bDist hn (qLineI (f • cB p₁) (f • cI p₃)) (f • p₂) := by
          rw [← hfp₁, ← hfp₂, coeBoundary_smul, coeInterior_smul]
      _ = bDist hn (qLineI (g • cB q₁) (g • cI q₃)) (g • q₂) := by
          rw [bergmanInfDist_quatLineInterior_smul, hdL₂, bergmanInfDist_quatLineInterior_smul]
      _ = bDist hn (qLineI (cB (oPt hn)) (cI z)) (bPt hn) := by
          rw [← coeBoundary_smul, ← coeInterior_smul, hgq₁, hgq₂]
  rw [cosh_half_bergmanInfDist_quatLineInterior_origin_basePoint_sq hn r,
    cosh_half_bergmanInfDist_quatLineInterior_origin_basePoint_sq hn z] at hcc2
  have hqr_eq := hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary r (iPt hn))
  have hqz_eq := hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary z (iPt hn))
  set R' := ∑ j : Fin (n - 1), ‖stdLift hn (cI r) (midIdx j)‖ ^ 2
  set Z' := ∑ j : Fin (n - 1), ‖stdLift hn (cI z) (midIdx j)‖ ^ 2
  have hR_Z_re : R' * (stdLift hn (cI z) 0).re = Z' * (stdLift hn (cI r) 0).re := by
    linear_combination -h1 + (stdLift hn (cI r) 0).re * hqz_eq - (stdLift hn (cI z) 0).re * hqr_eq
  have hR_Z_sq : R' * ‖stdLift hn (cI z) 0‖ ^ 2 = Z' * ‖stdLift hn (cI r) 0‖ ^ 2 := by
    have hr_nsq : 2 * ‖stdLift hn (cI r) 0‖ ^ 2 ≠ 0 := by
      positivity [(interior_stdLift_zero_props hn r).2.2]
    have hz_nsq : 2 * ‖stdLift hn (cI z) 0‖ ^ 2 ≠ 0 := by
      positivity [(interior_stdLift_zero_props hn z).2.2]
    field_simp [hr_nsq, hz_nsq] at hcc2; linarith
  have hsq_re : ‖stdLift hn (cI r) 0‖ ^ 2 * (stdLift hn (cI z) 0).re =
      ‖stdLift hn (cI z) 0‖ ^ 2 * (stdLift hn (cI r) 0).re := by
    have hmul : R' * (‖stdLift hn (cI r) 0‖ ^ 2 * (stdLift hn (cI z) 0).re -
        ‖stdLift hn (cI z) 0‖ ^ 2 * (stdLift hn (cI r) 0).re) = 0 := by
      linear_combination ‖stdLift hn (cI r) 0‖ ^ 2 * hR_Z_re - (stdLift hn (cI r) 0).re * hR_Z_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hmid_r_ne)
  have hsq_q : ‖stdLift hn (cI r) 0‖ ^ 2 * hQ (stdLift hn (cI z)) =
      ‖stdLift hn (cI z) 0‖ ^ 2 * hQ (stdLift hn (cI r)) := by
    have hmul : (stdLift hn (cI r) 0).re * (‖stdLift hn (cI r) 0‖ ^ 2 * hQ (stdLift hn (cI z)) -
        ‖stdLift hn (cI z) 0‖ ^ 2 * hQ (stdLift hn (cI r))) = 0 := by
      linear_combination ‖stdLift hn (cI r) 0‖ ^ 2 * h1 + hQ (stdLift hn (cI r)) * hsq_re
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrr_lt.ne)
  have hhoro_eq : horosphericalRatio hn (oPt hn) (bPt hn) r =
      horosphericalRatio hn (oPt hn) (bPt hn) z := by
    rw [horosphericalRatio_origin_basePoint hn r, horosphericalRatio_origin_basePoint hn z,
      div_eq_div_iff hqr_lt.ne hqz_lt.ne]
    linear_combination -2 * hsq_q
  rw [← horosphericalRatio_smul hn f p₁ p₂ p₃, hfp₁, hfp₂, hhoro_eq,
    ← hgq₁, ← hgq₂, horosphericalRatio_smul hn g q₁ q₂ q₃]

/-- Collinear counterexample in `Boundary n × Space n × Space n`: `(o, basePoint, γ(-log 2))` and
`(o, basePoint, γ(log 2))` have identical $\mathbb{H}$-line distances and Bergman distances yet lie
in distinct `Sp n`-orbits. -/
theorem exists_triple_case_iii_distances_eq_not_congruent (hn : 1 ≤ n) :
    ∃ (p₁ q₁ : Boundary n) (p₂ p₃ q₂ q₃ : Space n),
      p₂ ≠ p₃ ∧ q₂ ≠ q₃ ∧
      bDist hn (qLineI (cB p₁) (cI p₂)) p₃ = bDist hn (qLineI (cB q₁) (cI q₂)) q₃ ∧
      bDist hn (qLineI (cB p₁) (cI p₃)) p₂ = bDist hn (qLineI (cB q₁) (cI q₃)) q₂ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ ∧
      ¬ ∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃ := by
  set o := oPt hn; set b := bPt hn
  set p₃ := verticalGeodesic hn (-Real.log 2); set q₃ := verticalGeodesic hn (Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdp : bergmanDist hn b p₃ = Real.log 2 := by
    rw [bergmanDist_comm, bergmanDist_geodesic_points, abs_neg, abs_of_pos hlog]
  have hdq : bergmanDist hn b q₃ = Real.log 2 := by
    rw [bergmanDist_comm, bergmanDist_geodesic_points, abs_of_pos hlog]
  have hzero_of_mem : ∀ {S : Set (Space n)} {x : Space n}, x ∈ S → bDist hn S x = 0 :=
    fun hx ↦ le_antisymm ((bergmanInfDist_le hn hx).trans_eq (bergmanDist_self hn _))
      (bergmanInfDist_nonneg hn _ _)
  have hq_v : ∀ t : ℝ, qLineI (cB o) (cI (verticalGeodesic hn t)) = qLineI (cB o) (cB (iPt hn)) :=
    fun t ↦ by
      rw [quatLineInterior_def, quatLineInterior_def, quatLine_eq_of_mem (left_mem_quatLine _ _)
        (mem_quatLineInterior_iff.mp (verticalGeodesic_mem_quatLineInterior hn t))
        (coeInterior_ne_coeBoundary _ _).symm]
  have hb_mem : b ∈ qLineI (cB o) (cB (iPt hn)) := by
    dsimp only [b]; rw [← verticalGeodesic_zero hn]
    exact verticalGeodesic_mem_quatLineInterior hn 0
  refine ⟨o, o, b, p₃, b, q₃, fun h ↦ hlog.ne' (by rw [← hdp, h, bergmanDist_self]),
    fun h ↦ hlog.ne' (by rw [← hdq, h, bergmanDist_self]), ?_, ?_, hdp.trans hdq.symm, ?_⟩
  · rw [quatLineInterior_origin_basePoint hn,
      hzero_of_mem (verticalGeodesic_mem_quatLineInterior hn _),
      hzero_of_mem (verticalGeodesic_mem_quatLineInterior hn _)]
  · rw [hq_v (-Real.log 2), hq_v (Real.log 2), hzero_of_mem hb_mem]
  · rintro ⟨h, ho, hb, hpq⟩
    have hh := horosphericalRatio_smul hn h o b p₃
    rw [ho, hb, hpq, horosphericalRatio_origin_basePoint_verticalGeodesic hn,
      horosphericalRatio_origin_basePoint_verticalGeodesic hn, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    norm_num at hh

/-- Two triples of interior points in `Space n` with `p₁ ≠ p₂` are `Sp n`-congruent iff their
Cartan angular invariants and all three pairwise Bergman distances agree. -/
theorem exists_sp_smul_triple_interior_iff (hn : 1 ≤ n) {p₁ p₂ p₃ q₁ q₂ q₃ : Space n}
    (hp₁₂ : p₁ ≠ p₂) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      cartanAngle hn (cI p₁) (cI p₂) (cI p₃) = cartanAngle hn (cI q₁) (cI q₂) (cI q₃) ∧
      bergmanDist hn p₁ p₂ = bergmanDist hn q₁ q₂ ∧
      bergmanDist hn p₁ p₃ = bergmanDist hn q₁ q₃ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ := by
  constructor
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨by simp only [coeInterior_smul, cartanAngle_smul],
      (bergmanDist_smul hn h p₁ p₂).symm, (bergmanDist_smul hn h p₁ p₃).symm,
      (bergmanDist_smul hn h p₂ p₃).symm⟩
  · rintro ⟨hang, hd₁₂, hd₁₃, hd₂₃⟩
    obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_pair_space hn p₁ p₂
    obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_pair_space hn q₁ q₂
    set t := bergmanDist hn p₁ p₂
    have ht_pos : 0 < t := lt_of_le_of_ne (bergmanDist_nonneg hn p₁ p₂)
      (fun h0 ↦ hp₁₂ ((bergmanDist_eq_zero_iff hn).mp h0.symm))
    rw [← hd₁₂] at hgq₂
    set r := f • p₃; set z := g • q₃
    obtain ⟨hqr_lt, hrr_lt, _⟩ := interior_stdLift_zero_props hn r
    obtain ⟨hqz_lt, hrz_lt, _⟩ := interior_stdLift_zero_props hn z
    set c := exp t
    have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr ht_pos
    have hc_pos : 0 < c := exp_pos t
    have htri : ∀ x : Space n, hermTriple (bL n) (verticalGeodesicLift n t) (stdLift hn (cI x)) =
        ((c + 1 : ℝ) : ℍ[ℝ]) * ((stdLift hn (cI x) 0 - (c : ℍ[ℝ])) *
          (1 - star (stdLift hn (cI x) 0))) := fun x ↦ by
      have hvu : hF (verticalGeodesicLift n t) (bL n) = -((c + 1 : ℝ) : ℍ[ℝ]) := by
        rw [hermForm_conj_symm, verticalGeodesicLift_eq_vecScale_add, baseLift_def,
          hermForm_add_left, hermForm_add_right, hermForm_add_right, hermForm_vecScale_right,
          hermForm_vecScale_right, hermForm_self_eq_coe, (isNull_inftyLift hn).hermQuad_eq_zero,
          hermForm_inftyLift_originLift hn, hermForm_originLift_inftyLift hn, hermForm_self_eq_coe,
          (isNull_originLift hn).hermQuad_eq_zero]; simp [c, add_comm]
      have hxv : hF (stdLift hn (cI x)) (verticalGeodesicLift n t) =
          stdLift hn (cI x) 0 - (c : ℍ[ℝ]) := by
        rw [verticalGeodesicLift_eq_vecScale_add, hermForm_add_right, hermForm_vecScale_right,
          hermForm_inftyLift_right hn, stdLift_last_of_interior hn x, hermForm_originLift_right hn]
        simp [c, sub_eq_add_neg, add_comm]
      have hux : hF (bL n) (stdLift hn (cI x)) = -(1 - star (stdLift hn (cI x) 0)) := by
        rw [hermForm_conj_symm, baseLift_def, hermForm_add_right, hermForm_inftyLift_right hn,
          stdLift_last_of_interior hn x, hermForm_originLift_right hn]; simp; abel
      rw [hermTriple_def, hvu, hxv, hux]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    have hprod_re : ∀ q : ℍ[ℝ],
        ((q - (c : ℍ[ℝ])) * (1 - star q)).re = (c + 1) * q.re - ‖q‖ ^ 2 - c := fun q ↦ by
      rw [q_norm_sq_coords]; simp only [re_mul, re_sub, re_coe, re_one, re_star, imI_sub, imI_coe,
        imI_one, imI_star, imJ_sub, imJ_coe, imJ_one, imJ_star, imK_sub, imK_coe, imK_one, imK_star]
      ring
    have hnorm_one_sub : ∀ q : ℍ[ℝ], ‖1 - star q‖ = ‖q - 1‖ := fun q ↦ by
      rw [← _root_.norm_star (1 - star q), star_sub, star_one, star_star, norm_sub_rev]
    have hcos := congrArg Real.cos <|
      calc cartanAngle hn (cI (bPt hn)) (cI (verticalGeodesic hn t)) (cI r)
        _ = cartanAngle hn (f • cI p₁) (f • cI p₂) (f • cI p₃) := by
            rw [← hfp₁, ← hfp₂, coeInterior_smul, coeInterior_smul, coeInterior_smul]
        _ = cartanAngle hn (g • cI q₁) (g • cI q₂) (g • cI q₃) := by
            rw [cartanAngle_smul, hang, cartanAngle_smul]
        _ = cartanAngle hn (cI (bPt hn)) (cI (verticalGeodesic hn t)) (cI z) := by
            rw [← coeInterior_smul, ← coeInterior_smul, ← coeInterior_smul, hgq₁, hgq₂]
    rw [cos_cartanAngle hn (stdLift_base hn ▸ iLS hn _) (isLift_verticalGeodesic hn t) (iLS hn _),
      cos_cartanAngle hn (stdLift_base hn ▸ iLS hn _) (isLift_verticalGeodesic hn t) (iLS hn _),
      htri r, htri z, q_re_coe_mul, q_re_coe_mul] at hcos
    simp only [norm_mul, norm_coe, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < c + 1),
      hprod_re, hnorm_one_sub] at hcos
    have hd1 : bergmanDist hn (verticalGeodesic hn 0) r =
        bergmanDist hn (verticalGeodesic hn 0) z := by
      calc bergmanDist hn (verticalGeodesic hn 0) r
        _ = bergmanDist hn (f • p₁) (f • p₃) := by rw [verticalGeodesic_zero hn, ← hfp₁]
        _ = bergmanDist hn (verticalGeodesic hn 0) z := by
            rw [bergmanDist_smul, hd₁₃, ← bergmanDist_smul hn g, hgq₁, verticalGeodesic_zero hn]
    have hd2 : bergmanDist hn (verticalGeodesic hn t) r =
        bergmanDist hn (verticalGeodesic hn t) z := by
      calc bergmanDist hn (verticalGeodesic hn t) r
        _ = bergmanDist hn (f • p₂) (f • p₃) := by rw [← hfp₂]
        _ = bergmanDist hn (verticalGeodesic hn t) z := by
            rw [bergmanDist_smul, hd₂₃, ← bergmanDist_smul hn g, hgq₂]
    set rr := stdLift hn (cI r) 0; set rz := stdLift hn (cI z) 0
    set Br := ‖rr - 1‖; set Cr := ‖rr - (c : ℍ[ℝ])‖
    set Bz := ‖rz - 1‖; set Cz := ‖rz - (c : ℍ[ℝ])‖
    set Ar := (c + 1) * rr.re - ‖rr‖ ^ 2 - c; set Az := (c + 1) * rz.re - ‖rz‖ ^ 2 - c
    set qr := hQ (stdLift hn (cI r)); set qz := hQ (stdLift hn (cI z))
    have sq_eq_of_nonneg : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ 2 = v ^ 2 → u = v :=
      fun hu hv huv ↦ by rw [← Real.sqrt_sq hu, ← Real.sqrt_sq hv, huv]
    have hBr_pos : 0 < Br := norm_pos_iff.mpr fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp at this; linarith [hrr_lt]
    have hCr_pos : 0 < Cr := norm_pos_iff.mpr fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp at this; linarith [hrr_lt, hc_pos]
    have hBz_pos : 0 < Bz := norm_pos_iff.mpr fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp at this; linarith [hrz_lt]
    have hCz_pos : 0 < Cz := norm_pos_iff.mpr fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp at this; linarith [hrz_lt, hc_pos]
    have hb_r : Br ^ 2 = ‖rr‖ ^ 2 - 2 * 1 * rr.re + 1 ^ 2 := by simpa using q_norm_sub_coe_sq rr 1
    have hc_r : Cr ^ 2 = ‖rr‖ ^ 2 - 2 * c * rr.re + c ^ 2 := q_norm_sub_coe_sq rr c
    have hb_z : Bz ^ 2 = ‖rz‖ ^ 2 - 2 * 1 * rz.re + 1 ^ 2 := by simpa using q_norm_sub_coe_sq rz 1
    have hc_z : Cz ^ 2 = ‖rz‖ ^ 2 - 2 * c * rz.re + c ^ 2 := q_norm_sub_coe_sq rz c
    have hB_eq : Br ^ 2 * qz = Bz ^ 2 * qr := by
      have h := verticalGeodesic_dist_eq_imp hn 0 hd1; rw [exp_zero] at h
      linear_combination h + hb_r * qz - hb_z * qr
    have hC_eq : Cr ^ 2 * qz = Cz ^ 2 * qr := by
      have h := verticalGeodesic_dist_eq_imp hn t hd2
      linear_combination h + hc_r * qz - hc_z * qr
    have hBC_sq : (Cr * Br * (-qz)) ^ 2 = (Cz * Bz * (-qr)) ^ 2 := by
      linear_combination Cr ^ 2 * qz * hB_eq + Bz ^ 2 * qr * hC_eq
    have hBC_eq : Cr * Br * qz = Cz * Bz * qr := by
      have hneg := sq_eq_of_nonneg (mul_pos (mul_pos hCr_pos hBr_pos) (neg_pos.mpr hqz_lt)).le
        (mul_pos (mul_pos hCz_pos hBz_pos) (neg_pos.mpr hqr_lt)).le hBC_sq
      linear_combination -hneg
    have hA_CB : Ar * (Cz * Bz) = Az * (Cr * Br) := by
      have hc1 : c + 1 ≠ 0 := by linarith [hc_pos]
      field_simp [hc1, hBr_pos.ne', hCr_pos.ne', hBz_pos.ne', hCz_pos.ne'] at hcos
      linear_combination -hcos
    have hA_eq : Ar * qz = Az * qr := by
      have hmul : Cz * Bz * (Ar * qz - Az * qr) = 0 := by
        linear_combination qz * hA_CB + Az * hBC_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_pos hCz_pos hBz_pos).ne')
    have hid_r : 2 * Ar + Br ^ 2 + Cr ^ 2 = (c - 1) ^ 2 := by rw [hb_r, hc_r]; dsimp [Ar]; ring
    have hid_z : 2 * Az + Bz ^ 2 + Cz ^ 2 = (c - 1) ^ 2 := by rw [hb_z, hc_z]; dsimp [Az]; ring
    have hqz_eq : qz = qr := mul_left_cancel₀ (pow_ne_zero 2 (by linarith [hc_gt] : c - 1 ≠ 0)) <|
      calc (c - 1) ^ 2 * qz = (2 * Ar + Br ^ 2 + Cr ^ 2) * qz := by rw [hid_r]
        _ = (2 * Az + Bz ^ 2 + Cz ^ 2) * qr := by linear_combination 2 * hA_eq + hB_eq + hC_eq
        _ = (c - 1) ^ 2 * qr := by rw [hid_z]
    have hB2 : Br ^ 2 = Bz ^ 2 := mul_right_cancel₀ hqr_lt.ne (hqz_eq ▸ hB_eq)
    have hC2 : Cr ^ 2 = Cz ^ 2 := mul_right_cancel₀ hqr_lt.ne (hqz_eq ▸ hC_eq)
    have hre_eq : rz.re = rr.re := by
      have hdiff : 2 * (c - 1) * (rz.re - rr.re) = 0 := by
        linear_combination (hb_r - hc_r) - (hb_z - hc_z) - (hB2 - hC2)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by linarith [hc_gt]))
    have hnm_eq : ‖rz‖ = ‖rr‖ := sq_eq_of_nonneg (norm_nonneg rz) (norm_nonneg rr) <| by
      linear_combination hb_r - hb_z - hB2 + 2 * hre_eq
    obtain ⟨k, hfix, hkr⟩ := exists_fixing_interior_smul hn hre_eq hnm_eq hqz_eq
    have hkb : k • bPt hn = bPt hn := ((fixing_verticalGeodesic_iff hn k).mp hfix).2.2
    exact ⟨g⁻¹ * k * f, by rw [mul_smul, mul_smul, hfp₁, hkb, ← hgq₁, inv_smul_smul],
      by rw [mul_smul, mul_smul, hfp₂, hfix t, ← hgq₂, inv_smul_smul],
      by rw [mul_smul, mul_smul, show f • p₃ = r from rfl, hkr, inv_smul_smul]⟩

private lemma exists_perm_boundary_first (p : Fin 3 → CSp n) :
    ∃ σ : Equiv.Perm (Fin 3),
      (∀ b : Boundary n, p (σ 1) = cB b → ∃ a : Boundary n, p (σ 0) = cB a) ∧
      (∀ b : Boundary n, p (σ 2) = cB b → ∃ a : Boundary n, p (σ 1) = cB a) := by
  have hnot : ∀ {x : Space n} {b : Boundary n}, cI x = cB b → False :=
    fun h ↦ coeInterior_ne_coeBoundary _ _ h
  rcases eq_coeInterior_or_coeBoundary (p 0) with ⟨x₀, h0⟩ | ⟨b₀, h0⟩ <;>
    rcases eq_coeInterior_or_coeBoundary (p 1) with ⟨x₁, h1⟩ | ⟨b₁, h1⟩ <;>
    rcases eq_coeInterior_or_coeBoundary (p 2) with ⟨x₂, h2⟩ | ⟨b₂, h2⟩
  · exact ⟨1, fun _ hb ↦ (hnot (h1.symm.trans hb)).elim,
      fun _ hb ↦ (hnot (h2.symm.trans hb)).elim⟩
  · exact ⟨Equiv.swap 0 2, fun _ hb ↦ (hnot (h1.symm.trans hb)).elim,
      fun _ hb ↦ (hnot (h0.symm.trans hb)).elim⟩
  · exact ⟨Equiv.swap 0 1, fun _ hb ↦ (hnot (h0.symm.trans hb)).elim,
      fun _ hb ↦ (hnot (h2.symm.trans hb)).elim⟩
  · exact ⟨Equiv.swap 0 2, fun _ _ ↦ ⟨b₂, h2⟩, fun _ hb ↦ (hnot (h0.symm.trans hb)).elim⟩
  · exact ⟨1, fun _ hb ↦ (hnot (h1.symm.trans hb)).elim,
      fun _ hb ↦ (hnot (h2.symm.trans hb)).elim⟩
  · exact ⟨Equiv.swap 1 2, fun _ _ ↦ ⟨b₀, h0⟩, fun _ hb ↦ (hnot (h1.symm.trans hb)).elim⟩
  · exact ⟨1, fun _ _ ↦ ⟨b₀, h0⟩, fun _ hb ↦ (hnot (h2.symm.trans hb)).elim⟩
  · exact ⟨1, fun _ _ ↦ ⟨b₀, h0⟩, fun _ _ ↦ ⟨b₁, h1⟩⟩

/-- Unified `Sp n`-congruence criterion for arbitrary pairwise distinct triples in `ClosedSpace n`:
`(p₁, p₂, p₃)` and `(q₁, q₂, q₃)` are `Sp n`-congruent iff after a simultaneous index permutation
placing boundary points before interior points, one of the four point-type characterizations holds.
-/
theorem exists_sp_smul_triple_closedSpace_iff (hn : 1 ≤ n) {p₁ p₂ p₃ q₁ q₂ q₃ : CSp n}
    (hp₁₂ : p₁ ≠ p₂) (hp₂₃ : p₂ ≠ p₃) (hp₁₃ : p₁ ≠ p₃)
    (hq₁₂ : q₁ ≠ q₂) (hq₂₃ : q₂ ≠ q₃) (hq₁₃ : q₁ ≠ q₃) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      ∃ σ : Equiv.Perm (Fin 3),
        let P := ![p₁, p₂, p₃] ∘ σ; let Q := ![q₁, q₂, q₃] ∘ σ
        (∃ b₁ b₂ b₃ c₁ c₂ c₃ : Boundary n,
          P 0 = cB b₁ ∧ P 1 = cB b₂ ∧ P 2 = cB b₃ ∧ Q 0 = cB c₁ ∧ Q 1 = cB c₂ ∧ Q 2 = cB c₃ ∧
          cartanAngle hn (P 0) (P 1) (P 2) = cartanAngle hn (Q 0) (Q 1) (Q 2)) ∨
        (∃ (b₁ b₂ c₁ c₂ : Boundary n) (x₃ y₃ : Space n),
          P 0 = cB b₁ ∧ P 1 = cB b₂ ∧ P 2 = cI x₃ ∧ Q 0 = cB c₁ ∧ Q 1 = cB c₂ ∧ Q 2 = cI y₃ ∧
          cartanAngle hn (P 0) (P 1) (P 2) = cartanAngle hn (Q 0) (Q 1) (Q 2) ∧
          bDist hn (qLineI (P 0) (P 1)) x₃ = bDist hn (qLineI (Q 0) (Q 1)) y₃) ∨
        (∃ (b₁ c₁ : Boundary n) (x₂ x₃ y₂ y₃ : Space n),
          P 0 = cB b₁ ∧ P 1 = cI x₂ ∧ P 2 = cI x₃ ∧ Q 0 = cB c₁ ∧ Q 1 = cI y₂ ∧ Q 2 = cI y₃ ∧
          bDist hn (qLineI (P 0) (P 1)) x₃ = bDist hn (qLineI (Q 0) (Q 1)) y₃ ∧
          bDist hn (qLineI (P 0) (P 2)) x₂ = bDist hn (qLineI (Q 0) (Q 2)) y₂ ∧
          bergmanDist hn x₂ x₃ = bergmanDist hn y₂ y₃ ∧
          horosphericalRatio hn b₁ x₂ x₃ = horosphericalRatio hn c₁ y₂ y₃) ∨
        (∃ x₁ x₂ x₃ y₁ y₂ y₃ : Space n,
          P 0 = cI x₁ ∧ P 1 = cI x₂ ∧ P 2 = cI x₃ ∧ Q 0 = cI y₁ ∧ Q 1 = cI y₂ ∧ Q 2 = cI y₃ ∧
          cartanAngle hn (P 0) (P 1) (P 2) = cartanAngle hn (Q 0) (Q 1) (Q 2) ∧
          bergmanDist hn x₁ x₂ = bergmanDist hn y₁ y₂ ∧
          bergmanDist hn x₁ x₃ = bergmanDist hn y₁ y₃ ∧
          bergmanDist hn x₂ x₃ = bergmanDist hn y₂ y₃) := by
  set p : Fin 3 → CSp n := ![p₁, p₂, p₃]; set q : Fin 3 → CSp n := ![q₁, q₂, q₃]
  have hp_inj : ∀ {i j : Fin 3}, i ≠ j → p i ≠ p j := fun {i j} hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
    | 0, 1 => exact hp₁₂ | 1, 0 => exact hp₁₂.symm | 1, 2 => exact hp₂₃
    | 2, 1 => exact hp₂₃.symm | 0, 2 => exact hp₁₃ | 2, 0 => exact hp₁₃.symm
  have hq_inj : ∀ {i j : Fin 3}, i ≠ j → q i ≠ q j := fun {i j} hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
    | 0, 1 => exact hq₁₂ | 1, 0 => exact hq₁₂.symm | 1, 2 => exact hq₂₃
    | 2, 1 => exact hq₂₃.symm | 0, 2 => exact hq₁₃ | 2, 0 => exact hq₁₃.symm
  constructor
  · rintro ⟨h, h0, h1, h2⟩
    have hall : ∀ i : Fin 3, h • p i = q i := fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2
    obtain ⟨σ, hord₁, hord₂⟩ := exists_perm_boundary_first p
    refine ⟨σ, ?_⟩; set P := p ∘ σ; set Q := q ∘ σ
    have hPQ : ∀ j : Fin 3, Q j = h • P j := fun j ↦ (hall (σ j)).symm
    rcases eq_coeInterior_or_coeBoundary (P 2) with ⟨x₃, hx₃⟩ | ⟨b₃, hb₃⟩
    · rcases eq_coeInterior_or_coeBoundary (P 1) with ⟨x₂, hx₂⟩ | ⟨b₂, hb₂⟩
      · rcases eq_coeInterior_or_coeBoundary (P 0) with ⟨x₁, hx₁⟩ | ⟨b₁, hb₁⟩
        · right; right; right
          exact ⟨x₁, x₂, x₃, h • x₁, h • x₂, h • x₃, hx₁, hx₂, hx₃,
            by rw [hPQ 0, hx₁, coeInterior_smul], by rw [hPQ 1, hx₂, coeInterior_smul],
            by rw [hPQ 2, hx₃, coeInterior_smul], by rw [hPQ 0, hPQ 1, hPQ 2, cartanAngle_smul],
            (bergmanDist_smul hn h x₁ x₂).symm, (bergmanDist_smul hn h x₁ x₃).symm,
            (bergmanDist_smul hn h x₂ x₃).symm⟩
        · right; right; left
          exact ⟨b₁, h • b₁, x₂, x₃, h • x₂, h • x₃, hb₁, hx₂, hx₃,
            by rw [hPQ 0, hb₁, coeBoundary_smul], by rw [hPQ 1, hx₂, coeInterior_smul],
            by rw [hPQ 2, hx₃, coeInterior_smul],
            by rw [hPQ 0, hPQ 1, bergmanInfDist_quatLineInterior_smul],
            by rw [hPQ 0, hPQ 2, bergmanInfDist_quatLineInterior_smul],
            (bergmanDist_smul hn h x₂ x₃).symm, (horosphericalRatio_smul hn h b₁ x₂ x₃).symm⟩
      · obtain ⟨b₁, hb₁⟩ := hord₁ b₂ hb₂; right; left
        have hb₁' : P 0 = cB b₁ := hb₁
        exact ⟨b₁, b₂, h • b₁, h • b₂, x₃, h • x₃, hb₁', hb₂, hx₃,
          by rw [hPQ 0, hb₁', coeBoundary_smul], by rw [hPQ 1, hb₂, coeBoundary_smul],
          by rw [hPQ 2, hx₃, coeInterior_smul], by rw [hPQ 0, hPQ 1, hPQ 2, cartanAngle_smul],
          by rw [hPQ 0, hPQ 1, bergmanInfDist_quatLineInterior_smul]⟩
    · obtain ⟨b₂, hb₂⟩ := hord₂ b₃ hb₃; obtain ⟨b₁, hb₁⟩ := hord₁ b₂ hb₂; left
      have hb₁' : P 0 = cB b₁ := hb₁; have hb₂' : P 1 = cB b₂ := hb₂
      exact ⟨b₁, b₂, b₃, h • b₁, h • b₂, h • b₃, hb₁', hb₂', hb₃,
        by rw [hPQ 0, hb₁', coeBoundary_smul], by rw [hPQ 1, hb₂', coeBoundary_smul],
        by rw [hPQ 2, hb₃, coeBoundary_smul], by rw [hPQ 0, hPQ 1, hPQ 2, cartanAngle_smul]⟩
  · rintro ⟨σ, hcases⟩
    have hp01 := hp_inj (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have hp12 := hp_inj (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have hp02 := hp_inj (σ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    have hq01 := hq_inj (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have hq12 := hq_inj (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have hq02 := hq_inj (σ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    suffices ∃ h : Sp n, h • p (σ 0) = q (σ 0) ∧ h • p (σ 1) = q (σ 1) ∧ h • p (σ 2) = q (σ 2) by
      obtain ⟨h, hh0, hh1, hh2⟩ := this
      have hσ : ∀ j : Fin 3, h • p (σ j) = q (σ j) := fun j ↦
        match j with | 0 => hh0 | 1 => hh1 | 2 => hh2
      have hi : ∀ i : Fin 3, h • p i = q i := fun i ↦ by simpa using hσ (σ.symm i)
      exact ⟨h, hi 0, hi 1, hi 2⟩
    rcases hcases with ⟨b₁, b₂, b₃, c₁, c₂, c₃, hb₁, hb₂, hb₃, hc₁, hc₂, hc₃, hang⟩ |
        ⟨b₁, b₂, c₁, c₂, x₃, y₃, hb₁, hb₂, hx₃, hc₁, hc₂, hy₃, hang, hd⟩ |
        ⟨b₁, c₁, x₂, x₃, y₂, y₃, hb₁, hx₂, hx₃, hc₁, hy₂, hy₃, hd1, hd2, hd3, hhr⟩ |
        ⟨x₁, x₂, x₃, y₁, y₂, y₃, hx₁, hx₂, hx₃, hy₁, hy₂, hy₃, hang, hd12, hd13, hd23⟩
    · simp only [Function.comp_apply] at hb₁ hb₂ hb₃ hc₁ hc₂ hc₃ hang
      rw [hb₁, hb₂, hb₃, hc₁, hc₂, hc₃] at hang; rw [hb₁, hb₂, hb₃, hc₁, hc₂, hc₃]
      obtain ⟨h, h1, h2, h3⟩ := (exists_sp_smul_triple_boundary_iff hn
        (fun e ↦ hp01 (hb₁.trans ((congrArg cB e).trans hb₂.symm)))
        (fun e ↦ hp12 (hb₂.trans ((congrArg cB e).trans hb₃.symm)))
        (fun e ↦ hp02 (hb₁.trans ((congrArg cB e).trans hb₃.symm)))
        (fun e ↦ hq01 (hc₁.trans ((congrArg cB e).trans hc₂.symm)))
        (fun e ↦ hq12 (hc₂.trans ((congrArg cB e).trans hc₃.symm)))
        (fun e ↦ hq02 (hc₁.trans ((congrArg cB e).trans hc₃.symm)))).mpr hang
      exact ⟨h, by simp [← coeBoundary_smul, h1], by simp [← coeBoundary_smul, h2],
        by simp [← coeBoundary_smul, h3]⟩
    · simp only [Function.comp_apply] at hb₁ hb₂ hx₃ hc₁ hc₂ hy₃ hang hd
      rw [hb₁, hb₂, hx₃, hc₁, hc₂, hy₃] at hang; rw [hb₁, hb₂, hc₁, hc₂] at hd
      rw [hb₁, hb₂, hx₃, hc₁, hc₂, hy₃]
      obtain ⟨h, h1, h2, h3⟩ := (exists_sp_smul_triple_two_boundary_one_interior_iff hn
        (fun e ↦ hp01 (hb₁.trans ((congrArg cB e).trans hb₂.symm)))
        (fun e ↦ hq01 (hc₁.trans ((congrArg cB e).trans hc₂.symm))) x₃ y₃).mpr ⟨hang, hd⟩
      exact ⟨h, by simp [← coeBoundary_smul, h1], by simp [← coeBoundary_smul, h2],
        by simp [← coeInterior_smul, h3]⟩
    · simp only [Function.comp_apply] at hb₁ hx₂ hx₃ hc₁ hy₂ hy₃ hd1 hd2
      rw [hb₁, hx₂, hc₁, hy₂] at hd1; rw [hb₁, hx₃, hc₁, hy₃] at hd2
      rw [hb₁, hx₂, hx₃, hc₁, hy₂, hy₃]
      obtain ⟨h, h1, h2, h3⟩ :=
        (exists_sp_smul_triple_one_boundary_two_interior_iff hn).mpr ⟨hd1, hd2, hd3, hhr⟩
      exact ⟨h, by simp [← coeBoundary_smul, h1], by simp [← coeInterior_smul, h2],
        by simp [← coeInterior_smul, h3]⟩
    · simp only [Function.comp_apply] at hx₁ hx₂ hx₃ hy₁ hy₂ hy₃ hang
      rw [hx₁, hx₂, hx₃, hy₁, hy₂, hy₃] at hang; rw [hx₁, hx₂, hx₃, hy₁, hy₂, hy₃]
      obtain ⟨h, h1, h2, h3⟩ := (exists_sp_smul_triple_interior_iff hn
        (fun e ↦ hp01 (hx₁.trans ((congrArg cI e).trans hx₂.symm)))).mpr ⟨hang, hd12, hd13, hd23⟩
      exact ⟨h, by simp [← coeInterior_smul, h1], by simp [← coeInterior_smul, h2],
        by simp [← coeInterior_smul, h3]⟩

/-- Geodesic-distance variant for two boundary points and one interior point: distance to the
$\mathbb{H}$-line can be replaced by distance to `geodesicRange hn p₁ p₂ hp₁₂`. -/
theorem exists_sp_smul_triple_two_boundary_one_interior_geodesicDist_iff (hn : 1 ≤ n)
    {p₁ p₂ q₁ q₂ : Boundary n} (hp₁₂ : p₁ ≠ p₂) (hq₁₂ : q₁ ≠ q₂) (p₃ q₃ : Space n) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      cartanAngle hn (cB p₁) (cB p₂) (cI p₃) = cartanAngle hn (cB q₁) (cB q₂) (cI q₃) ∧
      bDist hn (geodesicRange hn p₁ p₂ hp₁₂) p₃ = bDist hn (geodesicRange hn q₁ q₂ hq₁₂) q₃ := by
  rw [exists_sp_smul_triple_two_boundary_one_interior_iff hn hp₁₂ hq₁₂ p₃ q₃]
  refine and_congr_right fun hang ↦ ?_
  have htan := congrArg Real.tan hang
  rw [tan_cartanAngle_eq_sinh_bergmanInfDist_lineProj hn hp₁₂ p₃,
    tan_cartanAngle_eq_sinh_bergmanInfDist_lineProj hn hq₁₂ q₃] at htan
  have hd_proj := Real.sinh_injective htan
  have hc_pos := cosh_pos (bDist hn (geodesicRange hn q₁ q₂ hq₁₂) (lineProj hn q₁ q₂ hq₁₂ q₃) / 2)
  refine ⟨fun hdL ↦ cosh_half_sq_inj (bergmanInfDist_nonneg hn _ _) (bergmanInfDist_nonneg hn _ _)
      (by rw [cosh_half_bergmanInfDist_geodesicRange hn hp₁₂ p₃,
        cosh_half_bergmanInfDist_geodesicRange hn hq₁₂ q₃, hdL, hd_proj]),
    fun hdG ↦ cosh_half_sq_inj (bergmanInfDist_nonneg hn _ _) (bergmanInfDist_nonneg hn _ _) ?_⟩
  have hcG := congrArg (fun d ↦ cosh (d / 2)) hdG
  rw [cosh_half_bergmanInfDist_geodesicRange hn hp₁₂ p₃,
    cosh_half_bergmanInfDist_geodesicRange hn hq₁₂ q₃, hd_proj] at hcG
  rw [mul_right_cancel₀ hc_pos.ne' hcG]

private lemma hermQuad_vec3 (a b : ℍ[ℝ]) :
    hQ (![a, b, 1] : Fin 3 → ℍ[ℝ]) = 2 * a.re + ‖b‖ ^ 2 := by
  have hn : (1 : ℕ) ≤ 2 := by decide
  rw [hermQuad_eq_fin hn, Fin.sum_univ_one]
  have hm : (![a, b, 1] : Fin 3 → ℍ[ℝ]) (midIdx 0) = b := by rw [midIdx_def]; rfl
  have hl : (![a, b, 1] : Fin 3 → ℍ[ℝ]) (Fin.last 2) = 1 := rfl
  rw [hm, hl]; simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, re_star]
private lemma mkSpace2_stdLift_coord (a b : ℍ[ℝ]) (hv : IsNegative (![a, b, 1] : Fin 3 → ℍ[ℝ])) :
    let hn : 1 ≤ 2 := by decide
    stdLift hn (cI (mkSpace ![a, b, 1] hv)) = ![a, b, 1] ∧
      siegelCoord hn (cI (mkSpace ![a, b, 1] hv)) = ![a, b] := by
  intro hn
  have hL : stdLift hn (cI (mkSpace ![a, b, 1] hv)) = ![a, b, 1] :=
    (eq_stdLift_of_isLift_of_last_eq_one hn (isLift_iff.mpr ⟨hv.ne_zero, by
      rw [val_coeInterior, val_mkSpace]⟩) rfl).symm
  exact ⟨hL, funext fun i ↦ by fin_cases i <;> simp [siegelCoord_apply, hL]⟩

/-- Cross-type necessity witness in dimension `2`: `p₃ = (-1, √6/2) ∈ Space 2` and
`q₃ = (-1, √2 i) ∈ Boundary 2` both have Cartan angular invariant `0` with `(o, ∞)`, yet no
`f : Sp 2` maps `coeInterior p₃` to `coeBoundary q₃`. -/
theorem exists_two_boundary_closedSpace_cartanAngle_eq_not_congruent :
    let hn : 1 ≤ 2 := by decide
    ∃ (p₃ : Space 2) (q₃ : Boundary 2),
      siegelCoord hn (cI p₃) = ![-1, ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ])] ∧
      siegelCoord hn (cB q₃) = ![-1, ⟨0, Real.sqrt 2, 0, 0⟩] ∧
      cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cI p₃) = 0 ∧
      cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cB q₃) = 0 ∧
      ¬ ∃ f : Sp 2, f • cI p₃ = cB q₃ := by
  intro hn
  have hv_neg : IsNegative (![-1, ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ]), 1] : Fin 3 → ℍ[ℝ]) := by
    rw [isNegative_iff, hermQuad_vec3]; simp [Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hw_null : IsNull (![-1, ⟨0, Real.sqrt 2, 0, 0⟩, 1] : Fin 3 → ℍ[ℝ]) := by
    refine isNull_iff.mpr ⟨fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
    rw [hermQuad_vec3, q_norm_sq_coords]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hp_lift, hp_coord⟩ := mkSpace2_stdLift_coord (-1) ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ]) hv_neg
  set q₃ := mkBoundary ![-1, ⟨0, Real.sqrt 2, 0, 0⟩, 1] hw_null
  have hq_lift : stdLift hn (cB q₃) = ![-1, ⟨0, Real.sqrt 2, 0, 0⟩, 1] :=
    (eq_stdLift_of_isLift_of_last_eq_one hn (isLift_iff.mpr ⟨hw_null.ne_zero, by
      rw [val_coeBoundary, val_mkBoundary]⟩) rfl).symm
  have hq_ne : cB q₃ ≠ cB (iPt hn) := fun h ↦ one_ne_zero <| by
    have := congrFun (congrArg (stdLift hn) h) 2
    rwa [hq_lift, stdLift_infty, inftyLift_of_ne_zero (by decide)] at this
  refine ⟨mkSpace _ hv_neg, q₃, hp_coord,
    funext fun i ↦ by fin_cases i <;> simp [siegelCoord_apply, hq_lift], ?_, ?_, ?_⟩
  · rw [cartanAngle_def, stdLift_origin, stdLift_infty, liftCartanAngle_def,
      hermTriple_origin_infty_stdLift hn (coeInterior_ne_coeBoundary _ _), hp_lift]; simp
  · rw [cartanAngle_def, stdLift_origin, stdLift_infty, liftCartanAngle_def,
      hermTriple_origin_infty_stdLift hn hq_ne, hq_lift]; simp
  · rintro ⟨f, hf⟩; exact coeInterior_ne_coeBoundary (f • _) q₃ ((coeInterior_smul f _).trans hf)

/-- Interior necessity witness in `Space 2`: `p₃ = (-1, √6/2)` and `q₃ = basePoint _` share Cartan
angular invariant `0` with `(o, ∞)` yet are not `G_{o,∞}`-congruent. -/
theorem exists_two_boundary_one_interior_cartanAngle_eq_not_congruent :
    let hn : 1 ≤ 2 := by decide
    ∃ p₃ q₃ : Space 2,
      cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cI p₃) =
        cartanAngle hn (cB (oPt hn)) (cB (iPt hn)) (cI q₃) ∧
      ¬ ∃ h : Sp 2, h • oPt hn = oPt hn ∧ h • iPt hn = iPt hn ∧ h • p₃ = q₃ := by
  intro hn
  obtain ⟨p₃, _, hp_coord, _, hp_ang, _, _⟩ :=
    exists_two_boundary_closedSpace_cartanAngle_eq_not_congruent
  refine ⟨p₃, bPt hn, hp_ang.trans ?_, ?_⟩
  · symm; rw [cartanAngle_def, stdLift_origin, stdLift_infty, liftCartanAngle_def,
      hermTriple_origin_infty_stdLift hn (coeInterior_ne_coeBoundary _ _), stdLift_base,
      baseLift_def, Pi.add_apply, inftyLift_zero, originLift_of_ne_last (fin_zero_ne_last hn)]; simp
  · rintro ⟨h, ho, hi, hpq⟩
    obtain ⟨κ, _, hre, _, hmid⟩ := (exists_stabilizer_origin_infty_smul_eq_iff hn
      (coeInterior_ne_coeBoundary _ _) (coeInterior_ne_coeBoundary _ _)).mp
      ⟨h, ho, hi, (coeInterior_smul h p₃).symm.trans (congrArg cI hpq)⟩
    have hb0 : siegelCoord hn (cI (bPt hn)) ⟨0, hn⟩ = -1 := by
      rw [siegelCoord_zero_eq, stdLift_base, baseLift_def, Pi.add_apply, inftyLift_zero,
        originLift_of_ne_last (fin_zero_ne_last hn), add_zero]
    have hb1 : siegelCoord hn (cI (bPt hn)) ⟨1, by decide⟩ = 0 := by
      rw [siegelCoord_apply, stdLift_base, baseLift_def, Pi.add_apply,
        inftyLift_of_ne_zero (by decide), originLift_of_ne_last (by decide), add_zero]
    rw [show siegelCoord hn (cI p₃) ⟨0, hn⟩ = -1 by rw [hp_coord]; rfl, hb0] at hre
    simp only [re_neg, re_one] at hre
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at hmid; simp only [Fin.val_zero, zero_add] at hmid
    rw [hb1, show siegelCoord hn (cI p₃) ⟨1, by decide⟩ = ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ]) by
        rw [hp_coord]; rfl, show κ ^ 2 = 1 by linarith, one_mul, norm_zero, norm_coe,
      Real.norm_eq_abs, sq_abs] at hmid
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- Counterexample in `Space 2` showing that `p₃ = (-1 + i, √6/2)` and `q₃ = (-2/5 + i/5, √15/5)`
have equal distance to `L_{o, basePoint}`, equal Bergman distance to `basePoint`, and equal Cartan
angular invariant with `(o, basePoint)`, yet no `h : Sp 2` fixes `o` and `basePoint` and maps `p₃`
to `q₃`. -/
theorem exists_remark_4_2_counterexample :
    let hn : 1 ≤ 2 := by decide
    ∃ p₃ q₃ : Space 2,
      siegelCoord hn (cI p₃) = ![⟨-1, 1, 0, 0⟩, ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ])] ∧
      siegelCoord hn (cI q₃) = ![⟨-(2 / 5), 1 / 5, 0, 0⟩, ((Real.sqrt 15 / 5 : ℝ) : ℍ[ℝ])] ∧
      bDist hn (qLineI (cB (oPt hn)) (cI (bPt hn))) p₃ =
        bDist hn (qLineI (cB (oPt hn)) (cI (bPt hn))) q₃ ∧
      bergmanDist hn (bPt hn) p₃ = bergmanDist hn (bPt hn) q₃ ∧
      cartanAngle hn (cB (oPt hn)) (cI (bPt hn)) (cI p₃) =
        cartanAngle hn (cB (oPt hn)) (cI (bPt hn)) (cI q₃) ∧
      ¬ ∃ h : Sp 2, h • oPt hn = oPt hn ∧ h • bPt hn = bPt hn ∧ h • p₃ = q₃ := by
  intro hn
  set a : ℍ[ℝ] := ⟨-1, 1, 0, 0⟩; set b : ℍ[ℝ] := ((Real.sqrt 6 / 2 : ℝ) : ℍ[ℝ])
  set c : ℍ[ℝ] := ⟨-(2 / 5), 1 / 5, 0, 0⟩; set d : ℍ[ℝ] := ((Real.sqrt 15 / 5 : ℝ) : ℍ[ℝ])
  have hqv : hQ (![a, b, 1] : Fin 3 → ℍ[ℝ]) = -(1 / 2) := by
    rw [hermQuad_vec3]; simp [a, b, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hqw : hQ (![c, d, 1] : Fin 3 → ℍ[ℝ]) = -(1 / 5) := by
    rw [hermQuad_vec3]; simp [c, d, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]; norm_num
  have hv_neg : IsNegative (![a, b, 1] : Fin 3 → ℍ[ℝ]) := isNegative_iff.mpr (by linarith)
  have hw_neg : IsNegative (![c, d, 1] : Fin 3 → ℍ[ℝ]) := isNegative_iff.mpr (by linarith)
  obtain ⟨hp_lift, hp_coord⟩ := mkSpace2_stdLift_coord a b hv_neg
  obtain ⟨hq_lift, hq_coord⟩ := mkSpace2_stdLift_coord c d hw_neg
  set p₃ := mkSpace ![a, b, 1] hv_neg; set q₃ := mkSpace ![c, d, 1] hw_neg
  have ha_nsq : ‖a‖ ^ 2 = 2 := by rw [q_norm_sq_coords]; norm_num [a]
  have hc_nsq : ‖c‖ ^ 2 = 1 / 5 := by rw [q_norm_sq_coords]; norm_num [c]
  have ha_m1 : ‖a - 1‖ ^ 2 = 5 := by
    have h := q_norm_sub_coe_sq a 1; rw [coe_one, ha_nsq] at h; norm_num [a] at h; exact h
  have hc_m1 : ‖c - 1‖ ^ 2 = 2 := by
    have h := q_norm_sub_coe_sq c 1; rw [coe_one, hc_nsq] at h; norm_num [c] at h; exact h
  have htri_ob : ∀ x : Space 2, hermTriple (oL 2) (bL 2) (stdLift hn (cI x)) =
      (1 - stdLift hn (cI x) 0) * star (stdLift hn (cI x) 0) := fun x ↦ by
    have hbo : hF (bL 2) (oL 2) = -1 := by
      rw [hermForm_conj_symm, hermForm_originLift_baseLift hn]; simp
    have hxb : hF (stdLift hn (cI x)) (bL 2) = stdLift hn (cI x) 0 - 1 := by
      rw [baseLift_def, hermForm_add_right, hermForm_inftyLift_right hn,
        stdLift_last_of_interior hn x, hermForm_originLift_right hn]; abel
    have hox : hF (oL 2) (stdLift hn (cI x)) = star (stdLift hn (cI x) 0) := by
      rw [hermForm_conj_symm, hermForm_originLift_right hn]
    rw [hermTriple_def, hbo, hxb, hox, neg_one_mul, neg_sub]
  refine ⟨p₃, q₃, hp_coord, hq_coord, ?_, ?_, ?_, ?_⟩
  · rw [quatLineInterior_origin_basePoint hn]
    refine cosh_half_sq_inj (bergmanInfDist_nonneg hn _ _) (bergmanInfDist_nonneg hn _ _) ?_
    rw [cosh_half_bergmanInfDist_quatLineInterior_sq_paperEta hn
        (inftyPoint_ne_originPoint hn).symm,
      cosh_half_bergmanInfDist_quatLineInterior_sq_paperEta hn
        (inftyPoint_ne_originPoint hn).symm,
      re_paperEta_origin_infty hn p₃, re_paperEta_origin_infty hn q₃,
      hp_lift, hq_lift, hqv, hqw]; norm_num [a, c]
  · rw [← verticalGeodesic_zero hn]
    refine cosh_half_sq_inj (bergmanDist_nonneg hn _ _) (bergmanDist_nonneg hn _ _) ?_
    rw [cosh_half_bergmanDist_verticalGeodesic_sq hn 0 p₃,
      cosh_half_bergmanDist_verticalGeodesic_sq hn 0 q₃, exp_zero, coe_one, hp_lift, hq_lift,
      hqv, hqw]; simp only [Matrix.cons_val_zero, ha_m1, hc_m1]; norm_num
  · rw [cartanAngle_def, cartanAngle_def, stdLift_origin, stdLift_base, liftCartanAngle_def,
      liftCartanAngle_def, htri_ob p₃, htri_ob q₃, hp_lift, hq_lift]; congr 1
    have hre_q : ∀ q : ℍ[ℝ], ((1 - q) * star q).re = q.re - ‖q‖ ^ 2 := fun q ↦ by
      rw [sub_mul, one_mul, q_self_mul_star, re_sub, re_coe, re_star]
    have hnm_q : ∀ q : ℍ[ℝ], ‖(1 - q) * star q‖ = Real.sqrt (‖q - 1‖ ^ 2 * ‖q‖ ^ 2) := fun q ↦ by
      rw [norm_mul, _root_.norm_star, norm_sub_rev, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    simp only [Matrix.cons_val_zero]; rw [hre_q, hre_q, hnm_q, hnm_q, ha_nsq, hc_nsq, ha_m1, hc_m1]
    have hs : Real.sqrt (2 * (1 / 5)) = Real.sqrt 10 / 5 := by
      rw [show (2 : ℝ) * (1 / 5) = 10 / 5 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    rw [show (5 : ℝ) * 2 = 10 by norm_num, hs]; norm_num [a, c]; ring
  · rintro ⟨h, ho, hb, hpq⟩
    have hend : geodesicEndpoint hn (oPt hn) (bPt hn) = iPt hn :=
      (existsUnique_other_geodesic_endpoint hn (oPt hn) (bPt hn)).unique
        ⟨ne_geodesicEndpoint hn _ _, mem_geodesicRange_geodesicEndpoint hn _ _⟩
        ⟨(inftyPoint_ne_originPoint hn).symm, by
          rw [geodesicRange_origin_infty hn]; exact ⟨0, verticalGeodesic_zero hn⟩⟩
    have hi : h • iPt hn = iPt hn := by rw [← hend, smul_geodesicEndpoint, ho, hb]
    have hfix := (fixing_verticalGeodesic_iff hn h).mpr ⟨ho, hi, hb⟩
    have hre := ((exists_fixing_verticalGeodesic_smul_eq_iff hn (coeInterior_ne_coeBoundary _ _)
      (coeInterior_ne_coeBoundary _ _)).mp
      ⟨h, hfix, (coeInterior_smul h p₃).symm.trans (congrArg cI hpq)⟩).1
    rw [siegelCoord_zero_eq, siegelCoord_zero_eq, hp_lift, hq_lift] at hre
    norm_num [a, c] at hre

/-- Line-distance variant for interior triples: Cartan angular invariant equality can be replaced
by equality of `bergmanInfDist hn (quatLineInterior (coeInterior p₁) (coeInterior p₂)) p₃`. -/
theorem exists_sp_smul_triple_interior_lineDist_iff (hn : 1 ≤ n)
    {p₁ p₂ p₃ q₁ q₂ q₃ : Space n} (hp₁₂ : p₁ ≠ p₂) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      bDist hn (qLineI (cI p₁) (cI p₂)) p₃ = bDist hn (qLineI (cI q₁) (cI q₂)) q₃ ∧
      bergmanDist hn p₁ p₂ = bergmanDist hn q₁ q₂ ∧
      bergmanDist hn p₁ p₃ = bergmanDist hn q₁ q₃ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ := by
  constructor
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨by simp only [coeInterior_smul, bergmanInfDist_quatLineInterior_smul],
      (bergmanDist_smul hn h p₁ p₂).symm, (bergmanDist_smul hn h p₁ p₃).symm,
      (bergmanDist_smul hn h p₂ p₃).symm⟩
  · rintro ⟨hdL, hd₁₂, hd₁₃, hd₂₃⟩
    obtain ⟨f, hfp₁, hfp₂⟩ := exists_sp_smul_eq_pair_space hn p₁ p₂
    obtain ⟨g, hgq₁, hgq₂⟩ := exists_sp_smul_eq_pair_space hn q₁ q₂
    set t := bergmanDist hn p₁ p₂
    have ht_pos : 0 < t := lt_of_le_of_ne (bergmanDist_nonneg hn p₁ p₂)
      (fun h0 ↦ hp₁₂ ((bergmanDist_eq_zero_iff hn).mp h0.symm))
    rw [← hd₁₂] at hgq₂
    set r := f • p₃; set z := g • q₃
    obtain ⟨hqr_lt, _, _⟩ := interior_stdLift_zero_props hn r
    set c := exp t
    have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr ht_pos
    have h1 := origin_infty_lineDist_eq_imp hn <|
      calc bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) r
        _ = bDist hn (qLineI (f • cI p₁) (f • cI p₂)) (f • p₃) := by
            rw [← quatLineInterior_basePoint_verticalGeodesic hn ht_pos.ne', ← hfp₁, ← hfp₂,
              coeInterior_smul, coeInterior_smul]
        _ = bDist hn (qLineI (g • cI q₁) (g • cI q₂)) (g • q₃) := by
            rw [bergmanInfDist_quatLineInterior_smul, hdL, bergmanInfDist_quatLineInterior_smul]
        _ = bDist hn (qLineI (cB (oPt hn)) (cB (iPt hn))) z := by
            rw [← coeInterior_smul, ← coeInterior_smul, hgq₁, hgq₂,
              quatLineInterior_basePoint_verticalGeodesic hn ht_pos.ne']
    have h2 := verticalGeodesic_dist_eq_imp hn 0 (r := r) (z := z) <|
      calc bergmanDist hn (verticalGeodesic hn 0) r
        _ = bergmanDist hn (f • p₁) (f • p₃) := by rw [verticalGeodesic_zero hn, ← hfp₁]
        _ = bergmanDist hn (verticalGeodesic hn 0) z := by
            rw [bergmanDist_smul, hd₁₃, ← bergmanDist_smul hn g, hgq₁, verticalGeodesic_zero hn]
    rw [exp_zero] at h2
    have h3 := verticalGeodesic_dist_eq_imp hn t (r := r) (z := z) <|
      calc bergmanDist hn (verticalGeodesic hn t) r
        _ = bergmanDist hn (f • p₂) (f • p₃) := by rw [← hfp₂]
        _ = bergmanDist hn (verticalGeodesic hn t) z := by
            rw [bergmanDist_smul, hd₂₃, ← bergmanDist_smul hn g, hgq₂]
    rw [show exp t = c from rfl] at h3
    set rr := stdLift hn (cI r) 0; set rz := stdLift hn (cI z) 0
    set qr := hQ (stdLift hn (cI r)); set qz := hQ (stdLift hn (cI z))
    have hqz_eq : qz = qr := by
      have hcomb : (c ^ 2 - 1) * qz = (c ^ 2 - 1) * qr := by
        linear_combination h3 - h2 + 2 * (c - 1) * h1
      exact mul_left_cancel₀ (by nlinarith [hc_gt]) hcomb
    have hre_eq : rz.re = rr.re := by rw [hqz_eq] at h1; nlinarith [hqr_lt]
    have hnm_eq : ‖rz‖ = ‖rr‖ := by
      have h2' := mul_right_cancel₀ hqr_lt.ne (hqz_eq ▸ h2)
      have hsq : ‖rz‖ ^ 2 = ‖rr‖ ^ 2 := by linarith [h2', hre_eq]
      nlinarith [norm_nonneg rz, norm_nonneg rr, hsq]
    obtain ⟨k, hfix, hkr⟩ := exists_fixing_interior_smul hn hre_eq hnm_eq hqz_eq
    have hkb : k • bPt hn = bPt hn := ((fixing_verticalGeodesic_iff hn k).mp hfix).2.2
    exact ⟨g⁻¹ * k * f, by rw [mul_smul, mul_smul, hfp₁, hkb, ← hgq₁, inv_smul_smul],
      by rw [mul_smul, mul_smul, hfp₂, hfix t, ← hgq₂, inv_smul_smul],
      by rw [mul_smul, mul_smul, show f • p₃ = r from rfl, hkr, inv_smul_smul]⟩

/-- Swapped line-distance variant for interior triples: Cartan angular invariant equality can
equivalently be replaced by equality of
`bergmanInfDist hn (quatLineInterior (coeInterior p₁) (coeInterior p₃)) p₂`. -/
theorem exists_sp_smul_triple_interior_lineDist_swap_iff (hn : 1 ≤ n)
    {p₁ p₂ p₃ q₁ q₂ q₃ : Space n} (hp₁₃ : p₁ ≠ p₃) :
    (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      bDist hn (qLineI (cI p₁) (cI p₃)) p₂ = bDist hn (qLineI (cI q₁) (cI q₃)) q₂ ∧
      bergmanDist hn p₁ p₂ = bergmanDist hn q₁ q₂ ∧
      bergmanDist hn p₁ p₃ = bergmanDist hn q₁ q₃ ∧
      bergmanDist hn p₂ p₃ = bergmanDist hn q₂ q₃ := by
  have hswap : (∃ h : Sp n, h • p₁ = q₁ ∧ h • p₂ = q₂ ∧ h • p₃ = q₃) ↔
      ∃ h : Sp n, h • p₁ = q₁ ∧ h • p₃ = q₃ ∧ h • p₂ = q₂ := exists_congr fun _ ↦ by tauto
  rw [hswap, exists_sp_smul_triple_interior_lineDist_iff hn hp₁₃,
    bergmanDist_comm hn p₃ p₂, bergmanDist_comm hn q₃ q₂]
  tauto

end Papers.arxiv_1505_01240
