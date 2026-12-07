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
public import Papers.arxiv_1505_01240.CrossRatioIdentities
public import Papers.arxiv_1505_01240.QuaternionSimilarity
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity

/-!
# Congruence of Boundary Quadruples by Quaternionic Geometric Invariants

Geometric-invariant congruence criterion for pairwise distinct boundary quadruples in
$\partial\mathbf{H}_{\mathbb{H}}^n$ (`\label{thmcong}`, `main.tex:1068–1111`) in Wensheng Cao,
*Congruence classes of points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `ThmCongPrintedCond`, `thmCongPrintedCond_def`, `thmCongPrintedCond_smul`: the six geometric
  conditions printed in Theorem 5.6 (three cross-ratio similarities and three Cartan angular
  invariant equalities).
- `liftQuadImDet`, `quadImDet`, `quadImDet_smul_eq_zero_iff`, `quadImDet_eq_zero_of_dim_one`,
  `quadImDet_eq_zero_of_complexSlice`: the oriented imaginary triple determinant distinguishing the
  two $\mathrm{O}(3)$ chiral orientations of non-coplanar triples in $\mathrm{Im}(\mathbb{H})$.
- `quadruple_congruent_sp_iff`, `quadruple_congruent_psp_iff`: sharp geometric congruence theorem
  requiring `ThmCongPrintedCond` together with the fourth Cartan angular invariant
  $\mathbb{A}_{\mathbb{H}}(p_1, p_3, p_4)$.
- `quadruple_congruent_sp_of_imDet_eq_zero_iff`, `quadruple_congruent_sp_of_dim_one_iff`,
  `quadruple_congruent_sp_of_complexSlice_iff`: sufficiency of the six printed conditions when
  `quadImDet hn p = 0`, in dimension `n = 1`, or on complex slices.
- `exists_boundary_quadruples_thmcong_printed_not_congruent`: explicit $\mathrm{O}(3) \setminus
  \mathrm{SO}(3)$ reflection counterexample in `Boundary n` for every `2 ≤ n`.
- `exists_noncoplanar_congruent_boundary_quadruples`: non-vacuity witness of non-coplanar
  congruent quadruples (`2 ≤ n`).

## Formalization notes

- In `\label{thmcong}` (`main.tex:1068–1111`), conjugation by $\mathrm{Sp}(1)$ acts on
  $\mathrm{Im}(\mathbb{H}) \cong \mathbb{R}^3$ via $\mathrm{SO}(3)$ rather than $\mathrm{O}(3)$,
  so the six printed conditions `ThmCongPrintedCond` do not fix the sign of the imaginary triple
  determinant for non-coplanar configurations when `2 ≤ n`
  (`exists_boundary_quadruples_thmcong_printed_not_congruent`). Adjoining the fourth Cartan
  angular invariant $\mathbb{A}_{\mathbb{H}}(p_1, p_3, p_4)$ determines the sign of `imDet`
  (`quadruple_congruent_sp_iff`), while the six printed conditions suffice when `quadImDet = 0`,
  in dimension `n = 1`, or on complex slices.
- In `\label{w430}` (`main.tex:1097`), the denominator is printed with
  $|\langle \hat{\bf p}_4, \hat{\bf p}_3 \rangle|$ alongside numerator
  $\langle \hat{\bf p}_3, \hat{\bf p}_4 \rangle$.
-/

public section

open Matrix QuaternionicHyperbolic Real
open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "HQuad[" m "]" => Fin 4 → Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "hF" => hermForm
local notation "hQ" => hermQuad
local notation "vSc" => vecScale
local notation "cA" => cartanAngle
local notation "cR" => crossRatio

/-! ### 1. Private quaternion, `Fin`, and determinant helpers -/

private lemma fin_cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0) (hl : P (Fin.last n))
    (hm : ∀ k : Fin (n - 1), P (midIdx k)) (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0; · exact hi0 ▸ h0
  by_cases hil : i = Fin.last n; · exact hil ▸ hl
  have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have hl' : i.1 ≠ n := fun h ↦ hil (Fin.ext (by simp [h]))
  exact (Fin.ext (by simp [val_midIdx]; omega) : i = midIdx ⟨i.1 - 1, by omega⟩) ▸ hm _

private lemma fin_zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma qext {a b : ℍ[ℝ]} (h1 : a.re = b.re) (h2 : a.imI = b.imI) (h3 : a.imJ = b.imJ)
    (h4 : a.imK = b.imK) : a = b := QuaternionAlgebra.ext h1 h2 h3 h4

private lemma q_norm_sq_coords (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_inv_eq_smul_star (q : ℍ[ℝ]) : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq]

private lemma q_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

private lemma hermForm_originLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (originLift n) = z 0 := by
  rw [hermForm_eq_fin hn, originLift_last, originLift_of_ne_last (fin_zero_ne_last hn),
    Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]]; simp

private lemma hermForm_inftyLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (inftyLift n) = -z (Fin.last n) := by
  rw [hermForm_eq_fin hn, inftyLift_zero,
    Finset.sum_eq_zero fun k _ ↦ by simp [inftyLift_of_ne_zero (midIdx_ne_zero k)],
    inftyLift_of_ne_zero (fin_zero_ne_last hn).symm]; simp

private lemma hermForm_inftyLift_left_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF (inftyLift n) z = -star (z (Fin.last n)) := by
  rw [hermForm_conj_symm, hermForm_inftyLift_right_eq hn, star_neg]

private lemma hermForm_originLift_left_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF (originLift n) z = star (z 0) := by
  rw [hermForm_conj_symm, hermForm_originLift_right_eq hn]

private lemma imDet_smul_left (r : ℝ) (a b c : ℍ[ℝ]) : imDet (r • a) b c = r * imDet a b c := by
  rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma imDet_smul_mid (r : ℝ) (a b c : ℍ[ℝ]) : imDet a (r • b) c = r * imDet a b c := by
  rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma imDet_smul_right (r : ℝ) (a b c : ℍ[ℝ]) : imDet a b (r • c) = r * imDet a b c := by
  rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma imDet_swap_mid_right (a b c : ℍ[ℝ]) : imDet a c b = -imDet a b c := by
  rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma imDet_star_star_star (a b c : ℍ[ℝ]) :
    imDet (star a) (star b) (star c) = -imDet a b c := by
  rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma imDet_conj_nz {q : ℍ[ℝ]} (hq : q ≠ 0) (a b c : ℍ[ℝ]) :
    imDet (star q * a * q) (star q * b * q) (star q * c * q) = (‖q‖ ^ 2) ^ 3 * imDet a b c := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hu_nsq : Quaternion.normSq (‖q‖⁻¹ • q) = 1 := by
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self, ← sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hnq)]
  let u : unitary ℍ[ℝ] := ⟨‖q‖⁻¹ • q, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr hu_nsq⟩
  have hconj : ∀ x : ℍ[ℝ], star q * x * q = (‖q‖ ^ 2) • (star (u : ℍ[ℝ]) * x * (u : ℍ[ℝ])) :=
    fun x ↦ by
      have hsc : ‖q‖ ^ 2 * (‖q‖⁻¹ * ‖q‖⁻¹) = 1 := by field_simp [hnq]
      simp only [u, QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hsc,
        one_smul]
  rw [hconj a, hconj b, hconj c, imDet_smul_left, imDet_smul_mid, imDet_smul_right,
    imDet_conj_unitary u a b c]
  ring

private lemma imDet_sq_eq (a b c : ℍ[ℝ]) :
    imDet a b c ^ 2 =
      (‖a‖ ^ 2 - a.re ^ 2) * (‖b‖ ^ 2 - b.re ^ 2) * (‖c‖ ^ 2 - c.re ^ 2) +
        2 * ((a * star b).re - a.re * b.re) * ((a * star c).re - a.re * c.re) *
          ((b * star c).re - b.re * c.re) -
        (‖a‖ ^ 2 - a.re ^ 2) * ((b * star c).re - b.re * c.re) ^ 2 -
        (‖b‖ ^ 2 - b.re ^ 2) * ((a * star c).re - a.re * c.re) ^ 2 -
        (‖c‖ ^ 2 - c.re ^ 2) * ((a * star b).re - a.re * b.re) ^ 2 := by
  rw [imDet_def, Matrix.det_fin_three, q_norm_sq_coords a, q_norm_sq_coords b, q_norm_sq_coords c]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    QuaternionAlgebra.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-! ### 2. Printed Geometric Conditions and Intrinsic Imaginary Triple Determinant -/

/-- The six geometric conditions printed in Theorem 5.6 (`\label{thmcong}`, `main.tex:1072–1075`):
three quaternionic cross-ratio similarities and three Cartan angular invariant equalities. -/
def ThmCongPrintedCond {n : ℕ} (hn : 1 ≤ n) (p q : Fin 4 → Boundary n) : Prop :=
  IsSimilar (cR hn (cB (p 0)) (cB (p 1)) (cB (p 2)) (cB (p 3)))
      (cR hn (cB (q 0)) (cB (q 1)) (cB (q 2)) (cB (q 3))) ∧
    IsSimilar (cR hn (cB (p 0)) (cB (p 3)) (cB (p 2)) (cB (p 1)))
      (cR hn (cB (q 0)) (cB (q 3)) (cB (q 2)) (cB (q 1))) ∧
    IsSimilar (cR hn (cB (p 1)) (cB (p 3)) (cB (p 2)) (cB (p 0)))
      (cR hn (cB (q 1)) (cB (q 3)) (cB (q 2)) (cB (q 0))) ∧
    cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)) = cA hn (cB (q 0)) (cB (q 1)) (cB (q 2)) ∧
    cA hn (cB (p 0)) (cB (p 1)) (cB (p 3)) = cA hn (cB (q 0)) (cB (q 1)) (cB (q 3)) ∧
    cA hn (cB (p 1)) (cB (p 2)) (cB (p 3)) = cA hn (cB (q 1)) (cB (q 2)) (cB (q 3))

/-- Defining formula for `ThmCongPrintedCond`. -/
theorem thmCongPrintedCond_def {n : ℕ} (hn : 1 ≤ n) (p q : Fin 4 → Boundary n) :
    ThmCongPrintedCond hn p q ↔
      IsSimilar (cR hn (cB (p 0)) (cB (p 1)) (cB (p 2)) (cB (p 3)))
        (cR hn (cB (q 0)) (cB (q 1)) (cB (q 2)) (cB (q 3))) ∧
      IsSimilar (cR hn (cB (p 0)) (cB (p 3)) (cB (p 2)) (cB (p 1)))
        (cR hn (cB (q 0)) (cB (q 3)) (cB (q 2)) (cB (q 1))) ∧
      IsSimilar (cR hn (cB (p 1)) (cB (p 3)) (cB (p 2)) (cB (p 0)))
        (cR hn (cB (q 1)) (cB (q 3)) (cB (q 2)) (cB (q 0))) ∧
      cA hn (cB (p 0)) (cB (p 1)) (cB (p 2)) = cA hn (cB (q 0)) (cB (q 1)) (cB (q 2)) ∧
      cA hn (cB (p 0)) (cB (p 1)) (cB (p 3)) = cA hn (cB (q 0)) (cB (q 1)) (cB (q 3)) ∧
      cA hn (cB (p 1)) (cB (p 2)) (cB (p 3)) = cA hn (cB (q 1)) (cB (q 2)) (cB (q 3)) :=
  Iff.rfl

/-- `ThmCongPrintedCond` is invariant under independent `Sp n`-actions on `p` and `q`. -/
theorem thmCongPrintedCond_smul {n : ℕ} (hn : 1 ≤ n) (g₁ g₂ : Sp n) (p q : Fin 4 → Boundary n) :
    ThmCongPrintedCond hn (fun i ↦ g₁ • p i) (fun i ↦ g₂ • q i) ↔ ThmCongPrintedCond hn p q := by
  have hcr : ∀ a b c d e f g h : ClosedSpace n,
      (IsSimilar (cR hn (g₁ • a) (g₁ • b) (g₁ • c) (g₁ • d))
          (cR hn (g₂ • e) (g₂ • f) (g₂ • g) (g₂ • h)) ↔
        IsSimilar (cR hn a b c d) (cR hn e f g h)) := fun a b c d e f g h ↦
    ⟨fun hsim ↦ isSimilar_trans (isSimilar_crossRatio_smul hn g₁ _ _ _ _)
        (isSimilar_trans hsim (isSimilar_symm (isSimilar_crossRatio_smul hn g₂ _ _ _ _))),
      fun hsim ↦ isSimilar_trans (isSimilar_symm (isSimilar_crossRatio_smul hn g₁ _ _ _ _))
        (isSimilar_trans hsim (isSimilar_crossRatio_smul hn g₂ _ _ _ _))⟩
  simp only [thmCongPrintedCond_def, coeBoundary_smul, cartanAngle_smul, hcr]

/-- Oriented imaginary determinant `imDet` of the three homogeneous invariants
`⟨u₁, u₀⟩⟨u₂, u₁⟩⟨u₀, u₂⟩`, `⟨u₁, u₀⟩⟨u₃, u₁⟩⟨u₀, u₃⟩`, and
`⟨u₁, u₀⟩⟨u₁, u₂⟩⁻¹⟨u₃, u₂⟩⟨u₃, u₁⟩⁻¹⟨u₀, u₁⟩`, which transform by identical conjugation `star a₀ *
(_) * a₀` under right rescaling `uᵢ ↦ vSc (u i) (a i)`. -/
noncomputable def liftQuadImDet {n : ℕ} (u : HQuad[n]) : ℝ :=
  imDet (hermTriple (u 0) (u 1) (u 2)) (hermTriple (u 0) (u 1) (u 3))
    (hF (u 1) (u 0) * (hF (u 1) (u 2))⁻¹ * hF (u 3) (u 2) * (hF (u 3) (u 1))⁻¹ * hF (u 0) (u 1))

/-- Defining formula for `liftQuadImDet`. -/
theorem liftQuadImDet_def {n : ℕ} (u : HQuad[n]) :
    liftQuadImDet u =
      imDet (hermTriple (u 0) (u 1) (u 2)) (hermTriple (u 0) (u 1) (u 3))
        (hF (u 1) (u 0) * (hF (u 1) (u 2))⁻¹ * hF (u 3) (u 2) *
          (hF (u 3) (u 1))⁻¹ * hF (u 0) (u 1)) := by
  rfl

private lemma liftQuadImDet_origin_infty {n : ℕ} (hn : 1 ≤ n) {u : HQuad[n]}
    (hu0 : u 0 = originLift n) (hu1 : u 1 = inftyLift n)
    (hu2 : u 2 (Fin.last n) = 1) (hu3 : u 3 (Fin.last n) = 1) :
    liftQuadImDet u = -imDet (u 2 0) (u 3 0) (hF (u 2) (u 3)) := by
  rw [liftQuadImDet_def, hu0, hu1]
  simp only [hermTriple_def, hermForm_inftyLift_originLift hn, hermForm_originLift_inftyLift hn,
    hermForm_inftyLift_right_eq hn, hermForm_inftyLift_left_eq hn, hermForm_originLift_left_eq hn,
    hu2, hu3, star_one, inv_neg, inv_one, mul_neg, neg_neg, one_mul, mul_one]
  rw [hermForm_conj_symm (u 2) (u 3)]
  exact imDet_star_star_star (u 2 0) (u 3 0) (hF (u 2) (u 3))

/-- Intrinsic imaginary triple determinant `quadImDet` on `Boundary n` quadruples. -/
noncomputable def quadImDet {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n) : ℝ :=
  liftQuadImDet (fun i ↦ stdLift hn (cB (p i)))

/-- Defining formula for `quadImDet`. -/
theorem quadImDet_def {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n) :
    quadImDet hn p = liftQuadImDet (fun i ↦ stdLift hn (cB (p i))) := by
  rfl

private lemma liftQuadImDet_mulVec {n : ℕ} (g : Sp n) (u : HQuad[n]) :
    liftQuadImDet (fun i ↦ g.val *ᵥ u i) = liftQuadImDet u := by
  simp only [liftQuadImDet_def, hermForm_mulVec, hermTriple_mulVec]

private lemma liftQuadImDet_vecScale {n : ℕ} (u : HQuad[n]) {a : Fin 4 → ℍ[ℝ]}
    (ha : ∀ i, a i ≠ 0) :
    liftQuadImDet (fun i ↦ vSc (u i) (a i)) =
      (‖a 1‖ ^ 2 * ‖a 2‖ ^ 2) * (‖a 1‖ ^ 2 * ‖a 3‖ ^ 2) * (‖a 0‖ ^ 2) ^ 3 * liftQuadImDet u := by
  let S := hF (u 1) (u 0) * (hF (u 1) (u 2))⁻¹ * hF (u 3) (u 2) *
    (hF (u 3) (u 1))⁻¹ * hF (u 0) (u 1)
  have hS_sc : hF (vSc (u 1) (a 1)) (vSc (u 0) (a 0)) *
      (hF (vSc (u 1) (a 1)) (vSc (u 2) (a 2)))⁻¹ *
      hF (vSc (u 3) (a 3)) (vSc (u 2) (a 2)) *
      (hF (vSc (u 3) (a 3)) (vSc (u 1) (a 1)))⁻¹ *
      hF (vSc (u 0) (a 0)) (vSc (u 1) (a 1)) = star (a 0) * S * a 0 := by
    simp only [hermForm_vecScale_left, hermForm_vecScale_right, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel_left₀ (ha 1), mul_inv_cancel_left₀ (ha 3),
      inv_mul_cancel_left₀ (star_ne_zero.mpr (ha 1)),
      inv_mul_cancel_left₀ (star_ne_zero.mpr (ha 2)), S]
  rw [liftQuadImDet_def, liftQuadImDet_def, hermTriple_vecScale, hermTriple_vecScale, hS_sc]
  simp only [norm_mul, mul_pow]
  rw [imDet_smul_left, imDet_smul_mid, imDet_conj_nz (ha 0)]
  ring

/-- Vanishing of `quadImDet` is invariant under the diagonal action of `Sp n`. -/
theorem quadImDet_smul_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (g : Sp n) (p : Fin 4 → Boundary n) :
    quadImDet hn (fun i ↦ g • p i) = 0 ↔ quadImDet hn p = 0 := by
  choose a ha hveq using fun i : Fin 4 ↦
    (isLift_stdLift hn (cB (g • p i))).eq_vecScale
      (coeBoundary_smul g (p i) ▸ (isLift_stdLift hn (cB (p i))).smul g)
  have hfun : (fun i ↦ g.val *ᵥ stdLift hn (cB (p i))) =
      fun i ↦ vSc (stdLift hn (cB (g • p i))) (a i) := funext hveq
  have heq : quadImDet hn p =
      (‖a 1‖ ^ 2 * ‖a 2‖ ^ 2) * (‖a 1‖ ^ 2 * ‖a 3‖ ^ 2) * (‖a 0‖ ^ 2) ^ 3 *
        quadImDet hn (fun i ↦ g • p i) := by
    rw [quadImDet_def, ← liftQuadImDet_mulVec g, hfun, liftQuadImDet_vecScale _ ha, quadImDet_def]
  rw [heq, mul_eq_zero]
  have hpos : (‖a 1‖ ^ 2 * ‖a 2‖ ^ 2) * (‖a 1‖ ^ 2 * ‖a 3‖ ^ 2) * (‖a 0‖ ^ 2) ^ 3 ≠ 0 := by
    have h0 : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr (ha 0)
    have h1 : ‖a 1‖ ≠ 0 := norm_ne_zero_iff.mpr (ha 1)
    have h2 : ‖a 2‖ ≠ 0 := norm_ne_zero_iff.mpr (ha 2)
    have h3 : ‖a 3‖ ≠ 0 := norm_ne_zero_iff.mpr (ha 3)
    positivity
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hpos⟩

/-- In dimension `n = 1`, `quadImDet` vanishes identically on every boundary quadruple. -/
theorem quadImDet_eq_zero_of_dim_one (p : Fin 4 → Boundary 1) :
    quadImDet (by decide : 1 ≤ 1) p = 0 := by
  by_cases hp01 : p 0 = p 1
  · rw [quadImDet_def, liftQuadImDet_def, hp01]
    simp only [hermTriple_def, hermForm_self_eq_coe,
      (isLift_stdLift (by decide : 1 ≤ 1) (cB (p 1))).isNull_of_boundary.hermQuad_eq_zero,
      Quaternion.coe_zero, zero_mul, imDet_def, QuaternionAlgebra.imI_zero,
      QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, Matrix.det_fin_three]
    simp
  · obtain ⟨g, hg0, hg1⟩ := exists_sp_smul_eq_pair_boundary (by decide : 1 ≤ 1) hp01
    rw [← quadImDet_smul_eq_zero_iff (by decide : 1 ≤ 1) g p]
    set q := fun i ↦ g • p i
    by_cases h2inf : q 2 = inftyPoint (by decide : 1 ≤ 1)
    · rw [quadImDet_def, liftQuadImDet_def, show q 1 = inftyPoint (by decide : 1 ≤ 1) from hg1,
        h2inf]
      simp only [hermTriple_def, hermForm_self_eq_coe,
        (isLift_stdLift (by decide : 1 ≤ 1)
          (cB (inftyPoint (by decide : 1 ≤ 1)))).isNull_of_boundary.hermQuad_eq_zero,
        Quaternion.coe_zero, mul_zero, zero_mul, imDet_def, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, Matrix.det_fin_three]
      simp
    by_cases h3inf : q 3 = inftyPoint (by decide : 1 ≤ 1)
    · rw [quadImDet_def, liftQuadImDet_def, show q 1 = inftyPoint (by decide : 1 ≤ 1) from hg1,
        h3inf]
      simp only [hermTriple_def, hermForm_self_eq_coe,
        (isLift_stdLift (by decide : 1 ≤ 1)
          (cB (inftyPoint (by decide : 1 ≤ 1)))).isNull_of_boundary.hermQuad_eq_zero,
        Quaternion.coe_zero, mul_zero, zero_mul, imDet_def, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, Matrix.det_fin_three]
      simp
    have hq2_ne : cB (q 2) ≠ cB (inftyPoint (by decide : 1 ≤ 1)) :=
      fun h ↦ h2inf (coeBoundary_injective 1 h)
    have hq3_ne : cB (q 3) ≠ cB (inftyPoint (by decide : 1 ≤ 1)) :=
      fun h ↦ h3inf (coeBoundary_injective 1 h)
    set p2 := stdLift (by decide : 1 ≤ 1) (cB (q 2))
    set p3 := stdLift (by decide : 1 ≤ 1) (cB (q 3))
    have hempty : (Finset.univ : Finset (Fin (1 - 1))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun k ↦ by have hk := k.isLt; simp at hk⟩
    have hp2_re : (p2 0).re = 0 := by
      have hq := hermQuad_stdLift_eq (by decide : 1 ≤ 1) hq2_ne
      rw [(isLift_stdLift (by decide : 1 ≤ 1) (cB (q 2))).isNull_of_boundary.hermQuad_eq_zero] at hq
      rw [hempty, Finset.sum_empty, add_zero] at hq; linarith
    have hp3_re : (p3 0).re = 0 := by
      have hq := hermQuad_stdLift_eq (by decide : 1 ≤ 1) hq3_ne
      rw [(isLift_stdLift (by decide : 1 ≤ 1) (cB (q 3))).isNull_of_boundary.hermQuad_eq_zero] at hq
      rw [hempty, Finset.sum_empty, add_zero] at hq; linarith
    have ha_eq : hF p2 p3 = p2 0 + star (p3 0) := by
      dsimp only [p2, p3]
      rw [hermForm_eq_fin (by decide : 1 ≤ 1),
        stdLift_last_eq_one_of_ne_infty (by decide : 1 ≤ 1) hq2_ne,
        stdLift_last_eq_one_of_ne_infty (by decide : 1 ≤ 1) hq3_ne, hempty, Finset.sum_empty]
      simp [add_comm]
    have h0 : stdLift (by decide : 1 ≤ 1) (cB (q 0)) = originLift 1 := by
      rw [show q 0 = originPoint (by decide : 1 ≤ 1) from hg0, stdLift_origin]
    have h1 : stdLift (by decide : 1 ≤ 1) (cB (q 1)) = inftyLift 1 := by
      rw [show q 1 = inftyPoint (by decide : 1 ≤ 1) from hg1, stdLift_infty]
    rw [quadImDet_def, liftQuadImDet_origin_infty (by decide : 1 ≤ 1) h0 h1
      (stdLift_last_eq_one_of_ne_infty (by decide : 1 ≤ 1) hq2_ne)
      (stdLift_last_eq_one_of_ne_infty (by decide : 1 ≤ 1) hq3_ne)]
    change -imDet (p2 0) (p3 0) (hF p2 p3) = 0
    rw [ha_eq, imDet_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
      QuaternionAlgebra.imK_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- On any complex-slice quadruple (where `imJ = 0` and `imK = 0` in all standard lifts),
`quadImDet` vanishes identically. -/
theorem quadImDet_eq_zero_of_complexSlice {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → Boundary n)
    (hslice : ∀ i : Fin 4, ∀ m : Fin (n + 1),
      (stdLift hn (cB (p i)) m).imJ = 0 ∧ (stdLift hn (cB (p i)) m).imK = 0) :
    quadImDet hn p = 0 := by
  have hmul : ∀ {x y : ℍ[ℝ]}, (x.imJ = 0 ∧ x.imK = 0) → (y.imJ = 0 ∧ y.imK = 0) →
      (star y * x).imJ = 0 ∧ (star y * x).imK = 0 := fun ⟨hxJ, hxK⟩ ⟨hyJ, hyK⟩ ↦ by
    simp [hxJ, hxK, hyJ, hyK]
  have hadd : ∀ {x y : ℍ[ℝ]}, (x.imJ = 0 ∧ x.imK = 0) → (y.imJ = 0 ∧ y.imK = 0) →
      (x + y).imJ = 0 ∧ (x + y).imK = 0 := fun ⟨hxJ, hxK⟩ ⟨hyJ, hyK⟩ ↦ by
    simp [hxJ, hxK, hyJ, hyK]
  have hJK : ∀ i j : Fin 4,
      (hF (stdLift hn (cB (p i))) (stdLift hn (cB (p j)))).imJ = 0 ∧
      (hF (stdLift hn (cB (p i))) (stdLift hn (cB (p j)))).imK = 0 := by
    intro i j; rw [hermForm_eq_fin hn]
    refine hadd (hadd (hmul (hslice i (Fin.last n)) (hslice j 0)) ?_)
      (hmul (hslice i 0) (hslice j (Fin.last n)))
    exact Finset.sum_induction _ (fun q : ℍ[ℝ] ↦ q.imJ = 0 ∧ q.imK = 0)
      (fun _ _ ha hb ↦ hadd ha hb) ⟨rfl, rfl⟩
      fun k _ ↦ hmul (hslice i (midIdx k)) (hslice j (midIdx k))
  have hT : ∀ i j k : Fin 4,
      (hermTriple (stdLift hn (cB (p i))) (stdLift hn (cB (p j)))
        (stdLift hn (cB (p k)))).imJ = 0 := by
    intro i j k; obtain ⟨h1J, h1K⟩ := hJK j i; obtain ⟨h2J, h2K⟩ := hJK k j
    obtain ⟨h3J, h3K⟩ := hJK i k
    simp [hermTriple_def, h1J, h1K, h2J, h2K, h3J, h3K]
  rw [quadImDet_def, liftQuadImDet_def, imDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hT 0 1 2, hT 0 1 3]
  have hS : (hF (stdLift hn (cB (p 1))) (stdLift hn (cB (p 0))) *
      (hF (stdLift hn (cB (p 1))) (stdLift hn (cB (p 2))))⁻¹ *
      hF (stdLift hn (cB (p 3))) (stdLift hn (cB (p 2))) *
      (hF (stdLift hn (cB (p 3))) (stdLift hn (cB (p 1))))⁻¹ *
      hF (stdLift hn (cB (p 0))) (stdLift hn (cB (p 1)))).imJ = 0 := by
    have hinv : ∀ {q : ℍ[ℝ]}, q.imJ = 0 → q.imK = 0 → q⁻¹.imJ = 0 ∧ q⁻¹.imK = 0 := by
      intro q hJ hK; rw [q_inv_eq_smul_star]; simp [hJ, hK]
    obtain ⟨h01J, h01K⟩ := hJK 0 1; obtain ⟨h10J, h10K⟩ := hJK 1 0
    obtain ⟨h12J, h12K⟩ := hinv (hJK 1 2).1 (hJK 1 2).2
    obtain ⟨h32J, h32K⟩ := hJK 3 2; obtain ⟨h31J, h31K⟩ := hinv (hJK 3 1).1 (hJK 3 1).2
    simp [h01J, h01K, h10J, h10K, h12J, h12K, h32J, h32K, h31J, h31K]
  rw [hS]; ring

/-! ### 3. Main Congruence Theorem and Sharp Orientations -/

private lemma congruent_of_origin_infty_aligned {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j)
    (hq : Pairwise fun i j ↦ q i ≠ q j)
    (hp0 : p 0 = originPoint hn) (hp1 : p 1 = inftyPoint hn)
    (hq0 : q 0 = originPoint hn) (hq1 : q 1 = inftyPoint hn)
    (hcond : ThmCongPrintedCond hn p q)
    (hdetOrAngle :
      let r₁ := stdLift hn (cB (p 2)) 0
      let s₁ := stdLift hn (cB (p 3)) 0
      let a := hF (stdLift hn (cB (p 2))) (stdLift hn (cB (p 3)))
      let z₁ := stdLift hn (cB (q 2)) 0
      let w₁ := stdLift hn (cB (q 3)) 0
      let b := hF (stdLift hn (cB (q 2))) (stdLift hn (cB (q 3)))
      imDet r₁ s₁ a = imDet ((‖r₁‖ / ‖z₁‖) • z₁) ((‖r₁‖ / ‖z₁‖) • w₁) ((‖r₁‖ / ‖z₁‖) • b) ∨
        cA hn (cB (p 0)) (cB (p 2)) (cB (p 3)) = cA hn (cB (q 0)) (cB (q 2)) (cB (q 3))) :
    ∃ h : Sp n, ∀ i, h • p i = q i := by
  have hp2_inf : p 2 ≠ inftyPoint hn := hp1 ▸ hp (by decide : (2 : Fin 4) ≠ 1)
  have hp3_inf : p 3 ≠ inftyPoint hn := hp1 ▸ hp (by decide : (3 : Fin 4) ≠ 1)
  have hq2_inf : q 2 ≠ inftyPoint hn := hq1 ▸ hq (by decide : (2 : Fin 4) ≠ 1)
  have hq3_inf : q 3 ≠ inftyPoint hn := hq1 ▸ hq (by decide : (3 : Fin 4) ≠ 1)
  have hp2_ne : cB (p 2) ≠ cB (inftyPoint hn) := fun h ↦ hp2_inf (coeBoundary_injective n h)
  have hp3_ne : cB (p 3) ≠ cB (inftyPoint hn) := fun h ↦ hp3_inf (coeBoundary_injective n h)
  have hq2_ne : cB (q 2) ≠ cB (inftyPoint hn) := fun h ↦ hq2_inf (coeBoundary_injective n h)
  have hq3_ne : cB (q 3) ≠ cB (inftyPoint hn) := fun h ↦ hq3_inf (coeBoundary_injective n h)
  set p₂ := stdLift hn (cB (p 2)); set p₃ := stdLift hn (cB (p 3))
  set q₂ := stdLift hn (cB (q 2)); set q₃ := stdLift hn (cB (q 3))
  set r₁ := p₂ 0; set s₁ := p₃ 0; set a := hF p₂ p₃
  set z₁ := q₂ 0; set w₁ := q₃ 0; set b := hF q₂ q₃
  have hp₂l : p₂ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hp2_ne
  have hp₃l : p₃ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hp3_ne
  have hq₂l : q₂ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq2_ne
  have hq₃l : q₃ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq3_ne
  have hp2_o : hF p₂ (originLift n) = r₁ := hermForm_originLift_right_eq hn p₂
  have hp3_o : hF p₃ (originLift n) = s₁ := hermForm_originLift_right_eq hn p₃
  have hq2_o : hF q₂ (originLift n) = z₁ := hermForm_originLift_right_eq hn q₂
  have hq3_o : hF q₃ (originLift n) = w₁ := hermForm_originLift_right_eq hn q₃
  have hr₁_ne : r₁ ≠ 0 := by
    rw [← hp2_o, ← stdLift_origin hn, ← hp0]
    exact hermForm_ne_zero_of_ne hn
      (fun h ↦ hp (by decide : (0 : Fin 4) ≠ 2) (coeBoundary_injective n h).symm)
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have hs₁_ne : s₁ ≠ 0 := by
    rw [← hp3_o, ← stdLift_origin hn, ← hp0]
    exact hermForm_ne_zero_of_ne hn
      (fun h ↦ hp (by decide : (0 : Fin 4) ≠ 3) (coeBoundary_injective n h).symm)
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have hz₁_ne : z₁ ≠ 0 := by
    rw [← hq2_o, ← stdLift_origin hn, ← hq0]
    exact hermForm_ne_zero_of_ne hn
      (fun h ↦ hq (by decide : (0 : Fin 4) ≠ 2) (coeBoundary_injective n h).symm)
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have hw₁_ne : w₁ ≠ 0 := by
    rw [← hq3_o, ← stdLift_origin hn, ← hq0]
    exact hermForm_ne_zero_of_ne hn
      (fun h ↦ hq (by decide : (0 : Fin 4) ≠ 3) (coeBoundary_injective n h).symm)
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have ha_ne : a ≠ 0 :=
    hermForm_ne_zero_of_ne hn (fun h ↦ hp (by decide : (2 : Fin 4) ≠ 3) (coeBoundary_injective n h))
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have hb_ne : b ≠ 0 :=
    hermForm_ne_zero_of_ne hn (fun h ↦ hq (by decide : (2 : Fin 4) ≠ 3) (coeBoundary_injective n h))
      (isLift_stdLift hn _) (isLift_stdLift hn _)
  have hnr : 0 < ‖r₁‖ := norm_pos_iff.mpr hr₁_ne
  have hns : 0 < ‖s₁‖ := norm_pos_iff.mpr hs₁_ne
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
  have hnw : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  set κ : ℝ := ‖r₁‖ / ‖z₁‖
  have hκ_pos : 0 < κ := div_pos hnr hnz
  rcases hcond with ⟨hcr1, hcr2, hcr3, hang123, hang124, hang234⟩
  have hcr1_p : cR hn (cB (p 0)) (cB (p 1)) (cB (p 2)) (cB (p 3)) = r₁ * s₁⁻¹ := by
    rw [hp0, hp1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_originLift_right_eq hn, hermForm_originLift_right_eq hn,
      hermForm_inftyLift_right_eq hn, hermForm_inftyLift_right_eq hn,
      stdLift_last_eq_one_of_ne_infty hn hp2_ne, stdLift_last_eq_one_of_ne_infty hn hp3_ne]
    simp [r₁, s₁, p₂, p₃]
  have hcr1_q : cR hn (cB (q 0)) (cB (q 1)) (cB (q 2)) (cB (q 3)) = z₁ * w₁⁻¹ := by
    rw [hq0, hq1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_originLift_right_eq hn, hermForm_originLift_right_eq hn,
      hermForm_inftyLift_right_eq hn, hermForm_inftyLift_right_eq hn,
      stdLift_last_eq_one_of_ne_infty hn hq2_ne, stdLift_last_eq_one_of_ne_infty hn hq3_ne]
    simp [z₁, w₁, q₂, q₃]
  have hcr2_p : cR hn (cB (p 0)) (cB (p 3)) (cB (p 2)) (cB (p 1)) = r₁ * a⁻¹ := by
    rw [hp0, hp1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_originLift_right_eq hn, hermForm_inftyLift_originLift hn,
      hermForm_conj_symm _ (inftyLift n), hermForm_inftyLift_right_eq hn,
      stdLift_last_eq_one_of_ne_infty hn hp3_ne]
    simp [a, r₁, p₂, p₃]
  have hcr2_q : cR hn (cB (q 0)) (cB (q 3)) (cB (q 2)) (cB (q 1)) = z₁ * b⁻¹ := by
    rw [hq0, hq1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_originLift_right_eq hn, hermForm_inftyLift_originLift hn,
      hermForm_conj_symm _ (inftyLift n), hermForm_inftyLift_right_eq hn,
      stdLift_last_eq_one_of_ne_infty hn hq3_ne]
    simp [b, z₁, q₂, q₃]
  have hcr3_p : cR hn (cB (p 1)) (cB (p 3)) (cB (p 2)) (cB (p 0)) = a⁻¹ * star s₁ := by
    rw [hp0, hp1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_inftyLift_right_eq hn, stdLift_last_eq_one_of_ne_infty hn hp2_ne,
      hermForm_originLift_inftyLift hn, hermForm_conj_symm _ (originLift n),
      hermForm_originLift_right_eq hn]
    simp [a, s₁, p₂, p₃]
  have hcr3_q : cR hn (cB (q 1)) (cB (q 3)) (cB (q 2)) (cB (q 0)) = b⁻¹ * star w₁ := by
    rw [hq0, hq1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
      hermForm_inftyLift_right_eq hn, stdLift_last_eq_one_of_ne_infty hn hq2_ne,
      hermForm_originLift_inftyLift hn, hermForm_conj_symm _ (originLift n),
      hermForm_originLift_right_eq hn]
    simp [b, w₁, q₂, q₃]
  rw [hcr1_p, hcr1_q, isSimilar_iff] at hcr1
  rw [hcr2_p, hcr2_q, isSimilar_iff] at hcr2
  rw [hcr3_p, hcr3_q, isSimilar_iff] at hcr3
  have hns_eq : ‖s₁‖ = κ * ‖w₁‖ := by
    have h := hcr1.2; rw [norm_mul, norm_mul, norm_inv, norm_inv] at h
    dsimp only [κ]; field_simp [hnr.ne', hns.ne', hnz.ne', hnw.ne'] at h ⊢; linarith
  have hna_eq : ‖a‖ = κ * ‖b‖ := by
    have h := hcr2.2; rw [norm_mul, norm_mul, norm_inv, norm_inv] at h
    dsimp only [κ]; field_simp [hnr.ne', hna.ne', hnz.ne', hnb.ne'] at h ⊢; linarith
  have hnr_eq : ‖r₁‖ = ‖κ • z₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]; dsimp only [κ]; field_simp [hnz.ne']
  have hns_eq' : ‖s₁‖ = ‖κ • w₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, hns_eq]
  have hna_eq' : ‖a‖ = ‖κ • b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, hna_eq]
  have hre_r : r₁.re = (κ • z₁).re := by
    have hc := congrArg Real.cos hang123
    rw [hp0, hp1, hq0, hq1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
        (isLift_stdLift hn _),
      cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
      stdLift_origin, stdLift_infty, hermTriple_origin_infty_stdLift hn hp2_ne,
      hermTriple_origin_infty_stdLift hn hq2_ne] at hc
    simp only [Quaternion.re_star, _root_.norm_star] at hc
    change -(r₁.re) / ‖r₁‖ = -(z₁.re) / ‖z₁‖ at hc
    rw [neg_div, neg_div, neg_inj] at hc
    rw [QuaternionAlgebra.re_smul, smul_eq_mul]
    dsimp only [κ]; field_simp [hnr.ne', hnz.ne'] at hc ⊢; linarith only [hc]
  have hre_s : s₁.re = (κ • w₁).re := by
    have hc := congrArg Real.cos hang124
    rw [hp0, hp1, hq0, hq1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
        (isLift_stdLift hn _),
      cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
      stdLift_origin, stdLift_infty, hermTriple_origin_infty_stdLift hn hp3_ne,
      hermTriple_origin_infty_stdLift hn hq3_ne] at hc
    simp only [Quaternion.re_star, _root_.norm_star] at hc
    change -(s₁.re) / ‖s₁‖ = -(w₁.re) / ‖w₁‖ at hc
    rw [neg_div, neg_div, neg_inj] at hc
    rw [QuaternionAlgebra.re_smul, smul_eq_mul]
    calc s₁.re = ‖s₁‖ * (s₁.re / ‖s₁‖) := by field_simp [hns.ne']
      _ = ‖s₁‖ * (w₁.re / ‖w₁‖) := by rw [hc]
      _ = (κ * ‖w₁‖) * (w₁.re / ‖w₁‖) := by rw [hns_eq]
      _ = κ * w₁.re := by field_simp [hnw.ne']
  have hre_a : a.re = (κ • b).re := by
    have hc := congrArg Real.cos hang234
    have hTp : hermTriple (inftyLift n) p₂ p₃ = star a := by
      rw [hermTriple_def, hermForm_inftyLift_right_eq hn, hp₂l, hermForm_conj_symm p₂ p₃,
        hermForm_conj_symm p₃ (inftyLift n), hermForm_inftyLift_right_eq hn, hp₃l]
      simp [a]
    have hTq : hermTriple (inftyLift n) q₂ q₃ = star b := by
      rw [hermTriple_def, hermForm_inftyLift_right_eq hn, hq₂l, hermForm_conj_symm q₂ q₃,
        hermForm_conj_symm q₃ (inftyLift n), hermForm_inftyLift_right_eq hn, hq₃l]
      simp [b]
    rw [hp1, hq1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
        (isLift_stdLift hn _),
      cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
      stdLift_infty] at hc
    dsimp only [p₂, p₃, q₂, q₃] at hTp hTq
    rw [hTp, hTq] at hc
    simp only [Quaternion.re_star, _root_.norm_star] at hc
    rw [neg_div, neg_div, neg_inj] at hc
    rw [QuaternionAlgebra.re_smul, smul_eq_mul]
    calc a.re = ‖a‖ * (a.re / ‖a‖) := by field_simp [hna.ne']
      _ = ‖a‖ * (b.re / ‖b‖) := by rw [hc]
      _ = (κ * ‖b‖) * (b.re / ‖b‖) := by rw [hna_eq]
      _ = κ * b.re := by field_simp [hnb.ne']
  have h12 : (r₁ * star s₁).re = ((κ • z₁) * star (κ • w₁)).re := by
    have h := hcr1.1
    rw [q_inv_eq_smul_star s₁, q_inv_eq_smul_star w₁, mul_smul_comm, mul_smul_comm,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul] at h
    simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
      QuaternionAlgebra.re_smul, smul_eq_mul]
    rw [hns_eq] at h
    have hrw : (r₁ * star s₁).re = κ ^ 2 * (z₁ * star w₁).re := by
      field_simp [hns.ne', hnw.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
    rw [hrw]; ring
  have h13 : (r₁ * star a).re = ((κ • z₁) * star (κ • b)).re := by
    have h := hcr2.1
    rw [q_inv_eq_smul_star a, q_inv_eq_smul_star b, mul_smul_comm, mul_smul_comm,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul] at h
    simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
      QuaternionAlgebra.re_smul, smul_eq_mul]
    rw [hna_eq] at h
    have hrw : (r₁ * star a).re = κ ^ 2 * (z₁ * star b).re := by
      field_simp [hna.ne', hnb.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
    rw [hrw]; ring
  have h23 : (s₁ * star a).re = ((κ • w₁) * star (κ • b)).re := by
    have h := hcr3.1
    rw [q_inv_eq_smul_star a, q_inv_eq_smul_star b, smul_mul_assoc, smul_mul_assoc,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul,
      ← Quaternion.re_star (star a * star s₁), star_mul, star_star, star_star,
      ← Quaternion.re_star (star b * star w₁), star_mul, star_star, star_star] at h
    rw [hna_eq] at h
    have hmul : (s₁ * a).re = ((κ • w₁) * (κ • b)).re := by
      simp only [smul_mul_assoc, mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul]
      have hsawb : (s₁ * a).re = κ ^ 2 * (w₁ * b).re := by
        field_simp [hna.ne', hnb.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
      rw [hsawb]; ring
    exact (re_mul_eq_iff_re_mul_star_eq hre_s hre_a).mp hmul
  have hdet : imDet r₁ s₁ a = imDet (κ • z₁) (κ • w₁) (κ • b) := by
    rcases hdetOrAngle with hdet_eq | hang023
    · exact hdet_eq
    · have hc := congrArg Real.cos hang023
      have hTp : hermTriple (originLift n) p₂ p₃ = r₁ * star a * star s₁ := by
        rw [hermTriple_def, hermForm_originLift_right_eq hn, hermForm_conj_symm p₂ p₃,
          hermForm_conj_symm p₃ (originLift n), hermForm_originLift_right_eq hn]
      have hTq : hermTriple (originLift n) q₂ q₃ = z₁ * star b * star w₁ := by
        rw [hermTriple_def, hermForm_originLift_right_eq hn, hermForm_conj_symm q₂ q₃,
          hermForm_conj_symm q₃ (originLift n), hermForm_originLift_right_eq hn]
      rw [hp0, hq0, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
          (isLift_stdLift hn _),
        cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
        stdLift_origin] at hc
      dsimp only [p₂, p₃, q₂, q₃] at hTp hTq
      rw [hTp, hTq] at hc
      have hnorm_p : ‖r₁ * star a * star s₁‖ = ‖r₁‖ * ‖a‖ * ‖s₁‖ := by
        simp only [norm_mul, _root_.norm_star]
      have hnorm_q : ‖z₁ * star b * star w₁‖ = ‖z₁‖ * ‖b‖ * ‖w₁‖ := by
        simp only [norm_mul, _root_.norm_star]
      rw [hnorm_p, hnorm_q, hns_eq, hna_eq] at hc
      have hre3 : (r₁ * star a * star s₁).re =
          ((κ • z₁) * star (κ • b) * star (κ • w₁)).re := by
        simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
          QuaternionAlgebra.re_smul, smul_eq_mul]
        have hrq : (r₁ * star a * star s₁).re = κ ^ 3 * (z₁ * star b * star w₁).re := by
          have hr_eq : ‖r₁‖ = κ * ‖z₁‖ := by dsimp only [κ]; field_simp [hnz.ne']
          rw [hr_eq] at hc
          field_simp [hnz.ne', hnb.ne', hnw.ne', hκ_pos.ne'] at hc ⊢; linarith only [hc]
        rw [hrq]; ring
      have h13' : (r₁ * star (star a)).re = ((κ • z₁) * star (star (κ • b))).re := by
        simpa only [star_star] using (re_mul_eq_iff_re_mul_star_eq hre_r hre_a).mpr h13
      have h12' : (r₁ * star (star s₁)).re = ((κ • z₁) * star (star (κ • w₁))).re := by
        simpa only [star_star] using (re_mul_eq_iff_re_mul_star_eq hre_r hre_s).mpr h12
      have h32' : (star a * star (star s₁)).re = (star (κ • b) * star (star (κ • w₁))).re := by
        rw [star_star, star_star, q_re_mul_comm (star a) s₁, q_re_mul_comm (star (κ • b)) (κ • w₁)]
        exact h23
      have hdet_star := (imDet_eq_iff_re_mul_mul_eq hre_r
        (by simpa only [Quaternion.re_star] using hre_a)
        (by simpa only [Quaternion.re_star] using hre_s) h13' h12' h32').mpr hre3
      rw [imDet_swap_mid_right r₁ a s₁, imDet_swap_mid_right (κ • z₁) (κ • b) (κ • w₁)]
      have h1 : imDet r₁ (star a) (star s₁) = imDet r₁ a s₁ := by
        rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
        simp only [Matrix.of_apply, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
          QuaternionAlgebra.imK_star, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      have h2 : imDet (κ • z₁) (star (κ • b)) (star (κ • w₁)) =
          imDet (κ • z₁) (κ • b) (κ • w₁) := by
        rw [imDet_def, imDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
        simp only [Matrix.of_apply, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
          QuaternionAlgebra.imK_star, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      linarith only [hdet_star, h1, h2]
  obtain ⟨u, hu1, hu2, hu3⟩ :=
    exists_unitary_conj_triple hre_r hre_s hre_a hnr_eq hns_eq' hna_eq' h12 h13 h23 hdet
  set μ₀ : ℍ[ℝ] := star (u : ℍ[ℝ])
  have hμ₀_mul : μ₀ * star μ₀ = 1 := by simp [μ₀]
  have hμ₀_smul : star μ₀ * μ₀ = 1 := by simp [μ₀]
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℍ[ℝ]) (by simpa [h0] using hμ₀_mul.symm)
  have hr₁_conj : μ₀ * r₁ * star μ₀ = κ • z₁ := by simpa [μ₀] using hu1
  have hs₁_conj : μ₀ * s₁ * star μ₀ = κ • w₁ := by simpa [μ₀] using hu2
  have ha_conj : μ₀ * a * star μ₀ = κ • b := by simpa [μ₀] using hu3
  set sk : ℝ := Real.sqrt κ
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hκ_pos
  have hsk_sq : sk ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  set μ : ℍ[ℝ] := sk⁻¹ • μ₀
  have hμ_ne : μ ≠ 0 := smul_ne_zero (inv_ne_zero hsk_pos.ne') hμ₀_ne
  set rMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ p₂ (midIdx k)
  set sMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ p₃ (midIdx k)
  set zMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ sk • (q₂ (midIdx k) * μ₀)
  set wMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ sk • (q₃ (midIdx k) * μ₀)
  have hcoe_sum : ∀ f : Fin (n - 1) → ℝ,
      ∑ k : Fin (n - 1), ((f k : ℝ) : ℍ[ℝ]) = ((∑ k : Fin (n - 1), f k : ℝ) : ℍ[ℝ]) :=
    fun f ↦ by
      classical
      induction (Finset.univ : Finset (Fin (n - 1))) using Finset.induction with
      | empty => simp
      | insert k s hk ih => simp [Finset.sum_insert hk, ih]
  have hmid_sq : ∀ x : Fin (n - 1) → ℍ[ℝ],
      star x ⬝ᵥ x = ((∑ k : Fin (n - 1), ‖x k‖ ^ 2 : ℝ) : ℍ[ℝ]) := fun x ↦ by
    rw [dotProduct, ← hcoe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ q_star_mul_self (x k)
  have hμ₀_norm : ‖μ₀‖ = 1 := by
    have h := congrArg QuaternionAlgebra.re hμ₀_mul
    rw [q_self_mul_star, Quaternion.re_coe, QuaternionAlgebra.re_one] at h
    nlinarith only [h, norm_nonneg μ₀]
  have hrr : star rMid ⬝ᵥ rMid = star zMid ⬝ᵥ zMid := by
    have hpq2 := hermQuad_stdLift_eq hn hp2_ne
    have hqq2 := hermQuad_stdLift_eq hn hq2_ne
    rw [(isLift_stdLift hn (cB (p 2))).isNull_of_boundary.hermQuad_eq_zero] at hpq2
    rw [(isLift_stdLift hn (cB (q 2))).isNull_of_boundary.hermQuad_eq_zero] at hqq2
    rw [hmid_sq rMid, hmid_sq zMid, Quaternion.coe_inj]
    have hsum_z : ∑ k : Fin (n - 1), ‖zMid k‖ ^ 2 = κ * ∑ k : Fin (n - 1), ‖q₂ (midIdx k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [zMid, norm_smul, Real.norm_eq_abs, abs_of_pos hsk_pos, norm_mul, hμ₀_norm,
        mul_one, mul_pow, hsk_sq]
    rw [hsum_z]
    have hsum_p : ∑ k : Fin (n - 1), ‖p₂ (midIdx k)‖ ^ 2 = -2 * r₁.re := by
      dsimp only [p₂, r₁] at hpq2 ⊢; linarith only [hpq2]
    have hsum_q : ∑ k : Fin (n - 1), ‖q₂ (midIdx k)‖ ^ 2 = -2 * z₁.re := by
      dsimp only [q₂, z₁] at hqq2 ⊢; linarith only [hqq2]
    have hr_re : r₁.re = κ * z₁.re := by simpa [QuaternionAlgebra.re_smul] using hre_r
    change ∑ k : Fin (n - 1), ‖p₂ (midIdx k)‖ ^ 2 = _
    rw [hsum_p, hsum_q, hr_re]; ring
  have hss : star sMid ⬝ᵥ sMid = star wMid ⬝ᵥ wMid := by
    have hpq3 := hermQuad_stdLift_eq hn hp3_ne
    have hqq3 := hermQuad_stdLift_eq hn hq3_ne
    rw [(isLift_stdLift hn (cB (p 3))).isNull_of_boundary.hermQuad_eq_zero] at hpq3
    rw [(isLift_stdLift hn (cB (q 3))).isNull_of_boundary.hermQuad_eq_zero] at hqq3
    rw [hmid_sq sMid, hmid_sq wMid, Quaternion.coe_inj]
    have hsum_w : ∑ k : Fin (n - 1), ‖wMid k‖ ^ 2 = κ * ∑ k : Fin (n - 1), ‖q₃ (midIdx k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [wMid, norm_smul, Real.norm_eq_abs, abs_of_pos hsk_pos, norm_mul, hμ₀_norm,
        mul_one, mul_pow, hsk_sq]
    rw [hsum_w]
    have hsum_p : ∑ k : Fin (n - 1), ‖p₃ (midIdx k)‖ ^ 2 = -2 * s₁.re := by
      dsimp only [p₃, s₁] at hpq3 ⊢; linarith only [hpq3]
    have hsum_q : ∑ k : Fin (n - 1), ‖q₃ (midIdx k)‖ ^ 2 = -2 * w₁.re := by
      dsimp only [q₃, w₁] at hqq3 ⊢; linarith only [hqq3]
    have hs_re : s₁.re = κ * w₁.re := by simpa [QuaternionAlgebra.re_smul] using hre_s
    change ∑ k : Fin (n - 1), ‖p₃ (midIdx k)‖ ^ 2 = _
    rw [hsum_p, hsum_q, hs_re]; ring
  have hsr : star sMid ⬝ᵥ rMid = star wMid ⬝ᵥ zMid := by
    have ha_eq : a = r₁ + star sMid ⬝ᵥ rMid + star s₁ := by
      dsimp only [a]; rw [hermForm_eq_fin hn, hp₂l, hp₃l, mul_one, star_one, one_mul]
      change star s₁ + star sMid ⬝ᵥ rMid + r₁ = _; abel
    have hb_eq : b = z₁ + (∑ k : Fin (n - 1), star (q₃ (midIdx k)) * q₂ (midIdx k)) + star w₁ := by
      dsimp only [b]; rw [hermForm_eq_fin hn, hq₂l, hq₃l, mul_one, star_one, one_mul]
      change star w₁ + (∑ k : Fin (n - 1), star (q₃ (midIdx k)) * q₂ (midIdx k)) + z₁ = _; abel
    have hsr_p : star sMid ⬝ᵥ rMid = a - r₁ - star s₁ := by rw [ha_eq]; abel
    have hwz_q : ∑ k : Fin (n - 1), star (q₃ (midIdx k)) * q₂ (midIdx k) = b - z₁ - star w₁ := by
      rw [hb_eq]; abel
    have hdot_w : star wMid ⬝ᵥ zMid =
        κ • (star μ₀ * (∑ k : Fin (n - 1), star (q₃ (midIdx k)) * q₂ (midIdx k)) * μ₀) := by
      simp only [dotProduct, Pi.star_apply, wMid, zMid, QuaternionAlgebra.star_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, star_mul, mul_assoc, Finset.mul_sum,
        Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show sk * sk = κ by rw [← sq, hsk_sq]]
    have hconj : ∀ x : ℍ[ℝ], star μ₀ * (μ₀ * x * star μ₀) * μ₀ = x := fun x ↦ by
      calc star μ₀ * (μ₀ * x * star μ₀) * μ₀
          = (star μ₀ * μ₀) * x * (star μ₀ * μ₀) := by simp only [mul_assoc]
        _ = x := by rw [hμ₀_smul, one_mul, mul_one]
    rw [hsr_p, hdot_w, hwz_q, ← smul_mul_assoc, ← mul_smul_comm, smul_sub, smul_sub,
      ← Quaternion.star_smul, ← ha_conj, ← hr₁_conj, ← hs₁_conj]
    have hstar_s : star (μ₀ * s₁ * star μ₀) = μ₀ * star s₁ * star μ₀ := by
      simp only [star_mul, star_star, mul_assoc]
    rw [hstar_s, mul_sub, sub_mul, mul_sub, sub_mul, hconj, hconj, hconj]
  obtain ⟨A, hA_mem, hAr, hAs⟩ := exists_unitary_mulVec_pair_eq hrr hss hsr
  let h : Sp n := diagSp hn μ hμ_ne ⟨A, hA_mem⟩
  refine ⟨h, ?_⟩
  have h2_eq' : h • p 2 = q 2 := by
    apply coeBoundary_injective n
    rw [coeBoundary_smul]
    refine (isLift_stdLift hn (h • cB (p 2))).eq_point ?_
    rw [stdLift_diagSp_smul hn μ hμ_ne ⟨A, hA_mem⟩ hp2_ne]
    have hv : vSc (h.val *ᵥ p₂) (star μ) = q₂ := funext (fin_cases_zlm
      (by
        simp only [vecScale_apply, h, diagSp_mulVec_zero, μ, QuaternionAlgebra.star_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        change (sk⁻¹ * sk⁻¹) • (μ₀ * r₁ * star μ₀) = z₁
        rw [hr₁_conj, smul_smul, show sk⁻¹ * sk⁻¹ * κ = 1 by
          rw [← mul_inv, ← sq, hsk_sq, inv_mul_cancel₀ hκ_pos.ne'], one_smul])
      (by simp only [vecScale_apply, h, diagSp_mulVec_last, hp₂l, mul_one,
          inv_mul_cancel₀ (star_ne_zero.mpr hμ_ne), hq₂l])
      fun k ↦ by
        simp only [vecScale_apply, h, diagSp_mulVec_midIdx]
        change (A *ᵥ rMid) k * star μ = q₂ (midIdx k)
        rw [hAr]
        simp only [zMid, μ, QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_assoc, hμ₀_mul, mul_one, inv_mul_cancel₀ hsk_pos.ne', one_smul])
    rw [hv]; exact isLift_stdLift hn (cB (q 2))
  have h3_eq' : h • p 3 = q 3 := by
    apply coeBoundary_injective n
    rw [coeBoundary_smul]
    refine (isLift_stdLift hn (h • cB (p 3))).eq_point ?_
    rw [stdLift_diagSp_smul hn μ hμ_ne ⟨A, hA_mem⟩ hp3_ne]
    have hv : vSc (h.val *ᵥ p₃) (star μ) = q₃ := funext (fin_cases_zlm
      (by
        simp only [vecScale_apply, h, diagSp_mulVec_zero, μ, QuaternionAlgebra.star_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        change (sk⁻¹ * sk⁻¹) • (μ₀ * s₁ * star μ₀) = w₁
        rw [hs₁_conj, smul_smul, show sk⁻¹ * sk⁻¹ * κ = 1 by
          rw [← mul_inv, ← sq, hsk_sq, inv_mul_cancel₀ hκ_pos.ne'], one_smul])
      (by simp only [vecScale_apply, h, diagSp_mulVec_last, hp₃l, mul_one,
          inv_mul_cancel₀ (star_ne_zero.mpr hμ_ne), hq₃l])
      fun k ↦ by
        simp only [vecScale_apply, h, diagSp_mulVec_midIdx]
        change (A *ᵥ sMid) k * star μ = q₃ (midIdx k)
        rw [hAs]
        simp only [wMid, μ, QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_assoc, hμ₀_mul, mul_one, inv_mul_cancel₀ hsk_pos.ne', one_smul])
    rw [hv]; exact isLift_stdLift hn (cB (q 3))
  intro i
  fin_cases i <;> dsimp
  · rw [hp0, hq0]; exact diagSp_smul_origin hn μ hμ_ne ⟨A, hA_mem⟩
  · rw [hp1, hq1]; exact diagSp_smul_infty hn μ hμ_ne ⟨A, hA_mem⟩
  · exact h2_eq'
  · exact h3_eq'

/-- **Sharp geometric congruence criterion (`\label{thmcong}`, `Sp(n, 1)`)**: two pairwise distinct
quadruples `p, q : Fin 4 → Boundary n` (`1 ≤ n`) are congruent in `Sp n` if and only if all six
printed invariants in `ThmCongPrintedCond` hold together with equality of the fourth Cartan angular
invariant `cartanAngle hn (cB (p 0)) (cB (p 2)) (cB (p 3))`. -/
theorem quadruple_congruent_sp_iff {n : ℕ} (hn : 1 ≤ n) {p q : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hq : Pairwise fun i j ↦ q i ≠ q j) :
    (∃ h : Sp n, ∀ i, h • p i = q i) ↔
      ThmCongPrintedCond hn p q ∧
        cA hn (cB (p 0)) (cB (p 2)) (cB (p 3)) = cA hn (cB (q 0)) (cB (q 2)) (cB (q 3)) := by
  constructor
  · rintro ⟨h, hh⟩
    have hq_eq : q = fun i ↦ h • p i := funext fun i ↦ (hh i).symm
    rw [hq_eq]
    have hcond_self : ThmCongPrintedCond hn p p := by
      simp only [thmCongPrintedCond_def, isSimilar_refl, and_self]
    refine ⟨by simpa only [one_smul] using (thmCongPrintedCond_smul hn 1 h p p).mpr hcond_self,
      by simp only [coeBoundary_smul, cartanAngle_smul]⟩
  · rintro ⟨hcond, hang023⟩
    obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_sp_smul_eq_pair_boundary hn (hp (by decide : (0 : Fin 4) ≠ 1))
    obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_sp_smul_eq_pair_boundary hn (hq (by decide : (0 : Fin 4) ≠ 1))
    let p' : Fin 4 → Boundary n := fun i ↦ g₁ • p i
    let q' : Fin 4 → Boundary n := fun i ↦ g₂ • q i
    have hp' : Pairwise fun i j ↦ p' i ≠ p' j :=
      fun _ _ hij h ↦ hp hij (MulAction.injective g₁ h)
    have hq' : Pairwise fun i j ↦ q' i ≠ q' j :=
      fun _ _ hij h ↦ hq hij (MulAction.injective g₂ h)
    have hcond' : ThmCongPrintedCond hn p' q' := (thmCongPrintedCond_smul hn g₁ g₂ p q).mpr hcond
    have hang' : cA hn (cB (p' 0)) (cB (p' 2)) (cB (p' 3)) =
        cA hn (cB (q' 0)) (cB (q' 2)) (cB (q' 3)) := by
      simpa only [p', q', coeBoundary_smul, cartanAngle_smul] using hang023
    obtain ⟨h', hh'⟩ := congruent_of_origin_infty_aligned hn hp' hq' hg₁0 hg₁1 hg₂0 hg₂1 hcond'
      (Or.inr hang')
    refine ⟨g₂⁻¹ * h' * g₁, fun i ↦ ?_⟩
    calc (g₂⁻¹ * h' * g₁) • p i = g₂⁻¹ • (h' • p' i) := by simp only [p', mul_smul]
      _ = g₂⁻¹ • (g₂ • q i) := by rw [hh' i]
      _ = q i := inv_smul_smul g₂ (q i)

/-- **Sharp geometric congruence criterion (`PSp(n, 1)`)**: equivalence of `PSp n`-congruence and
`ThmCongPrintedCond hn p q` together with `cartanAngle hn (cB (p 0)) (cB (p 2)) (cB (p 3))`. -/
theorem quadruple_congruent_psp_iff {n : ℕ} (hn : 1 ≤ n) {p q : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hq : Pairwise fun i j ↦ q i ≠ q j) :
    (∃ h : PSp n, ∀ i, h • p i = q i) ↔
      ThmCongPrintedCond hn p q ∧
        cA hn (cB (p 0)) (cB (p 2)) (cB (p 3)) = cA hn (cB (q 0)) (cB (q 2)) (cB (q 3)) := by
  rw [← quadruple_congruent_sp_iff hn hp hq]
  constructor
  · rintro ⟨h, hh⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
    exact ⟨g, fun i ↦ by simpa [quotient_mk_smul_boundary] using hh i⟩
  · rintro ⟨g, hg⟩
    exact ⟨(g : PSp n), fun i ↦ by simpa [quotient_mk_smul_boundary] using hg i⟩

/-- **Coplanar geometric congruence (`imDet = 0`)**: when `quadImDet hn p = 0`, the six printed
conditions of `ThmCongPrintedCond hn p q` alone are necessary and sufficient for `Sp n`-congruence.
-/
theorem quadruple_congruent_sp_of_imDet_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j)
    (hq : Pairwise fun i j ↦ q i ≠ q j) (hdet0 : quadImDet hn p = 0) :
    (∃ h : Sp n, ∀ i, h • p i = q i) ↔ ThmCongPrintedCond hn p q := by
  refine ⟨fun h ↦ ((quadruple_congruent_sp_iff hn hp hq).mp h).1, fun hcond ↦ ?_⟩
  obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_sp_smul_eq_pair_boundary hn (hp (by decide : (0 : Fin 4) ≠ 1))
  obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_sp_smul_eq_pair_boundary hn (hq (by decide : (0 : Fin 4) ≠ 1))
  let p' : Fin 4 → Boundary n := fun i ↦ g₁ • p i
  let q' : Fin 4 → Boundary n := fun i ↦ g₂ • q i
  have hp'0 : p' 0 = originPoint hn := hg₁0
  have hp'1 : p' 1 = inftyPoint hn := hg₁1
  have hq'0 : q' 0 = originPoint hn := hg₂0
  have hq'1 : q' 1 = inftyPoint hn := hg₂1
  have hp' : Pairwise fun i j ↦ p' i ≠ p' j := fun _ _ hij h ↦ hp hij (MulAction.injective g₁ h)
  have hq' : Pairwise fun i j ↦ q' i ≠ q' j := fun _ _ hij h ↦ hq hij (MulAction.injective g₂ h)
  have hcond' : ThmCongPrintedCond hn p' q' := (thmCongPrintedCond_smul hn g₁ g₂ p q).mpr hcond
  have hdet0' : quadImDet hn p' = 0 := (quadImDet_smul_eq_zero_iff hn g₁ p).mpr hdet0
  have hp2_ne : cB (p' 2) ≠ cB (inftyPoint hn) :=
    fun h ↦ hp' (by decide : (1 : Fin 4) ≠ 2) (hp'1 ▸ coeBoundary_injective n h).symm
  have hp3_ne : cB (p' 3) ≠ cB (inftyPoint hn) :=
    fun h ↦ hp' (by decide : (1 : Fin 4) ≠ 3) (hp'1 ▸ coeBoundary_injective n h).symm
  have hq2_ne : cB (q' 2) ≠ cB (inftyPoint hn) :=
    fun h ↦ hq' (by decide : (1 : Fin 4) ≠ 2) (hq'1 ▸ coeBoundary_injective n h).symm
  have hq3_ne : cB (q' 3) ≠ cB (inftyPoint hn) :=
    fun h ↦ hq' (by decide : (1 : Fin 4) ≠ 3) (hq'1 ▸ coeBoundary_injective n h).symm
  set p₂ := stdLift hn (cB (p' 2)); set p₃ := stdLift hn (cB (p' 3))
  set q₂ := stdLift hn (cB (q' 2)); set q₃ := stdLift hn (cB (q' 3))
  set r₁ := p₂ 0; set s₁ := p₃ 0; set a := hF p₂ p₃
  set z₁ := q₂ 0; set w₁ := q₃ 0; set b := hF q₂ q₃
  have hp₂l : p₂ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hp2_ne
  have hp₃l : p₃ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hp3_ne
  have hq₂l : q₂ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq2_ne
  have hq₃l : q₃ (Fin.last n) = 1 := stdLift_last_eq_one_of_ne_infty hn hq3_ne
  have hqIm_p : quadImDet hn p' = -imDet r₁ s₁ a := by
    have h0 : stdLift hn (cB (p' 0)) = originLift n := by rw [hp'0, stdLift_origin]
    have h1 : stdLift hn (cB (p' 1)) = inftyLift n := by rw [hp'1, stdLift_infty]
    rw [quadImDet_def, liftQuadImDet_origin_infty hn h0 h1 hp₂l hp₃l]
  have hdet_p : imDet r₁ s₁ a = 0 := by linarith only [hdet0', hqIm_p]
  have hdet_q : imDet ((‖r₁‖ / ‖z₁‖) • z₁) ((‖r₁‖ / ‖z₁‖) • w₁) ((‖r₁‖ / ‖z₁‖) • b) = 0 := by
    have hp2_o : hF p₂ (originLift n) = r₁ := hermForm_originLift_right_eq hn p₂
    have hp3_o : hF p₃ (originLift n) = s₁ := hermForm_originLift_right_eq hn p₃
    have hq2_o : hF q₂ (originLift n) = z₁ := hermForm_originLift_right_eq hn q₂
    have hq3_o : hF q₃ (originLift n) = w₁ := hermForm_originLift_right_eq hn q₃
    have hr₁_ne : r₁ ≠ 0 := by
      rw [← hp2_o, ← stdLift_origin hn, ← hp'0]
      exact hermForm_ne_zero_of_ne hn
        (fun h ↦ hp' (by decide : (0 : Fin 4) ≠ 2) (coeBoundary_injective n h).symm)
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    have hs₁_ne : s₁ ≠ 0 := by
      rw [← hp3_o, ← stdLift_origin hn, ← hp'0]
      exact hermForm_ne_zero_of_ne hn
        (fun h ↦ hp' (by decide : (0 : Fin 4) ≠ 3) (coeBoundary_injective n h).symm)
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    have hz₁_ne : z₁ ≠ 0 := by
      rw [← hq2_o, ← stdLift_origin hn, ← hq'0]
      exact hermForm_ne_zero_of_ne hn
        (fun h ↦ hq' (by decide : (0 : Fin 4) ≠ 2) (coeBoundary_injective n h).symm)
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    have hw₁_ne : w₁ ≠ 0 := by
      rw [← hq3_o, ← stdLift_origin hn, ← hq'0]
      exact hermForm_ne_zero_of_ne hn
        (fun h ↦ hq' (by decide : (0 : Fin 4) ≠ 3) (coeBoundary_injective n h).symm)
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    have ha_ne : a ≠ 0 :=
      hermForm_ne_zero_of_ne hn
        (fun h ↦ hp' (by decide : (2 : Fin 4) ≠ 3) (coeBoundary_injective n h))
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    have hb_ne : b ≠ 0 :=
      hermForm_ne_zero_of_ne hn
        (fun h ↦ hq' (by decide : (2 : Fin 4) ≠ 3) (coeBoundary_injective n h))
        (isLift_stdLift hn _) (isLift_stdLift hn _)
    set κ : ℝ := ‖r₁‖ / ‖z₁‖
    have hnr : 0 < ‖r₁‖ := norm_pos_iff.mpr hr₁_ne
    have hns : 0 < ‖s₁‖ := norm_pos_iff.mpr hs₁_ne
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
    have hnw : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hκ_pos : 0 < κ := div_pos hnr hnz
    rcases hcond' with ⟨hcr1, hcr2, hcr3, hang123, hang124, hang234⟩
    have hcr1_p : cR hn (cB (p' 0)) (cB (p' 1)) (cB (p' 2)) (cB (p' 3)) = r₁ * s₁⁻¹ := by
      rw [hp'0, hp'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn, hermForm_originLift_right_eq hn,
        hermForm_inftyLift_right_eq hn, hermForm_inftyLift_right_eq hn,
        stdLift_last_eq_one_of_ne_infty hn hp2_ne, stdLift_last_eq_one_of_ne_infty hn hp3_ne]
      simp [r₁, s₁, p₂, p₃]
    have hcr1_q : cR hn (cB (q' 0)) (cB (q' 1)) (cB (q' 2)) (cB (q' 3)) = z₁ * w₁⁻¹ := by
      rw [hq'0, hq'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn, hermForm_originLift_right_eq hn,
        hermForm_inftyLift_right_eq hn, hermForm_inftyLift_right_eq hn,
        stdLift_last_eq_one_of_ne_infty hn hq2_ne, stdLift_last_eq_one_of_ne_infty hn hq3_ne]
      simp [z₁, w₁, q₂, q₃]
    have hcr2_p : cR hn (cB (p' 0)) (cB (p' 3)) (cB (p' 2)) (cB (p' 1)) = r₁ * a⁻¹ := by
      rw [hp'0, hp'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn, hermForm_inftyLift_originLift hn,
        hermForm_inftyLift_left_eq hn, stdLift_last_eq_one_of_ne_infty hn hp3_ne]
      simp [a, r₁, p₂, p₃]
    have hcr2_q : cR hn (cB (q' 0)) (cB (q' 3)) (cB (q' 2)) (cB (q' 1)) = z₁ * b⁻¹ := by
      rw [hq'0, hq'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn, hermForm_inftyLift_originLift hn,
        hermForm_inftyLift_left_eq hn, stdLift_last_eq_one_of_ne_infty hn hq3_ne]
      simp [b, z₁, q₂, q₃]
    have hcr3_p : cR hn (cB (p' 1)) (cB (p' 3)) (cB (p' 2)) (cB (p' 0)) = a⁻¹ * star s₁ := by
      rw [hp'0, hp'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_inftyLift_right_eq hn, stdLift_last_eq_one_of_ne_infty hn hp2_ne,
        hermForm_originLift_inftyLift hn, hermForm_originLift_left_eq hn]
      simp [a, s₁, p₂, p₃]
    have hcr3_q : cR hn (cB (q' 1)) (cB (q' 3)) (cB (q' 2)) (cB (q' 0)) = b⁻¹ * star w₁ := by
      rw [hq'0, hq'1, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_inftyLift_right_eq hn, stdLift_last_eq_one_of_ne_infty hn hq2_ne,
        hermForm_originLift_inftyLift hn, hermForm_originLift_left_eq hn]
      simp [b, w₁, q₂, q₃]
    rw [hcr1_p, hcr1_q, isSimilar_iff] at hcr1
    rw [hcr2_p, hcr2_q, isSimilar_iff] at hcr2
    rw [hcr3_p, hcr3_q, isSimilar_iff] at hcr3
    have hns_eq : ‖s₁‖ = κ * ‖w₁‖ := by
      have h := hcr1.2; rw [norm_mul, norm_mul, norm_inv, norm_inv] at h
      dsimp only [κ]; field_simp [hnr.ne', hns.ne', hnz.ne', hnw.ne'] at h ⊢; linarith
    have hna_eq : ‖a‖ = κ * ‖b‖ := by
      have h := hcr2.2; rw [norm_mul, norm_mul, norm_inv, norm_inv] at h
      dsimp only [κ]; field_simp [hnr.ne', hna.ne', hnz.ne', hnb.ne'] at h ⊢; linarith
    have hnr_eq : ‖r₁‖ = ‖κ • z₁‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]; dsimp only [κ]; field_simp [hnz.ne']
    have hns_eq' : ‖s₁‖ = ‖κ • w₁‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, hns_eq]
    have hna_eq' : ‖a‖ = ‖κ • b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, hna_eq]
    have hre_r : r₁.re = (κ • z₁).re := by
      have hc := congrArg Real.cos hang123
      rw [hp'0, hp'1, hq'0, hq'1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
          (isLift_stdLift hn _),
        cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
        stdLift_origin, stdLift_infty, hermTriple_origin_infty_stdLift hn hp2_ne,
        hermTriple_origin_infty_stdLift hn hq2_ne] at hc
      simp only [Quaternion.re_star, _root_.norm_star] at hc
      change -(r₁.re) / ‖r₁‖ = -(z₁.re) / ‖z₁‖ at hc
      rw [neg_div, neg_div, neg_inj] at hc
      rw [QuaternionAlgebra.re_smul, smul_eq_mul]
      dsimp only [κ]; field_simp [hnr.ne', hnz.ne'] at hc ⊢; linarith only [hc]
    have hre_s : s₁.re = (κ • w₁).re := by
      have hc := congrArg Real.cos hang124
      rw [hp'0, hp'1, hq'0, hq'1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
          (isLift_stdLift hn _),
        cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
        stdLift_origin, stdLift_infty, hermTriple_origin_infty_stdLift hn hp3_ne,
        hermTriple_origin_infty_stdLift hn hq3_ne] at hc
      simp only [Quaternion.re_star, _root_.norm_star] at hc
      change -(s₁.re) / ‖s₁‖ = -(w₁.re) / ‖w₁‖ at hc
      rw [neg_div, neg_div, neg_inj] at hc
      rw [QuaternionAlgebra.re_smul, smul_eq_mul]
      calc s₁.re = ‖s₁‖ * (s₁.re / ‖s₁‖) := by field_simp [hns.ne']
        _ = ‖s₁‖ * (w₁.re / ‖w₁‖) := by rw [hc]
        _ = (κ * ‖w₁‖) * (w₁.re / ‖w₁‖) := by rw [hns_eq]
        _ = κ * w₁.re := by field_simp [hnw.ne']
    have hre_a : a.re = (κ • b).re := by
      have hc := congrArg Real.cos hang234
      have hTp : hermTriple (inftyLift n) p₂ p₃ = star a := by
        rw [hermTriple_def, hermForm_inftyLift_right_eq hn, hp₂l, hermForm_conj_symm p₂ p₃,
          hermForm_inftyLift_left_eq hn, hp₃l]; simp [a]
      have hTq : hermTriple (inftyLift n) q₂ q₃ = star b := by
        rw [hermTriple_def, hermForm_inftyLift_right_eq hn, hq₂l, hermForm_conj_symm q₂ q₃,
          hermForm_inftyLift_left_eq hn, hq₃l]; simp [b]
      rw [hp'1, hq'1, cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _)
          (isLift_stdLift hn _),
        cos_cartanAngle hn (isLift_stdLift hn _) (isLift_stdLift hn _) (isLift_stdLift hn _),
        stdLift_infty] at hc
      dsimp only [p₂, p₃, q₂, q₃] at hTp hTq
      rw [hTp, hTq] at hc
      simp only [Quaternion.re_star, _root_.norm_star] at hc
      rw [neg_div, neg_div, neg_inj] at hc
      rw [QuaternionAlgebra.re_smul, smul_eq_mul]
      calc a.re = ‖a‖ * (a.re / ‖a‖) := by field_simp [hna.ne']
        _ = ‖a‖ * (b.re / ‖b‖) := by rw [hc]
        _ = (κ * ‖b‖) * (b.re / ‖b‖) := by rw [hna_eq]
        _ = κ * b.re := by field_simp [hnb.ne']
    have h12 : (r₁ * star s₁).re = ((κ • z₁) * star (κ • w₁)).re := by
      have h := hcr1.1
      rw [q_inv_eq_smul_star s₁, q_inv_eq_smul_star w₁, mul_smul_comm, mul_smul_comm,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul] at h
      simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
        QuaternionAlgebra.re_smul, smul_eq_mul]
      rw [hns_eq] at h
      have hrw : (r₁ * star s₁).re = κ ^ 2 * (z₁ * star w₁).re := by
        field_simp [hns.ne', hnw.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
      rw [hrw]; ring
    have h13 : (r₁ * star a).re = ((κ • z₁) * star (κ • b)).re := by
      have h := hcr2.1
      rw [q_inv_eq_smul_star a, q_inv_eq_smul_star b, mul_smul_comm, mul_smul_comm,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul] at h
      simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm,
        QuaternionAlgebra.re_smul, smul_eq_mul]
      rw [hna_eq] at h
      have hrw : (r₁ * star a).re = κ ^ 2 * (z₁ * star b).re := by
        field_simp [hna.ne', hnb.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
      rw [hrw]; ring
    have h23 : (s₁ * star a).re = ((κ • w₁) * star (κ • b)).re := by
      have h := hcr3.1
      rw [q_inv_eq_smul_star a, q_inv_eq_smul_star b, smul_mul_assoc, smul_mul_assoc,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul,
        ← Quaternion.re_star (star a * star s₁), star_mul, star_star, star_star,
        ← Quaternion.re_star (star b * star w₁), star_mul, star_star, star_star, hna_eq] at h
      have hmul : (s₁ * a).re = ((κ • w₁) * (κ • b)).re := by
        simp only [smul_mul_assoc, mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul]
        have hsawb : (s₁ * a).re = κ ^ 2 * (w₁ * b).re := by
          field_simp [hna.ne', hnb.ne', hκ_pos.ne'] at h ⊢; linarith only [h]
        rw [hsawb]; ring
      exact (re_mul_eq_iff_re_mul_star_eq hre_s hre_a).mp hmul
    have hsq : imDet ((‖r₁‖ / ‖z₁‖) • z₁) ((‖r₁‖ / ‖z₁‖) • w₁) ((‖r₁‖ / ‖z₁‖) • b) ^ 2 = 0 := by
      have hsq_eq : imDet r₁ s₁ a ^ 2 =
          imDet (κ • z₁) (κ • w₁) (κ • b) ^ 2 := by
        rw [imDet_sq_eq r₁ s₁ a, imDet_sq_eq (κ • z₁) (κ • w₁) (κ • b),
          hre_r, hre_s, hre_a, hnr_eq, hns_eq', hna_eq', h12, h13, h23]
      rw [hdet_p, zero_pow two_ne_zero] at hsq_eq
      exact hsq_eq.symm
    exact sq_eq_zero_iff.mp hsq
  obtain ⟨h', hh'⟩ := congruent_of_origin_infty_aligned hn hp' hq' hp'0 hp'1 hq'0 hq'1 hcond'
    (Or.inl (hdet_p.trans hdet_q.symm))
  refine ⟨g₂⁻¹ * h' * g₁, fun i ↦ ?_⟩
  calc (g₂⁻¹ * h' * g₁) • p i = g₂⁻¹ • (h' • p' i) := by simp only [p', mul_smul]
    _ = g₂⁻¹ • (g₂ • q i) := by rw [hh' i]
    _ = q i := inv_smul_smul g₂ (q i)

/-- **Dimension-one geometric congruence (`n = 1`)**: in `Boundary 1`, the six printed conditions
`ThmCongPrintedCond` alone are necessary and sufficient for `Sp 1`-congruence. -/
theorem quadruple_congruent_sp_of_dim_one_iff {p q : Fin 4 → Boundary 1}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hq : Pairwise fun i j ↦ q i ≠ q j) :
    (∃ h : Sp 1, ∀ i, h • p i = q i) ↔ ThmCongPrintedCond (by decide : 1 ≤ 1) p q :=
  quadruple_congruent_sp_of_imDet_eq_zero_iff (by decide : 1 ≤ 1) hp hq
    (quadImDet_eq_zero_of_dim_one p)

/-- **Complex-slice geometric congruence**: whenever `p` lies in a complex slice (`imJ = 0` and
`imK = 0` on all standard lifts), the six printed conditions `ThmCongPrintedCond` alone are
necessary and sufficient for `Sp n`-congruence. -/
theorem quadruple_congruent_sp_of_complexSlice_iff {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j)
    (hq : Pairwise fun i j ↦ q i ≠ q j)
    (hslice : ∀ i : Fin 4, ∀ m : Fin (n + 1),
      (stdLift hn (cB (p i)) m).imJ = 0 ∧ (stdLift hn (cB (p i)) m).imK = 0) :
    (∃ h : Sp n, ∀ i, h • p i = q i) ↔ ThmCongPrintedCond hn p q :=
  quadruple_congruent_sp_of_imDet_eq_zero_iff hn hp hq
    (quadImDet_eq_zero_of_complexSlice hn p hslice)

/-! ### 4. $\mathrm{O}(3) \setminus \mathrm{SO}(3)$ Counterexample and Non-Vacuity Witness -/

private noncomputable def mkFinVec {n : ℕ} (a : ℍ[ℝ]) (mid : Fin (n - 1) → ℍ[ℝ]) (b : ℍ[ℝ]) :
    HVec[n] :=
  fun i ↦
    if i = 0 then a
    else if i = Fin.last n then b
    else if h : 0 < i.1 ∧ i.1 < n then mid ⟨i.1 - 1, by omega⟩ else 0

private lemma mkFinVec_zero {n : ℕ} (a : ℍ[ℝ]) (mid : Fin (n - 1) → ℍ[ℝ]) (b : ℍ[ℝ]) :
    mkFinVec a mid b 0 = a := by simp [mkFinVec]

private lemma mkFinVec_last {n : ℕ} (hn : 1 ≤ n) (a : ℍ[ℝ]) (mid : Fin (n - 1) → ℍ[ℝ])
    (b : ℍ[ℝ]) : mkFinVec a mid b (Fin.last n) = b := by
  simp [mkFinVec, (fin_zero_ne_last hn).symm]

private lemma mkFinVec_midIdx {n : ℕ} (a : ℍ[ℝ]) (mid : Fin (n - 1) → ℍ[ℝ]) (b : ℍ[ℝ])
    (k : Fin (n - 1)) : mkFinVec a mid b (midIdx k) = mid k := by
  have hk : k.1 + 1 < n := by omega
  simp [mkFinVec, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

private lemma exists_boundary_mid_of_null {n : ℕ} (hn : 2 ≤ n) (a b : ℍ[ℝ])
    (hq : 2 * a.re + ‖b‖ ^ 2 = 0) :
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    let v := mkFinVec a (Pi.single i₀ b) 1
    ∃ p : Boundary n, IsNull v ∧ stdLift (by omega) (cB p) = v := by
  intro i₀ v
  have hn1 : 1 ≤ n := by omega
  have hne : v ≠ 0 := fun h0 ↦ one_ne_zero (α := ℍ[ℝ]) (by
    simpa [v, mkFinVec_last hn1] using congrFun h0 (Fin.last n))
  have hnull : IsNull v := isNull_iff.mpr ⟨hne, by
    rw [hermQuad_eq_fin hn1]
    simp only [v, mkFinVec_zero, mkFinVec_last hn1, mkFinVec_midIdx, mul_one]
    rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simpa using hq⟩
  have hlift : IsLift (cB (mkBoundary v hnull)) v :=
    isLift_iff.mpr ⟨hne, by rw [val_coeBoundary, val_mkBoundary]⟩
  exact ⟨mkBoundary v hnull, hnull,
    (eq_stdLift_of_isLift_of_last_eq_one hn1 hlift (mkFinVec_last hn1 _ _ _)).symm⟩

private lemma hermForm_mkFinVec_single {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    hF (mkFinVec a₁ (Pi.single i₀ b₁) 1) (mkFinVec a₂ (Pi.single i₀ b₂) 1) =
      a₁ + star b₂ * b₁ + star a₂ := by
  intro i₀
  have hn1 : 1 ≤ n := by omega
  rw [hermForm_eq_fin hn1]
  simp only [mkFinVec_zero, mkFinVec_last hn1, mkFinVec_midIdx, star_one, one_mul, mul_one]
  rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk])
    (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
  simp only [Pi.single_eq_same]; abel

private lemma boundary_ne_of_stdLift {n : ℕ} (hn : 1 ≤ n) {p q : Boundary n} {i : Fin (n + 1)}
    (h : stdLift hn (cB p) i ≠ stdLift hn (cB q) i) : p ≠ q :=
  fun heq ↦ h (congrFun (congrArg (fun x ↦ stdLift hn (cB x)) heq) i)

/-- **Orientation reflection counterexample (`O(3) \ SO(3)`, `2 ≤ n`)**: for every `n ≥ 2`, there
exist two pairwise distinct boundary quadruples `p, q : Fin 4 → Boundary n` satisfying all six
printed conditions of `ThmCongPrintedCond (by omega) p q` (in fact all pairwise cross-ratios in the
first three pairs and all three printed Cartan angles match) that are NOT congruent in `Sp n` (or
`PSp n`), separated by the fourth Cartan angular invariant `cartanAngle hn (cB (p 0)) (cB (p 2))
(cB (p 3))` (`arccos (1 / 10) ≠ arccos (9 / 10)`). -/
theorem exists_boundary_quadruples_thmcong_printed_not_congruent {n : ℕ} (hn : 2 ≤ n) :
    ∃ p q : Fin 4 → Boundary n,
      (Pairwise fun i j ↦ p i ≠ p j) ∧
      (Pairwise fun i j ↦ q i ≠ q j) ∧
      ThmCongPrintedCond (by omega) p q ∧
      quadImDet (by omega) p ≠ quadImDet (by omega) q ∧
      cA (by omega) (cB (p 0)) (cB (p 2)) (cB (p 3)) ≠
        cA (by omega) (cB (q 0)) (cB (q 2)) (cB (q 3)) ∧
      (¬ ∃ h : Sp n, ∀ i, h • p i = q i) ∧
      (¬ ∃ h : PSp n, ∀ i, h • p i = q i) := by
  have hn1 : 1 ≤ n := by omega
  let r₁ : ℍ[ℝ] := ⟨-1 / 2, 1, 0, 0⟩; let r₂ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let s₁ : ℍ[ℝ] := ⟨-1 / 2, 0, 1, 0⟩; let s₂ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let z₂ : ℍ[ℝ] := ⟨0, -1, 0, 0⟩
  have hnr₂ : ‖r₂‖ ^ 2 = 1 := by rw [q_norm_sq_coords]; norm_num [r₂]
  have hns₂ : ‖s₂‖ ^ 2 = 1 := by rw [q_norm_sq_coords]; norm_num [s₂]
  have hnz₂ : ‖z₂‖ ^ 2 = 1 := by rw [q_norm_sq_coords]; norm_num [z₂]
  obtain ⟨p₂, _, hp₂⟩ := exists_boundary_mid_of_null hn r₁ r₂ (by rw [hnr₂]; norm_num [r₁])
  obtain ⟨p₃, _, hp₃⟩ := exists_boundary_mid_of_null hn s₁ s₂ (by rw [hns₂]; norm_num [s₁])
  obtain ⟨q₂, _, hq₂⟩ := exists_boundary_mid_of_null hn r₁ z₂ (by rw [hnz₂]; norm_num [r₁])
  let p : Fin 4 → Boundary n := ![originPoint hn1, inftyPoint hn1, p₂, p₃]
  let q : Fin 4 → Boundary n := ![originPoint hn1, inftyPoint hn1, q₂, p₃]
  have ha_val : hF (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)) = ⟨-1, 1, -1, 1⟩ := by
    rw [hp₂, hp₃, hermForm_mkFinVec_single hn]; ext <;> simp [r₁, r₂, s₁, s₂]
  have hb_val : hF (stdLift hn1 (cB q₂)) (stdLift hn1 (cB p₃)) = ⟨-1, 1, -1, -1⟩ := by
    rw [hq₂, hp₃, hermForm_mkFinVec_single hn]; ext <;> simp [r₁, z₂, s₁, s₂]
  have hp_pair : Pairwise fun i j ↦ p i ≠ p j := by
    have h01 : originPoint hn1 ≠ inftyPoint hn1 := (inftyPoint_ne_originPoint hn1).symm
    have h02 : originPoint hn1 ≠ p₂ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hp₂, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [r₁] at this)
    have h03 : originPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hp₃, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [s₁] at this)
    have h12 : inftyPoint hn1 ≠ p₂ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hp₂, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h13 : inftyPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hp₃, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h23 : p₂ ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [hp₂, hp₃, mkFinVec_zero, mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.imI h; norm_num [r₁, s₁] at this)
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [p] <;>
      first | exact absurd rfl hij | exact h01 | exact h02 | exact h03 |
        exact h01.symm | exact h12 | exact h13 | exact h02.symm |
        exact h12.symm | exact h23 | exact h03.symm | exact h13.symm | exact h23.symm
  have hq_pair : Pairwise fun i j ↦ q i ≠ q j := by
    have h01 : originPoint hn1 ≠ inftyPoint hn1 := (inftyPoint_ne_originPoint hn1).symm
    have h02 : originPoint hn1 ≠ q₂ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hq₂, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [r₁] at this)
    have h03 : originPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hp₃, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [s₁] at this)
    have h12 : inftyPoint hn1 ≠ q₂ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hq₂, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h13 : inftyPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hp₃, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h23 : q₂ ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [hq₂, hp₃, mkFinVec_zero, mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.imI h; norm_num [r₁, s₁] at this)
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [q] <;>
      first | exact absurd rfl hij | exact h01 | exact h02 | exact h03 |
        exact h01.symm | exact h12 | exact h13 | exact h02.symm |
        exact h12.symm | exact h23 | exact h03.symm | exact h13.symm | exact h23.symm
  have hp0 : p 0 = originPoint hn1 := rfl
  have hp1 : p 1 = inftyPoint hn1 := rfl
  have hp2 : p 2 = p₂ := rfl
  have hp3 : p 3 = p₃ := rfl
  have hq0 : q 0 = originPoint hn1 := rfl
  have hq1 : q 1 = inftyPoint hn1 := rfl
  have hq2 : q 2 = q₂ := rfl
  have hq3 : q 3 = p₃ := rfl
  have hp2l : stdLift hn1 (cB p₂) (Fin.last n) = 1 := by rw [hp₂, mkFinVec_last hn1]
  have hp3l : stdLift hn1 (cB p₃) (Fin.last n) = 1 := by rw [hp₃, mkFinVec_last hn1]
  have hq2l : stdLift hn1 (cB q₂) (Fin.last n) = 1 := by rw [hq₂, mkFinVec_last hn1]
  have hp2_0 : stdLift hn1 (cB p₂) 0 = r₁ := by rw [hp₂, mkFinVec_zero]
  have hp3_0 : stdLift hn1 (cB p₃) 0 = s₁ := by rw [hp₃, mkFinVec_zero]
  have hq2_0 : stdLift hn1 (cB q₂) 0 = r₁ := by rw [hq₂, mkFinVec_zero]
  let a : ℍ[ℝ] := ⟨-1, 1, -1, 1⟩; let b : ℍ[ℝ] := ⟨-1, 1, -1, -1⟩
  have ha_nsq : ‖a‖ ^ 2 = 4 := by rw [q_norm_sq_coords]; norm_num [a]
  have hb_nsq : ‖b‖ ^ 2 = 4 := by rw [q_norm_sq_coords]; norm_num [b]
  have ha_norm : ‖a‖ = 2 := by nlinarith [norm_nonneg a]
  have hb_norm : ‖b‖ = 2 := by nlinarith [norm_nonneg b]
  have hainv : a⁻¹ = (1 / 4 : ℝ) • star a := by rw [q_inv_eq_smul_star, ha_nsq]; norm_num
  have hbinv : b⁻¹ = (1 / 4 : ℝ) • star b := by rw [q_inv_eq_smul_star, hb_nsq]; norm_num
  have hcr1 : cR hn1 (cB (p 0)) (cB (p 1)) (cB (p 2)) (cB (p 3)) =
      cR hn1 (cB (q 0)) (cB (q 1)) (cB (q 2)) (cB (q 3)) := by
    rw [hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, crossRatio_def, crossRatio_def,
      liftCrossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty]
    simp only [hermForm_originLift_right_eq hn1, hermForm_inftyLift_right_eq hn1,
      hp2l, hp3l, hq2l, hp2_0, hp3_0, hq2_0]
  have hcr2 : IsSimilar (cR hn1 (cB (p 0)) (cB (p 3)) (cB (p 2)) (cB (p 1)))
      (cR hn1 (cB (q 0)) (cB (q 3)) (cB (q 2)) (cB (q 1))) := by
    have hL : cR hn1 (cB (p 0)) (cB (p 3)) (cB (p 2)) (cB (p 1)) = r₁ * a⁻¹ := by
      rw [hp0, hp1, hp2, hp3, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn1, hp2_0, hermForm_inftyLift_originLift hn1,
        hermForm_inftyLift_left_eq hn1, hp3l, ha_val]; simp [a]
    have hR : cR hn1 (cB (q 0)) (cB (q 3)) (cB (q 2)) (cB (q 1)) = r₁ * b⁻¹ := by
      rw [hq0, hq1, hq2, hq3, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_originLift_right_eq hn1, hq2_0, hermForm_inftyLift_originLift hn1,
        hermForm_inftyLift_left_eq hn1, hp3l, hb_val]; simp [b]
    rw [hL, hR, isSimilar_iff, hainv, hbinv, mul_smul_comm, mul_smul_comm]
    refine ⟨?_, by simp [norm_smul, ha_norm, hb_norm]⟩
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, QuaternionAlgebra.re_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      r₁, a, b]
    norm_num
  have hcr3 : IsSimilar (cR hn1 (cB (p 1)) (cB (p 3)) (cB (p 2)) (cB (p 0)))
      (cR hn1 (cB (q 1)) (cB (q 3)) (cB (q 2)) (cB (q 0))) := by
    have hL : cR hn1 (cB (p 1)) (cB (p 3)) (cB (p 2)) (cB (p 0)) = a⁻¹ * star s₁ := by
      rw [hp0, hp1, hp2, hp3, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_inftyLift_right_eq hn1, hp2l, hermForm_originLift_inftyLift hn1,
        hermForm_originLift_left_eq hn1, hp3_0, ha_val]; simp [a]
    have hR : cR hn1 (cB (q 1)) (cB (q 3)) (cB (q 2)) (cB (q 0)) = b⁻¹ * star s₁ := by
      rw [hq0, hq1, hq2, hq3, crossRatio_def, liftCrossRatio_def, stdLift_origin, stdLift_infty,
        hermForm_inftyLift_right_eq hn1, hq2l, hermForm_originLift_inftyLift hn1,
        hermForm_originLift_left_eq hn1, hp3_0, hb_val]; simp [b]
    rw [hL, hR, isSimilar_iff, hainv, hbinv, smul_mul_assoc, smul_mul_assoc]
    refine ⟨?_, by simp [norm_smul, ha_norm, hb_norm]⟩
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, QuaternionAlgebra.re_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      s₁, a, b]
    norm_num
  have hang123 : cA hn1 (cB (p 0)) (cB (p 1)) (cB (p 2)) =
      cA hn1 (cB (q 0)) (cB (q 1)) (cB (q 2)) := by
    rw [hp0, hp1, hp2, hq0, hq1, hq2, cartanAngle_def, cartanAngle_def, liftCartanAngle_def,
      liftCartanAngle_def, stdLift_origin, stdLift_infty,
      hermTriple_origin_infty_stdLift hn1
        (fun h ↦ hp_pair (by decide : (2 : Fin 4) ≠ 1) (hp1 ▸ hp2 ▸ coeBoundary_injective n h)),
      hermTriple_origin_infty_stdLift hn1
        (fun h ↦ hq_pair (by decide : (2 : Fin 4) ≠ 1) (hq1 ▸ hq2 ▸ coeBoundary_injective n h)),
      hp2_0, hq2_0]
  have hang124 : cA hn1 (cB (p 0)) (cB (p 1)) (cB (p 3)) =
      cA hn1 (cB (q 0)) (cB (q 1)) (cB (q 3)) := rfl
  have hang234 : cA hn1 (cB (p 1)) (cB (p 2)) (cB (p 3)) =
      cA hn1 (cB (q 1)) (cB (q 2)) (cB (q 3)) := by
    have hTp : hermTriple (inftyLift n) (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)) = star a := by
      rw [hermTriple_def, hermForm_inftyLift_right_eq hn1, hp2l,
        hermForm_conj_symm (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)), ha_val,
        hermForm_inftyLift_left_eq hn1, hp3l]; simp [a]
    have hTq : hermTriple (inftyLift n) (stdLift hn1 (cB q₂)) (stdLift hn1 (cB p₃)) = star b := by
      rw [hermTriple_def, hermForm_inftyLift_right_eq hn1, hq2l,
        hermForm_conj_symm (stdLift hn1 (cB q₂)) (stdLift hn1 (cB p₃)), hb_val,
        hermForm_inftyLift_left_eq hn1, hp3l]; simp [b]
    rw [hp1, hp2, hp3, hq1, hq2, hq3, cartanAngle_def, cartanAngle_def, liftCartanAngle_def,
      liftCartanAngle_def, stdLift_infty, hTp, hTq]
    simp only [Quaternion.re_star, _root_.norm_star, ha_norm, hb_norm,
      show a.re = -1 from rfl, show b.re = -1 from rfl]
  have hcond : ThmCongPrintedCond hn1 p q :=
    ⟨hcr1 ▸ isSimilar_refl _, hcr2, hcr3, hang123, hang124, hang234⟩
  have hp_imDet : quadImDet hn1 p = -1 := by
    have h0 : stdLift hn1 (cB (p 0)) = originLift n := by rw [hp0, stdLift_origin]
    have h1 : stdLift hn1 (cB (p 1)) = inftyLift n := by rw [hp1, stdLift_infty]
    rw [quadImDet_def, liftQuadImDet_origin_infty hn1 h0 h1
      (by simpa [hp2] using hp2l) (by simpa [hp3] using hp3l)]
    rw [hp2, hp3, hp2_0, hp3_0, ha_val, imDet_def, Matrix.det_fin_three]; norm_num [r₁, s₁]
  have hq_imDet : quadImDet hn1 q = 1 := by
    have h0 : stdLift hn1 (cB (q 0)) = originLift n := by rw [hq0, stdLift_origin]
    have h1 : stdLift hn1 (cB (q 1)) = inftyLift n := by rw [hq1, stdLift_infty]
    rw [quadImDet_def, liftQuadImDet_origin_infty hn1 h0 h1
      (by simpa [hq2] using hq2l) (by simpa [hq3] using hp3l)]
    rw [hq2, hq3, hq2_0, hp3_0, hb_val, imDet_def, Matrix.det_fin_three]; norm_num [r₁, s₁]
  have hcos_p : Real.cos (cA hn1 (cB (p 0)) (cB (p 2)) (cB (p 3))) = 1 / 10 := by
    have hT : hermTriple (originLift n) (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)) =
        r₁ * star a * star s₁ := by
      rw [hermTriple_def, hermForm_originLift_right_eq hn1, hp2_0,
        hermForm_conj_symm (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)), ha_val,
        hermForm_originLift_left_eq hn1, hp3_0]
    rw [hp0, hp2, hp3,
      cos_cartanAngle hn1 (isLift_stdLift hn1 _) (isLift_stdLift hn1 _) (isLift_stdLift hn1 _),
      stdLift_origin, hT]
    have hre : (r₁ * star a * star s₁).re = -1 / 4 := by
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, r₁, a, s₁]; norm_num
    have hnr₁ : ‖r₁‖ ^ 2 = 5 / 4 := by rw [q_norm_sq_coords]; norm_num [r₁]
    have hns₁ : ‖s₁‖ ^ 2 = 5 / 4 := by rw [q_norm_sq_coords]; norm_num [s₁]
    have hnorm : ‖r₁ * star a * star s₁‖ = 5 / 2 := by
      rw [norm_mul, norm_mul, _root_.norm_star, _root_.norm_star, ha_norm]
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp
        (by rw [mul_pow, mul_pow, hnr₁, hns₁]; norm_num)
    rw [hre, hnorm]; norm_num
  have hcos_q : Real.cos (cA hn1 (cB (q 0)) (cB (q 2)) (cB (q 3))) = 9 / 10 := by
    have hT : hermTriple (originLift n) (stdLift hn1 (cB q₂)) (stdLift hn1 (cB p₃)) =
        r₁ * star b * star s₁ := by
      rw [hermTriple_def, hermForm_originLift_right_eq hn1, hq2_0,
        hermForm_conj_symm (stdLift hn1 (cB q₂)) (stdLift hn1 (cB p₃)), hb_val,
        hermForm_originLift_left_eq hn1, hp3_0]
    rw [hq0, hq2, hq3,
      cos_cartanAngle hn1 (isLift_stdLift hn1 _) (isLift_stdLift hn1 _) (isLift_stdLift hn1 _),
      stdLift_origin, hT]
    have hre : (r₁ * star b * star s₁).re = -9 / 4 := by
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, r₁, b, s₁]; norm_num
    have hnr₁ : ‖r₁‖ ^ 2 = 5 / 4 := by rw [q_norm_sq_coords]; norm_num [r₁]
    have hns₁ : ‖s₁‖ ^ 2 = 5 / 4 := by rw [q_norm_sq_coords]; norm_num [s₁]
    have hnorm : ‖r₁ * star b * star s₁‖ = 5 / 2 := by
      rw [norm_mul, norm_mul, _root_.norm_star, _root_.norm_star, hb_norm]
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp
        (by rw [mul_pow, mul_pow, hnr₁, hns₁]; norm_num)
    rw [hre, hnorm]; norm_num
  have hang_ne : cA hn1 (cB (p 0)) (cB (p 2)) (cB (p 3)) ≠
      cA hn1 (cB (q 0)) (cB (q 2)) (cB (q 3)) := by
    intro h
    have hc := congrArg Real.cos h
    rw [hcos_p, hcos_q] at hc
    norm_num at hc
  have hnot_sp : ¬ ∃ h : Sp n, ∀ i, h • p i = q i := fun h ↦
    hang_ne ((quadruple_congruent_sp_iff hn1 hp_pair hq_pair).mp h).2
  have hnot_psp : ¬ ∃ h : PSp n, ∀ i, h • p i = q i := fun h ↦
    hang_ne ((quadruple_congruent_psp_iff hn1 hp_pair hq_pair).mp h).2
  exact ⟨p, q, hp_pair, hq_pair, hcond, by rw [hp_imDet, hq_imDet]; norm_num, hang_ne,
    hnot_sp, hnot_psp⟩

/-- **Non-vacuity witness (`2 ≤ n`)**: for every `n ≥ 2`, there exist non-coplanar (`quadImDet ≠ 0`)
pairwise distinct boundary quadruples `p, q : Fin 4 → Boundary n` satisfying all hypotheses and
conclusions of `quadruple_congruent_sp_iff`, connected by a nontrivial `h : Sp n` (`p ≠ q`). -/
theorem exists_noncoplanar_congruent_boundary_quadruples {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p q : Fin 4 → Boundary n) (h : Sp n),
      (Pairwise fun i j ↦ p i ≠ p j) ∧
      (Pairwise fun i j ↦ q i ≠ q j) ∧
      p ≠ q ∧
      quadImDet (by omega) p ≠ 0 ∧
      ThmCongPrintedCond (by omega) p q ∧
      cA (by omega) (cB (p 0)) (cB (p 2)) (cB (p 3)) =
        cA (by omega) (cB (q 0)) (cB (q 2)) (cB (q 3)) ∧
      (∀ i, h • p i = q i) := by
  have hn1 : 1 ≤ n := by omega
  let r₁ : ℍ[ℝ] := ⟨-1 / 2, 1, 0, 0⟩; let r₂ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let s₁ : ℍ[ℝ] := ⟨-1 / 2, 0, 1, 0⟩; let s₂ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hnr₂ : ‖r₂‖ ^ 2 = 1 := by rw [q_norm_sq_coords]; norm_num [r₂]
  have hns₂ : ‖s₂‖ ^ 2 = 1 := by rw [q_norm_sq_coords]; norm_num [s₂]
  obtain ⟨p₂, _, hp₂⟩ := exists_boundary_mid_of_null hn r₁ r₂ (by rw [hnr₂]; norm_num [r₁])
  obtain ⟨p₃, _, hp₃⟩ := exists_boundary_mid_of_null hn s₁ s₂ (by rw [hns₂]; norm_num [s₁])
  let p : Fin 4 → Boundary n := ![originPoint hn1, inftyPoint hn1, p₂, p₃]
  have ha_val : hF (stdLift hn1 (cB p₂)) (stdLift hn1 (cB p₃)) = ⟨-1, 1, -1, 1⟩ := by
    rw [hp₂, hp₃, hermForm_mkFinVec_single hn]; ext <;> simp [r₁, r₂, s₁, s₂]
  have hp2l : stdLift hn1 (cB p₂) (Fin.last n) = 1 := by rw [hp₂, mkFinVec_last hn1]
  have hp3l : stdLift hn1 (cB p₃) (Fin.last n) = 1 := by rw [hp₃, mkFinVec_last hn1]
  have hp2_0 : stdLift hn1 (cB p₂) 0 = r₁ := by rw [hp₂, mkFinVec_zero]
  have hp3_0 : stdLift hn1 (cB p₃) 0 = s₁ := by rw [hp₃, mkFinVec_zero]
  have hp_pair : Pairwise fun i j ↦ p i ≠ p j := by
    have h01 : originPoint hn1 ≠ inftyPoint hn1 := (inftyPoint_ne_originPoint hn1).symm
    have h02 : originPoint hn1 ≠ p₂ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hp₂, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [r₁] at this)
    have h03 : originPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [stdLift_origin, hp₃, originLift_of_ne_last (fin_zero_ne_last hn1), mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.re h; norm_num [s₁] at this)
    have h12 : inftyPoint hn1 ≠ p₂ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hp₂, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h13 : inftyPoint hn1 ≠ p₃ := boundary_ne_of_stdLift hn1 (i := Fin.last n) (by
      rw [stdLift_infty, hp₃, inftyLift_of_ne_zero (fin_zero_ne_last hn1).symm, mkFinVec_last hn1]
      exact zero_ne_one)
    have h23 : p₂ ≠ p₃ := boundary_ne_of_stdLift hn1 (i := 0) (by
      rw [hp₂, hp₃, mkFinVec_zero, mkFinVec_zero]
      intro h; have := congrArg QuaternionAlgebra.imI h; norm_num [r₁, s₁] at this)
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [p] <;>
      first | exact absurd rfl hij | exact h01 | exact h02 | exact h03 |
        exact h01.symm | exact h12 | exact h13 | exact h02.symm |
        exact h12.symm | exact h23 | exact h03.symm | exact h13.symm | exact h23.symm
  have hp0 : p 0 = originPoint hn1 := rfl
  have hp1 : p 1 = inftyPoint hn1 := rfl
  have hp2 : p 2 = p₂ := rfl
  have hp3 : p 3 = p₃ := rfl
  have hp_imDet : quadImDet hn1 p = -1 := by
    have h0 : stdLift hn1 (cB (p 0)) = originLift n := by rw [hp0, stdLift_origin]
    have h1 : stdLift hn1 (cB (p 1)) = inftyLift n := by rw [hp1, stdLift_infty]
    rw [quadImDet_def, liftQuadImDet_origin_infty hn1 h0 h1
      (by simpa [hp2] using hp2l) (by simpa [hp3] using hp3l)]
    rw [hp2, hp3, hp2_0, hp3_0, ha_val, imDet_def, Matrix.det_fin_three]; norm_num [r₁, s₁]
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hqj_ne : qj ≠ 0 := fun h ↦ by have := congrArg QuaternionAlgebra.imJ h; norm_num [qj] at this
  let h : Sp n := diagSp hn1 qj hqj_ne 1
  let q : Fin 4 → Boundary n := fun i ↦ h • p i
  have hq_pair : Pairwise fun i j ↦ q i ≠ q j :=
    fun _ _ hij heq ↦ hp_pair hij (MulAction.injective h heq)
  have hne_pq : p ≠ q := by
    intro heq
    have hp2_eq : cB (h • p₂) = cB p₂ := congrArg cB (congrFun heq.symm 2)
    have hinf : cB p₂ ≠ cB (inftyPoint hn1) :=
      fun h0 ↦ hp_pair (by decide : (1 : Fin 4) ≠ 2) (coeBoundary_injective n h0).symm
    have hs := stdLift_diagSp_smul hn1 qj hqj_ne 1 hinf
    change stdLift hn1 (h • cB p₂) = _ at hs
    rw [← coeBoundary_smul, hp2_eq] at hs
    have h0 := congrArg QuaternionAlgebra.imI (congrFun hs 0)
    simp only [vecScale_apply, diagSp_mulVec_zero, hp2_0] at h0
    norm_num [qj, r₁] at h0
  obtain ⟨hcond, hang⟩ := (quadruple_congruent_sp_iff hn1 hp_pair hq_pair).mp ⟨h, fun _ ↦ rfl⟩
  exact ⟨p, q, h, hp_pair, hq_pair, hne_pq, by rw [hp_imDet]; norm_num, hcond, hang,
    fun _ ↦ rfl⟩

end Papers.arxiv_1505_01240
