module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_00793.UnimodularFlowHelpers
public import Papers.arxiv_1501_00793.UnimodularLieGroups4D

/-!
# Ricci Flow Quasi-Convergence for Class A7ii (`U3I0`, Section 8.3–8.4)

Formalization in Lean with standard Lean axioms of Subcase (A7ii) of Section 8 of Songbo Hou,
*Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`):

* Frame `matLambdaA7ii a2 a3 a6` (`|a2| < 1`), structure constants `a7iiStructConst`, and the
  exact diagonal Ricci flow ODE system along the invariant locus `B = (1 - a2^2) C`
  (`isMetricFlowOn_diagBasisBilin_frameA7ii_iff`).
* Explicit closed-form canonical smooth Ricci flow `ricciFlowMetricA7ii`
  (`isSmoothRicciFlowOn_ricciFlowMetricA7ii`) and uniqueness on `[0, ∞)` (`eq_a7iiSol_of_ode`)
  under `λ₂ = (1 - a₂²) λ₃` with conserved `B D = λ₂ λ₄`.
* Lemma 8.2 (`lemma_8_2_sameFrame_iff`: `[g]_α` is a 2-parameter family characterized by
  `λ̄₂ λ̄₄ = λ₂ λ₄`).
* Relative-frame transition `Λ Λ'⁻¹ = A` (`matLambdaA7ii_mul_inv_eq`), 9-term Frobenius norm
  expansion (`lieBilinDiffNormSq_a7ii_twoFrames`), necessity of `a₂' = a₂`, and Theorem 8.2
  (`theorem_8_2_twoFrames_iff`: `[g]` is a 2-parameter family).

## Main declarations

* `Papers.«arxiv-1501.00793».matLambdaA7ii`, `Papers.«arxiv-1501.00793».frameA7ii`,
  `Papers.«arxiv-1501.00793».a7iiStructConst`,
  `Papers.«arxiv-1501.00793».bracket_frameA7ii_eq_sum`,
  `Papers.«arxiv-1501.00793».isMetricFlowOn_diagBasisBilin_frameA7ii_iff`,
  `Papers.«arxiv-1501.00793».a7iiSolA`, `Papers.«arxiv-1501.00793».a7iiSolB`,
  `Papers.«arxiv-1501.00793».a7iiSolC`, `Papers.«arxiv-1501.00793».a7iiSolD`,
  `Papers.«arxiv-1501.00793».a7iiHorizon`, `Papers.«arxiv-1501.00793».ricciFlowMetricA7ii`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_ricciFlowMetricA7ii`,
  `Papers.«arxiv-1501.00793».eq_a7iiSol_of_ode`,
  `Papers.«arxiv-1501.00793».lemma_8_2_sameFrame_iff`,
  `Papers.«arxiv-1501.00793».matA7iiTransition`,
  `Papers.«arxiv-1501.00793».theorem_8_2_twoFrames_iff`

## Source correspondence

* `main.tex`, Section 8.3–8.4 (lines 778–879): Class A7ii (`U3I0`).

## Formalization Notes

None in Section 8.3–8.4.
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### Class A7 (`U3I0`): Subcase (A7ii) (Section 8.3–8.4) -/

section ClassA7ii

/-- Frame transformation matrix `Λ` for Class A7ii (Section 8.4). -/
def matLambdaA7ii (a2 a3 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -a3,  0, a6;
     0,   1, a2, a3;
     0,   0,  1,  0;
     0,   0,  0,  1]

/-- Definitional unfolding of `matLambdaA7ii`. -/
theorem matLambdaA7ii_def (a2 a3 a6 : ℝ) :
    matLambdaA7ii a2 a3 a6 =
      !![1, -a3,  0, a6;
         0,   1, a2, a3;
         0,   0,  1,  0;
         0,   0,  0,  1] := by rfl

/-- `matLambdaA7ii a2 a3 a6` has determinant `1`. -/
@[simp] theorem det_matLambdaA7ii (a2 a3 a6 : ℝ) : (matLambdaA7ii a2 a3 a6).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [matLambdaA7ii])]
  simp [Fin.prod_univ_four, matLambdaA7ii]

/-- `matLambdaA7ii a2 a3 a6` has unit determinant. -/
theorem isUnit_det_matLambdaA7ii (a2 a3 a6 : ℝ) : IsUnit (matLambdaA7ii a2 a3 a6).det := by
  rw [det_matLambdaA7ii]; exact isUnit_one

/-- Transformed basis `frameTransform basisA7 (matLambdaA7ii a2 a3 a6)` for Class A7ii. -/
def frameA7ii (a2 a3 a6 : ℝ) : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7) :=
  frameTransform basisA7 (matLambdaA7ii a2 a3 a6) (isUnit_det_matLambdaA7ii a2 a3 a6)

/-- Definitional unfolding of `frameA7ii`. -/
theorem frameA7ii_def (a2 a3 a6 : ℝ) :
    frameA7ii a2 a3 a6 =
      frameTransform basisA7 (matLambdaA7ii a2 a3 a6) (isUnit_det_matLambdaA7ii a2 a3 a6) := by
  rfl

/-- Structure constants of `GroupA7` in `frameA7ii a2 a3 a6`. -/
def a7iiStructConst (a2 : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 1 => a2 | 1, 0, 1 => -a2
  | 0, 1, 2 => 1 - a2 ^ 2 | 1, 0, 2 => -(1 - a2 ^ 2)
  | 0, 2, 1 => 1 | 2, 0, 1 => -1
  | 0, 2, 2 => -a2 | 2, 0, 2 => a2
  | 1, 2, 3 => -1 | 2, 1, 3 => 1
  | _, _, _ => 0

/-- Definitional unfolding of `a7iiStructConst`. -/
theorem a7iiStructConst_def (a2 : ℝ) :
    a7iiStructConst a2 = fun
      | 0, 1, 1 => a2 | 1, 0, 1 => -a2
      | 0, 1, 2 => 1 - a2 ^ 2 | 1, 0, 2 => -(1 - a2 ^ 2)
      | 0, 2, 1 => 1 | 2, 0, 1 => -1
      | 0, 2, 2 => -a2 | 2, 0, 2 => a2
      | 1, 2, 3 => -1 | 2, 1, 3 => 1
      | _, _, _ => 0 := by rfl

/-- Expansion of Lie brackets in `frameA7ii a2 a3 a6` via `a7iiStructConst a2`. -/
theorem bracket_frameA7ii_eq_sum (a2 a3 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA7ii a2 a3 a6 i, frameA7ii a2 a3 a6 j⁆ =
      ∑ k : Fin 4, a7iiStructConst a2 i j k • frameA7ii a2 a3 a6 k := by
  fin_cases i <;> fin_cases j <;>
    simp [frameA7ii, matLambdaA7ii, Fin.sum_univ_four, a7iiStructConst,
      add_lie, lie_add, smul_lie, lie_smul] <;> module

private def f4 {α : Type*} (x0 x1 x2 x3 : α) : Fin 4 → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3

private lemma f4_0 {α : Type*} (x0 x1 x2 x3 : α) : f4 x0 x1 x2 x3 0 = x0 := rfl
private lemma f4_1 {α : Type*} (x0 x1 x2 x3 : α) : f4 x0 x1 x2 x3 1 = x1 := rfl
private lemma f4_2 {α : Type*} (x0 x1 x2 x3 : α) : f4 x0 x1 x2 x3 2 = x2 := rfl
private lemma f4_3 {α : Type*} (x0 x1 x2 x3 : α) : f4 x0 x1 x2 x3 3 = x3 := rfl

private def a7iiC (a2 : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  f4
    (f4 (f4 0 0 0 0) (f4 0 a2 (1 - a2 ^ 2) 0) (f4 0 1 (-a2) 0) (f4 0 0 0 0))
    (f4 (f4 0 (-a2) (-(1 - a2 ^ 2)) 0) (f4 0 0 0 0) (f4 0 0 0 (-1)) (f4 0 0 0 0))
    (f4 (f4 0 (-1) a2 0) (f4 0 0 0 1) (f4 0 0 0 0) (f4 0 0 0 0))
    (f4 (f4 0 0 0 0) (f4 0 0 0 0) (f4 0 0 0 0) (f4 0 0 0 0))

private lemma a7iiStructConst_eq_f4 (a2 : ℝ) (i j k : Fin 4) :
    a7iiStructConst a2 i j k = a7iiC a2 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private def ricciA7iiVal (a2 A B C D : ℝ) : Fin 4 → Fin 4 → ℝ :=
  f4
    (f4 (-(B ^ 2 + 2 * (1 + a2 ^ 2) * B * C + (1 - a2 ^ 2) ^ 2 * C ^ 2) / (2 * B * C)) 0 0 0)
    (f4 0 (-(A * D - B ^ 2 + (1 - a2 ^ 2) ^ 2 * C ^ 2) / (2 * A * C))
      (a2 * ((1 - a2 ^ 2) * C - B) / A) 0)
    (f4 0 (a2 * ((1 - a2 ^ 2) * C - B) / A)
      (-(A * D + B ^ 2 - (1 - a2 ^ 2) ^ 2 * C ^ 2) / (2 * A * B)) 0)
    (f4 0 0 0 (D ^ 2 / (2 * B * C)))

private def koszulA7ii (a2 A B C D : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  f4
    (f4 (f4 0 0 0 0) (f4 0 0 (((1 - a2 ^ 2) * C - B) / (2 * C)) 0)
      (f4 0 ((B - (1 - a2 ^ 2) * C) / (2 * B)) 0 0) (f4 0 0 0 0))
    (f4 (f4 0 (-a2) (-((1 - a2 ^ 2) * C + B) / (2 * C)) 0) (f4 (a2 * B / A) 0 0 0)
      (f4 ((B + (1 - a2 ^ 2) * C) / (2 * A)) 0 0 (-(1 / 2))) (f4 0 0 (D / (2 * C)) 0))
    (f4 (f4 0 (-(B + (1 - a2 ^ 2) * C) / (2 * B)) a2 0)
      (f4 (((1 - a2 ^ 2) * C + B) / (2 * A)) 0 0 (1 / 2))
      (f4 (-a2 * C / A) 0 0 0) (f4 0 (-D / (2 * B)) 0 0))
    (f4 (f4 0 0 0 0) (f4 0 0 (D / (2 * C)) 0) (f4 0 (-D / (2 * B)) 0 0) (f4 0 0 0 0))

private theorem koszulChristoffel_a7ii (a2 : ℝ) {A B C D : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (hD : D ≠ 0) (i j k : Fin 4) :
    koszulChristoffel (a7iiStructConst a2) ![A, B, C, D] i j k = koszulA7ii a2 A B C D i j k := by
  rw [koszulChristoffel_def]
  have hvec : (![A, B, C, D] : Fin 4 → ℝ) = f4 A B C D := by ext x; fin_cases x <;> rfl
  rw [hvec, a7iiStructConst_eq_f4, a7iiStructConst_eq_f4, a7iiStructConst_eq_f4]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    (simp only [a7iiC, koszulA7ii, f4_0, f4_1, f4_2, f4_3]
     field_simp [hA, hB, hC, hD]
     first | done | ring)

private theorem ricciA7ii_of_sum (a2 a3 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4)
    (hsum : ∑ m : Fin 4, ∑ p : Fin 4,
        (koszulA7ii a2 A B C D a b p * koszulA7ii a2 A B C D m p m -
          koszulA7ii a2 A B C D m b p * koszulA7ii a2 A B C D a p m -
          a7iiStructConst a2 m a p * koszulA7ii a2 A B C D p b m) =
        ricciA7iiVal a2 A B C D a b) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA7ii a2 a3 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA7ii a2 a3 a6) hw)
        (frameA7ii a2 a3 a6 a) (frameA7ii a2 a3 a6 b) = ricciA7iiVal a2 A B C D a b := by
  intro hw
  rw [ricciOfForm_diagBasisBilin_apply (frameA7ii a2 a3 a6) (a7iiStructConst a2)
    (bracket_frameA7ii_eq_sum a2 a3 a6) hw]
  simpa only [koszulChristoffel_a7ii a2 hA.ne' hB.ne' hC.ne' hD.ne'] using hsum

private theorem ricciA7ii_sum_row0 (a2 : ℝ) {A B C D : ℝ} (hB : B ≠ 0) (hC : C ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA7ii a2 A B C D 0 b p * koszulA7ii a2 A B C D m p m -
        koszulA7ii a2 A B C D m b p * koszulA7ii a2 A B C D 0 p m -
        a7iiStructConst a2 m 0 p * koszulA7ii a2 A B C D p b m) =
      ricciA7iiVal a2 A B C D 0 b := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb with rfl | rfl | rfl | rfl <;>
    (simp_rw [Fin.sum_univ_four, a7iiStructConst_eq_f4]
     simp only [koszulA7ii, a7iiC, ricciA7iiVal, f4_0, f4_1, f4_2, f4_3, mul_zero, zero_mul]
     first | done | (field_simp [hB, hC]; ring))

private theorem ricciA7ii_sum_row1 (a2 : ℝ) {A B C D : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA7ii a2 A B C D 1 b p * koszulA7ii a2 A B C D m p m -
        koszulA7ii a2 A B C D m b p * koszulA7ii a2 A B C D 1 p m -
        a7iiStructConst a2 m 1 p * koszulA7ii a2 A B C D p b m) =
      ricciA7iiVal a2 A B C D 1 b := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb with rfl | rfl | rfl | rfl <;>
    (simp_rw [Fin.sum_univ_four, a7iiStructConst_eq_f4]
     simp only [koszulA7ii, a7iiC, ricciA7iiVal, f4_0, f4_1, f4_2, f4_3, mul_zero, zero_mul]
     first | done | (field_simp [hA, hB, hC]; ring))

private theorem ricciA7ii_sum_row2 (a2 : ℝ) {A B C D : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA7ii a2 A B C D 2 b p * koszulA7ii a2 A B C D m p m -
        koszulA7ii a2 A B C D m b p * koszulA7ii a2 A B C D 2 p m -
        a7iiStructConst a2 m 2 p * koszulA7ii a2 A B C D p b m) =
      ricciA7iiVal a2 A B C D 2 b := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb with rfl | rfl | rfl | rfl <;>
    (simp_rw [Fin.sum_univ_four, a7iiStructConst_eq_f4]
     simp only [koszulA7ii, a7iiC, ricciA7iiVal, f4_0, f4_1, f4_2, f4_3, mul_zero, zero_mul]
     first | done | (field_simp [hA, hB, hC]; ring))

private theorem ricciA7ii_sum_row3 (a2 : ℝ) {A B C D : ℝ} (hB : B ≠ 0) (hC : C ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA7ii a2 A B C D 3 b p * koszulA7ii a2 A B C D m p m -
        koszulA7ii a2 A B C D m b p * koszulA7ii a2 A B C D 3 p m -
        a7iiStructConst a2 m 3 p * koszulA7ii a2 A B C D p b m) =
      ricciA7iiVal a2 A B C D 3 b := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb with rfl | rfl | rfl | rfl <;>
    (simp_rw [Fin.sum_univ_four, a7iiStructConst_eq_f4]
     simp only [koszulA7ii, a7iiC, ricciA7iiVal, f4_0, f4_1, f4_2, f4_3, mul_zero, zero_mul]
     first | done | (field_simp [hB, hC]; ring))

private lemma ricciOfForm_frameA7ii_diagBasisBilin (a2 a3 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA7ii a2 a3 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA7ii a2 a3 a6) hw)
        (frameA7ii a2 a3 a6 a) (frameA7ii a2 a3 a6 b) = ricciA7iiVal a2 A B C D a b := by
  intro hw
  refine ricciA7ii_of_sum a2 a3 a6 hA hB hC hD a b ?_
  match a with
  | 0 => exact ricciA7ii_sum_row0 a2 hB.ne' hC.ne' b
  | 1 => exact ricciA7ii_sum_row1 a2 hA.ne' hB.ne' hC.ne' b
  | 2 => exact ricciA7ii_sum_row2 a2 hA.ne' hB.ne' hC.ne' b
  | 3 => exact ricciA7ii_sum_row3 a2 hB.ne' hC.ne' b

/-- Exact diagonal Ricci flow ODE system on `GroupA7` in `frameA7ii a2 a3 a6` along the
invariant locus `B = (1 - a2 ^ 2) * C` (Section 8.3). -/
theorem isMetricFlowOn_diagBasisBilin_frameA7ii_iff
    (a2 a3 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t)
    (hBC : ∀ t ∈ s, B t = (1 - a2 ^ 2) * C t) :
    let Y := frameA7ii a2 a3 a6
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i :=
      fun t ht i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht]
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin Y ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin Y (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A
          (((B t) ^ 2 + 2 * (1 + a2 ^ 2) * B t * C t + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) /
            (B t * C t)) t ∧
        HasDerivAt B
          ((A t * D t - (B t) ^ 2 + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * C t)) t ∧
        HasDerivAt C
          ((A t * D t + (B t) ^ 2 - (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * B t)) t ∧
        HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := by
  intro Y hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff Y (fun t ↦ ![A t, B t, C t, D t]) s hw]
  refine forall₂_congr fun t ht ↦ ?_
  have hAt := hA t ht; have hBt := hB t ht; have hCt := hC t ht; have hDt := hD t ht
  have hr0 := ricciOfForm_frameA7ii_diagBasisBilin a2 a3 a6 hAt hBt hCt hDt 0 0
  have hr1 := ricciOfForm_frameA7ii_diagBasisBilin a2 a3 a6 hAt hBt hCt hDt 1 1
  have hr2 := ricciOfForm_frameA7ii_diagBasisBilin a2 a3 a6 hAt hBt hCt hDt 2 2
  have hr3 := ricciOfForm_frameA7ii_diagBasisBilin a2 a3 a6 hAt hBt hCt hDt 3 3
  simp only [ricciA7iiVal, f4_0, f4_1, f4_2, f4_3] at hr0 hr1 hr2 hr3
  have heq0 : -2 * LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
      (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y 0) (Y 0) =
      ((B t) ^ 2 + 2 * (1 + a2 ^ 2) * B t * C t + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) /
        (B t * C t) := by
    rw [hr0]; field_simp [hBt.ne', hCt.ne']
  have heq1 : -2 * LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
      (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y 1) (Y 1) =
      (A t * D t - (B t) ^ 2 + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * C t) := by
    rw [hr1]; field_simp [hAt.ne', hCt.ne']
  have heq2 : -2 * LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
      (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y 2) (Y 2) =
      (A t * D t + (B t) ^ 2 - (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * B t) := by
    rw [hr2]; field_simp [hAt.ne', hBt.ne']
  have heq3 : -2 * LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
      (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y 3) (Y 3) =
      -(D t) ^ 2 / (B t * C t) := by
    rw [hr3]; field_simp [hBt.ne', hCt.ne']
  refine ⟨fun ⟨_, hdiag⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨hd0, hd1, hd2, hd3⟩ ↦ ⟨fun i j hij ↦ ?_,
    fun i ↦ ?_⟩⟩
  · have h0 := hdiag 0; rw [heq0] at h0; exact h0
  · have h1 := hdiag 1; rw [heq1] at h1; exact h1
  · have h2 := hdiag 2; rw [heq2] at h2; exact h2
  · have h3 := hdiag 3; rw [heq3] at h3; exact h3
  · rw [ricciOfForm_frameA7ii_diagBasisBilin a2 a3 a6 hAt hBt hCt hDt i j]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | rfl
      | (simp only [ricciA7iiVal, f4_1, f4_2]; rw [hBC t ht]; ring)
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [heq0]; exact hd0
    · rw [heq1]; exact hd1
    · rw [heq2]; exact hd2
    · rw [heq3]; exact hd3

/-- First diagonal component `A(t) = lam1 + 4 t` for Class A7ii. -/
def a7iiSolA (lam1 t : ℝ) : ℝ := lam1 + 4 * t

/-- Definitional unfolding of `a7iiSolA`. -/
theorem a7iiSolA_def (lam1 t : ℝ) : a7iiSolA lam1 t = lam1 + 4 * t := by rfl

/-- Second diagonal component `B(t) = (lam2^3 + 3(1 - a2^2) lam2 lam4 t)^{1/3}` for Class A7ii. -/
def a7iiSolB (a2 lam2 lam4 t : ℝ) : ℝ :=
  (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `a7iiSolB`. -/
theorem a7iiSolB_def (a2 lam2 lam4 t : ℝ) :
    a7iiSolB a2 lam2 lam4 t =
      (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (1 / 3 : ℝ) := by rfl

/-- Third diagonal component `C(t) = (1 - a2^2)⁻¹ B(t)` for Class A7ii. -/
def a7iiSolC (a2 lam2 lam4 t : ℝ) : ℝ :=
  (1 - a2 ^ 2)⁻¹ * (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `a7iiSolC`. -/
theorem a7iiSolC_def (a2 lam2 lam4 t : ℝ) :
    a7iiSolC a2 lam2 lam4 t =
      (1 - a2 ^ 2)⁻¹ * (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (1 / 3 : ℝ) := by rfl

/-- Fourth diagonal component `D(t) = lam2 lam4 (lam2^3 + 3(1 - a2^2) lam2 lam4 t)^{-1/3}`
for Class A7ii. -/
def a7iiSolD (a2 lam2 lam4 t : ℝ) : ℝ :=
  lam2 * lam4 * (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (-(1 / 3 : ℝ))

/-- Definitional unfolding of `a7iiSolD`. -/
theorem a7iiSolD_def (a2 lam2 lam4 t : ℝ) :
    a7iiSolD a2 lam2 lam4 t =
      lam2 * lam4 * (lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t) ^ (-(1 / 3 : ℝ)) := by rfl

/-- Backward extension radius `δ > 0` for the canonical Class A7ii Ricci flow. -/
def a7iiHorizon (a2 lam1 lam2 lam4 : ℝ) : ℝ :=
  min (lam1 / 8) (lam2 ^ 3 / (2 * (3 * (1 - a2 ^ 2) * lam2 * lam4)))

/-- Definitional unfolding of `a7iiHorizon`. -/
theorem a7iiHorizon_def (a2 lam1 lam2 lam4 : ℝ) :
    a7iiHorizon a2 lam1 lam2 lam4 =
      min (lam1 / 8) (lam2 ^ 3 / (2 * (3 * (1 - a2 ^ 2) * lam2 * lam4))) := by rfl

/-- Strict positivity of `a7iiHorizon` when `a2 ^ 2 < 1` and `lam1, lam2, lam4 > 0`. -/
theorem a7iiHorizon_pos {a2 lam1 lam2 lam4 : ℝ} (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) :
    0 < a7iiHorizon a2 lam1 lam2 lam4 := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  rw [a7iiHorizon_def]
  exact lt_min (by positivity) (by positivity)

private lemma a7iiHorizon_rad_pos {a2 lam1 lam2 lam4 : ℝ} (ha2 : a2 ^ 2 < 1)
    (h2 : 0 < lam2) (h4 : 0 < lam4) {t : ℝ}
    (ht : t ∈ Ioi (-a7iiHorizon a2 lam1 lam2 lam4)) :
    0 < lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  set α₀ : ℝ := lam2 ^ 3; set β₀ : ℝ := 3 * (1 - a2 ^ 2) * lam2 * lam4
  have hα₀ : 0 < α₀ := by positivity
  have hβ₀ : 0 < β₀ := by positivity
  have hgt : -a7iiHorizon a2 lam1 lam2 lam4 < t := ht
  have hle : a7iiHorizon a2 lam1 lam2 lam4 ≤ α₀ / (2 * β₀) := min_le_right _ _
  have hlt : α₀ / (2 * β₀) < α₀ / β₀ := by rw [div_lt_div_iff₀ (by positivity) hβ₀]; nlinarith
  have hneg : -t < α₀ / β₀ := by linarith
  rw [lt_div_iff₀ hβ₀] at hneg; linarith

/-- Positivity of canonical Class A7ii metric weights on `(-a7iiHorizon, ∞)`. -/
theorem a7iiWeights_pos {a2 lam1 lam2 lam3 lam4 : ℝ} (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) {t : ℝ}
    (ht : t ∈ Ioi (-a7iiHorizon a2 lam1 lam2 lam4)) :
    0 < a7iiSolA lam1 t ∧ 0 < a7iiSolB a2 lam2 lam4 t ∧
      0 < (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t ∧ 0 < a7iiSolD a2 lam2 lam4 t := by
  have hP := a7iiHorizon_rad_pos ha2 h2 h4 ht
  have hgt : -a7iiHorizon a2 lam1 lam2 lam4 < t := ht
  have hle : a7iiHorizon a2 lam1 lam2 lam4 ≤ lam1 / 8 := min_le_left _ _
  have hA : 0 < a7iiSolA lam1 t := by rw [a7iiSolA_def]; linarith
  have hB : 0 < a7iiSolB a2 lam2 lam4 t := by
    rw [a7iiSolB_def]; exact Real.rpow_pos_of_pos hP _
  have hC : 0 < (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t := mul_pos (div_pos h3 h2) hB
  have hD : 0 < a7iiSolD a2 lam2 lam4 t := by
    rw [a7iiSolD_def]; exact mul_pos (mul_pos h2 h4) (Real.rpow_pos_of_pos hP _)
  exact ⟨hA, hB, hC, hD⟩

/-- Canonical global forward smooth Ricci flow metric family on `GroupA7` (`U3I0`) for
Class A7ii in the diagonalizing frame `frameA7ii a2 a3 a6`. -/
def ricciFlowMetricA7ii (a2 a3 a6 lam1 lam2 lam3 lam4 : ℝ) (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Heis ∞ (ℝ × E2 × ℝ)
      (fun x : GroupA7 ↦ TangentSpace I4Heis x) :=
  diagLieMetricFamilyOnFour (frameA7ii a2 a3 a6) (a7iiHorizon_pos ha2 h1 h2 h4)
    (A := a7iiSolA lam1) (B := a7iiSolB a2 lam2 lam4)
    (C := fun t ↦ (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t) (D := a7iiSolD a2 lam2 lam4)
    (fun _ ht ↦ a7iiWeights_pos ha2 h1 h2 h3 h4 ht)

/-- Definitional unfolding of `ricciFlowMetricA7ii`. -/
theorem ricciFlowMetricA7ii_def (a2 a3 a6 lam1 lam2 lam3 lam4 : ℝ) (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4 =
      diagLieMetricFamilyOnFour (frameA7ii a2 a3 a6) (a7iiHorizon_pos ha2 h1 h2 h4)
        (A := a7iiSolA lam1) (B := a7iiSolB a2 lam2 lam4)
        (C := fun t ↦ (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t) (D := a7iiSolD a2 lam2 lam4)
        (fun _ ht ↦ a7iiWeights_pos ha2 h1 h2 h3 h4 ht) := by rfl

/-- `ricciFlowMetricA7ii` is a smooth Ricci flow on `GroupA7` (`U3I0`) on `[0, ∞)` whenever
`lam2 = (1 - a2 ^ 2) * lam3` (Section 8.3). -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA7ii
    (a2 a3 a6 lam1 lam2 lam3 lam4 : ℝ) (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hlam23 : lam2 = (1 - a2 ^ 2) * lam3) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4) (Ici 0) := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  set α₀ : ℝ := lam2 ^ 3; set β₀ : ℝ := 3 * (1 - a2 ^ 2) * lam2 * lam4
  have hα₀ : 0 < α₀ := by positivity
  have hβ₀ : 0 < β₀ := by positivity
  let δ := a7iiHorizon a2 lam1 lam2 lam4
  have hδ : 0 < δ := a7iiHorizon_pos ha2 h1 h2 h4
  have hsubP : Ioi (-δ) ⊆ Ioi (-α₀ / β₀) := Ioi_subset_Ioi (by
    have hle : δ ≤ α₀ / (2 * β₀) := min_le_right _ _
    have hlt : α₀ / (2 * β₀) ≤ α₀ / β₀ := by
      rw [div_le_div_iff₀ (by positivity) hβ₀]; nlinarith
    rw [neg_div, neg_le_neg_iff]; linarith)
  let A := a7iiSolA lam1; let B := a7iiSolB a2 lam2 lam4
  let C : ℝ → ℝ := fun t ↦ (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t
  let D := a7iiSolD a2 lam2 lam4
  have hC_eq : C = a7iiSolC a2 lam2 lam4 := funext fun t ↦ by
    dsimp only [C]; rw [a7iiSolB_def, a7iiSolC_def, hlam23]
    congr 1; field_simp [h1a.ne', h3.ne']
  have hpos : ∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t :=
    fun _ ht ↦ a7iiWeights_pos ha2 h1 h2 h3 h4 ht
  have hBC_rel : ∀ t ∈ Ioi (-δ), B t = (1 - a2 ^ 2) * C t := fun t _ ↦ by
    dsimp only [B, C]
    have hmul : (1 - a2 ^ 2) * (lam3 / lam2) = 1 := by
      rw [hlam23]; field_simp [h1a.ne', h3.ne']
    rw [← mul_assoc, hmul, one_mul]
  have hA_smooth : ContDiffOn ℝ ∞ A (Ioi (-δ)) := by
    rw [show A = fun t ↦ lam1 + 4 * t from funext fun _ ↦ a7iiSolA_def _ _]
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioi (-δ)) := by
    rw [show B = fun t ↦ (α₀ + β₀ * t) ^ (1 / 3 : ℝ) from
      funext fun _ ↦ a7iiSolB_def _ _ _ _]
    exact (contDiffOn_linear_rpow hβ₀).mono hsubP
  have hC_smooth : ContDiffOn ℝ ∞ C (Ioi (-δ)) := contDiffOn_const.mul hB_smooth
  have hD_smooth : ContDiffOn ℝ ∞ D (Ioi (-δ)) := by
    rw [show D = fun t ↦ lam2 * lam4 * (α₀ + β₀ * t) ^ (-(1 / 3 : ℝ)) from
      funext fun _ ↦ a7iiSolD_def _ _ _ _]
    exact contDiffOn_const.mul ((contDiffOn_linear_rpow hβ₀).mono hsubP)
  have hode : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (((B t) ^ 2 + 2 * (1 + a2 ^ 2) * B t * C t + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) /
        (B t * C t)) t ∧
      HasDerivAt B ((A t * D t - (B t) ^ 2 + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * C t)) t ∧
      HasDerivAt C ((A t * D t + (B t) ^ 2 - (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := by
    intro t ht
    have hPt := a7iiHorizon_rad_pos ha2 h2 h4 ht
    have hbc := hBC_rel t ht
    obtain ⟨hAp, hBp, hCp, _⟩ := hpos t ht
    have hAt := hAp.ne'; have hBt := hBp.ne'; have hCt := hCp.ne'
    have hB_d : HasDerivAt B ((1 - a2 ^ 2) * D t / B t) t := by
      rw [show B = fun s ↦ (α₀ + β₀ * s) ^ (1 / 3 : ℝ) from
        funext fun _ ↦ a7iiSolB_def _ _ _ _]
      refine (hasDerivAt_linear_rpow hβ₀ (hsubP ht)).congr_deriv ?_
      have hexp : (α₀ + β₀ * t) ^ ((1 / 3 : ℝ) - 1) =
          (α₀ + β₀ * t) ^ (-(1 / 3 : ℝ)) / (α₀ + β₀ * t) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_sub hPt]; congr 1; norm_num
      change (1 / 3 : ℝ) * β₀ * (α₀ + β₀ * t) ^ ((1 / 3 : ℝ) - 1) = (1 - a2 ^ 2) * D t / B t
      dsimp only [B, D]
      rw [hexp, a7iiSolD_def, a7iiSolB_def]; dsimp only [β₀, α₀]; ring
    have hC_d : HasDerivAt C (D t / B t) t := by
      rw [hC_eq]
      rw [show a7iiSolC a2 lam2 lam4 = fun s ↦ (1 - a2 ^ 2)⁻¹ * B s from
        funext fun _ ↦ by dsimp only [B]; rw [a7iiSolC_def, a7iiSolB_def]]
      refine (hB_d.const_mul (1 - a2 ^ 2)⁻¹).congr_deriv ?_; field_simp [h1a.ne', hBt]
    have hD_d : HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := by
      rw [show D = fun s ↦ lam2 * lam4 * (α₀ + β₀ * s) ^ (-(1 / 3 : ℝ)) from
        funext fun _ ↦ a7iiSolD_def _ _ _ _]
      refine ((hasDerivAt_linear_rpow hβ₀ (hsubP ht)).const_mul (lam2 * lam4)).congr_deriv ?_
      have hexp : (α₀ + β₀ * t) ^ (-(1 / 3 : ℝ) - 1) =
          ((α₀ + β₀ * t) ^ (-(1 / 3 : ℝ))) ^ 2 / ((α₀ + β₀ * t) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((α₀ + β₀ * t) ^ (-(1 / 3 : ℝ))) 2,
          ← Real.rpow_natCast ((α₀ + β₀ * t) ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_mul hPt.le, ← Real.rpow_mul hPt.le, ← Real.rpow_sub hPt]
        congr 1; norm_num
      change lam2 * lam4 * (-(1 / 3 : ℝ) * β₀ * (α₀ + β₀ * t) ^ (-(1 / 3 : ℝ) - 1)) =
        -(D t) ^ 2 / (B t * C t)
      dsimp only [B, D]
      rw [hexp, hC_eq, a7iiSolD_def, a7iiSolB_def, a7iiSolC_def]
      dsimp only [β₀, α₀]
      field_simp [h1a.ne', (Real.rpow_pos_of_pos hPt (1 / 3 : ℝ)).ne']
    refine ⟨?_, ?_, ?_, hD_d⟩
    · rw [show A = fun s ↦ lam1 + 4 * s from funext fun _ ↦ a7iiSolA_def _ _]
      refine (((hasDerivAt_id t).const_mul 4).const_add lam1).congr_deriv ?_
      rw [hbc]; field_simp [h1a.ne', hCt]; ring
    · refine hB_d.congr_deriv ?_; rw [hbc]; field_simp [h1a.ne', hAt, hCt]; ring
    · refine hC_d.congr_deriv ?_; rw [hbc]; field_simp [h1a.ne', hAt, hCt]; ring
  have hmf := (isMetricFlowOn_diagBasisBilin_frameA7ii_iff a2 a3 a6 A B C D (Ioi (-δ))
    (fun _ ht ↦ (hpos _ ht).1) (fun _ ht ↦ (hpos _ ht).2.1)
    (fun _ ht ↦ (hpos _ ht).2.2.1) (fun _ ht ↦ (hpos _ ht).2.2.2) hBC_rel).mpr hode
  rw [ricciFlowMetricA7ii_def, diagLieMetricFamilyOnFour_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow hδ _
    (isInnerProductForm_diagBasisBilin_four (frameA7ii a2 a3 a6) hpos)
    (contDiffOn_diagBasisBilin_four (frameA7ii a2 a3 a6) hA_smooth hB_smooth hC_smooth hD_smooth)
    hmf

/-- Uniqueness on `[0, ∞)`: any positive `(A, B, C, D)` along the invariant locus
`B = (1 - a2^2) * C` starting at `(λ₁, λ₂, λ₃, λ₄)` and solving the Class A7ii Ricci flow ODEs
agrees with `(a7iiSolA, a7iiSolB, a7iiSolC, a7iiSolD)` on `[0, ∞)`. -/
theorem eq_a7iiSol_of_ode {a2 lam1 lam2 lam3 lam4 : ℝ} (ha2 : a2 ^ 2 < 1)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (hBC : ∀ t ∈ Ici (0 : ℝ), B t = (1 - a2 ^ 2) * C t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A
        (((B t) ^ 2 + 2 * (1 + a2 ^ 2) * B t * C t + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) /
          (B t * C t)) t ∧
      HasDerivAt B
        ((A t * D t - (B t) ^ 2 + (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * C t)) t ∧
      HasDerivAt C
        ((A t * D t + (B t) ^ 2 - (1 - a2 ^ 2) ^ 2 * (C t) ^ 2) / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t) :
    ∀ t ∈ Ici (0 : ℝ),
      A t = a7iiSolA lam1 t ∧ B t = a7iiSolB a2 lam2 lam4 t ∧
      C t = a7iiSolC a2 lam2 lam4 t ∧ D t = a7iiSolD a2 lam2 lam4 t := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  have hBD_const : ∀ t ∈ Ici (0 : ℝ), B t * D t = lam2 * lam4 := fun t ht ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ B s * D s) (fun s hs ↦ by
      obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
      obtain ⟨_, hBd, _, hDd⟩ := hode s hs.1
      refine (hBd.fun_mul hDd).congr_deriv ?_
      have hbc : B s = (1 - a2 ^ 2) * C s := hBC s hs.1
      field_simp [hAs.ne', hBs.ne', hCs.ne']; rw [hbc]; ring) ht
    simpa [h0.2.1, h0.2.2.2] using hc
  intro t ht
  obtain ⟨_, hBt, hCt, hDt⟩ := hpos t ht
  have hA_eq : A t = a7iiSolA lam1 t := by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s - 4 * s) (fun s hs ↦ by
      obtain ⟨_, hBs, hCs, _⟩ := hpos s hs.1
      refine ((hode s hs.1).1.sub ((hasDerivAt_id s).const_mul 4)).congr_deriv ?_
      have hbc : B s = (1 - a2 ^ 2) * C s := hBC s hs.1
      rw [hbc]; field_simp [h1a.ne', hCs.ne']; ring) ht
    rw [h0.1, mul_zero, sub_zero] at hc
    rw [a7iiSolA_def]; linarith
  have hB_cube : B t ^ 3 = lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t := by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t)
      (f := fun s ↦ B s ^ 3 - 3 * (1 - a2 ^ 2) * lam2 * lam4 * s) (fun s hs ↦ by
        obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
        obtain ⟨_, hBd, _, _⟩ := hode s hs.1
        refine ((hBd.fun_pow 3).sub ((hasDerivAt_id s).const_mul _)).congr_deriv ?_
        have hbc := hBC s hs.1
        have hbd := hBD_const s hs.1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
        field_simp [hAs.ne', hCs.ne']
        rw [show A s * (1 - a2 ^ 2) * C s * lam2 * lam4 =
          A s * ((1 - a2 ^ 2) * C s) * (lam2 * lam4) by ring, ← hbc, ← hbd]
        rw [hbc]; ring) ht
    rw [h0.2.1, mul_zero, sub_zero] at hc; linarith
  have hP : 0 < lam2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t := by
    rw [← hB_cube]; positivity
  have hB_eq : B t = a7iiSolB a2 lam2 lam4 t := by
    rw [a7iiSolB_def, ← hB_cube, ← Real.rpow_natCast (B t) 3, ← Real.rpow_mul hBt.le]
    norm_num
  have hC_eq : C t = a7iiSolC a2 lam2 lam4 t := by
    rw [a7iiSolC_def, ← a7iiSolB_def, ← hB_eq, hBC t ht, inv_mul_cancel_left₀ h1a.ne']
  have hD_eq : D t = a7iiSolD a2 lam2 lam4 t := by
    have hbd := hBD_const t ht
    rw [a7iiSolD_def, Real.rpow_neg hP.le, ← a7iiSolB_def, ← hB_eq, ← div_eq_mul_inv,
      eq_div_iff hBt.ne']
    linarith
  exact ⟨hA_eq, hB_eq, hC_eq, hD_eq⟩

private lemma quasiConvergesTo_a7ii_iff_tendsto
    {a2 a3 a6 a2' a3' a6' lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (ha2 : a2 ^ 2 < 1) (ha2' : a2' ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (S : ℝ → ℝ)
    (hS_nn : ∀ t ∈ Ioi (-a7iiHorizon a2 lam1 lam2 lam4), 0 ≤ S t)
    (hS : ∀ t,
      let A := a7iiSolA lam1 t; let B := a7iiSolB a2 lam2 lam4 t
      let C := (lam3 / lam2) * B; let D := a7iiSolD a2 lam2 lam4 t
      let ABar := a7iiSolA lamBar1 t; let BBar := a7iiSolB a2' lamBar2 lamBar4 t
      let CBar := (lamBar3 / lamBar2) * BBar; let DBar := a7iiSolD a2' lamBar2 lamBar4 t
      ∀ hb : IsInnerProductForm (diagBasisBilin (frameA7ii a2 a3 a6) ![A, B, C, D]),
      lieBilinDiffNormSq (diagBasisBilin (frameA7ii a2' a3' a6') ![ABar, BBar, CBar, DBar])
        (diagBasisBilin (frameA7ii a2 a3 a6) ![A, B, C, D]) hb = S t) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7ii a2' a3' a6' lamBar1 lamBar2 lamBar3 lamBar4 ha2' hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4) ↔
      Tendsto S atTop (𝓝 0) := by
  let δ := a7iiHorizon a2 lam1 lam2 lam4
  let δBar := a7iiHorizon a2' lamBar1 lamBar2 lamBar4
  let d := min δ δBar
  have hd : 0 < d := lt_min (a7iiHorizon_pos ha2 h1 h2 h4) (a7iiHorizon_pos ha2' hb1 hb2 hb4)
  have hsub1 : Ioi (-d) ⊆ Ioi (-δ) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsub2 : Ioi (-d) ⊆ Ioi (-δBar) := Ioi_subset_Ioi (neg_le_neg (min_le_right _ _))
  have hp1 : ∀ t ∈ Ioi (-d), 0 < a7iiSolA lam1 t ∧ 0 < a7iiSolB a2 lam2 lam4 t ∧
      0 < (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t ∧ 0 < a7iiSolD a2 lam2 lam4 t :=
    fun _ ht ↦ a7iiWeights_pos ha2 h1 h2 h3 h4 (hsub1 ht)
  have hp2 : ∀ t ∈ Ioi (-d), 0 < a7iiSolA lamBar1 t ∧ 0 < a7iiSolB a2' lamBar2 lamBar4 t ∧
      0 < (lamBar3 / lamBar2) * a7iiSolB a2' lamBar2 lamBar4 t ∧
      0 < a7iiSolD a2' lamBar2 lamBar4 t :=
    fun _ ht ↦ a7iiWeights_pos ha2' hb1 hb2 hb3 hb4 (hsub2 ht)
  have hc1 : ∀ᶠ t in atTop,
      ricciFlowMetricA7ii a2' a3' a6' lamBar1 lamBar2 lamBar3 lamBar4 ha2' hb1 hb2 hb3 hb4 t =
      diagLieMetricFamilyOnFour (frameA7ii a2' a3' a6') hd hp2 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA7ii_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub2 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  have hc2 : ∀ᶠ t in atTop,
      ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4 t =
      diagLieMetricFamilyOnFour (frameA7ii a2 a3 a6) hd hp1 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA7ii_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub1 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  rw [quasiConvergesTo_congr_atTop hc1 hc2, diagLieMetricFamilyOnFour_def,
    diagLieMetricFamilyOnFour_def]
  exact quasiConvergesTo_lieMetricFamilyOn_iff hd _ _ _ _ S
    (fun t ht ↦ hS_nn t (hsub1 ht)) (fun t _ ↦ hS t _)

/-- **Lemma 8.2** (`[g]_α` for Class A7ii): in a common diagonalizing frame `frameA7ii a2 a3 a6`
(`a2 ^ 2 < 1`), `gBar` quasi-converges to `g` if and only if `lamBar2 * lamBar4 = lam2 * lam4`,
forming a 2-parameter family. -/
theorem lemma_8_2_sameFrame_iff
    {a2 a3 a6 lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ} (ha2 : a2 ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hlam23 : lam2 = (1 - a2 ^ 2) * lam3)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (hlamBar23 : lamBar2 = (1 - a2 ^ 2) * lamBar3) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7ii a2 a3 a6 lamBar1 lamBar2 lamBar3 lamBar4 ha2 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4) ↔
      lamBar2 * lamBar4 = lam2 * lam4 := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  let δ := a7iiHorizon a2 lam1 lam2 lam4
  let δBar := a7iiHorizon a2 lamBar1 lamBar2 lamBar4
  set β : ℝ := 3 * (1 - a2 ^ 2) * lam2 * lam4
  set βBar : ℝ := 3 * (1 - a2 ^ 2) * lamBar2 * lamBar4
  have hβ : 0 < β := by positivity
  have hβBar : 0 < βBar := by positivity
  have hC_eq : ∀ t, (lam3 / lam2) * a7iiSolB a2 lam2 lam4 t = a7iiSolC a2 lam2 lam4 t := fun t ↦ by
    rw [a7iiSolB_def, a7iiSolC_def, hlam23]; congr 1; field_simp [h1a.ne', h3.ne']
  have hCBar_eq : ∀ t,
      (lamBar3 / lamBar2) * a7iiSolB a2 lamBar2 lamBar4 t = a7iiSolC a2 lamBar2 lamBar4 t :=
    fun t ↦ by
      rw [a7iiSolB_def, a7iiSolC_def, hlamBar23]; congr 1; field_simp [h1a.ne', hb3.ne']
  have hB_lim : Tendsto (fun t ↦ a7iiSolB a2 lamBar2 lamBar4 t / a7iiSolB a2 lam2 lam4 t)
      atTop (𝓝 ((βBar / β) ^ (1 / 3 : ℝ))) :=
    tendsto_linear_rpow_ratio (p := (1 / 3 : ℝ)) hβBar hβ
  have hD_lim : Tendsto (fun t ↦ a7iiSolD a2 lamBar2 lamBar4 t / a7iiSolD a2 lam2 lam4 t) atTop
      (𝓝 ((lamBar2 * lamBar4 / (lam2 * lam4)) * (βBar / β) ^ (-(1 / 3 : ℝ)))) := by
    have hq := (tendsto_linear_rpow_ratio (α₁ := lamBar2 ^ 3) (α₂ := lam2 ^ 3)
      (p := -(1 / 3 : ℝ)) hβBar hβ).const_mul (lamBar2 * lamBar4 / (lam2 * lam4))
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max (-δ) (-δBar))] with t _
    dsimp only [a7iiSolD]; ring
  refine (quasiConvergesTo_a7ii_iff_tendsto ha2 ha2 h1 h2 h3 h4 hb1 hb2 hb3 hb4
    (fun t ↦ ((a7iiSolA lam1 t - a7iiSolA lamBar1 t) / a7iiSolA lam1 t) ^ 2 +
      ((a7iiSolB a2 lam2 lam4 t - a7iiSolB a2 lamBar2 lamBar4 t) / a7iiSolB a2 lam2 lam4 t) ^ 2 +
      ((a7iiSolC a2 lam2 lam4 t - a7iiSolC a2 lamBar2 lamBar4 t) / a7iiSolC a2 lam2 lam4 t) ^ 2 +
      ((a7iiSolD a2 lam2 lam4 t - a7iiSolD a2 lamBar2 lamBar4 t) / a7iiSolD a2 lam2 lam4 t) ^ 2)
    (fun _ _ ↦ by positivity)
    (fun t hb ↦ by
      rw [lieBilinDiffNormSq_diagBasisBilin_four (frameA7ii a2 a3 a6) _ _ _ _ _ _ _ _ hb,
        hC_eq t, hCBar_eq t])).trans ⟨?_, ?_⟩
  · intro hsum
    have hB_sq : Tendsto (fun t ↦
        ((a7iiSolB a2 lam2 lam4 t - a7iiSolB a2 lamBar2 lamBar4 t) /
          a7iiSolB a2 lam2 lam4 t) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) hsum
      have : 0 ≤ ((a7iiSolA lam1 t - a7iiSolA lamBar1 t) / a7iiSolA lam1 t) ^ 2 := sq_nonneg _
      have : 0 ≤ ((a7iiSolC a2 lam2 lam4 t - a7iiSolC a2 lamBar2 lamBar4 t) /
            a7iiSolC a2 lam2 lam4 t) ^ 2 +
          ((a7iiSolD a2 lam2 lam4 t - a7iiSolD a2 lamBar2 lamBar4 t) /
            a7iiSolD a2 lam2 lam4 t) ^ 2 := by positivity
      linarith
    have hr1 : (βBar / β) ^ (1 / 3 : ℝ) = 1 :=
      tendsto_nhds_unique hB_lim (tendsto_div_eq_one_of_sq_rel_zero
        (by
          filter_upwards [eventually_gt_atTop (-δ)] with t ht
          exact (a7iiWeights_pos ha2 h1 h2 h3 h4 ht).2.1) hB_sq)
    have hcube : ((βBar / β) ^ (1 / 3 : ℝ)) ^ 3 = βBar / β := by
      rw [← Real.rpow_natCast ((βBar / β) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (div_pos hβBar hβ).le]; norm_num
    rw [hr1, one_pow] at hcube
    have hβeq : βBar = β := (div_eq_one_iff_eq hβ.ne').mp hcube.symm
    dsimp only [βBar, β] at hβeq
    have hfac : 3 * (1 - a2 ^ 2) * (lamBar2 * lamBar4 - lam2 * lam4) = 0 := by
      linear_combination hβeq
    linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) h1a.ne')]
  · intro hKeq
    have hβeq : βBar = β := by
      dsimp only [βBar, β]; linear_combination 3 * (1 - a2 ^ 2) * hKeq
    have hB1 : Tendsto (fun t ↦ a7iiSolB a2 lamBar2 lamBar4 t / a7iiSolB a2 lam2 lam4 t)
        atTop (𝓝 1) := by
      have hq := hB_lim; rw [hβeq, div_self hβ.ne', Real.one_rpow] at hq; exact hq
    have hD1 : Tendsto (fun t ↦ a7iiSolD a2 lamBar2 lamBar4 t / a7iiSolD a2 lam2 lam4 t)
        atTop (𝓝 1) := by
      have hq := hD_lim
      rw [hKeq, hβeq, div_self hβ.ne', div_self (mul_pos h2 h4).ne', Real.one_rpow, mul_one] at hq
      exact hq
    have hA1 : Tendsto (fun t ↦ a7iiSolA lamBar1 t / a7iiSolA lam1 t) atTop (𝓝 1) := by
      have hq := tendsto_linear_rpow_ratio (α₁ := lamBar1) (α₂ := lam1) (p := 1)
        (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4)
      rw [div_self (by norm_num : (4 : ℝ) ≠ 0), Real.one_rpow] at hq
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
      dsimp only; rw [a7iiSolA_def, a7iiSolA_def, Real.rpow_one, Real.rpow_one]
    have hC1 : Tendsto (fun t ↦ a7iiSolC a2 lamBar2 lamBar4 t / a7iiSolC a2 lam2 lam4 t)
        atTop (𝓝 1) := by
      refine hB1.congr' ?_
      filter_upwards [eventually_gt_atTop (max (-δ) (-δBar))] with t _
      rw [a7iiSolB_def, a7iiSolB_def, a7iiSolC_def, a7iiSolC_def]; field_simp [h1a.ne']
    have h1t := tendsto_sq_rel_zero_of_div_eq_one
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        exact (a7iiWeights_pos ha2 h1 h2 h3 h4 ht).1) hA1
    have h2t := tendsto_sq_rel_zero_of_div_eq_one
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        exact (a7iiWeights_pos ha2 h1 h2 h3 h4 ht).2.1) hB1
    have h3t := tendsto_sq_rel_zero_of_div_eq_one
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        rw [← hC_eq t]; exact (a7iiWeights_pos ha2 h1 h2 h3 h4 ht).2.2.1) hC1
    have h4t := tendsto_sq_rel_zero_of_div_eq_one
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        exact (a7iiWeights_pos ha2 h1 h2 h3 h4 ht).2.2.2) hD1
    simpa using ((h1t.add h2t).add h3t).add h4t

/-- Relative transition matrix `A = Λ Λ'⁻¹` for Class A7ii (Section 8.4). -/
def matA7iiTransition (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, c,  d;
     0, 1, b, -a;
     0, 0, 1,  0;
     0, 0, 0,  1]

/-- Definitional unfolding of `matA7iiTransition`. -/
theorem matA7iiTransition_def (a b c d : ℝ) :
    matA7iiTransition a b c d =
      !![1, a, c,  d;
         0, 1, b, -a;
         0, 0, 1,  0;
         0, 0, 0,  1] := by rfl

/-- Exact formula `Λ * Λ'⁻¹ = matA7iiTransition a b c d` for Class A7ii (Section 8.4). -/
theorem matLambdaA7ii_mul_inv_eq (a2 a3 a6 a2' a3' a6' : ℝ) :
    matLambdaA7ii a2 a3 a6 * (matLambdaA7ii a2' a3' a6')⁻¹ =
      matA7iiTransition (a3' - a3) (a2 - a2') (a2' * a3 - a2' * a3')
        (a6 - a6' + a3 * a3' - a3' ^ 2) := by
  have hmul : matLambdaA7ii a2 a3 a6 =
      matA7iiTransition (a3' - a3) (a2 - a2') (a2' * a3 - a2' * a3')
        (a6 - a6' + a3 * a3' - a3' ^ 2) * matLambdaA7ii a2' a3' a6' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matLambdaA7ii, matA7iiTransition, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  calc matLambdaA7ii a2 a3 a6 * (matLambdaA7ii a2' a3' a6')⁻¹
      = (matA7iiTransition (a3' - a3) (a2 - a2') (a2' * a3 - a2' * a3')
          (a6 - a6' + a3 * a3' - a3' ^ 2) * matLambdaA7ii a2' a3' a6') *
        (matLambdaA7ii a2' a3' a6')⁻¹ := by rw [← hmul]
    _ = matA7iiTransition (a3' - a3) (a2 - a2') (a2' * a3 - a2' * a3')
          (a6 - a6' + a3 * a3' - a3' ^ 2) *
        (matLambdaA7ii a2' a3' a6' * (matLambdaA7ii a2' a3' a6')⁻¹) := Matrix.mul_assoc _ _ _
    _ = matA7iiTransition (a3' - a3) (a2 - a2') (a2' * a3 - a2' * a3')
          (a6 - a6' + a3 * a3' - a3' ^ 2) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_matLambdaA7ii a2' a3' a6'), Matrix.mul_one]

/-- Exact 9-term Frobenius norm expansion `|ḡ - g|²_g` across two Class A7ii frames
(Section 8.4). -/
theorem lieBilinDiffNormSq_a7ii_twoFrames
    (a2 a3 a6 a2' a3' a6' A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagBasisBilin (frameA7ii a2 a3 a6) ![A, B, C, D])) :
    let α := frameA7ii a2 a3 a6; let β := frameA7ii a2' a3' a6'
    let a := a3' - a3; let b := a2 - a2'; let c := a2' * a3 - a2' * a3'
    let d := a6 - a6' + a3 * a3' - a3' ^ 2
    lieBilinDiffNormSq (diagBasisBilin β ![ABar, BBar, CBar, DBar])
        (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - ABar - a ^ 2 * BBar - c ^ 2 * CBar - d ^ 2 * DBar) / A) ^ 2 +
      ((B - BBar - b ^ 2 * CBar - a ^ 2 * DBar) / B) ^ 2 +
      ((C - CBar) / C) ^ 2 +
      ((D - DBar) / D) ^ 2 +
      2 * (a * BBar + b * c * CBar - a * d * DBar) ^ 2 / (A * B) +
      2 * (c * CBar) ^ 2 / (A * C) +
      2 * (d * DBar) ^ 2 / (A * D) +
      2 * (b * CBar) ^ 2 / (B * C) +
      2 * (a * DBar) ^ 2 / (B * D) := by
  intro α β a b c d
  have hrel : ∀ i, α i = ∑ k, matA7iiTransition a b c d i k • β k := by
    have hff := (frameTransform_frameTransform basisA7 (matLambdaA7ii a2 a3 a6)
      (matLambdaA7ii a2' a3' a6') (isUnit_det_matLambdaA7ii a2 a3 a6)
      (isUnit_det_matLambdaA7ii a2' a3' a6')).2
    rw [matLambdaA7ii_mul_inv_eq] at hff; exact hff
  clear_value a b c d
  rw [lieBilinDiffNormSq_frameTransform_four α β (matA7iiTransition a b c d) hrel
    A B C D ABar BBar CBar DBar hb, sum_four_four_eq]
  simp only [matrix_mul_diag_mul_transpose_four]; simp [matA7iiTransition]
  ring

/-- **Theorem 8.2** (`[g]` for Class A7ii across diagonalizing frames): for `a2 ^ 2 < 1` and
`a2' ^ 2 < 1`, `gBar ∈ [g]` if and only if `a2' = a2 ∧ lamBar2 * lamBar4 = lam2 * lam4`,
necessitating `a2' = a2` and leaving a 2-parameter family. -/
theorem theorem_8_2_twoFrames_iff
    {a2 a3 a6 a2' a3' a6' lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (ha2 : a2 ^ 2 < 1) (ha2' : a2' ^ 2 < 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hlam23 : lam2 = (1 - a2 ^ 2) * lam3)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (hlamBar23 : lamBar2 = (1 - a2' ^ 2) * lamBar3) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7ii a2' a3' a6' lamBar1 lamBar2 lamBar3 lamBar4 ha2' hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7ii a2 a3 a6 lam1 lam2 lam3 lam4 ha2 h1 h2 h3 h4) ↔
      a2' = a2 ∧ lamBar2 * lamBar4 = lam2 * lam4 := by
  have h1a : 0 < 1 - a2 ^ 2 := sub_pos.mpr ha2
  have h1a' : 0 < 1 - a2' ^ 2 := sub_pos.mpr ha2'
  let δ := a7iiHorizon a2 lam1 lam2 lam4
  let δBar := a7iiHorizon a2' lamBar1 lamBar2 lamBar4
  let a := a3' - a3; let b := a2 - a2'; let c := a2' * a3 - a2' * a3'
  let d₀ := a6 - a6' + a3 * a3' - a3' ^ 2
  let A := a7iiSolA lam1; let B := a7iiSolB a2 lam2 lam4
  let C := a7iiSolC a2 lam2 lam4; let D := a7iiSolD a2 lam2 lam4
  let ABar := a7iiSolA lamBar1; let BBar := a7iiSolB a2' lamBar2 lamBar4
  let CBar := a7iiSolC a2' lamBar2 lamBar4; let DBar := a7iiSolD a2' lamBar2 lamBar4
  have hC_eq : ∀ t, (lam3 / lam2) * B t = C t := fun t ↦ by
    dsimp only [B, C]; rw [a7iiSolB_def, a7iiSolC_def, hlam23]; congr 1
    field_simp [h1a.ne', h3.ne']
  have hCBar_eq : ∀ t, (lamBar3 / lamBar2) * BBar t = CBar t := fun t ↦ by
    dsimp only [BBar, CBar]; rw [a7iiSolB_def, a7iiSolC_def, hlamBar23]; congr 1
    field_simp [h1a'.ne', hb3.ne']
  have hpos : ∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t := fun t ht ↦ by
    have hw := a7iiWeights_pos ha2 h1 h2 h3 h4 ht; rw [hC_eq t] at hw; exact hw
  set β₁ : ℝ := 3 * (1 - a2 ^ 2) * lam2 * lam4
  set β₂ : ℝ := 3 * (1 - a2' ^ 2) * lamBar2 * lamBar4
  have hβ₁ : 0 < β₁ := mul_pos (mul_pos (mul_pos (by norm_num) h1a) h2) h4
  have hβ₂ : 0 < β₂ := mul_pos (mul_pos (mul_pos (by norm_num) h1a') hb2) hb4
  let S : ℝ → ℝ := fun t ↦
    ((A t - ABar t - a ^ 2 * BBar t - c ^ 2 * CBar t - d₀ ^ 2 * DBar t) / A t) ^ 2 +
    ((B t - BBar t - b ^ 2 * CBar t - a ^ 2 * DBar t) / B t) ^ 2 +
    ((C t - CBar t) / C t) ^ 2 +
    ((D t - DBar t) / D t) ^ 2 +
    2 * (a * BBar t + b * c * CBar t - a * d₀ * DBar t) ^ 2 / (A t * B t) +
    2 * (c * CBar t) ^ 2 / (A t * C t) +
    2 * (d₀ * DBar t) ^ 2 / (A t * D t) +
    2 * (b * CBar t) ^ 2 / (B t * C t) +
    2 * (a * DBar t) ^ 2 / (B t * D t)
  refine (quasiConvergesTo_a7ii_iff_tendsto ha2 ha2' h1 h2 h3 h4 hb1 hb2 hb3 hb4 S
    (fun t ht ↦ by obtain ⟨hA, hB, hC, hD⟩ := hpos t ht; dsimp only [S]; positivity)
    (fun t hb ↦ by
      rw [lieBilinDiffNormSq_a7ii_twoFrames a2 a3 a6 a2' a3' a6'
        (A t) (B t) ((lam3 / lam2) * B t) (D t)
        (ABar t) (BBar t) ((lamBar3 / lamBar2) * BBar t) (DBar t) hb,
        hC_eq t, hCBar_eq t])).trans ⟨?_, ?_⟩
  · intro hsum
    have hpos_ev : ∀ᶠ t in atTop, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t :=
      (eventually_gt_atTop (-δ)).mono fun t ht ↦ hpos t ht
    have hC_sq : Tendsto (fun t ↦ ((C t - CBar t) / C t) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hpos_ev.mono fun t ⟨hAt, hBt, _, hDt⟩ ↦ ?_) hsum
      dsimp only [S]
      have : 0 ≤ ((A t - ABar t - a ^ 2 * BBar t - c ^ 2 * CBar t - d₀ ^ 2 * DBar t) / A t) ^ 2 +
          ((B t - BBar t - b ^ 2 * CBar t - a ^ 2 * DBar t) / B t) ^ 2 := by positivity
      have : 0 ≤ ((D t - DBar t) / D t) ^ 2 +
          2 * (a * BBar t + b * c * CBar t - a * d₀ * DBar t) ^ 2 / (A t * B t) +
          2 * (c * CBar t) ^ 2 / (A t * C t) + 2 * (d₀ * DBar t) ^ 2 / (A t * D t) +
          2 * (b * CBar t) ^ 2 / (B t * C t) + 2 * (a * DBar t) ^ 2 / (B t * D t) := by positivity
      linarith
    have hC_one := tendsto_div_eq_one_of_sq_rel_zero
      (hpos_ev.mono fun _ h ↦ h.2.2.1) hC_sq
    have h8_sq : Tendsto (fun t ↦ 2 * (b * CBar t) ^ 2 / (B t * C t)) atTop (𝓝 0) := by
      refine squeeze_zero' (hpos_ev.mono fun t ⟨_, hBt, hCt, _⟩ ↦ by positivity)
        (hpos_ev.mono fun t ⟨hAt, hBt, hCt, hDt⟩ ↦ ?_) hsum
      dsimp only [S]
      have : 0 ≤ ((A t - ABar t - a ^ 2 * BBar t - c ^ 2 * CBar t - d₀ ^ 2 * DBar t) / A t) ^ 2 +
          ((B t - BBar t - b ^ 2 * CBar t - a ^ 2 * DBar t) / B t) ^ 2 +
          ((C t - CBar t) / C t) ^ 2 + ((D t - DBar t) / D t) ^ 2 +
          2 * (a * BBar t + b * c * CBar t - a * d₀ * DBar t) ^ 2 / (A t * B t) +
          2 * (c * CBar t) ^ 2 / (A t * C t) + 2 * (d₀ * DBar t) ^ 2 / (A t * D t) := by positivity
      have : 0 ≤ 2 * (a * DBar t) ^ 2 / (B t * D t) := by positivity
      linarith
    have h8_lim : Tendsto (fun t ↦ 2 * (b * CBar t) ^ 2 / (B t * C t)) atTop
        (𝓝 (2 * b ^ 2 / (1 - a2 ^ 2))) := by
      have hq := (hC_one.pow 2).const_mul (2 * b ^ 2 / (1 - a2 ^ 2)); norm_num at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨_, _, hCt, _⟩ := hpos t ht
      have hbc : B t = (1 - a2 ^ 2) * C t := by
        dsimp only [B, C, a7iiSolB, a7iiSolC]; rw [mul_inv_cancel_left₀ h1a.ne']
      rw [hbc]; field_simp [h1a.ne', hCt.ne']
    have hb_eq0 : 2 * b ^ 2 / (1 - a2 ^ 2) = 0 := tendsto_nhds_unique h8_lim h8_sq
    have ha2_eq : a2' = a2 := by
      have hb0 : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
        ((div_eq_zero_iff.mp hb_eq0).resolve_right h1a.ne')).resolve_left (by norm_num))
      dsimp only [b] at hb0; linarith
    refine ⟨ha2_eq, ?_⟩
    have hC_lim := (tendsto_linear_rpow_ratio (α₁ := lamBar2 ^ 3) (α₂ := lam2 ^ 3)
      (p := (1 / 3 : ℝ)) hβ₂ hβ₁).const_mul ((1 - a2' ^ 2)⁻¹ / (1 - a2 ^ 2)⁻¹)
    have hr1 : (β₂ / β₁) ^ (1 / 3 : ℝ) = 1 := by
      have h1' : Tendsto (fun t ↦ CBar t / C t) atTop (𝓝 ((β₂ / β₁) ^ (1 / 3 : ℝ))) := by
        rw [ha2_eq, div_self (inv_ne_zero h1a.ne'), one_mul] at hC_lim
        refine hC_lim.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t _ ↦ ?_)
        dsimp only [C, CBar, β₁, β₂]; rw [a7iiSolC_def, a7iiSolC_def, ha2_eq]
        field_simp [h1a.ne']
      exact tendsto_nhds_unique h1' hC_one
    have hcube : ((β₂ / β₁) ^ (1 / 3 : ℝ)) ^ 3 = β₂ / β₁ := by
      rw [← Real.rpow_natCast ((β₂ / β₁) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (div_pos hβ₂ hβ₁).le]; norm_num
    rw [hr1, one_pow] at hcube
    have hβeq : β₂ = β₁ := (div_eq_one_iff_eq hβ₁.ne').mp hcube.symm
    dsimp only [β₂, β₁] at hβeq; rw [ha2_eq] at hβeq
    have hfac : 3 * (1 - a2 ^ 2) * (lamBar2 * lamBar4 - lam2 * lam4) = 0 := by
      linear_combination hβeq
    linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) h1a.ne')]
  · rintro ⟨ha2_eq, hKeq⟩
    have hb0 : b = 0 := by dsimp only [b]; linarith
    have hβeq : β₂ = β₁ := by
      dsimp only [β₂, β₁]; rw [ha2_eq]; linear_combination 3 * (1 - a2 ^ 2) * hKeq
    have hpos_ev : ∀ᶠ t in atTop, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t :=
      (eventually_gt_atTop (-δ)).mono fun t ht ↦ hpos t ht
    have hB1 : Tendsto (fun t ↦ BBar t / B t) atTop (𝓝 1) := by
      have hq := tendsto_linear_rpow_ratio (α₁ := lamBar2 ^ 3) (α₂ := lam2 ^ 3)
        (p := (1 / 3 : ℝ)) hβ₂ hβ₁
      rw [hβeq, div_self hβ₁.ne', Real.one_rpow] at hq
      refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t _ ↦ ?_)
      dsimp only [B, BBar, β₁]; rw [a7iiSolB_def, a7iiSolB_def, ha2_eq]
      have hpoly : lamBar2 ^ 3 + 3 * (1 - a2 ^ 2) * lamBar2 * lamBar4 * t =
          lamBar2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t := by
        linear_combination (3 * (1 - a2 ^ 2) * t) * hKeq
      rw [hpoly]
    have hC1 : Tendsto (fun t ↦ CBar t / C t) atTop (𝓝 1) := by
      refine hB1.congr' ?_
      filter_upwards [eventually_gt_atTop (max (-δ) (-δBar))] with t _
      dsimp only [B, C, BBar, CBar]; rw [a7iiSolB_def, a7iiSolB_def, a7iiSolC_def, a7iiSolC_def,
        ha2_eq]; field_simp [h1a.ne']
    have hD1 : Tendsto (fun t ↦ DBar t / D t) atTop (𝓝 1) := by
      have hq := (tendsto_linear_rpow_ratio (α₁ := lamBar2 ^ 3) (α₂ := lam2 ^ 3)
        (p := -(1 / 3 : ℝ)) hβ₂ hβ₁).const_mul (lamBar2 * lamBar4 / (lam2 * lam4))
      rw [hKeq, hβeq, div_self hβ₁.ne', div_self (mul_pos h2 h4).ne',
        Real.one_rpow, mul_one] at hq
      refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t _ ↦ ?_)
      dsimp only [D, DBar, β₁]; rw [a7iiSolD_def, a7iiSolD_def, ha2_eq]
      have hpoly : lamBar2 ^ 3 + 3 * (1 - a2 ^ 2) * lamBar2 * lamBar4 * t =
          lamBar2 ^ 3 + 3 * (1 - a2 ^ 2) * lam2 * lam4 * t := by
        linear_combination (3 * (1 - a2 ^ 2) * t) * hKeq
      rw [hpoly, hKeq]
      field_simp [h2.ne', h4.ne']
    have hA1 : Tendsto (fun t ↦ ABar t / A t) atTop (𝓝 1) := by
      have hq := tendsto_linear_rpow_ratio (α₁ := lamBar1) (α₂ := lam1) (p := 1)
        (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4)
      rw [div_self (by norm_num : (4 : ℝ) ≠ 0), Real.one_rpow] at hq
      refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
      dsimp only [A, ABar]; rw [a7iiSolA_def, a7iiSolA_def, Real.rpow_one, Real.rpow_one]
    have hB_atTop : Tendsto B atTop atTop :=
      (tendsto_linear_rpow_atTop (α := lam2 ^ 3) hβ₁ (by norm_num : (0 : ℝ) < 1 / 3)).congr'
        (Eventually.of_forall fun t ↦ by dsimp only [B]; rw [a7iiSolB_def])
    have hD_zero : Tendsto D atTop (𝓝 0) := by
      have hq := (tendsto_linear_rpow_nhds_zero (α := lam2 ^ 3) hβ₁
        (by norm_num : -(1 / 3 : ℝ) < 0)).const_mul (lam2 * lam4)
      rw [mul_zero] at hq
      refine hq.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only [D]; rw [a7iiSolD_def]
    have hB_div_A : Tendsto (fun t ↦ B t / A t) atTop (𝓝 0) := by
      have hq := (tendsto_linear_rpow_ratio (α₁ := lam2 ^ 3) (α₂ := lam1) (p := (1 / 3 : ℝ)) hβ₁
        (by norm_num : (0 : ℝ) < 4)).mul
        (tendsto_linear_rpow_nhds_zero (α := lam1) (by norm_num : (0 : ℝ) < 4)
          (by norm_num : -(2 / 3 : ℝ) < 0))
      rw [mul_zero] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-δ))] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
      have hAt : 0 < lam1 + 4 * t := by linarith
      dsimp only [B, A, β₁]; rw [a7iiSolB_def, a7iiSolA_def]
      calc (lam2 ^ 3 + β₁ * t) ^ (1 / 3 : ℝ) / (lam1 + 4 * t) ^ (1 / 3 : ℝ) *
            (lam1 + 4 * t) ^ (-(2 / 3 : ℝ))
          = (lam2 ^ 3 + β₁ * t) ^ (1 / 3 : ℝ) /
              ((lam1 + 4 * t) ^ (1 / 3 : ℝ) * (lam1 + 4 * t) ^ (2 / 3 : ℝ)) := by
            rw [Real.rpow_neg hAt.le]; ring
        _ = (lam2 ^ 3 + β₁ * t) ^ (1 / 3 : ℝ) / (lam1 + 4 * t) := by
            rw [← Real.rpow_add hAt, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    have hC_div_A : Tendsto (fun t ↦ C t / A t) atTop (𝓝 0) := by
      simpa using (hB_div_A.const_mul (1 - a2 ^ 2)⁻¹).congr' (by
        filter_upwards [eventually_gt_atTop (-δ)] with t _
        dsimp only [B, C]; rw [a7iiSolB_def, a7iiSolC_def]; ring)
    have hD_div_A : Tendsto (fun t ↦ D t / A t) atTop (𝓝 0) :=
      (hD_zero.div_atTop
        ((tendsto_const_nhds (x := lam1)).add_atTop (tendsto_id.const_mul_atTop
          (by norm_num : (0 : ℝ) < 4)))).congr'
        (Eventually.of_forall fun t ↦ by dsimp only [A, id_eq]; rw [a7iiSolA_def])
    have hD_div_B : Tendsto (fun t ↦ D t / B t) atTop (𝓝 0) := hD_zero.div_atTop hB_atTop
    have hBBar_A' : Tendsto (fun t ↦ BBar t / A t) atTop (𝓝 0) := by
      have hq : Tendsto (fun t ↦ BBar t / A t) atTop (𝓝 (1 * 0)) :=
        (hB1.mul hB_div_A).congr' (hpos_ev.mono fun t hp ↦ by
          dsimp only; field_simp [hp.1.ne', hp.2.1.ne'])
      simpa only [mul_zero] using hq
    have hCBar_A' : Tendsto (fun t ↦ CBar t / A t) atTop (𝓝 0) := by
      have hq : Tendsto (fun t ↦ CBar t / A t) atTop (𝓝 (1 * 0)) :=
        (hC1.mul hC_div_A).congr' (hpos_ev.mono fun t hp ↦ by
          dsimp only; field_simp [hp.1.ne', hp.2.2.1.ne'])
      simpa only [mul_zero] using hq
    have hDBar_A' : Tendsto (fun t ↦ DBar t / A t) atTop (𝓝 0) := by
      have hq : Tendsto (fun t ↦ DBar t / A t) atTop (𝓝 (1 * 0)) :=
        (hD1.mul hD_div_A).congr' (hpos_ev.mono fun t hp ↦ by
          dsimp only; field_simp [hp.1.ne', hp.2.2.2.ne'])
      simpa only [mul_zero] using hq
    have hDBar_B' : Tendsto (fun t ↦ DBar t / B t) atTop (𝓝 0) := by
      have hq : Tendsto (fun t ↦ DBar t / B t) atTop (𝓝 (1 * 0)) :=
        (hD1.mul hD_div_B).congr' (hpos_ev.mono fun t hp ↦ by
          dsimp only; field_simp [hp.2.1.ne', hp.2.2.2.ne'])
      simpa only [mul_zero] using hq
    have ht1 : Tendsto (fun t ↦
        ((A t - ABar t - a ^ 2 * BBar t - c ^ 2 * CBar t - d₀ ^ 2 * DBar t) / A t) ^ 2)
        atTop (𝓝 0) := by
      refine tendsto_sq_zero_of_tendsto_zero ?_
      have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hA1).sub
        (hBBar_A'.const_mul (a ^ 2))).sub ((hCBar_A'.const_mul (c ^ 2)).add
        (hDBar_A'.const_mul (d₀ ^ 2)))
      norm_num at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht; field_simp [(hpos t ht).1.ne']; ring
    have ht2 : Tendsto (fun t ↦ ((B t - BBar t - b ^ 2 * CBar t - a ^ 2 * DBar t) / B t) ^ 2)
        atTop (𝓝 0) := by
      refine tendsto_sq_zero_of_tendsto_zero ?_
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hB1).sub (hDBar_B'.const_mul (a ^ 2))
      norm_num at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      rw [hb0]; field_simp [(hpos t ht).2.1.ne']; ring
    have ht3 := tendsto_sq_rel_zero_of_div_eq_one
      (by filter_upwards [eventually_gt_atTop (-δ)] with t ht; exact (hpos t ht).2.2.1) hC1
    have ht4 := tendsto_sq_rel_zero_of_div_eq_one
      (by filter_upwards [eventually_gt_atTop (-δ)] with t ht; exact (hpos t ht).2.2.2) hD1
    have ht5 : Tendsto (fun t ↦
        2 * (a * BBar t + b * c * CBar t - a * d₀ * DBar t) ^ 2 / (A t * B t)) atTop (𝓝 0) := by
      have hprod := (((hB1.const_mul a).sub (hDBar_B'.const_mul (a * d₀))).mul
        ((hBBar_A'.const_mul a).sub (hDBar_A'.const_mul (a * d₀)))).const_mul 2
      norm_num at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨hA, hB, _, _⟩ := hpos t ht; rw [hb0]; field_simp [hA.ne', hB.ne']; ring
    have ht6 : Tendsto (fun t ↦ 2 * (c * CBar t) ^ 2 / (A t * C t)) atTop (𝓝 0) := by
      have hprod := (hC1.mul hCBar_A').const_mul (2 * c ^ 2); norm_num at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨hA, _, hC, _⟩ := hpos t ht; field_simp [hA.ne', hC.ne']
    have ht7 : Tendsto (fun t ↦ 2 * (d₀ * DBar t) ^ 2 / (A t * D t)) atTop (𝓝 0) := by
      have hprod := (hD1.mul hDBar_A').const_mul (2 * d₀ ^ 2); norm_num at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨hA, _, _, hD⟩ := hpos t ht; field_simp [hA.ne', hD.ne']
    have ht8 : Tendsto (fun t ↦ 2 * (b * CBar t) ^ 2 / (B t * C t)) atTop (𝓝 0) := by
      simp [hb0]
    have ht9 : Tendsto (fun t ↦ 2 * (a * DBar t) ^ 2 / (B t * D t)) atTop (𝓝 0) := by
      have hprod := (hD1.mul hDBar_B').const_mul (2 * a ^ 2); norm_num at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨_, hB, _, hD⟩ := hpos t ht; field_simp [hB.ne', hD.ne']
    dsimp only [S]
    simpa only [add_zero] using
      ((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add ht9)

end ClassA7ii

end Papers.arxiv_1501_00793

end
