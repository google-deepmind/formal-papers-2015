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
public import Papers.arxiv_1505_01240.NormalizedGramMatrix
public import Papers.arxiv_1505_01240.ConfigSpaceEquiv
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Homeomorph.Defs
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
import TauCeti.Topology.QuaternionicProjectiveSpace.Charts
import Mathlib.Topology.Algebra.Monoid

/-!
# Semi-Normalized Gram Matrix and $\mathrm{Sp}(1)$-Quotient Moduli Homeomorphism

Semi-normalized boundary lifts, semi-normalized $4 \times 4$ Hermitian Gram matrices, and the
$\mathrm{Sp}(1)$-conjugation moduli quotient homeomorphism in Wensheng Cao, *Congruence classes of
points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean axioms:
- `\label{flam1'}`, `\label{inter-gram}` (`main.tex:1041–1063`): `semiLambda₁`
  (`semiLambda₁_def`), `semiLambda₁_eq_inv_sqrt`, `semiNormNu`, `semiNormLift`,
  `semiModelGramMatrix`, `semiOmega₁`, `semiOmega₂`, `semiOmega₃`, `semiOmegaTriple`,
  `gramMatrix_semiNormLift`, `IsSemiOmegaEquiv`, `isGramEquiv_semiModelGramMatrix_iff`,
  `quadruple_congruent_psp_iff_isSemiOmegaEquiv`, `semiModuliSet`, `mem_semiModuliSet_iff`,
  `semiModuliQuotientHomeomorph` (`main.tex:1060` writes
  $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ for
  $(\omega_1, \omega_2, \omega_3) \in \mathbb{H} \times \mathbb{H} \times \mathbb{H}$).

## Formalization notes

- In `main.tex:1060`, the ambient product for $(\omega_1, \omega_2, \omega_3)$ is printed as
  $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ instead of
  $\mathbb{H} \times \mathbb{H} \times \mathbb{H}$.
-/

public section

open Matrix QuaternionicHyperbolic Real Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "HQuad[" m "]" => Fin 4 → Fin (m + 1) → ℍ[ℝ]
local notation "HMat4" => Matrix (Fin 4) (Fin 4) ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "hF" => hermForm
local notation "vSc" => vecScale

/-! ### 1. Private quaternion, vector, and `Fin 4` helpers -/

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

private lemma fin_zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv; omega

private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_inv_eq_smul_star (q : ℍ[ℝ]) : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq]

private lemma q_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

private lemma q_coe_inv {r : ℝ} : ((r : ℍ[ℝ]))⁻¹ = ((r⁻¹ : ℝ) : ℍ[ℝ]) := by
  by_cases hr : r = 0; · simp [hr]
  exact inv_eq_of_mul_eq_one_right (by rw [← Quaternion.coe_mul, mul_inv_cancel₀ hr]; rfl)

private lemma hermForm_originLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (originLift n) = z 0 := by
  rw [hermForm_eq_fin hn, originLift_last, originLift_of_ne_last (fin_zero_ne_last hn),
    Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]]; simp

private lemma hermForm_inftyLift_right_eq {n : ℕ} (hn : 1 ≤ n) (z : HVec[n]) :
    hF z (inftyLift n) = -z (Fin.last n) := by
  rw [hermForm_eq_fin hn, inftyLift_zero,
    Finset.sum_eq_zero fun k _ ↦ by simp [inftyLift_of_ne_zero (midIdx_ne_zero k)],
    inftyLift_of_ne_zero (fin_zero_ne_last hn).symm]; simp

/-! ### 2. Semi-normalized lift and semi-normalized Gram matrix -/

/-- Positive real scaling factor `√(‖⟨p₂, p₃⟩‖ / (‖⟨p₂, p₁⟩‖ * ‖⟨p₁, p₃⟩‖))` of the
semi-normalized lift. -/
noncomputable def semiLambda₁ {n : ℕ} (pVec : HQuad[n]) : ℝ :=
  Real.sqrt (‖hF (pVec 1) (pVec 2)‖ / (‖hF (pVec 1) (pVec 0)‖ * ‖hF (pVec 0) (pVec 2)‖))

/-- Defining formula for `semiLambda₁`. -/
theorem semiLambda₁_def {n : ℕ} (pVec : HQuad[n]) :
    semiLambda₁ pVec =
      Real.sqrt (‖hF (pVec 1) (pVec 2)‖ / (‖hF (pVec 1) (pVec 0)‖ * ‖hF (pVec 0) (pVec 2)‖)) := by
  rfl

/-- Equivalence `semiLambda₁ pVec = (√‖⟨p₁, p₃ λ₃⟩‖)⁻¹` between the two forms of the
semi-normalizing scalar. -/
theorem semiLambda₁_eq_inv_sqrt {n : ℕ} (pVec : HQuad[n]) :
    semiLambda₁ pVec = (Real.sqrt ‖hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))‖)⁻¹ := by
  rw [semiLambda₁_def, stepOneLambda₃_def, hermForm_vecScale_right, norm_mul, norm_star,
    norm_mul, norm_inv, norm_hermForm_comm (pVec 2) (pVec 1),
    norm_hermForm_comm (pVec 0) (pVec 1), ← Real.sqrt_inv]
  congr 1; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Four-tuple of scaling factors `(λ₁, λ₂ λ₁⁻¹, λ₃ λ₁, λ₄ λ₁⁻¹)` for the semi-normalized lift. -/
noncomputable def semiNormNu {n : ℕ} (pVec : HQuad[n]) : Fin 4 → ℍ[ℝ] :=
  ![(semiLambda₁ pVec : ℍ[ℝ]), stepOneLambda₂ pVec * ((semiLambda₁ pVec)⁻¹ : ℍ[ℝ]),
    stepOneLambda₃ pVec * (semiLambda₁ pVec : ℍ[ℝ]),
    stepOneLambda₄ pVec * ((semiLambda₁ pVec)⁻¹ : ℍ[ℝ])]

/-- Defining formula for `semiNormNu`. -/
theorem semiNormNu_def {n : ℕ} (pVec : HQuad[n]) : semiNormNu pVec =
    ![(semiLambda₁ pVec : ℍ[ℝ]), stepOneLambda₂ pVec * ((semiLambda₁ pVec)⁻¹ : ℍ[ℝ]),
      stepOneLambda₃ pVec * (semiLambda₁ pVec : ℍ[ℝ]),
      stepOneLambda₄ pVec * ((semiLambda₁ pVec)⁻¹ : ℍ[ℝ])] := by
  rfl

/-- Semi-normalized lift `m_i = vecScale (p_i) (semiNormNu pVec i)` of a quadruple of vectors. -/
noncomputable def semiNormLift {n : ℕ} (pVec : HQuad[n]) : HQuad[n] :=
  fun i ↦ vSc (pVec i) (semiNormNu pVec i)

/-- Defining formula for `semiNormLift`. -/
theorem semiNormLift_def {n : ℕ} (pVec : HQuad[n]) :
    semiNormLift pVec = fun i ↦ vSc (pVec i) (semiNormNu pVec i) := by
  rfl

/-- Componentwise evaluation of `semiNormLift`. -/
@[simp] theorem semiNormLift_apply {n : ℕ} (pVec : HQuad[n]) (i : Fin 4) :
    semiNormLift pVec i = vSc (pVec i) (semiNormNu pVec i) := by
  rfl

/-- Semi-normalized `4 × 4` Hermitian Gram matrix parameterized by `(ω₁, ω₂, ω₃) ∈ ℍ[ℝ]³`. -/
def semiModelGramMatrix (ω₁ ω₂ ω₃ : ℍ[ℝ]) : HMat4 :=
  Matrix.of ![![0, 1, ω₃, ω₁], ![1, 0, 1, ω₂], ![star ω₃, 1, 0, 1], ![star ω₁, star ω₂, 1, 0]]

/-- Defining formula for `semiModelGramMatrix`. -/
theorem semiModelGramMatrix_def (ω₁ ω₂ ω₃ : ℍ[ℝ]) : semiModelGramMatrix ω₁ ω₂ ω₃ =
    Matrix.of ![![0, 1, ω₃, ω₁], ![1, 0, 1, ω₂], ![star ω₃, 1, 0, 1],
      ![star ω₁, star ω₂, 1, 0]] := by
  rfl

/-- Diagonal entries of `semiModelGramMatrix` vanish. -/
@[simp] theorem semiModelGramMatrix_diag (ω₁ ω₂ ω₃ : ℍ[ℝ]) (i : Fin 4) :
    semiModelGramMatrix ω₁ ω₂ ω₃ i i = 0 := by
  revert i; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [semiModelGramMatrix_def]

/-- Entry `(0, 1)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_zero_one (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 0 1 = 1 := by simp [semiModelGramMatrix_def]

/-- Entry `(0, 2)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_zero_two (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 0 2 = ω₃ := by simp [semiModelGramMatrix_def]

/-- Entry `(0, 3)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_zero_three (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 0 3 = ω₁ := by simp [semiModelGramMatrix_def]

/-- Entry `(1, 0)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_one_zero (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 1 0 = 1 := by simp [semiModelGramMatrix_def]

/-- Entry `(1, 2)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_one_two (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 1 2 = 1 := by simp [semiModelGramMatrix_def]

/-- Entry `(1, 3)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_one_three (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 1 3 = ω₂ := by simp [semiModelGramMatrix_def]

/-- Entry `(2, 0)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_two_zero (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 2 0 = star ω₃ := by simp [semiModelGramMatrix_def]

/-- Entry `(2, 1)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_two_one (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 2 1 = 1 := by simp [semiModelGramMatrix_def]

/-- Entry `(2, 3)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_two_three (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 2 3 = 1 := by simp [semiModelGramMatrix_def]

/-- Entry `(3, 0)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_three_zero (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 3 0 = star ω₁ := by simp [semiModelGramMatrix_def]

/-- Entry `(3, 1)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_three_one (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 3 1 = star ω₂ := by simp [semiModelGramMatrix_def]

/-- Entry `(3, 2)` of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_three_two (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    semiModelGramMatrix ω₁ ω₂ ω₃ 3 2 = 1 := by simp [semiModelGramMatrix_def]

/-- Conjugate-transpose symmetry of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_conjTranspose (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    (semiModelGramMatrix ω₁ ω₂ ω₃)ᴴ = semiModelGramMatrix ω₁ ω₂ ω₃ := by
  refine Matrix.ext (fin4_cases ?_ ?_ ?_ ?_) <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [Matrix.conjTranspose_apply]

/-- Every `semiModelGramMatrix ω₁ ω₂ ω₃` is Hermitian. -/
theorem isHermitian_semiModelGramMatrix (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    (semiModelGramMatrix ω₁ ω₂ ω₃).IsHermitian :=
  semiModelGramMatrix_conjTranspose ω₁ ω₂ ω₃

/-- Parameter injectivity of `semiModelGramMatrix`. -/
@[simp] theorem semiModelGramMatrix_eq_iff {ω₁ ω₂ ω₃ ω₁' ω₂' ω₃' : ℍ[ℝ]} :
    semiModelGramMatrix ω₁ ω₂ ω₃ = semiModelGramMatrix ω₁' ω₂' ω₃' ↔
      ω₁ = ω₁' ∧ ω₂ = ω₂' ∧ ω₃ = ω₃' :=
  ⟨fun h ↦ ⟨by simpa using congr_fun₂ h 0 3, by simpa using congr_fun₂ h 1 3,
      by simpa using congr_fun₂ h 0 2⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ by rw [h₁, h₂, h₃]⟩

/-- Third semi-normalized Gram invariant `ω₃ = ‖⟨p₁, p₂, p₃⟩‖⁻¹ • ⟨p₁, p₂, p₃⟩`. -/
noncomputable def semiOmega₃ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  ‖hermTriple (pVec 0) (pVec 1) (pVec 2)‖⁻¹ • hermTriple (pVec 0) (pVec 1) (pVec 2)

/-- Defining formula for `semiOmega₃`. -/
theorem semiOmega₃_def {n : ℕ} (pVec : HQuad[n]) : semiOmega₃ pVec =
    ‖hermTriple (pVec 0) (pVec 1) (pVec 2)‖⁻¹ • hermTriple (pVec 0) (pVec 1) (pVec 2) := by
  rfl

/-- First semi-normalized Gram invariant `ω₁ = (‖⟨p₁, p₂⟩‖²)⁻¹ • (⟨p₂, p₁⟩ 𝕏₂(p) ⟨p₁, p₂⟩)`. -/
noncomputable def semiOmega₁ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  (‖hF (pVec 0) (pVec 1)‖ ^ 2)⁻¹ •
    (hF (pVec 1) (pVec 0) * liftCrossRatio₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) *
      hF (pVec 0) (pVec 1))

/-- Defining formula for `semiOmega₁`. -/
theorem semiOmega₁_def {n : ℕ} (pVec : HQuad[n]) : semiOmega₁ pVec =
    (‖hF (pVec 0) (pVec 1)‖ ^ 2)⁻¹ •
      (hF (pVec 1) (pVec 0) * liftCrossRatio₂ (pVec 0) (pVec 1) (pVec 2) (pVec 3) *
        hF (pVec 0) (pVec 1)) := by
  rfl

/-- Second semi-normalized Gram invariant `ω₂ = ω₃ * 𝕏₃(p)`. -/
noncomputable def semiOmega₂ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  semiOmega₃ pVec * liftCrossRatio₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3)

/-- Defining formula for `semiOmega₂`. -/
theorem semiOmega₂_def {n : ℕ} (pVec : HQuad[n]) :
    semiOmega₂ pVec = semiOmega₃ pVec * liftCrossRatio₃ (pVec 0) (pVec 1) (pVec 2) (pVec 3) := by
  rfl

/-- Bundled triple `(ω₁, ω₂, ω₃) ∈ ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]` representing a semi-normalized Gram
matrix. -/
noncomputable def semiOmegaTriple {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] :=
  (semiOmega₁ pVec, semiOmega₂ pVec, semiOmega₃ pVec)

/-- Defining formula for `semiOmegaTriple`. -/
theorem semiOmegaTriple_def {n : ℕ} (pVec : HQuad[n]) :
    semiOmegaTriple pVec = (semiOmega₁ pVec, semiOmega₂ pVec, semiOmega₃ pVec) := by
  rfl

/-- On any lift of a pairwise distinct boundary quadruple (`1 ≤ n`), `semiOmega₃` has unit norm. -/
theorem norm_semiOmega₃ {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) : ‖semiOmega₃ pVec‖ = 1 := by
  have hT := hermTriple_ne_zero hn (fun h ↦ hp (by decide) (coeBoundary_injective n h))
    (fun h ↦ hp (by decide) (coeBoundary_injective n h))
    (fun h ↦ hp (by decide) (coeBoundary_injective n h)) (hpLift 0) (hpLift 1) (hpLift 2)
  rw [semiOmega₃_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hT)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT)]

/-- On any lift `pVec` of a pairwise distinct boundary quadruple `p : Fin 4 → Boundary n`
(`1 ≤ n`), `semiNormNu` is entrywise nonzero, `semiNormLift pVec` lifts `p`, and its Gram matrix
equals `semiModelGramMatrix (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec)`. -/
theorem gramMatrix_semiNormLift {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    (∀ i, semiNormNu pVec i ≠ 0) ∧
      (∀ i, IsLift (cB (p i)) (semiNormLift pVec i)) ∧
      gramMatrix (semiNormLift pVec) =
        semiModelGramMatrix (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec) := by
  have hne : ∀ i j : Fin 4, i ≠ j → hF (pVec i) (pVec j) ≠ 0 := fun i j hij ↦
    hermForm_ne_zero_of_ne hn (fun h ↦ hp hij (coeBoundary_injective n h)) (hpLift i) (hpLift j)
  set g₀₁ := hF (pVec 0) (pVec 1)
  set g₁₂ := hF (pVec 1) (pVec 2)
  set g₂₃ := hF (pVec 2) (pVec 3)
  set g₀₂ := hF (pVec 0) (pVec 2)
  have hg₀₁ : g₀₁ ≠ 0 := hne 0 1 (by decide)
  have hg₁₂ : g₁₂ ≠ 0 := hne 1 2 (by decide)
  have hg₂₃ : g₂₃ ≠ 0 := hne 2 3 (by decide)
  have hg₀₂ : g₀₂ ≠ 0 := hne 0 2 (by decide)
  have hs₁₀ : hF (pVec 1) (pVec 0) = star g₀₁ := hermForm_conj_symm _ _
  have hs₂₁ : hF (pVec 2) (pVec 1) = star g₁₂ := hermForm_conj_symm _ _
  have hs₃₂ : hF (pVec 3) (pVec 2) = star g₂₃ := hermForm_conj_symm _ _
  have hs₂₀ : hF (pVec 2) (pVec 0) = star g₀₂ := hermForm_conj_symm _ _
  have hl₁_pos : 0 < semiLambda₁ pVec := by
    rw [semiLambda₁_def]
    exact Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr hg₁₂)
      (mul_pos (norm_pos_iff.mpr (hne 1 0 (by decide))) (norm_pos_iff.mpr hg₀₂)))
  have hl₁_sq : semiLambda₁ pVec ^ 2 = ‖g₁₂‖ / (‖g₀₁‖ * ‖g₀₂‖) := by
    rw [semiLambda₁_def, norm_hermForm_comm (pVec 1) (pVec 0)]
    exact Real.sq_sqrt (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hl₁_coe_ne : (semiLambda₁ pVec : ℍ[ℝ]) ≠ 0 := fun h ↦
    hl₁_pos.ne' (by simpa using congrArg QuaternionAlgebra.re h)
  have hl₁_inv_ne : ((semiLambda₁ pVec : ℍ[ℝ]))⁻¹ ≠ 0 := inv_ne_zero hl₁_coe_ne
  have hl₂_eq : stepOneLambda₂ pVec = (star g₀₁)⁻¹ := by rw [stepOneLambda₂_def, hs₁₀]
  have hl₃_eq : stepOneLambda₃ pVec = (star g₁₂)⁻¹ * g₀₁ := by rw [stepOneLambda₃_def, hs₂₁]
  have hl₄_eq : stepOneLambda₄ pVec = (star g₂₃)⁻¹ * g₁₂ * (star g₀₁)⁻¹ := by
    rw [stepOneLambda₄_def, hs₃₂, hs₁₀]
  have hnu_ne : ∀ i, semiNormNu pVec i ≠ 0 := fin4_cases hl₁_coe_ne
    (mul_ne_zero (hl₂_eq ▸ inv_ne_zero (star_ne_zero.mpr hg₀₁)) hl₁_inv_ne)
    (mul_ne_zero (hl₃_eq ▸ mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₁₂)) hg₀₁) hl₁_coe_ne)
    (mul_ne_zero (hl₄_eq ▸ mul_ne_zero
      (mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₂₃)) hg₁₂)
      (inv_ne_zero (star_ne_zero.mpr hg₀₁))) hl₁_inv_ne)
  have hLift : ∀ i, IsLift (cB (p i)) (semiNormLift pVec i) :=
    fun i ↦ (hpLift i).vecScale (hnu_ne i)
  let m := semiNormLift pVec
  have hNull : ∀ i, hF (m i) (m i) = 0 := fun i ↦ by
    rw [hermForm_self_eq_coe, (hLift i).isNull_of_boundary.hermQuad_eq_zero, Quaternion.coe_zero]
  have hm01 : hF (m 0) (m 1) = 1 := by
    change hF (vSc (pVec 0) (semiNormNu pVec 0)) (vSc (pVec 1) (semiNormNu pVec 1)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hl₂_eq, star_mul,
      star_inv₀, star_star, Quaternion.star_coe, show hF (pVec 0) (pVec 1) = g₀₁ from rfl,
      mul_assoc, inv_mul_cancel_left₀ hg₀₁, inv_mul_cancel₀ hl₁_coe_ne]
  have hm12 : hF (m 1) (m 2) = 1 := by
    change hF (vSc (pVec 1) (semiNormNu pVec 1)) (vSc (pVec 2) (semiNormNu pVec 2)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val, hl₂_eq, hl₃_eq, star_mul,
      star_inv₀, star_star, Quaternion.star_coe, show hF (pVec 1) (pVec 2) = g₁₂ from rfl,
      mul_assoc, inv_mul_cancel_left₀ hg₁₂, mul_inv_cancel_left₀ (star_ne_zero.mpr hg₀₁),
      mul_inv_cancel₀ hl₁_coe_ne]
  have hm23 : hF (m 2) (m 3) = 1 := by
    change hF (vSc (pVec 2) (semiNormNu pVec 2)) (vSc (pVec 3) (semiNormNu pVec 3)) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val, hl₃_eq, hl₄_eq, star_mul, star_inv₀, star_star,
      Quaternion.star_coe, show hF (pVec 2) (pVec 3) = g₂₃ from rfl, mul_assoc,
      inv_mul_cancel_left₀ hg₂₃, mul_inv_cancel_left₀ (star_ne_zero.mpr hg₁₂),
      inv_mul_cancel_left₀ hg₀₁, inv_mul_cancel₀ hl₁_coe_ne]
  have hm02 : hF (m 0) (m 2) = semiOmega₃ pVec := by
    change hF (vSc (pVec 0) (semiNormNu pVec 0)) (vSc (pVec 2) (semiNormNu pVec 2)) = _
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val, hl₃_eq, star_mul, star_inv₀, star_star,
      Quaternion.star_coe]
    rw [q_inv_eq_smul_star g₁₂, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      semiOmega₃_def, hermTriple_def, hs₁₀, hs₂₁, show hF (pVec 0) (pVec 2) = g₀₂ from rfl]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    rw [norm_mul, norm_mul, _root_.norm_star, _root_.norm_star]
    have h1 : semiLambda₁ pVec * (semiLambda₁ pVec * (‖g₁₂‖ ^ 2)⁻¹) =
        semiLambda₁ pVec ^ 2 * (‖g₁₂‖ ^ 2)⁻¹ := by ring
    rw [h1, hl₁_sq]
    field_simp [norm_ne_zero_iff.mpr hg₀₁, norm_ne_zero_iff.mpr hg₁₂, norm_ne_zero_iff.mpr hg₀₂]
  have hm03 : hF (m 0) (m 3) = semiOmega₁ pVec := by
    change hF (vSc (pVec 0) (semiNormNu pVec 0)) (vSc (pVec 3) (semiNormNu pVec 3)) = _
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val, hl₄_eq, star_mul, star_inv₀,
      star_star, Quaternion.star_coe]
    rw [semiOmega₁_def, liftCrossRatio₂_def, liftCrossRatio_def, hs₁₀, hs₂₁,
      show hF (pVec 0) (pVec 1) = g₀₁ from rfl, show hF (pVec 2) (pVec 3) = g₂₃ from rfl,
      mul_assoc (star g₀₁) _ g₀₁, inv_mul_cancel_right₀ hg₀₁,
      q_coe_inv, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      q_inv_eq_smul_star g₀₁]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    field_simp [hl₁_pos.ne']
  have hm13 : hF (m 1) (m 3) = semiOmega₂ pVec := by
    change hF (vSc (pVec 1) (semiNormNu pVec 1)) (vSc (pVec 3) (semiNormNu pVec 3)) = _
    rw [hermForm_vecScale_right, hermForm_vecScale_left, semiNormNu_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val, hl₂_eq, hl₄_eq, star_mul,
      star_inv₀, star_star, Quaternion.star_coe]
    rw [semiOmega₂_def, semiOmega₃_def, hermTriple_def, liftCrossRatio₃_def, liftCrossRatio_def,
      hs₁₀, hs₂₁, hs₂₀, show hF (pVec 0) (pVec 2) = g₀₂ from rfl,
      show hF (pVec 2) (pVec 3) = g₂₃ from rfl]
    rw [q_inv_eq_smul_star g₀₁, q_coe_inv, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    have hg02_mul : g₀₂ * (star g₀₂ * (g₂₃⁻¹ * (hF (pVec 1) (pVec 3) * (star g₀₁)⁻¹))) =
        ‖g₀₂‖ ^ 2 • (g₂₃⁻¹ * (hF (pVec 1) (pVec 3) * (star g₀₁)⁻¹)) := by
      rw [← mul_assoc g₀₂ (star g₀₂), q_self_mul_star, Quaternion.coe_mul_eq_smul]
    rw [hg02_mul, mul_smul_comm, mul_smul_comm, smul_smul]
    congr 1
    rw [norm_mul, norm_mul, _root_.norm_star, _root_.norm_star]
    have hinv_sq : (semiLambda₁ pVec)⁻¹ * ((semiLambda₁ pVec)⁻¹ * (‖g₀₁‖ ^ 2)⁻¹) =
        (semiLambda₁ pVec ^ 2)⁻¹ * (‖g₀₁‖ ^ 2)⁻¹ := by ring
    rw [hinv_sq, hl₁_sq]
    field_simp [norm_ne_zero_iff.mpr hg₀₁, norm_ne_zero_iff.mpr hg₁₂, norm_ne_zero_iff.mpr hg₀₂]
  have hm10 : hF (m 1) (m 0) = 1 := by rw [hermForm_conj_symm, hm01, star_one]
  have hm21 : hF (m 2) (m 1) = 1 := by rw [hermForm_conj_symm, hm12, star_one]
  have hm32 : hF (m 3) (m 2) = 1 := by rw [hermForm_conj_symm, hm23, star_one]
  have hm20 : hF (m 2) (m 0) = star (semiOmega₃ pVec) := by rw [hermForm_conj_symm, hm02]
  have hm30 : hF (m 3) (m 0) = star (semiOmega₁ pVec) := by rw [hermForm_conj_symm, hm03]
  have hm31 : hF (m 3) (m 1) = star (semiOmega₂ pVec) := by rw [hermForm_conj_symm, hm13]
  refine ⟨hnu_ne, hLift, Matrix.ext fun i j ↦ ?_⟩
  rw [gramMatrix_apply, semiModelGramMatrix_def]
  change hF (m i) (m j) = _
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_
  exacts [hNull 0, hm01, hm02, hm03, hm10, hNull 1, hm12, hm13,
    hm20, hm21, hNull 2, hm23, hm30, hm31, hm32, hNull 3]

/-! ### 3. `Sp(1)` equivalence relation and semi-normalized moduli space -/

/-- Simultaneous conjugation equivalence of triples `ω, ω' ∈ ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]` by a unit
quaternion `μ ∈ Sp(1)`. -/
def IsSemiOmegaEquiv (ω ω' : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) : Prop :=
  ∃ μ : ℍ[ℝ], ‖μ‖ = 1 ∧ ω' = (star μ * ω.1 * μ, star μ * ω.2.1 * μ, star μ * ω.2.2 * μ)

/-- Defining equivalence for `IsSemiOmegaEquiv`. -/
theorem isSemiOmegaEquiv_def (ω ω' : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) :
    IsSemiOmegaEquiv ω ω' ↔
      ∃ μ : ℍ[ℝ], ‖μ‖ = 1 ∧ ω' = (star μ * ω.1 * μ, star μ * ω.2.1 * μ, star μ * ω.2.2 * μ) :=
  Iff.rfl

/-- Reflexivity of `IsSemiOmegaEquiv`. -/
theorem isSemiOmegaEquiv_refl (ω : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) : IsSemiOmegaEquiv ω ω :=
  ⟨1, norm_one, by simp⟩

/-- Symmetry of `IsSemiOmegaEquiv`. -/
theorem isSemiOmegaEquiv_symm {ω ω' : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (h : IsSemiOmegaEquiv ω ω') :
    IsSemiOmegaEquiv ω' ω := by
  obtain ⟨μ, hμ, rfl⟩ := h
  have h1 : μ * star μ = 1 := by rw [q_self_mul_star, hμ, one_pow, Quaternion.coe_one]
  have hc (x : ℍ[ℝ]) : star (star μ) * (star μ * x * μ) * star μ = x := by
    calc star (star μ) * (star μ * x * μ) * star μ
        = (μ * star μ) * x * (μ * star μ) := by simp [mul_assoc]
      _ = x := by rw [h1, one_mul, mul_one]
  exact ⟨star μ, by rw [_root_.norm_star, hμ],
    Prod.ext (hc _).symm (Prod.ext (hc _).symm (hc _).symm)⟩

/-- Transitivity of `IsSemiOmegaEquiv`. -/
theorem isSemiOmegaEquiv_trans {ω₁ ω₂ ω₃ : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]}
    (h₁₂ : IsSemiOmegaEquiv ω₁ ω₂) (h₂₃ : IsSemiOmegaEquiv ω₂ ω₃) :
    IsSemiOmegaEquiv ω₁ ω₃ := by
  obtain ⟨μ₁, hμ₁, rfl⟩ := h₁₂
  obtain ⟨μ₂, hμ₂, rfl⟩ := h₂₃
  exact ⟨μ₁ * μ₂, by rw [norm_mul, hμ₁, hμ₂, mul_one], by simp [star_mul, mul_assoc]⟩

/-- Two semi-normalized Gram matrices with unit `(0, 2)` entries (`‖ω.2.2‖ = 1` and
`‖ω'.2.2‖ = 1`) are `IsGramEquiv` if and only if `IsSemiOmegaEquiv ω ω'`. -/
theorem isGramEquiv_semiModelGramMatrix_iff {ω ω' : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]}
    (hω : ‖ω.2.2‖ = 1) (hω' : ‖ω'.2.2‖ = 1) :
    IsGramEquiv (semiModelGramMatrix ω.1 ω.2.1 ω.2.2)
      (semiModelGramMatrix ω'.1 ω'.2.1 ω'.2.2) ↔ IsSemiOmegaEquiv ω ω' := by
  rw [isGramEquiv_def, isSemiOmegaEquiv_def]
  constructor
  · rintro ⟨d, hd, hEq⟩
    have h01 : star (d 1) * d 0 = 1 := by simpa using hEq 0 1
    have h12 : star (d 2) * d 1 = 1 := by simpa using hEq 1 2
    have h23 : star (d 3) * d 2 = 1 := by simpa using hEq 2 3
    have h02 : star (d 2) * ω.2.2 * d 0 = ω'.2.2 := by simpa using hEq 0 2
    have hd2 : d 2 = d 0 := by
      have hs1 : star (d 1) = (d 0)⁻¹ := by
        rw [← mul_inv_cancel_right₀ (hd 0) (star (d 1)), h01, one_mul]
      have h12' : star (d 1) * d 2 = 1 := by simpa using congrArg star h12
      rw [hs1] at h12'
      calc d 2 = d 0 * ((d 0)⁻¹ * d 2) := by rw [← mul_assoc, mul_inv_cancel₀ (hd 0), one_mul]
        _ = d 0 := by rw [h12', mul_one]
    rw [hd2] at h02 h23
    have hd0_norm : ‖d 0‖ = 1 := by
      have hn := congrArg norm h02
      simp only [norm_mul, _root_.norm_star, hω, hω', mul_one] at hn
      nlinarith [norm_nonneg (d 0)]
    have hd0_u : d 0 * star (d 0) = 1 := by
      rw [q_self_mul_star, hd0_norm, one_pow, Quaternion.coe_one]
    have hd1 : d 1 = d 0 := star_injective <| by
      rw [← mul_one (star (d 1)), ← hd0_u, ← mul_assoc, h01, one_mul]
    have hd3 : d 3 = d 0 := star_injective <| by
      rw [← mul_one (star (d 3)), ← hd0_u, ← mul_assoc, h23, one_mul]
    have h03 : star (d 0) * ω.1 * d 0 = ω'.1 := by
      have h := hEq 0 3
      rwa [hd3, semiModelGramMatrix_zero_three, semiModelGramMatrix_zero_three] at h
    have h13 : star (d 0) * ω.2.1 * d 0 = ω'.2.1 := by
      have h := hEq 1 3
      rwa [hd1, hd3, semiModelGramMatrix_one_three, semiModelGramMatrix_one_three] at h
    exact ⟨d 0, hd0_norm, Prod.ext h03.symm (Prod.ext h13.symm h02.symm)⟩
  · rintro ⟨μ, hμ, hEq⟩
    have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
    have hμ_u : star μ * μ = 1 := by rw [q_star_mul_self, hμ, one_pow, Quaternion.coe_one]
    have h1 : ω'.1 = star μ * ω.1 * μ := congrArg Prod.fst hEq
    have h2 : ω'.2.1 = star μ * ω.2.1 * μ := congrArg (Prod.fst ∘ Prod.snd) hEq
    have h3 : ω'.2.2 = star μ * ω.2.2 * μ := congrArg (Prod.snd ∘ Prod.snd) hEq
    refine ⟨fun _ ↦ μ, fun _ ↦ hμ_ne, ?_⟩
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [mul_assoc, hμ_u, h1, h2, h3]

/-- Two pairwise distinct boundary quadruples (`1 ≤ n`) are congruent in `PSp n` if and only if
their semi-normalized triples satisfy `IsSemiOmegaEquiv`. -/
theorem quadruple_congruent_psp_iff_isSemiOmegaEquiv {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j)
    (hq : Pairwise fun i j ↦ q i ≠ q j) {pVec qVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) (hqLift : ∀ i, IsLift (cB (q i)) (qVec i)) :
    (∃ f : PSp n, ∀ i, f • p i = q i) ↔
      IsSemiOmegaEquiv (semiOmegaTriple pVec) (semiOmegaTriple qVec) := by
  obtain ⟨_, hmLift_p, hmG_p⟩ := gramMatrix_semiNormLift hn hp hpLift
  obtain ⟨_, hmLift_q, hmG_q⟩ := gramMatrix_semiNormLift hn hq hqLift
  rw [quadruple_congruent_psp_iff_isGramEquiv hn hp hq hmLift_p hmLift_q, hmG_p, hmG_q]
  exact isGramEquiv_semiModelGramMatrix_iff (ω := semiOmegaTriple pVec)
    (ω' := semiOmegaTriple qVec) (norm_semiOmega₃ hn hp hpLift) (norm_semiOmega₃ hn hq hqLift)

private lemma semiOmegaTriple_eq_of_gramMatrix_eq {n : ℕ} {m : HQuad[n]} {ω₁ ω₂ ω₃ : ℍ[ℝ]}
    (hω₃ : ‖ω₃‖ = 1) (hG : gramMatrix m = semiModelGramMatrix ω₁ ω₂ ω₃) :
    semiOmegaTriple m = (ω₁, ω₂, ω₃) := by
  have hE : ∀ i j, hF (m i) (m j) = semiModelGramMatrix ω₁ ω₂ ω₃ i j :=
    fun i j ↦ by simpa only [gramMatrix_apply] using congrFun (congrFun hG i) j
  have hT : hermTriple (m 0) (m 1) (m 2) = ω₃ := by
    rw [hermTriple_def, hE 1 0, hE 2 1, hE 0 2]; simp
  have hω₃_eq : semiOmega₃ m = ω₃ := by rw [semiOmega₃_def, hT, hω₃, inv_one, one_smul]
  have hω₁_eq : semiOmega₁ m = ω₁ := by
    rw [semiOmega₁_def, liftCrossRatio₂_def, liftCrossRatio_def, hE 0 1, hE 1 0, hE 2 1, hE 2 3,
      hE 0 3]; simp
  have hω₂_eq : semiOmega₂ m = ω₂ := by
    rw [semiOmega₂_def, hω₃_eq, liftCrossRatio₃_def, liftCrossRatio_def, hE 2 0, hE 2 3, hE 1 3,
      hE 1 0]
    simp only [semiModelGramMatrix_two_zero, semiModelGramMatrix_two_three,
      semiModelGramMatrix_one_three, semiModelGramMatrix_one_zero, inv_one, mul_one, ← mul_assoc]
    rw [q_self_mul_star, hω₃, one_pow, Quaternion.coe_one, one_mul]
  rw [semiOmegaTriple_def, hω₁_eq, hω₂_eq, hω₃_eq]

/-- Set of all semi-normalized Gram representations `(ω₁, ω₂, ω₃)` realized by lifts of pairwise
distinct boundary quadruples in `Boundary n`. -/
def semiModuliSet (n : ℕ) : Set (ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) :=
  {ω | ∃ (p : Fin 4 → Boundary n), (Pairwise fun i j ↦ p i ≠ p j) ∧
    ∃ pVec : HQuad[n], (∀ i, IsLift (cB (p i)) (pVec i)) ∧ semiOmegaTriple pVec = ω}

/-- Defining formula for `semiModuliSet`. -/
theorem semiModuliSet_def (n : ℕ) :
    semiModuliSet n =
      {ω | ∃ (p : Fin 4 → Boundary n), (Pairwise fun i j ↦ p i ≠ p j) ∧
        ∃ pVec : HQuad[n], (∀ i, IsLift (cB (p i)) (pVec i)) ∧ semiOmegaTriple pVec = ω} := by
  rfl

/-- `semiModuliSet n` is closed under simultaneous conjugation by any `u : unitary ℍ[ℝ]`. -/
theorem unitary_conj_mem_semiModuliSet {n : ℕ} {ω : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]}
    (hω : ω ∈ semiModuliSet n) (u : unitary ℍ[ℝ]) :
    ((u : ℍ[ℝ]) * ω.1 * star (u : ℍ[ℝ]),
     (u : ℍ[ℝ]) * ω.2.1 * star (u : ℍ[ℝ]),
     (u : ℍ[ℝ]) * ω.2.2 * star (u : ℍ[ℝ])) ∈ semiModuliSet n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨p, hp, pVec, hpLift, rfl⟩ := hω
    obtain ⟨_, hmLift, hmG⟩ := gramMatrix_semiNormLift hn hp hpLift
    have hu_u : (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := Unitary.coe_mul_star_self u
    have hu_ne : star (u : ℍ[ℝ]) ≠ 0 := fun h0 ↦
      one_ne_zero (α := ℍ[ℝ]) (by simpa [h0] using hu_u.symm)
    let m' : HQuad[n] := fun i ↦ vSc (semiNormLift pVec i) (star (u : ℍ[ℝ]))
    have hm'Lift : ∀ i, IsLift (cB (p i)) (m' i) := fun i ↦ (hmLift i).vecScale hu_ne
    have hω₃_norm : ‖(u : ℍ[ℝ]) * semiOmega₃ pVec * star (u : ℍ[ℝ])‖ = 1 := by
      have hu_n : ‖(u : ℍ[ℝ])‖ = 1 := by
        have h := congrArg QuaternionAlgebra.re hu_u
        rw [q_self_mul_star, Quaternion.re_coe, QuaternionAlgebra.re_one] at h
        nlinarith [norm_nonneg (u : ℍ[ℝ])]
      rw [norm_mul, norm_mul, _root_.norm_star, hu_n, norm_semiOmega₃ hn hp hpLift, mul_one,
        mul_one]
    have hm'G : gramMatrix m' = semiModelGramMatrix
        ((u : ℍ[ℝ]) * semiOmega₁ pVec * star (u : ℍ[ℝ]))
        ((u : ℍ[ℝ]) * semiOmega₂ pVec * star (u : ℍ[ℝ]))
        ((u : ℍ[ℝ]) * semiOmega₃ pVec * star (u : ℍ[ℝ])) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [gramMatrix_vecScale, hmG, star_star]
      revert i j
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [mul_assoc, hu_u]
    exact ⟨p, hp, m', hm'Lift, semiOmegaTriple_eq_of_gramMatrix_eq hω₃_norm hm'G⟩
  · obtain rfl : n = 0 := by omega
    obtain ⟨p, hp, pVec, hpLift, _⟩ := hω
    have h0 : ∀ i : Fin 4, pVec i = vSc (originLift 0) (pVec i 0) := fun i ↦ funext fun j ↦ by
      rw [Fin.fin_one_eq_zero j]
      have hlast : (0 : Fin 1) = Fin.last 0 := rfl
      rw [vecScale_apply, hlast, originLift_last, one_mul]
    have h00 : pVec 0 0 ≠ 0 := fun hz ↦ (hpLift 0).ne_zero (by rw [h0 0, hz, vecScale_zero])
    have h10 : pVec 1 0 ≠ 0 := fun hz ↦ (hpLift 1).ne_zero (by rw [h0 1, hz, vecScale_zero])
    have hl0 : IsLift (cB (p 0)) (originLift 0) := by
      have h := (hpLift 0).vecScale (inv_ne_zero h00)
      conv at h => arg 2; arg 1; rw [h0 0]
      rwa [vecScale_mul, mul_inv_cancel₀ h00, vecScale_one] at h
    have hl1 : IsLift (cB (p 1)) (originLift 0) := by
      have h := (hpLift 1).vecScale (inv_ne_zero h10)
      conv at h => arg 2; arg 1; rw [h0 1]
      rwa [vecScale_mul, mul_inv_cancel₀ h10, vecScale_one] at h
    exact absurd (coeBoundary_injective 0 (hl0.eq_point hl1)) (hp (by decide))

/-- Left conjugation scalar action of `unitary ℍ[ℝ]` on `semiModuliSet n`. -/
scoped instance instSMulUnitarySemiModuliSet (n : ℕ) : SMul (unitary ℍ[ℝ]) (semiModuliSet n) where
  smul u ω := ⟨((u : ℍ[ℝ]) * ω.1.1 * star (u : ℍ[ℝ]),
    (u : ℍ[ℝ]) * ω.1.2.1 * star (u : ℍ[ℝ]),
    (u : ℍ[ℝ]) * ω.1.2.2 * star (u : ℍ[ℝ])), unitary_conj_mem_semiModuliSet ω.2 u⟩

/-- Underlying triple of `u • ω` in `semiModuliSet n`. -/
@[simp] theorem coe_smul_semiModuliSet {n : ℕ} (u : unitary ℍ[ℝ]) (ω : semiModuliSet n) :
    ((u • ω : semiModuliSet n) : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) =
      ((u : ℍ[ℝ]) * ω.1.1 * star (u : ℍ[ℝ]),
       (u : ℍ[ℝ]) * ω.1.2.1 * star (u : ℍ[ℝ]),
       (u : ℍ[ℝ]) * ω.1.2.2 * star (u : ℍ[ℝ])) := by
  rfl

/-- Left conjugation `MulAction` of `unitary ℍ[ℝ]` on `semiModuliSet n`. -/
scoped instance instMulActionUnitarySemiModuliSet (n : ℕ) :
    MulAction (unitary ℍ[ℝ]) (semiModuliSet n) where
  one_smul ω := Subtype.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  mul_smul u₁ u₂ ω := Subtype.ext (Prod.ext (by simp [Submonoid.coe_mul, star_mul, mul_assoc])
    (Prod.ext (by simp [Submonoid.coe_mul, star_mul, mul_assoc])
      (by simp [Submonoid.coe_mul, star_mul, mul_assoc])))

/-- Orbit equivalence on `semiModuliSet n` under `unitary ℍ[ℝ]` coincides with
`IsSemiOmegaEquiv`. -/
theorem orbitRel_semiModuliSet_iff {n : ℕ} (ω ω' : semiModuliSet n) :
    MulAction.orbitRel (unitary ℍ[ℝ]) (semiModuliSet n) ω' ω ↔ IsSemiOmegaEquiv ω.1 ω'.1 := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu_n : ‖star (u : ℍ[ℝ])‖ = 1 := by
      rw [_root_.norm_star]
      have h : ((u : ℍ[ℝ]) * star (u : ℍ[ℝ])).re = (1 : ℍ[ℝ]).re :=
        congrArg QuaternionAlgebra.re (Unitary.coe_mul_star_self u)
      rw [q_self_mul_star, Quaternion.re_coe, QuaternionAlgebra.re_one] at h
      nlinarith [norm_nonneg (u : ℍ[ℝ])]
    exact ⟨star (u : ℍ[ℝ]), hu_n, by simpa [Subtype.ext_iff] using hu.symm⟩
  · rintro ⟨μ, hμ, hEq⟩
    have hmem : star μ ∈ unitary ℍ[ℝ] := by
      rw [Unitary.mem_iff, star_star, q_self_mul_star, q_star_mul_self, hμ, one_pow,
        Quaternion.coe_one]
      exact ⟨rfl, rfl⟩
    exact ⟨⟨star μ, hmem⟩, Subtype.ext (by simpa using hEq.symm)⟩

private def mkFinVec {n : ℕ} (a : ℍ[ℝ]) (mid : Fin (n - 1) → ℍ[ℝ]) (b : ℍ[ℝ]) : HVec[n] :=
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

private def semiPolarQuadruple {n : ℕ} (ω₁ ω₂ ω₃ : ℍ[ℝ]) (α β : Fin (n - 1) → ℍ[ℝ]) :
    HQuad[n] :=
  ![originLift n, vSc (inftyLift n) (-1), mkFinVec (star ω₃) α 1, mkFinVec (star ω₁) β (star ω₂)]

private lemma semiPolarQuadruple_spec {n : ℕ} (hn : 1 ≤ n) {ω₁ ω₂ ω₃ : ℍ[ℝ]}
    (hω₁ : ω₁ ≠ 0) {α β : Fin (n - 1) → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 - ω₁ - ω₂ * star ω₃)
    (hα : ∑ k, ‖α k‖ ^ 2 = -2 * ω₃.re) (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (ω₁ * star ω₂).re) :
    let v := semiPolarQuadruple ω₁ ω₂ ω₃ α β
    (∀ i, IsNull (v i)) ∧ gramMatrix v = semiModelGramMatrix ω₁ ω₂ ω₃ := by
  intro v
  have hNull0 : IsNull (v 0) := isNull_originLift hn
  have hNull1 : IsNull (v 1) := (isNull_inftyLift hn).vecScale (neg_ne_zero.mpr one_ne_zero)
  have hNull2 : IsNull (v 2) := by
    have hne : v 2 ≠ 0 := fun h0 ↦ one_ne_zero (α := ℍ[ℝ])
      (by simpa [v, semiPolarQuadruple, mkFinVec_last hn] using congrFun h0 (Fin.last n))
    refine isNull_iff.mpr ⟨hne, ?_⟩
    rw [hermQuad_eq_fin hn]
    simp only [v, semiPolarQuadruple, Matrix.cons_val, mkFinVec_zero, mkFinVec_last hn,
      mkFinVec_midIdx, star_star, mul_one, hα]
    ring
  have hNull3 : IsNull (v 3) := by
    have hne : v 3 ≠ 0 := fun h0 ↦
      (star_ne_zero.mpr hω₁) (by simpa [v, semiPolarQuadruple, mkFinVec_zero] using congrFun h0 0)
    refine isNull_iff.mpr ⟨hne, ?_⟩
    rw [hermQuad_eq_fin hn]
    simp only [v, semiPolarQuadruple, Matrix.cons_val, mkFinVec_zero, mkFinVec_last hn,
      mkFinVec_midIdx, star_star, hβ]
    ring
  have hNull : ∀ i, IsNull (v i) := fin4_cases hNull0 hNull1 hNull2 hNull3
  have hdiag : ∀ i, hF (v i) (v i) = 0 := fun i ↦ by
    rw [hermForm_self_eq_coe, (hNull i).hermQuad_eq_zero, Quaternion.coe_zero]
  have h01 : hF (v 0) (v 1) = 1 := by
    change hF (originLift n) (vSc (inftyLift n) (-1)) = 1
    rw [hermForm_vecScale_right, hermForm_originLift_inftyLift hn]; simp
  have h02 : hF (v 0) (v 2) = ω₃ := by
    rw [hermForm_conj_symm]; change star (hF (v 2) (originLift n)) = ω₃
    rw [hermForm_originLift_right_eq hn]; simp [v, semiPolarQuadruple, mkFinVec_zero]
  have h03 : hF (v 0) (v 3) = ω₁ := by
    rw [hermForm_conj_symm]; change star (hF (v 3) (originLift n)) = ω₁
    rw [hermForm_originLift_right_eq hn]; simp [v, semiPolarQuadruple, mkFinVec_zero]
  have h12 : hF (v 1) (v 2) = 1 := by
    rw [hermForm_conj_symm]; change star (hF (v 2) (vSc (inftyLift n) (-1))) = 1
    rw [hermForm_vecScale_right, hermForm_inftyLift_right_eq hn]
    simp [v, semiPolarQuadruple, mkFinVec_last hn]
  have h13 : hF (v 1) (v 3) = ω₂ := by
    rw [hermForm_conj_symm]; change star (hF (v 3) (vSc (inftyLift n) (-1))) = ω₂
    rw [hermForm_vecScale_right, hermForm_inftyLift_right_eq hn]
    simp [v, semiPolarQuadruple, mkFinVec_last hn]
  have h23 : hF (v 2) (v 3) = 1 := by
    rw [hermForm_eq_fin hn]
    simp only [v, semiPolarQuadruple, Matrix.cons_val, mkFinVec_zero, mkFinVec_last hn,
      mkFinVec_midIdx, star_star, mul_one]
    change ω₁ + star β ⬝ᵥ α + ω₂ * star ω₃ = 1
    rw [hαβ]; abel
  have h10 : hF (v 1) (v 0) = 1 := by rw [hermForm_conj_symm, h01, star_one]
  have h20 : hF (v 2) (v 0) = star ω₃ := by rw [hermForm_conj_symm, h02]
  have h30 : hF (v 3) (v 0) = star ω₁ := by rw [hermForm_conj_symm, h03]
  have h21 : hF (v 2) (v 1) = 1 := by rw [hermForm_conj_symm, h12, star_one]
  have h31 : hF (v 3) (v 1) = star ω₂ := by rw [hermForm_conj_symm, h13]
  have h32 : hF (v 3) (v 2) = 1 := by rw [hermForm_conj_symm, h23, star_one]
  refine ⟨hNull, Matrix.ext fun i j ↦ ?_⟩
  rw [gramMatrix_apply, semiModelGramMatrix_def]
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_
  exacts [hdiag 0, h01, h02, h03, h10, hdiag 1, h12, h13,
    h20, h21, hdiag 2, h23, h30, h31, h32, hdiag 3]

private lemma sum_norm_sq_single {m : ℕ} (i : Fin m) (x : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i x : Fin m → ℍ[ℝ]) k‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_norm_sq_add_single {m : ℕ} {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (x y : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
      ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  rw [hrest, add_zero]; simp [h01, h01.symm]

private noncomputable def midAlpha₁ {n : ℕ} (hn : 2 ≤ n) (ω₃ : ℍ[ℝ]) : Fin (n - 1) → ℍ[ℝ] :=
  Pi.single ⟨0, by omega⟩ (Real.sqrt (-2 * ω₃.re) : ℍ[ℝ])

private noncomputable def midBeta₁ {n : ℕ} (hn : 2 ≤ n) (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    Fin (n - 1) → ℍ[ℝ] :=
  if ω₃.re = 0 then
    Pi.single ⟨0, by omega⟩ (Real.sqrt (-2 * (ω₁ * star ω₂).re) : ℍ[ℝ])
  else if _ : n = 2 then
    Pi.single ⟨0, by omega⟩ ((Real.sqrt (-2 * ω₃.re))⁻¹ • star (1 - ω₁ - ω₂ * star ω₃))
  else
    Pi.single ⟨0, by omega⟩ ((Real.sqrt (-2 * ω₃.re))⁻¹ • star (1 - ω₁ - ω₂ * star ω₃)) +
      Pi.single ⟨1, by omega⟩
        ((Real.sqrt (4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) -
            ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2) / Real.sqrt (-2 * ω₃.re) : ℝ) : ℍ[ℝ])

private lemma midAlphaBeta₁_spec {n : ℕ} (hn : 2 ≤ n) {ω₁ ω₂ ω₃ : ℍ[ℝ]}
    (hre₃ : ω₃.re ≤ 0) (hre₁₂ : (ω₁ * star ω₂).re ≤ 0)
    (hcs : if n = 2 then ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 = 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)
      else ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 ≤ 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)) :
    star (midBeta₁ hn ω₁ ω₂ ω₃) ⬝ᵥ midAlpha₁ hn ω₃ = 1 - ω₁ - ω₂ * star ω₃ ∧
      (∑ k, ‖midAlpha₁ hn ω₃ k‖ ^ 2 = -2 * ω₃.re) ∧
      (∑ k, ‖midBeta₁ hn ω₁ ω₂ ω₃ k‖ ^ 2 = -2 * (ω₁ * star ω₂).re) := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set W : ℍ[ℝ] := 1 - ω₁ - ω₂ * star ω₃
  have hle : ‖W‖ ^ 2 ≤ 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) := by
    by_cases hn2 : n = 2
    · exact (by simpa [hn2] using hcs : ‖W‖ ^ 2 = _).le
    · simpa [hn2] using hcs
  have hα : ∑ k, ‖midAlpha₁ hn ω₃ k‖ ^ 2 = -2 * ω₃.re := by
    rw [midAlpha₁, sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by linarith)
  by_cases ha0 : ω₃.re = 0
  · have hW0 : W = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg W])
    have hα0 : midAlpha₁ hn ω₃ = 0 := by simp [midAlpha₁, ha0]
    refine ⟨by simp [hα0, hW0], hα, ?_⟩
    simp only [midBeta₁, ha0, ↓reduceIte]
    rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by linarith)
  · have ha_pos : 0 < -2 * ω₃.re := by linarith [lt_of_le_of_ne hre₃ ha0]
    set a := Real.sqrt (-2 * ω₃.re)
    have ha_pos' : 0 < a := Real.sqrt_pos.mpr ha_pos
    have ha_sq : a ^ 2 = -2 * ω₃.re := Real.sq_sqrt ha_pos.le
    by_cases hn2 : n = 2
    · have hEq : ‖W‖ ^ 2 = 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) := by simpa [hn2] using hcs
      refine ⟨?_, hα, ?_⟩
      · simp only [midAlpha₁, midBeta₁, ha0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, QuaternionAlgebra.star_smul,
          star_star, smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul,
          inv_mul_cancel₀ ha_pos'.ne', one_smul]
      · simp only [midBeta₁, ha0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [sum_norm_sq_single, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, _root_.norm_star,
          inv_pow, ha_sq, hEq]
        field_simp [ha_pos.ne']; ring
    · let i₁ : Fin (n - 1) := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
      refine ⟨?_, hα, ?_⟩
      · simp only [midAlpha₁, midBeta₁, ha0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [dotProduct_single, Pi.star_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h01, add_zero, QuaternionAlgebra.star_smul, star_star,
          smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul, inv_mul_cancel₀ ha_pos'.ne',
          one_smul]
      · simp only [midBeta₁, ha0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [sum_norm_sq_add_single h01, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          _root_.norm_star, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt (by linarith), inv_pow, ha_sq]
        field_simp [ha_pos.ne']; ring

private noncomputable def midBeta₂ {n : ℕ} (hn : 2 ≤ n) (ω₁ ω₂ : ℍ[ℝ]) : Fin (n - 1) → ℍ[ℝ] :=
  Pi.single ⟨0, by omega⟩ (Real.sqrt (-2 * (ω₁ * star ω₂).re) : ℍ[ℝ])

private noncomputable def midAlpha₂ {n : ℕ} (hn : 2 ≤ n) (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    Fin (n - 1) → ℍ[ℝ] :=
  if (ω₁ * star ω₂).re = 0 then
    Pi.single ⟨0, by omega⟩ (Real.sqrt (-2 * ω₃.re) : ℍ[ℝ])
  else if _ : n = 2 then
    Pi.single ⟨0, by omega⟩
      ((Real.sqrt (-2 * (ω₁ * star ω₂).re))⁻¹ • (1 - ω₁ - ω₂ * star ω₃))
  else
    Pi.single ⟨0, by omega⟩
      ((Real.sqrt (-2 * (ω₁ * star ω₂).re))⁻¹ • (1 - ω₁ - ω₂ * star ω₃)) +
      Pi.single ⟨1, by omega⟩
        ((Real.sqrt (4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) -
            ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2) / Real.sqrt (-2 * (ω₁ * star ω₂).re) : ℝ) : ℍ[ℝ])

private lemma midAlphaBeta₂_spec {n : ℕ} (hn : 2 ≤ n) {ω₁ ω₂ ω₃ : ℍ[ℝ]}
    (hre₃ : ω₃.re ≤ 0) (hre₁₂ : (ω₁ * star ω₂).re ≤ 0)
    (hcs : if n = 2 then ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 = 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)
      else ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 ≤ 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)) :
    star (midBeta₂ hn ω₁ ω₂) ⬝ᵥ midAlpha₂ hn ω₁ ω₂ ω₃ = 1 - ω₁ - ω₂ * star ω₃ ∧
      (∑ k, ‖midAlpha₂ hn ω₁ ω₂ ω₃ k‖ ^ 2 = -2 * ω₃.re) ∧
      (∑ k, ‖midBeta₂ hn ω₁ ω₂ k‖ ^ 2 = -2 * (ω₁ * star ω₂).re) := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set W : ℍ[ℝ] := 1 - ω₁ - ω₂ * star ω₃
  have hle : ‖W‖ ^ 2 ≤ 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) := by
    by_cases hn2 : n = 2
    · exact (by simpa [hn2] using hcs : ‖W‖ ^ 2 = _).le
    · simpa [hn2] using hcs
  have hβ : ∑ k, ‖midBeta₂ hn ω₁ ω₂ k‖ ^ 2 = -2 * (ω₁ * star ω₂).re := by
    rw [midBeta₂, sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by linarith)
  by_cases hb0 : (ω₁ * star ω₂).re = 0
  · have hW0 : W = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg W])
    have hβ0 : midBeta₂ hn ω₁ ω₂ = 0 := by unfold midBeta₂; rw [hb0]; simp
    refine ⟨by simp [hβ0, hW0], ?_, hβ⟩
    simp only [midAlpha₂, hb0, ↓reduceIte]
    rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by linarith)
  · have hb_pos : 0 < -2 * (ω₁ * star ω₂).re := by linarith [lt_of_le_of_ne hre₁₂ hb0]
    set b := Real.sqrt (-2 * (ω₁ * star ω₂).re)
    have hb_sq : b ^ 2 = -2 * (ω₁ * star ω₂).re := Real.sq_sqrt hb_pos.le
    by_cases hn2 : n = 2
    · have hEq : ‖W‖ ^ 2 = 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re) := by simpa [hn2] using hcs
      refine ⟨?_, ?_, hβ⟩
      · rw [dotProduct, Finset.sum_eq_single i₀]
        · dsimp only [i₀]
          simp only [Pi.star_apply, midBeta₂, midAlpha₂, hb0, ↓reduceIte, hn2, ↓reduceDIte,
            Pi.single_eq_same, Quaternion.star_coe, Quaternion.coe_mul_eq_smul, smul_smul]
          rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hb_pos).ne', one_smul]
        · intro k _ hk; dsimp only [i₀] at hk
          simp only [Pi.star_apply, midBeta₂, Pi.single_eq_of_ne hk, star_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · simp only [midAlpha₂, hb0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [sum_norm_sq_single, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hb_sq, hEq]
        field_simp [hb_pos.ne']; ring
    · let i₁ : Fin (n - 1) := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
      refine ⟨?_, ?_, hβ⟩
      · rw [dotProduct, Finset.sum_eq_single i₀]
        · dsimp only [i₀, i₁] at h01 ⊢
          simp only [Pi.star_apply, midBeta₂, midAlpha₂, hb0, ↓reduceIte, hn2, ↓reduceDIte,
            Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero,
            Quaternion.star_coe, Quaternion.coe_mul_eq_smul, smul_smul]
          rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hb_pos).ne', one_smul]
        · intro k _ hk; dsimp only [i₀] at hk
          simp only [Pi.star_apply, midBeta₂, Pi.single_eq_of_ne hk, star_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · simp only [midAlpha₂, hb0, ↓reduceIte, hn2, ↓reduceDIte]
        rw [sum_norm_sq_add_single h01, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by linarith),
          inv_pow, hb_sq]
        field_simp [hb_pos.ne']; ring

private lemma pairwise_mkBoundary_semiPolar {n : ℕ} {ω₁ ω₂ ω₃ : ℍ[ℝ]}
    (hnorm₃ : ‖ω₃‖ = 1) (hne₁ : ω₁ ≠ 0) (hne₂ : ω₂ ≠ 0)
    {v : HQuad[n]} (hNull : ∀ i, IsNull (v i))
    (hvG : gramMatrix v = semiModelGramMatrix ω₁ ω₂ ω₃) :
    Pairwise fun i j ↦ mkBoundary (v i) (hNull i) ≠ mkBoundary (v j) (hNull j) := by
  have hpLift : ∀ i, IsLift (cB (mkBoundary (v i) (hNull i))) (v i) :=
    fun i ↦ isLift_iff.mpr ⟨(hNull i).ne_zero, by simp⟩
  have hω₃_ne : ω₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm₃]; exact one_ne_zero)
  intro i j hij heq
  obtain ⟨c, _, hc⟩ := (hpLift i).eq_vecScale (congrArg cB heq ▸ hpLift j)
  have h0 : hF (v i) (v j) = 0 := by
    rw [hc, hermForm_vecScale_right, hermForm_self_eq_coe, (hNull i).hermQuad_eq_zero,
      Quaternion.coe_zero, mul_zero]
  have h1 : semiModelGramMatrix ω₁ ω₂ ω₃ i j ≠ 0 := by
    revert i j hij
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hij
    all_goals first | exact absurd rfl hij | simp [hω₃_ne, hne₁, hne₂]
  exact h1 ((by simpa only [gramMatrix_apply] using congrFun (congrFun hvG i) j) ▸ h0)

/-- Explicit algebraic characterization of `semiModuliSet n` for `2 ≤ n`. -/
theorem mem_semiModuliSet_iff {n : ℕ} (hn : 2 ≤ n) (ω₁ ω₂ ω₃ : ℍ[ℝ]) :
    (ω₁, ω₂, ω₃) ∈ semiModuliSet n ↔
      ‖ω₃‖ = 1 ∧ ω₃.re ≤ 0 ∧ (ω₁ * star ω₂).re ≤ 0 ∧ ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧
        (if n = 2 then ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 = 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)
         else ‖1 - ω₁ - ω₂ * star ω₃‖ ^ 2 ≤ 4 * (-ω₃.re) * (-(ω₁ * star ω₂).re)) := by
  have hn₁ : 1 ≤ n := by omega
  constructor
  · rintro ⟨p, hp, pVec, hpLift, hEq⟩
    have hω₁ : semiOmega₁ pVec = ω₁ := congrArg Prod.fst hEq
    have hω₂ : semiOmega₂ pVec = ω₂ := congrArg (Prod.fst ∘ Prod.snd) hEq
    have hω₃ : semiOmega₃ pVec = ω₃ := congrArg (Prod.snd ∘ Prod.snd) hEq
    subst hω₁; subst hω₂; subst hω₃
    obtain ⟨_, hmLift, hmG⟩ := gramMatrix_semiNormLift hn₁ hp hpLift
    let m := semiNormLift pVec
    have hm_entry : ∀ i j, hF (m i) (m j) =
        semiModelGramMatrix (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec) i j :=
      fun i j ↦ by simpa only [gramMatrix_apply] using congrFun (congrFun hmG i) j
    have hnorm₃ : ‖semiOmega₃ pVec‖ = 1 := norm_semiOmega₃ hn₁ hp hpLift
    have hre₃ : (semiOmega₃ pVec).re ≤ 0 := by
      rw [semiOmega₃_def, QuaternionAlgebra.re_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
        (re_hermTriple_nonpos hn₁ (hpLift 0) (hpLift 1) (hpLift 2))
    have hne₁ : semiOmega₁ pVec ≠ 0 := by
      rw [← semiModelGramMatrix_zero_three (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec),
        ← hm_entry 0 3]
      exact hermForm_ne_zero_of_ne hn₁
        (fun h ↦ hp (by decide : (0 : Fin 4) ≠ 3) (coeBoundary_injective n h))
        (hmLift 0) (hmLift 3)
    have hne₂ : semiOmega₂ pVec ≠ 0 := by
      rw [← semiModelGramMatrix_one_three (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec),
        ← hm_entry 1 3]
      exact hermForm_ne_zero_of_ne hn₁
        (fun h ↦ hp (by decide : (1 : Fin 4) ≠ 3) (coeBoundary_injective n h))
        (hmLift 1) (hmLift 3)
    have hre₁₂ : (semiOmega₁ pVec * star (semiOmega₂ pVec)).re ≤ 0 := by
      have hT : hermTriple (m 0) (m 1) (m 3) = star (semiOmega₂ pVec) * semiOmega₁ pVec := by
        rw [hermTriple_def, hm_entry 1 0, hm_entry 3 1, hm_entry 0 3]; simp
      rw [q_re_mul_comm, ← hT]
      exact re_hermTriple_nonpos hn₁ (hmLift 0) (hmLift 1) (hmLift 3)
    have hm01 : hF (m 0) (m 1) = 1 := by simpa using hm_entry 0 1
    obtain ⟨g, hg0, hg1⟩ := exists_sp_mulVec_align_zero_one hn₁
      (hmLift 0).isNull_of_boundary (hmLift 1).isNull_of_boundary (by rw [hm01]; exact one_ne_zero)
    rw [hm01, star_one] at hg1
    let v : HQuad[n] := fun i ↦ g.val *ᵥ m i
    have hvG : gramMatrix v =
        semiModelGramMatrix (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec) := by
      simpa [v, gramMatrix_mulVec] using hmG
    have hvE : ∀ i j, hF (v i) (v j) =
        semiModelGramMatrix (semiOmega₁ pVec) (semiOmega₂ pVec) (semiOmega₃ pVec) i j :=
      fun i j ↦ by simpa only [gramMatrix_apply] using congrFun (congrFun hvG i) j
    have hv2_0 : v 2 0 = star (semiOmega₃ pVec) := by
      have h := hvE 2 0
      change hF (v 2) (g.val *ᵥ semiNormLift pVec 0) = _ at h
      rwa [hg0, hermForm_originLift_right_eq hn₁, semiModelGramMatrix_two_zero] at h
    have hv2_l : v 2 (Fin.last n) = 1 := by
      have h := hvE 2 1
      change hF (v 2) (g.val *ᵥ semiNormLift pVec 1) = _ at h
      rw [hg1, hermForm_vecScale_right, hermForm_inftyLift_right_eq hn₁] at h
      simpa using h
    have hv3_0 : v 3 0 = star (semiOmega₁ pVec) := by
      have h := hvE 3 0
      change hF (v 3) (g.val *ᵥ semiNormLift pVec 0) = _ at h
      rwa [hg0, hermForm_originLift_right_eq hn₁, semiModelGramMatrix_three_zero] at h
    have hv3_l : v 3 (Fin.last n) = star (semiOmega₂ pVec) := by
      have h := hvE 3 1
      change hF (v 3) (g.val *ᵥ semiNormLift pVec 1) = _ at h
      rw [hg1, hermForm_vecScale_right, hermForm_inftyLift_right_eq hn₁] at h
      simpa using h
    let α : Fin (n - 1) → ℍ[ℝ] := fun k ↦ v 2 (midIdx k)
    let β : Fin (n - 1) → ℍ[ℝ] := fun k ↦ v 3 (midIdx k)
    have hα_sum : ∑ k, ‖α k‖ ^ 2 = 2 * -(semiOmega₃ pVec).re := by
      have hq := ((hmLift 2).isNull_of_boundary.mulVec g).hermQuad_eq_zero
      change hermQuad (v 2) = 0 at hq
      rw [hermQuad_eq_fin hn₁, hv2_0, hv2_l, star_star, mul_one] at hq
      dsimp only [α]; linarith
    have hβ_sum : ∑ k, ‖β k‖ ^ 2 = 2 * -(semiOmega₁ pVec * star (semiOmega₂ pVec)).re := by
      have hq := ((hmLift 3).isNull_of_boundary.mulVec g).hermQuad_eq_zero
      change hermQuad (v 3) = 0 at hq
      rw [hermQuad_eq_fin hn₁, hv3_0, hv3_l, star_star] at hq
      dsimp only [β]; linarith
    have hαβ : star β ⬝ᵥ α = 1 - semiOmega₁ pVec - semiOmega₂ pVec * star (semiOmega₃ pVec) := by
      have h := hvE 2 3
      rw [hermForm_eq_fin hn₁, hv3_0, hv2_l, hv3_l, hv2_0, star_star, star_star, mul_one,
        semiModelGramMatrix_two_three] at h
      change semiOmega₁ pVec + star β ⬝ᵥ α + semiOmega₂ pVec * star (semiOmega₃ pVec) = 1 at h
      calc star β ⬝ᵥ α
          = (semiOmega₁ pVec + star β ⬝ᵥ α + semiOmega₂ pVec * star (semiOmega₃ pVec)) -
              semiOmega₁ pVec - semiOmega₂ pVec * star (semiOmega₃ pVec) := by abel
        _ = 1 - semiOmega₁ pVec - semiOmega₂ pVec * star (semiOmega₃ pVec) := by rw [h]
    refine ⟨hnorm₃, hre₃, hre₁₂, hne₁, hne₂, ?_⟩
    rw [← hαβ]
    split_ifs with hn2
    · subst hn2
      let i₀ : Fin (2 - 1) := ⟨0, by decide⟩
      have huniv : (Finset.univ : Finset (Fin (2 - 1))) = {i₀} := rfl
      have hcs1 : ‖star β ⬝ᵥ α‖ ^ 2 = (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) := by
        simp only [dotProduct, huniv, Finset.sum_singleton, Pi.star_apply, norm_mul,
          _root_.norm_star]
        ring
      rw [hcs1, hα_sum, hβ_sum]; ring
    · calc ‖star β ⬝ᵥ α‖ ^ 2
          ≤ (∑ k, ‖α k‖ ^ 2) * (∑ k, ‖β k‖ ^ 2) := norm_sq_star_dotProduct_le α β
        _ = 4 * -(semiOmega₃ pVec).re * -(semiOmega₁ pVec * star (semiOmega₂ pVec)).re := by
            rw [hα_sum, hβ_sum]; ring
  · rintro ⟨hnorm₃, hre₃, hre₁₂, hne₁, hne₂, hcs⟩
    obtain ⟨hαβ, hα, hβ⟩ := midAlphaBeta₁_spec hn hre₃ hre₁₂ hcs
    obtain ⟨hNull, hvG⟩ := semiPolarQuadruple_spec hn₁ hne₁ hαβ hα hβ
    let v := semiPolarQuadruple ω₁ ω₂ ω₃ (midAlpha₁ hn ω₃) (midBeta₁ hn ω₁ ω₂ ω₃)
    exact ⟨fun i ↦ mkBoundary (v i) (hNull i),
      pairwise_mkBoundary_semiPolar hnorm₃ hne₁ hne₂ hNull hvG, v,
      fun i ↦ isLift_iff.mpr ⟨(hNull i).ne_zero, by simp⟩,
      semiOmegaTriple_eq_of_gramMatrix_eq hnorm₃ hvG⟩

local notation "PQuad[" m "]" => { p : Fin 4 → Boundary m // Pairwise fun i j ↦ p i ≠ p j }

private noncomputable def stdSemiOmega {n : ℕ} (hn : 1 ≤ n) (q : PQuad[n]) : semiModuliSet n :=
  ⟨semiOmegaTriple (fun i ↦ stdLift hn (cB (q.1 i))),
    ⟨q.1, q.2, fun i ↦ stdLift hn (cB (q.1 i)), fun i ↦ isLift_stdLift hn (cB (q.1 i)), rfl⟩⟩

private noncomputable def semiModuliFwd {n : ℕ} (hn : 1 ≤ n) :
    MulAction.orbitRel.Quotient (PSp n) PQuad[n] →
      MulAction.orbitRel.Quotient (unitary ℍ[ℝ]) (semiModuliSet n) :=
  Quotient.lift
    (fun q ↦ (⟦stdSemiOmega hn q⟧ :
      MulAction.orbitRel.Quotient (unitary ℍ[ℝ]) (semiModuliSet n)))
    fun q₁ q₂ hrel ↦ by
      change MulAction.orbitRel (PSp n) PQuad[n] q₁ q₂ at hrel
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      obtain ⟨f, hf⟩ := hrel
      have hEq : ∀ i, f • q₂.1 i = q₁.1 i :=
        fun i ↦ congrFun (congrArg Subtype.val hf) i
      exact Quotient.sound ((orbitRel_semiModuliSet_iff _ _).mpr
        ((quadruple_congruent_psp_iff_isSemiOmegaEquiv hn q₂.2 q₁.2
          (fun i ↦ isLift_stdLift hn (cB (q₂.1 i)))
          (fun i ↦ isLift_stdLift hn (cB (q₁.1 i)))).mp ⟨f, hEq⟩))

private lemma semiModuliFwd_bijective {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (semiModuliFwd hn) := by
  constructor
  · intro x₁ x₂ h
    induction x₁ using Quotient.inductionOn with | h q₁ =>
    induction x₂ using Quotient.inductionOn with | h q₂ =>
    refine Quotient.sound ?_
    change MulAction.orbitRel (PSp n) PQuad[n] q₁ q₂
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hrel := (orbitRel_semiModuliSet_iff _ _).mp (Quotient.exact h)
    obtain ⟨f, hf⟩ := (quadruple_congruent_psp_iff_isSemiOmegaEquiv hn q₂.2 q₁.2
      (fun i ↦ isLift_stdLift hn (cB (q₂.1 i)))
      (fun i ↦ isLift_stdLift hn (cB (q₁.1 i)))).mpr hrel
    exact ⟨f, Subtype.ext (funext hf)⟩
  · intro y
    induction y using Quotient.inductionOn with | h ω =>
    obtain ⟨p, hp, pVec, hpLift, hEq⟩ := ω.2
    let q : PQuad[n] := ⟨p, hp⟩
    refine ⟨⟦q⟧, Quotient.sound ((orbitRel_semiModuliSet_iff ω (stdSemiOmega hn q)).mpr ?_)⟩
    change IsSemiOmegaEquiv ω.1 (semiOmegaTriple (fun i ↦ stdLift hn (cB (p i))))
    rw [← hEq]
    exact (quadruple_congruent_psp_iff_isSemiOmegaEquiv hn hp hp hpLift
      (fun i ↦ isLift_stdLift hn (cB (p i)))).mp ⟨1, fun i ↦ one_smul _ _⟩

private lemma continuousAt_quat_inv {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]} {x : X}
    (hf : ContinuousAt f x) (hne : f x ≠ 0) : ContinuousAt (fun y ↦ (f y)⁻¹) x := by
  have h : (fun y ↦ (f y)⁻¹) = fun y ↦ (‖f y‖ ^ 2)⁻¹ • star (f y) :=
    funext fun y ↦ q_inv_eq_smul_star (f y)
  rw [h]
  exact ((hf.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul hf.star

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι)
    {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_hermForm {n : ℕ} :
    Continuous (fun p : HVec[n] × HVec[n] ↦ hF p.1 p.2) := by
  have h : (fun p : HVec[n] × HVec[n] ↦ hF p.1 p.2) =
      fun p ↦ ∑ i : Fin (n + 1), star (p.2 i) * ∑ j : Fin (n + 1), siegelJ n i j * p.1 j :=
    funext fun p ↦ by simp only [hermForm_def, dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [h]
  refine continuous_finset_sum' _ fun i _ ↦ Continuous.mul ?_ ?_
  · exact ((continuous_apply i).comp continuous_snd).star
  · exact continuous_finset_sum' _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)

private lemma continuousAt_semiOmegaTriple {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {f : X → HQuad[n]} {x : X} (hf : ContinuousAt f x) {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) (hLift : ∀ i, IsLift (cB (p i)) (f x i)) :
    ContinuousAt (fun y ↦ semiOmegaTriple (f y)) x := by
  have hcF : ∀ i j : Fin 4, ContinuousAt (fun y ↦ hF (f y i) (f y j)) x := fun i j ↦
    continuous_hermForm.continuousAt.comp
      (((continuous_apply i).continuousAt.comp hf).prodMk
        ((continuous_apply j).continuousAt.comp hf))
  have hne : ∀ i j : Fin 4, i ≠ j → hF (f x i) (f x j) ≠ 0 := fun i j hij ↦
    hermForm_ne_zero_of_ne hn (fun h ↦ hp hij (coeBoundary_injective n h)) (hLift i) (hLift j)
  have hcT : ContinuousAt (fun y ↦ hermTriple (f y 0) (f y 1) (f y 2)) x := by
    have h : (fun y ↦ hermTriple (f y 0) (f y 1) (f y 2)) =
        fun y ↦ hF (f y 1) (f y 0) * hF (f y 2) (f y 1) * hF (f y 0) (f y 2) :=
      funext fun _ ↦ hermTriple_def _ _ _
    rw [h]; exact ((hcF 1 0).mul (hcF 2 1)).mul (hcF 0 2)
  have hT_ne : hermTriple (f x 0) (f x 1) (f x 2) ≠ 0 :=
    hermTriple_ne_zero hn
      (fun h ↦ hp (by decide : (0 : Fin 4) ≠ 1) (coeBoundary_injective n h))
      (fun h ↦ hp (by decide : (1 : Fin 4) ≠ 2) (coeBoundary_injective n h))
      (fun h ↦ hp (by decide : (0 : Fin 4) ≠ 2) (coeBoundary_injective n h))
      (hLift 0) (hLift 1) (hLift 2)
  have hcω₃ : ContinuousAt (fun y ↦ semiOmega₃ (f y)) x := by
    have h : (fun y ↦ semiOmega₃ (f y)) =
        fun y ↦ ‖hermTriple (f y 0) (f y 1) (f y 2)‖⁻¹ • hermTriple (f y 0) (f y 1) (f y 2) :=
      funext fun _ ↦ semiOmega₃_def _
    rw [h]; exact (hcT.norm.inv₀ (norm_ne_zero_iff.mpr hT_ne)).smul hcT
  have hcCR₂ : ContinuousAt (fun y ↦ liftCrossRatio₂ (f y 0) (f y 1) (f y 2) (f y 3)) x := by
    have h : (fun y ↦ liftCrossRatio₂ (f y 0) (f y 1) (f y 2) (f y 3)) =
        fun y ↦ hF (f y 2) (f y 1) * (hF (f y 2) (f y 3))⁻¹ *
          hF (f y 0) (f y 3) * (hF (f y 0) (f y 1))⁻¹ :=
      funext fun _ ↦ by rw [liftCrossRatio₂_def, liftCrossRatio_def]
    rw [h]
    exact (((hcF 2 1).mul (continuousAt_quat_inv (hcF 2 3) (hne 2 3 (by decide)))).mul
      (hcF 0 3)).mul (continuousAt_quat_inv (hcF 0 1) (hne 0 1 (by decide)))
  have hcCR₃ : ContinuousAt (fun y ↦ liftCrossRatio₃ (f y 0) (f y 1) (f y 2) (f y 3)) x := by
    have h : (fun y ↦ liftCrossRatio₃ (f y 0) (f y 1) (f y 2) (f y 3)) =
        fun y ↦ hF (f y 2) (f y 0) * (hF (f y 2) (f y 3))⁻¹ *
          hF (f y 1) (f y 3) * (hF (f y 1) (f y 0))⁻¹ :=
      funext fun _ ↦ by rw [liftCrossRatio₃_def, liftCrossRatio_def]
    rw [h]
    exact (((hcF 2 0).mul (continuousAt_quat_inv (hcF 2 3) (hne 2 3 (by decide)))).mul
      (hcF 1 3)).mul (continuousAt_quat_inv (hcF 1 0) (hne 1 0 (by decide)))
  have hcω₁ : ContinuousAt (fun y ↦ semiOmega₁ (f y)) x := by
    have h : (fun y ↦ semiOmega₁ (f y)) = fun y ↦ (‖hF (f y 0) (f y 1)‖ ^ 2)⁻¹ •
        (hF (f y 1) (f y 0) * liftCrossRatio₂ (f y 0) (f y 1) (f y 2) (f y 3) *
          hF (f y 0) (f y 1)) := funext fun _ ↦ semiOmega₁_def _
    rw [h]
    exact (((hcF 0 1).norm.pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne 0 1 (by decide))))).smul
      (((hcF 1 0).mul hcCR₂).mul (hcF 0 1))
  have hcω₂ : ContinuousAt (fun y ↦ semiOmega₂ (f y)) x := by
    have h : (fun y ↦ semiOmega₂ (f y)) =
        fun y ↦ semiOmega₃ (f y) * liftCrossRatio₃ (f y 0) (f y 1) (f y 2) (f y 3) :=
      funext fun _ ↦ semiOmega₂_def _
    rw [h]; exact hcω₃.mul hcCR₃
  exact hcω₁.prodMk (hcω₂.prodMk hcω₃)

private lemma continuous_semiModuliFwd {n : ℕ} (hn : 1 ≤ n) :
    Continuous (semiModuliFwd hn) := by
  refine Continuous.quotient_lift (continuous_iff_continuousAt.mpr fun q₀ ↦ ?_) _
  classical
  let k : Fin 4 → Fin (n + 1) := fun i ↦
    Classical.choose (TauCeti.QuaternionicProjectiveSpace.exists_mem_affineOpen (q₀.1 i).val)
  have hk : ∀ i, (q₀.1 i).val ∈ TauCeti.QuaternionicProjectiveSpace.affineOpen (k i) := fun i ↦
    Classical.choose_spec (TauCeti.QuaternionicProjectiveSpace.exists_mem_affineOpen (q₀.1 i).val)
  have hc_val : ∀ i : Fin 4,
      Continuous (fun q : PQuad[n] ↦ (q.1 i).val) := fun i ↦
    (continuous_induced_dom (t := inferInstance)).comp
      ((continuous_apply i).comp continuous_subtype_val)
  let U : Set PQuad[n] :=
    {q | ∀ i : Fin 4, (q.1 i).val ∈ TauCeti.QuaternionicProjectiveSpace.affineOpen (k i)}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin 4,
        (fun q : PQuad[n] ↦ (q.1 i).val) ⁻¹'
          TauCeti.QuaternionicProjectiveSpace.affineOpen (k i) := by
      ext q; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      (TauCeti.QuaternionicProjectiveSpace.isOpen_affineOpen (k i)).preimage (hc_val i)
  let chartLift : PQuad[n] → HQuad[n] := fun q i j ↦
    TauCeti.QuaternionicProjectiveSpace.ratio (k i) j (q.1 i).val
  have hChartLift : ∀ q ∈ U, ∀ i, IsLift (cB (q.1 i)) (chartLift q i) := fun q hq i ↦ by
    let z := stdLift hn (cB (q.1 i))
    have hz : IsLift (cB (q.1 i)) z := isLift_stdLift hn (cB (q.1 i))
    have hproj : project z hz.ne_zero = (q.1 i).val := by
      simpa only [val_coeBoundary] using hz.project_eq
    have hrat : ∀ j, chartLift q i j = z j * (z (k i))⁻¹ := fun j ↦ by
      change TauCeti.QuaternionicProjectiveSpace.ratio (k i) j (q.1 i).val = _
      rw [← hproj, ratio_project]
    have hkk : chartLift q i (k i) ≠ 0 :=
      (TauCeti.QuaternionicProjectiveSpace.mem_affineOpen_iff (k i) (q.1 i).val).mp (hq i)
    have hinv_ne : (z (k i))⁻¹ ≠ 0 := fun h0 ↦ hkk (by rw [hrat (k i), h0, mul_zero])
    have hvsc : chartLift q i = vSc z (z (k i))⁻¹ :=
      funext fun j ↦ by rw [vecScale_apply, hrat j]
    rw [hvsc]; exact hz.vecScale hinv_ne
  have hc_chart : ContinuousAt chartLift q₀ := by
    rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
    exact ContinuousAt.comp (f := fun q : PQuad[n] ↦ (q.1 i).val)
      ((TauCeti.QuaternionicProjectiveSpace.continuousOn_ratio (k i) j).continuousAt
        ((TauCeti.QuaternionicProjectiveSpace.isOpen_affineOpen (k i)).mem_nhds (hk i)))
      (hc_val i).continuousAt
  let chartMod : PQuad[n] → semiModuliSet n := fun q ↦
    if hq : q ∈ U then
      ⟨semiOmegaTriple (chartLift q), ⟨q.1, q.2, chartLift q, hChartLift q hq, rfl⟩⟩
    else stdSemiOmega hn q
  have hc_mod : ContinuousAt chartMod q₀ := by
    rw [(Topology.IsInducing.mk
      (f := (Subtype.val : semiModuliSet n → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ])) rfl).continuousAt_iff]
    refine (continuousAt_semiOmegaTriple hn hc_chart q₀.2 (hChartLift q₀ hk)).congr ?_
    filter_upwards [hU_open.mem_nhds hk] with q hq
    simp only [Function.comp_apply, chartMod, hq, ↓reduceDIte]
  have hquot_eq : (fun q : PQuad[n] ↦
      (⟦stdSemiOmega hn q⟧ : MulAction.orbitRel.Quotient (unitary ℍ[ℝ]) (semiModuliSet n))) =
      fun q ↦ ⟦chartMod q⟧ := funext fun q ↦ by
    by_cases hq : q ∈ U
    · simp only [chartMod, hq, ↓reduceDIte]
      exact Quotient.sound ((orbitRel_semiModuliSet_iff _ _).mpr
        ((quadruple_congruent_psp_iff_isSemiOmegaEquiv hn q.2 q.2
          (hChartLift q hq) (fun i ↦ isLift_stdLift hn (cB (q.1 i)))).mp
          ⟨1, fun i ↦ one_smul _ _⟩))
    · simp only [chartMod, hq, ↓reduceDIte]
  rw [hquot_eq]
  exact continuous_quotient_mk'.continuousAt.comp hc_mod

private lemma continuousAt_polarInv_of_mid {n : ℕ} (hn : 2 ≤ n)
    (e : MulAction.orbitRel.Quotient (PSp n) PQuad[n] ≃
      MulAction.orbitRel.Quotient (unitary ℍ[ℝ]) (semiModuliSet n))
    (he : ∀ x, e x = semiModuliFwd (by omega) x)
    {α β : semiModuliSet n → Fin (n - 1) → ℍ[ℝ]}
    (hspec : ∀ ω : semiModuliSet n,
      star (β ω) ⬝ᵥ α ω = 1 - ω.1.1 - ω.1.2.1 * star ω.1.2.2 ∧
        (∑ k, ‖α ω k‖ ^ 2 = -2 * ω.1.2.2.re) ∧
        (∑ k, ‖β ω k‖ ^ 2 = -2 * (ω.1.1 * star ω.1.2.1).re))
    {ω₀ : semiModuliSet n} (hα : ContinuousAt α ω₀) (hβ : ContinuousAt β ω₀) :
    ContinuousAt (fun ω : semiModuliSet n ↦ e.symm ⟦ω⟧) ω₀ := by
  have hn₁ : 1 ≤ n := by omega
  let v : semiModuliSet n → HQuad[n] := fun ω ↦
    semiPolarQuadruple ω.1.1 ω.1.2.1 ω.1.2.2 (α ω) (β ω)
  have hmem : ∀ ω : semiModuliSet n, ‖ω.1.2.2‖ = 1 ∧ ω.1.1 ≠ 0 ∧ ω.1.2.1 ≠ 0 := fun ω ↦ by
    obtain ⟨h1, _, _, h4, h5, _⟩ := (mem_semiModuliSet_iff hn ω.1.1 ω.1.2.1 ω.1.2.2).mp ω.2
    exact ⟨h1, h4, h5⟩
  have hv_spec : ∀ ω : semiModuliSet n,
      (∀ i, IsNull (v ω i)) ∧
        gramMatrix (v ω) = semiModelGramMatrix ω.1.1 ω.1.2.1 ω.1.2.2 := fun ω ↦
    semiPolarQuadruple_spec hn₁ (hmem ω).2.1 (hspec ω).1 (hspec ω).2.1 (hspec ω).2.2
  let pMap : semiModuliSet n → PQuad[n] := fun ω ↦
    ⟨fun i ↦ mkBoundary (v ω i) ((hv_spec ω).1 i),
      pairwise_mkBoundary_semiPolar (hmem ω).1 (hmem ω).2.1 (hmem ω).2.2
        (hv_spec ω).1 (hv_spec ω).2⟩
  have hEq : (fun ω : semiModuliSet n ↦ e.symm ⟦ω⟧) = fun ω ↦ ⟦pMap ω⟧ := funext fun ω ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he]
    refine (Quotient.sound ((orbitRel_semiModuliSet_iff ω (stdSemiOmega hn₁ (pMap ω))).mpr ?_)).symm
    have hLift : ∀ i, IsLift (cB ((pMap ω).1 i)) (v ω i) :=
      fun i ↦ isLift_iff.mpr ⟨((hv_spec ω).1 i).ne_zero, by simp [pMap]⟩
    have hOm : semiOmegaTriple (v ω) = ω.1 :=
      semiOmegaTriple_eq_of_gramMatrix_eq (hmem ω).1 (hv_spec ω).2
    change IsSemiOmegaEquiv ω.1 (semiOmegaTriple (fun i ↦ stdLift hn₁ (cB ((pMap ω).1 i))))
    rw [← hOm]
    exact (quadruple_congruent_psp_iff_isSemiOmegaEquiv hn₁ (pMap ω).2 (pMap ω).2 hLift
      (fun i ↦ isLift_stdLift hn₁ (cB ((pMap ω).1 i)))).mp ⟨1, fun i ↦ one_smul _ _⟩
  have hc_mkFin : ∀ {a c : semiModuliSet n → ℍ[ℝ]} {m : semiModuliSet n → Fin (n - 1) → ℍ[ℝ]},
      ContinuousAt a ω₀ → ContinuousAt m ω₀ → ContinuousAt c ω₀ →
      ContinuousAt (fun ω ↦ mkFinVec (a ω) (m ω) (c ω)) ω₀ := by
    intro a c m ha hm hc
    rw [continuousAt_pi]; intro j
    by_cases hj0 : j = 0
    · subst hj0; simpa [mkFinVec_zero] using ha
    by_cases hjl : j = Fin.last n
    · subst hjl; simpa [mkFinVec_last hn₁] using hc
    have hj_lt : 0 < j.1 ∧ j.1 < n := by
      have h0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hl' : j.1 ≠ n := fun h ↦ hjl (Fin.ext (by simp [h]))
      omega
    have hfun : (fun ω ↦ mkFinVec (a ω) (m ω) (c ω) j) = fun ω ↦ m ω ⟨j.1 - 1, by omega⟩ :=
      funext fun ω ↦ by simp [mkFinVec, hj0, hjl, hj_lt]
    rw [hfun]; exact (continuous_apply _).continuousAt.comp hm
  have hc_ω₁ : ContinuousAt (fun ω : semiModuliSet n ↦ ω.1.1) ω₀ :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hc_ω₂ : ContinuousAt (fun ω : semiModuliSet n ↦ ω.1.2.1) ω₀ :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  have hc_ω₃ : ContinuousAt (fun ω : semiModuliSet n ↦ ω.1.2.2) ω₀ :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  have hc_v : ∀ i : Fin 4, ContinuousAt (fun ω ↦ v ω i) ω₀ :=
    fin4_cases continuousAt_const continuousAt_const
      (hc_mkFin hc_ω₃.star hα continuousAt_const)
      (hc_mkFin hc_ω₁.star hβ hc_ω₂.star)
  have hc_pMap : ContinuousAt pMap ω₀ := by
    rw [(Topology.IsInducing.mk
      (f := (Subtype.val : { p : Fin 4 → Boundary n // Pairwise fun i j ↦ p i ≠ p j } →
        Fin 4 → Boundary n)) rfl).continuousAt_iff, continuousAt_pi]
    intro i
    rw [(Topology.IsInducing.mk (f := @Boundary.val n) rfl).continuousAt_iff]
    have hproj_eq : Boundary.val ∘ (fun ω : semiModuliSet n ↦ (Subtype.val ∘ pMap) ω i) =
        (fun z : {z : HVec[n] // z ≠ 0} ↦ project z.1 z.2) ∘
          fun ω ↦ ⟨v ω i, ((hv_spec ω).1 i).ne_zero⟩ :=
      funext fun ω ↦ val_mkBoundary _ _
    rw [hproj_eq]
    have hsub : ContinuousAt (fun ω : semiModuliSet n ↦
        (⟨v ω i, ((hv_spec ω).1 i).ne_zero⟩ : {z : HVec[n] // z ≠ 0})) ω₀ := by
      rw [(Topology.IsInducing.mk
        (f := (Subtype.val : {z : HVec[n] // z ≠ 0} → HVec[n])) rfl).continuousAt_iff]
      exact hc_v i
    exact (continuous_project n).continuousAt.comp hsub
  rw [hEq]
  exact continuous_quotient_mk'.continuousAt.comp hc_pMap

/-- **Semi-normalized moduli space homeomorphism**: for `2 ≤ n`, the `PSp n`-congruence moduli
space of pairwise distinct boundary quadruples in `Boundary n` is homeomorphic to the
`unitary ℍ[ℝ]`-conjugation quotient of `semiModuliSet n`. -/
noncomputable def semiModuliQuotientHomeomorph {n : ℕ} (hn : 2 ≤ n) :
    MulAction.orbitRel.Quotient (PSp n)
      { p : Fin 4 → Boundary n // Pairwise fun i j ↦ p i ≠ p j } ≃ₜ
    MulAction.orbitRel.Quotient (unitary ℍ[ℝ]) (semiModuliSet n) := by
  have hn₁ : 1 ≤ n := by omega
  let e := Equiv.ofBijective (semiModuliFwd hn₁) (semiModuliFwd_bijective hn₁)
  refine
    { toEquiv := e
      continuous_toFun := continuous_semiModuliFwd hn₁
      continuous_invFun := ?_ }
  have hsymm_eq : ⇑e.symm =
      Quotient.lift (fun ω : semiModuliSet n ↦ e.symm ⟦ω⟧)
        (fun a b hab ↦ by rw [Quotient.sound hab]) :=
    funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  change Continuous ⇑e.symm
  rw [hsymm_eq]
  refine Continuous.quotient_lift (continuous_iff_continuousAt.mpr fun ω₀ ↦ ?_) _
  have hc_ω₁ : Continuous (fun ω : semiModuliSet n ↦ ω.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hc_ω₂ : Continuous (fun ω : semiModuliSet n ↦ ω.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hc_ω₃ : Continuous (fun ω : semiModuliSet n ↦ ω.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hc_re : Continuous (QuaternionAlgebra.re : ℍ[ℝ] → ℝ) :=
    (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)).continuous_of_finiteDimensional
  have hc_re₃ : Continuous (fun ω : semiModuliSet n ↦ ω.1.2.2.re) := hc_re.comp hc_ω₃
  have hc_re₁₂ : Continuous (fun ω : semiModuliSet n ↦ (ω.1.1 * star ω.1.2.1).re) :=
    hc_re.comp (hc_ω₁.mul hc_ω₂.star)
  have hc_a : Continuous (fun ω : semiModuliSet n ↦ Real.sqrt (-2 * ω.1.2.2.re)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hc_re₃)
  have hc_b : Continuous (fun ω : semiModuliSet n ↦ Real.sqrt (-2 * (ω.1.1 * star ω.1.2.1).re)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hc_re₁₂)
  have hc_W : Continuous (fun ω : semiModuliSet n ↦ 1 - ω.1.1 - ω.1.2.1 * star ω.1.2.2) :=
    (continuous_const.sub hc_ω₁).sub (hc_ω₂.mul hc_ω₃.star)
  have hc_R : Continuous (fun ω : semiModuliSet n ↦
      4 * (-ω.1.2.2.re) * (-(ω.1.1 * star ω.1.2.1).re) -
        ‖1 - ω.1.1 - ω.1.2.1 * star ω.1.2.2‖ ^ 2) :=
    ((continuous_const.mul hc_re₃.neg).mul hc_re₁₂.neg).sub (hc_W.norm.pow 2)
  have hc_coe : Continuous (fun r : ℝ ↦ (r : ℍ[ℝ])) :=
    (Algebra.linearMap ℝ ℍ[ℝ]).continuous_of_finiteDimensional
  have hc_single : ∀ k : Fin (n - 1),
      Continuous (fun x : ℍ[ℝ] ↦ (Pi.single k x : Fin (n - 1) → ℍ[ℝ])) :=
    fun k ↦ continuous_pi fun j ↦ by
      by_cases h : j = k
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne h]; exact continuous_const
  have hspec₁ : ∀ ω : semiModuliSet n,
      star (midBeta₁ hn ω.1.1 ω.1.2.1 ω.1.2.2) ⬝ᵥ midAlpha₁ hn ω.1.2.2 =
        1 - ω.1.1 - ω.1.2.1 * star ω.1.2.2 ∧
      (∑ k, ‖midAlpha₁ hn ω.1.2.2 k‖ ^ 2 = -2 * ω.1.2.2.re) ∧
      (∑ k, ‖midBeta₁ hn ω.1.1 ω.1.2.1 ω.1.2.2 k‖ ^ 2 = -2 * (ω.1.1 * star ω.1.2.1).re) :=
    fun ω ↦ by
      obtain ⟨_, h2, h3, _, _, h6⟩ := (mem_semiModuliSet_iff hn ω.1.1 ω.1.2.1 ω.1.2.2).mp ω.2
      exact midAlphaBeta₁_spec hn h2 h3 h6
  have hspec₂ : ∀ ω : semiModuliSet n,
      star (midBeta₂ hn ω.1.1 ω.1.2.1) ⬝ᵥ midAlpha₂ hn ω.1.1 ω.1.2.1 ω.1.2.2 =
        1 - ω.1.1 - ω.1.2.1 * star ω.1.2.2 ∧
      (∑ k, ‖midAlpha₂ hn ω.1.1 ω.1.2.1 ω.1.2.2 k‖ ^ 2 = -2 * ω.1.2.2.re) ∧
      (∑ k, ‖midBeta₂ hn ω.1.1 ω.1.2.1 k‖ ^ 2 = -2 * (ω.1.1 * star ω.1.2.1).re) :=
    fun ω ↦ by
      obtain ⟨_, h2, h3, _, _, h6⟩ := (mem_semiModuliSet_iff hn ω.1.1 ω.1.2.1 ω.1.2.2).mp ω.2
      exact midAlphaBeta₂_spec hn h2 h3 h6
  have hc_α₁ : Continuous (fun ω : semiModuliSet n ↦ midAlpha₁ hn ω.1.2.2) :=
    (hc_single ⟨0, by omega⟩).comp (hc_coe.comp hc_a)
  have hc_β₂ : Continuous (fun ω : semiModuliSet n ↦ midBeta₂ hn ω.1.1 ω.1.2.1) :=
    (hc_single ⟨0, by omega⟩).comp (hc_coe.comp hc_b)
  obtain ⟨_, hre₃₀, hre₁₂₀, _, _, _⟩ :=
    (mem_semiModuliSet_iff hn ω₀.1.1 ω₀.1.2.1 ω₀.1.2.2).mp ω₀.2
  by_cases ha0 : ω₀.1.2.2.re < 0
  · refine continuousAt_polarInv_of_mid hn e (fun _ ↦ rfl) hspec₁ hc_α₁.continuousAt ?_
    have ha_ne : Real.sqrt (-2 * ω₀.1.2.2.re) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    have hV : {ω : semiModuliSet n | ω.1.2.2.re < 0} ∈ 𝓝 ω₀ :=
      (isOpen_lt hc_re₃ continuous_const).mem_nhds ha0
    by_cases hn2 : n = 2
    · refine (((hc_single ⟨0, by omega⟩).continuousAt.comp
        ((hc_a.continuousAt.inv₀ ha_ne).smul hc_W.continuousAt.star))).congr ?_
      filter_upwards [hV] with ω hω
      simp only [Function.comp_apply, midBeta₁, ne_of_lt hω, ↓reduceIte, hn2, ↓reduceDIte]
      rfl
    · refine ((((hc_single ⟨0, by omega⟩).continuousAt.comp
          ((hc_a.continuousAt.inv₀ ha_ne).smul hc_W.continuousAt.star)).add
        ((hc_single ⟨1, by omega⟩).continuousAt.comp
          (hc_coe.continuousAt.comp
            ((Real.continuous_sqrt.comp hc_R).continuousAt.div hc_a.continuousAt ha_ne))))).congr ?_
      filter_upwards [hV] with ω hω
      simp only [Function.comp_apply, Pi.add_apply, Pi.div_apply, midBeta₁, ne_of_lt hω,
        ↓reduceIte, hn2, ↓reduceDIte]
      rfl
  · by_cases hb0 : (ω₀.1.1 * star ω₀.1.2.1).re < 0
    · refine continuousAt_polarInv_of_mid hn e (fun _ ↦ rfl) hspec₂ ?_ hc_β₂.continuousAt
      have hb_ne : Real.sqrt (-2 * (ω₀.1.1 * star ω₀.1.2.1).re) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith)).ne'
      have hV : {ω : semiModuliSet n | (ω.1.1 * star ω.1.2.1).re < 0} ∈ 𝓝 ω₀ :=
        (isOpen_lt hc_re₁₂ continuous_const).mem_nhds hb0
      by_cases hn2 : n = 2
      · refine (((hc_single ⟨0, by omega⟩).continuousAt.comp
          ((hc_b.continuousAt.inv₀ hb_ne).smul hc_W.continuousAt))).congr ?_
        filter_upwards [hV] with ω hω
        simp only [Function.comp_apply, midAlpha₂, ne_of_lt hω, ↓reduceIte, hn2, ↓reduceDIte]
        rfl
      · refine ((((hc_single ⟨0, by omega⟩).continuousAt.comp
            ((hc_b.continuousAt.inv₀ hb_ne).smul hc_W.continuousAt)).add
          ((hc_single ⟨1, by omega⟩).continuousAt.comp
            (hc_coe.continuousAt.comp
              ((Real.continuous_sqrt.comp hc_R).continuousAt.div hc_b.continuousAt
                hb_ne))))).congr ?_
        filter_upwards [hV] with ω hω
        simp only [Function.comp_apply, Pi.add_apply, Pi.div_apply, midAlpha₂, ne_of_lt hω,
          ↓reduceIte, hn2, ↓reduceDIte]
        rfl
    · have ha0' : ω₀.1.2.2.re = 0 := le_antisymm hre₃₀ (not_lt.mp ha0)
      have hb0' : (ω₀.1.1 * star ω₀.1.2.1).re = 0 := le_antisymm hre₁₂₀ (not_lt.mp hb0)
      refine continuousAt_polarInv_of_mid hn e (fun _ ↦ rfl) hspec₁ hc_α₁.continuousAt ?_
      rw [continuousAt_pi]; intro k
      have hk0 : midBeta₁ hn ω₀.1.1 ω₀.1.2.1 ω₀.1.2.2 k = 0 := by
        simp only [midBeta₁, ha0', ↓reduceIte]; rw [hb0']; simp
      rw [ContinuousAt, hk0, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun ω : semiModuliSet n ↦ Real.sqrt (-2 * (ω.1.1 * star ω.1.2.1).re))
        (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_) ?_
      · have hle_sum : ‖midBeta₁ hn ω.1.1 ω.1.2.1 ω.1.2.2 k‖ ^ 2 ≤
            -2 * (ω.1.1 * star ω.1.2.1).re := by
          rw [← (hspec₁ ω).2.2]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖midBeta₁ hn ω.1.1 ω.1.2.1 ω.1.2.2 j‖)
            (Finset.mem_univ k)
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hle_sum
      · have hb_zero : Real.sqrt (-2 * (ω₀.1.1 * star ω₀.1.2.1).re) = 0 := by
          rw [hb0']; simp only [mul_zero, Real.sqrt_zero]
        have ht := (hc_b.continuousAt (x := ω₀)).tendsto
        rw [hb_zero] at ht
        exact ht

/-- Any quadruple of boundary lifts realizes a point of `semiModuliSet n`. -/
theorem mem_semiModuliSet_of_lift {n : ℕ} {p : Fin 4 → Boundary n}
    (hp : Pairwise fun i j ↦ p i ≠ p j) {pVec : HQuad[n]}
    (hpLift : ∀ i, IsLift (cB (p i)) (pVec i)) :
    semiOmegaTriple pVec ∈ semiModuliSet n := by
  rw [semiModuliSet_def]
  exact ⟨p, hp, pVec, hpLift, rfl⟩

/-- Action of `semiModuliQuotientHomeomorph` on equivalence classes of boundary quadruples. -/
theorem semiModuliQuotientHomeomorph_apply {n : ℕ} (hn : 2 ≤ n)
    (q : { p : Fin 4 → Boundary n // Pairwise fun i j ↦ p i ≠ p j })
    {pVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (q.1 i)) (pVec i)) :
    semiModuliQuotientHomeomorph hn ⟦q⟧ =
      ⟦⟨semiOmegaTriple pVec, mem_semiModuliSet_of_lift q.2 hpLift⟩⟧ := by
  have hn₁ : 1 ≤ n := by omega
  dsimp only [semiModuliQuotientHomeomorph]
  change (Equiv.ofBijective (semiModuliFwd hn₁) (semiModuliFwd_bijective hn₁)) ⟦q⟧ = _
  rw [Equiv.ofBijective_apply]
  exact Quotient.sound ((orbitRel_semiModuliSet_iff _ _).mpr
    ((quadruple_congruent_psp_iff_isSemiOmegaEquiv hn₁ q.2 q.2 hpLift
      (fun i ↦ isLift_stdLift hn₁ (cB (q.1 i)))).mp ⟨1, fun i ↦ one_smul _ _⟩))

/-- Action of `(semiModuliQuotientHomeomorph hn).symm` on semi-normalized representations. -/
theorem semiModuliQuotientHomeomorph_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (q : { p : Fin 4 → Boundary n // Pairwise fun i j ↦ p i ≠ p j })
    {pVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (q.1 i)) (pVec i)) :
    (semiModuliQuotientHomeomorph hn).symm
        ⟦⟨semiOmegaTriple pVec, mem_semiModuliSet_of_lift q.2 hpLift⟩⟧ = ⟦q⟧ := by
  apply (semiModuliQuotientHomeomorph hn).injective
  rw [Homeomorph.apply_symm_apply, semiModuliQuotientHomeomorph_apply hn q hpLift]

end Papers.arxiv_1505_01240
