module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Tanburn, Emile Okada,
   Nikesh S. Dattani, "Reducing multi-qubit interactions in adiabatic quantum computation.
   Part 1: The "deduc-reduc" method and its application to quantum factorization of numbers",
   arXiv:1508.04816 (v2), https://arxiv.org/abs/1508.04816. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_1508_04816.QuickExample

import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Hamiltonian Formulation and Ground State of the Quick Example

Formalization of the Pauli-matrix encoding, 5-qubit Kronecker-product Hamiltonian, and ground-state
analysis from Section II (`main.tex:223-267`, Eqs. (8)–(11) and unnumbered `32 × 32` display) of
Tanburn, Okada, and Dattani (`arXiv:1508.04816v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Pauli projector formula note, repairs, and multi-qubit bridge**: `eq227_sq_eval`,
  `eq227_literal_ne_pauliZProjector`, `eq227_repair_linear`, `eq227_repair_quarter`,
  `pauliZProjector_eq_diagonal`, `pauliZProjector_sq_eq`, `singleQubitSpaceEquiv_binaryProjectorOp`.
- **5-qubit computational-basis indexing**: `fin32EquivFiveBits`, `fin32EquivFiveBits_apply`,
  `fiveQubitIndexEquiv`, `fin32EquivFiveBits_fiveQubitIndexEquiv`,
  `fin32EquivFiveBits_fiveQubitIndexEquiv_single`, `fiveQubitIndexEquiv_val`,
  `singleQubitIndexEquiv_fiveQubitIndexEquiv_symm`, `quickSolutionBool`,
  `fiveQubitIndexEquiv_quickSolutionBool`, `quickSolutionBool_toInt`.
- **5-qubit Kronecker products and matrix Hamiltonians**: `kron5`, `kron5_one`, `kron5_diagonal`,
  `projOrOne`, `kron5_projOrOne`, `term1Diag`, `two_smul_kron5_term1_eq_diagonal`,
  `quickHamiltonianMat`, `quickHamiltonianDiag`, `quickHamiltonianMat_eq_eval_diag`,
  `quickHamiltonianDiag_fiveQubitIndexEquiv`, `quickHamiltonianMat_eq_diagonal`.
- **Ground-state eigenvalue and `QubitSpace 5` operator bridge**: `quickHamiltonianDiag_ten`,
  `quickHamiltonianDiag_pos_of_ne_ten`, `quickHamiltonianDiag_nonneg`,
  `quickHamiltonianDiag_eq_zero_iff`, `groundStateProjectorDiag`, `groundStateProjectorMat`,
  `groundStateProjectorMat_sq`, `groundStateProjectorMat_trace`,
  `quickHamiltonianMat_mul_groundStateProjectorMat`, `quickHamiltonianOp`,
  `quickHamiltonianOp_eq_binaryProjectorOp_poly`, `isSymmetric_quickHamiltonianOp`,
  `quickHamiltonianOp_ket_quickSolutionBool`, `expectationValue_quickHamiltonianOp_nonneg`,
  `expectationValue_quickHamiltonianOp_ket_eq_zero_iff`,
  `expectationValue_quickHamiltonianOp_eq_zero_iff`, `quickHamiltonianOp_eq_zero_iff`,
  `groundState_unique_of_isNormalizedState`.

## Source correspondence

- Section II, Eq. (8) (single-qubit Pauli projector, `main.tex:226-230`):
  `eq227_sq_eval`, `eq227_literal_ne_pauliZProjector`, `eq227_repair_linear`,
  `eq227_repair_quarter`, `pauliZProjector_sq_eq`, `singleQubitSpaceEquiv_binaryProjectorOp`.
- Section II, Eqs. (9)–(10) (leading 5-qubit Kronecker product term, `main.tex:237-250`):
  `fiveQubitIndexEquiv`, `fin32EquivFiveBits`, `kron5`, `kron5_diagonal`, `term1Diag`,
  `two_smul_kron5_term1_eq_diagonal`.
- Section II, unnumbered `32 × 32` display (`main.tex:254-256`): `quickHamiltonianMat`,
  `quickHamiltonianDiag`, `quickHamiltonianMat_eq_diagonal`,
  `quickHamiltonianDiag_fiveQubitIndexEquiv`.
- Section II, Eq. (11) (ground-state projector and unique ground state, `main.tex:261-264`):
  `groundStateProjectorMat`, `groundStateProjectorMat_sq`,
  `quickHamiltonianMat_mul_groundStateProjectorMat`, `quickHamiltonianDiag_ten`,
  `quickHamiltonianDiag_pos_of_ne_ten`, `quickHamiltonianOp`,
  `quickHamiltonianOp_ket_quickSolutionBool`, `groundState_unique_of_isNormalizedState`.

## Formalization notes

- Section II, Eq. (8) (`main.tex:226-230`, `arXiv:1508.04816v2`) writes
  $x_i = \frac{1}{2}(1 - \sigma_z^{(i)})^2 = \mathrm{diag}(0, 1)$. Because
  $(1 - \sigma_z)^2 = \mathrm{diag}(0, 4) = 4\,\Pi_1$, the literal expression
  $\frac{1}{2}(1 - \sigma_z)^2$ evaluates to $\mathrm{diag}(0, 2) = 2\,\Pi_1 \ne \Pi_1$
  (`eq227_sq_eval`, `eq227_literal_ne_pauliZProjector`). The intended projector
  $\Pi_1 = \mathrm{diag}(0, 1)$ is obtained by removing the square (`eq227_repair_linear`:
  $\frac{1}{2}(1 - \sigma_z) = \Pi_1$) or replacing $\frac{1}{2}$ by $\frac{1}{4}$
  (`eq227_repair_quarter`: $\frac{1}{4}(1 - \sigma_z)^2 = \Pi_1$). Subsequent Kronecker-product
  computations (Eqs. (9)–(11) and the unnumbered `32 × 32` display at `main.tex:254-256`) use the
  intended projector $\mathrm{diag}(0, 1)$ and are unaffected.
-/

public section

namespace Papers.arxiv_1508_04816

open QuantumInformation Matrix PaperLib.UnitCommitment
open scoped Kronecker

/-! ### Single-Qubit Pauli Projector Note, Repairs, and Multi-Qubit Projector -/

section PauliProjector

/-- Evaluation of the literal LHS of Eq. (8) (`main.tex:226-230`):
`(1 / 2 : ℝ) • ((1 - pauliZMat) ^ 2) = (2 : ℝ) • pauliZProjector`. -/
theorem eq227_sq_eval :
    (1 / 2 : ℝ) • ((1 - pauliZMat) ^ 2) = (2 : ℝ) • pauliZProjector := by
  have h1 : (1 - pauliZMat) ^ 2 = (4 : ℝ) • pauliZProjector := by
    rw [← two_smul_pauliZProjector, sq, smul_mul_smul_comm, pauliZProjector_mul_self]
    norm_num
  rw [h1, smul_smul]
  norm_num

/-- Disproof of the literal Eq. (8) (`main.tex:226-230`) identity:
`(1 / 2)(1 - σ_z)^2 ≠ diag(0, 1)`. -/
theorem eq227_literal_ne_pauliZProjector :
    (1 / 2 : ℝ) • ((1 - pauliZMat) ^ 2) ≠ pauliZProjector := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [eq227_sq_eval] at h11
  simp only [Matrix.smul_apply, smul_eq_mul, pauliZProjector_apply_one_one] at h11
  norm_num at h11

/-- Linear repair of Eq. (8) (`main.tex:226-230`): `(1 / 2)(1 - σ_z) = diag(0, 1)`. -/
theorem eq227_repair_linear : (1 / 2 : ℝ) • (1 - pauliZMat) = pauliZProjector :=
  pauliZProjector_def.symm

/-- Quadratic repair of Eq. (8) (`main.tex:226-230`): `(1 / 4)(1 - σ_z)^2 = diag(0, 1)`. -/
theorem eq227_repair_quarter :
    (1 / 4 : ℝ) • ((1 - pauliZMat) ^ 2) = pauliZProjector := by
  have h1 : (1 - pauliZMat) ^ 2 = (4 : ℝ) • pauliZProjector := by
    rw [← two_smul_pauliZProjector, sq, smul_mul_smul_comm, pauliZProjector_mul_self]
    norm_num
  rw [h1, smul_smul]
  norm_num

/-- Diagonal representation of `pauliZProjector` as `diag(0, 1)`. -/
theorem pauliZProjector_eq_diagonal :
    pauliZProjector = Matrix.diagonal (fun a : Fin 2 ↦ if a = 1 then (1 : ℝ) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Idempotence of the repaired single-qubit binary projector `pauliZProjector`. -/
theorem pauliZProjector_sq_eq : pauliZProjector ^ 2 = pauliZProjector :=
  QuantumInformation.pauliZProjector_sq

/-- On `n = 1`, conjugating `binaryProjectorOp 0` by `singleQubitSpaceEquiv` gives
`pauliZProjector`. -/
theorem singleQubitSpaceEquiv_binaryProjectorOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ binaryProjectorOp (0 : Fin 1) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (pauliZProjector.map Complex.ofReal) := by
  rw [binaryProjectorOp_eq_diagBasisOp, singleQubitSpaceEquiv_pauliZProjector]

end PauliProjector

/-! ### Five-Qubit Computational-Basis Indexing -/

section FiveQubitIndexing

/-- MSB-first bijection between `Fin 32` and 5-tuples in `Fin 2`. -/
def fin32EquivFiveBits : Fin 32 ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun k :=
    (⟨k.val / 16, by omega⟩, ⟨(k.val / 8) % 2, by omega⟩,
      ⟨(k.val / 4) % 2, by omega⟩, ⟨(k.val / 2) % 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  invFun b :=
    ⟨16 * b.1.val + 8 * b.2.1.val + 4 * b.2.2.1.val + 2 * b.2.2.2.1.val + b.2.2.2.2.val, by
      have := b.1.isLt; have := b.2.1.isLt; have := b.2.2.1.isLt
      have := b.2.2.2.1.isLt; have := b.2.2.2.2.isLt; omega⟩
  left_inv k := by ext; dsimp only; omega
  right_inv b := by
    rcases b with ⟨b0, b1, b2, b3, b4⟩
    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; have := b4.isLt
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp only <;> omega

/-- Forward evaluation formula for `fin32EquivFiveBits`. -/
theorem fin32EquivFiveBits_apply (k : Fin 32) :
    fin32EquivFiveBits k =
      (⟨k.val / 16, by omega⟩, ⟨(k.val / 8) % 2, by omega⟩,
        ⟨(k.val / 4) % 2, by omega⟩, ⟨(k.val / 2) % 2, by omega⟩, ⟨k.val % 2, by omega⟩) := by
  rfl

/-- Inverse evaluation formula for `fin32EquivFiveBits`. -/
@[simp, grind =]
theorem fin32EquivFiveBits_symm_apply (b : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (fin32EquivFiveBits.symm b).val =
      16 * b.1.val + 8 * b.2.1.val + 4 * b.2.2.1.val + 2 * b.2.2.2.1.val + b.2.2.2.2.val := by
  rfl

/-- MSB-first bijection `(Fin 5 → Bool) ≃ Fin 32` (`x 0` has weight `16`, ..., `x 4` weight `1`). -/
def fiveQubitIndexEquiv : (Fin 5 → Bool) ≃ Fin 32 where
  toFun x :=
    fin32EquivFiveBits.symm
      (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1), finTwoEquiv.symm (x 2),
        finTwoEquiv.symm (x 3), finTwoEquiv.symm (x 4))
  invFun k :=
    let b := fin32EquivFiveBits k
    ![finTwoEquiv b.1, finTwoEquiv b.2.1, finTwoEquiv b.2.2.1, finTwoEquiv b.2.2.2.1,
      finTwoEquiv b.2.2.2.2]
  left_inv x := by
    simp only [Equiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  right_inv k := by
    dsimp only
    rcases hb : fin32EquivFiveBits k with ⟨b0, b1, b2, b3, b4⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_eq fin32EquivFiveBits).mpr hb.symm

/-- Applying `fin32EquivFiveBits` after `fiveQubitIndexEquiv` yields the five single-qubit
`finTwoEquiv.symm` coordinates. -/
@[simp, grind =]
theorem fin32EquivFiveBits_fiveQubitIndexEquiv (x : Fin 5 → Bool) :
    fin32EquivFiveBits (fiveQubitIndexEquiv x) =
      (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1), finTwoEquiv.symm (x 2),
        finTwoEquiv.symm (x 3), finTwoEquiv.symm (x 4)) := by
  change fin32EquivFiveBits (fin32EquivFiveBits.symm _) = _
  exact fin32EquivFiveBits.apply_symm_apply _

/-- Compatibility of `fin32EquivFiveBits` and `fiveQubitIndexEquiv` with `singleQubitIndexEquiv`. -/
theorem fin32EquivFiveBits_fiveQubitIndexEquiv_single (x : Fin 5 → Bool) :
    fin32EquivFiveBits (fiveQubitIndexEquiv x) =
      (singleQubitIndexEquiv (fun _ ↦ x 0), singleQubitIndexEquiv (fun _ ↦ x 1),
        singleQubitIndexEquiv (fun _ ↦ x 2), singleQubitIndexEquiv (fun _ ↦ x 3),
        singleQubitIndexEquiv (fun _ ↦ x 4)) := by
  simp [singleQubitIndexEquiv_apply]

private lemma finTwoEquiv_symm_val (b : Bool) :
    (finTwoEquiv.symm b).val = if b then 1 else 0 := by
  cases b <;> rfl

/-- Explicit MSB-first numerical value of `fiveQubitIndexEquiv x`. -/
theorem fiveQubitIndexEquiv_val (x : Fin 5 → Bool) :
    (fiveQubitIndexEquiv x).val =
      16 * (if x 0 then 1 else 0) + 8 * (if x 1 then 1 else 0) +
        4 * (if x 2 then 1 else 0) + 2 * (if x 3 then 1 else 0) + (if x 4 then 1 else 0) := by
  change (fin32EquivFiveBits.symm _).val = _
  rw [fin32EquivFiveBits_symm_apply]
  simp only [finTwoEquiv_symm_val]

/-- Compatibility of `fiveQubitIndexEquiv.symm` with `fin32EquivFiveBits` on each coordinate. -/
theorem singleQubitIndexEquiv_fiveQubitIndexEquiv_symm (k : Fin 32) :
    (singleQubitIndexEquiv (fun _ ↦ fiveQubitIndexEquiv.symm k 0),
        singleQubitIndexEquiv (fun _ ↦ fiveQubitIndexEquiv.symm k 1),
        singleQubitIndexEquiv (fun _ ↦ fiveQubitIndexEquiv.symm k 2),
        singleQubitIndexEquiv (fun _ ↦ fiveQubitIndexEquiv.symm k 3),
        singleQubitIndexEquiv (fun _ ↦ fiveQubitIndexEquiv.symm k 4)) =
      fin32EquivFiveBits k := by
  rw [← fin32EquivFiveBits_fiveQubitIndexEquiv_single, Equiv.apply_symm_apply]

/-- Boolean 5-bit ground-state vector `![false, true, false, true, false]`. -/
def quickSolutionBool : Fin 5 → Bool := ![false, true, false, true, false]

/-- Definitional equality for `quickSolutionBool`. -/
theorem quickSolutionBool_def : quickSolutionBool = ![false, true, false, true, false] := by rfl

/-- Coordinate `0` of `quickSolutionBool` is `false`. -/
@[simp] theorem quickSolutionBool_zero : quickSolutionBool 0 = false := by rfl
/-- Coordinate `1` of `quickSolutionBool` is `true`. -/
@[simp] theorem quickSolutionBool_one : quickSolutionBool 1 = true := by rfl
/-- Coordinate `2` of `quickSolutionBool` is `false`. -/
@[simp] theorem quickSolutionBool_two : quickSolutionBool 2 = false := by rfl
/-- Coordinate `3` of `quickSolutionBool` is `true`. -/
@[simp] theorem quickSolutionBool_three : quickSolutionBool 3 = true := by rfl
/-- Coordinate `4` of `quickSolutionBool` is `false`. -/
@[simp] theorem quickSolutionBool_four : quickSolutionBool 4 = false := by rfl

/-- Under `fiveQubitIndexEquiv`, `quickSolutionBool` maps to index `10`. -/
@[simp]
theorem fiveQubitIndexEquiv_quickSolutionBool : fiveQubitIndexEquiv quickSolutionBool = 10 := by
  ext
  rw [fiveQubitIndexEquiv_val]
  simp

/-- Converting `quickSolutionBool` to `{0, 1} ⊆ ℤ` recovers `quickSolution`. -/
theorem quickSolutionBool_toInt :
    (fun i ↦ if quickSolutionBool i then (1 : ℤ) else 0) = quickSolution := by
  ext i
  fin_cases i <;> simp [quickSolutionBool_def, quickSolution_def]

end FiveQubitIndexing

/-! ### Five-Qubit Kronecker Products and Diagonal Structure -/

section FiveQubitKronecker

/-- Five-fold Kronecker product of `2 × 2` real matrices, reindexed as a `32 × 32` matrix. -/
def kron5 (A₀ A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 32) (Fin 32) ℝ :=
  Matrix.reindex fin32EquivFiveBits.symm fin32EquivFiveBits.symm
    (A₀ ⊗ₖ (A₁ ⊗ₖ (A₂ ⊗ₖ (A₃ ⊗ₖ A₄))))

/-- Unapplied definitional equality for `kron5`. -/
theorem kron5_def (A₀ A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ) :
    kron5 A₀ A₁ A₂ A₃ A₄ =
      Matrix.reindex fin32EquivFiveBits.symm fin32EquivFiveBits.symm
        (A₀ ⊗ₖ (A₁ ⊗ₖ (A₂ ⊗ₖ (A₃ ⊗ₖ A₄)))) := by
  rfl

/-- Entrywise evaluation of `kron5`. -/
@[simp, grind =]
theorem kron5_apply (A₀ A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 32) :
    kron5 A₀ A₁ A₂ A₃ A₄ i j =
      A₀ (fin32EquivFiveBits i).1 (fin32EquivFiveBits j).1 *
        A₁ (fin32EquivFiveBits i).2.1 (fin32EquivFiveBits j).2.1 *
        A₂ (fin32EquivFiveBits i).2.2.1 (fin32EquivFiveBits j).2.2.1 *
        A₃ (fin32EquivFiveBits i).2.2.2.1 (fin32EquivFiveBits j).2.2.2.1 *
        A₄ (fin32EquivFiveBits i).2.2.2.2 (fin32EquivFiveBits j).2.2.2.2 := by
  simp only [kron5_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply]
  ring

private lemma kron5_isDiag {A₀ A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₀ : A₀.IsDiag) (h₁ : A₁.IsDiag) (h₂ : A₂.IsDiag) (h₃ : A₃.IsDiag) (h₄ : A₄.IsDiag) :
    (kron5 A₀ A₁ A₂ A₃ A₄).IsDiag := by
  rw [kron5_def]
  exact (h₀.kronecker (h₁.kronecker (h₂.kronecker (h₃.kronecker h₄)))).submatrix
    fin32EquivFiveBits.injective

/-- The `kron5` product of five `2 × 2` diagonal matrices is diagonal. -/
theorem kron5_diagonal (d₀ d₁ d₂ d₃ d₄ : Fin 2 → ℝ) :
    kron5 (Matrix.diagonal d₀) (Matrix.diagonal d₁) (Matrix.diagonal d₂)
        (Matrix.diagonal d₃) (Matrix.diagonal d₄) =
      Matrix.diagonal fun k : Fin 32 ↦
        d₀ (fin32EquivFiveBits k).1 * d₁ (fin32EquivFiveBits k).2.1 *
          d₂ (fin32EquivFiveBits k).2.2.1 * d₃ (fin32EquivFiveBits k).2.2.2.1 *
          d₄ (fin32EquivFiveBits k).2.2.2.2 := by
  have hdiag := kron5_isDiag (Matrix.isDiag_diagonal d₀) (Matrix.isDiag_diagonal d₁)
    (Matrix.isDiag_diagonal d₂) (Matrix.isDiag_diagonal d₃) (Matrix.isDiag_diagonal d₄)
  rw [← hdiag.diagonal_diag]
  congr 1
  funext k
  simp [Matrix.diag_apply, kron5_apply]

/-- The 5-fold Kronecker product of `2 × 2` identity matrices is the `32 × 32` identity. -/
@[simp]
theorem kron5_one : kron5 1 1 1 1 1 = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 1) :=
    Matrix.diagonal_one.symm
  rw [h1, kron5_diagonal]
  simp

/-- Single-qubit factor selector: `pauliZProjector` for `true`, identity `1` for `false`. -/
noncomputable def projOrOne (u : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if u then pauliZProjector else 1

/-- Definitional equality for `projOrOne`. -/
theorem projOrOne_def (u : Bool) : projOrOne u = if u then pauliZProjector else 1 := by rfl

/-- `projOrOne true` is `pauliZProjector`. -/
@[simp] theorem projOrOne_true : projOrOne true = pauliZProjector := by rfl

/-- `projOrOne false` is the `2 × 2` identity matrix. -/
@[simp] theorem projOrOne_false : projOrOne false = 1 := by rfl

private lemma projOrOne_eq_diagonal (u : Bool) :
    projOrOne u =
      Matrix.diagonal (fun a : Fin 2 ↦ if u then (if a = 1 then (1 : ℝ) else 0) else 1) := by
  cases u
  · simp [Matrix.diagonal_one]
  · simp [pauliZProjector_eq_diagonal]

private lemma projOrOne_diag_bit (u b : Bool) :
    (if u then (if finTwoEquiv.symm b = 1 then (1 : ℝ) else 0) else 1) =
      if u then (if b then 1 else 0) else 1 := by
  cases u <;> cases b <;> rfl

/-- Explicit diagonal formula for any `kron5` product of `pauliZProjector` and `1` factors. -/
theorem kron5_projOrOne (u₀ u₁ u₂ u₃ u₄ : Bool) :
    kron5 (projOrOne u₀) (projOrOne u₁) (projOrOne u₂) (projOrOne u₃) (projOrOne u₄) =
      Matrix.diagonal fun k : Fin 32 ↦
        (if u₀ then (if fiveQubitIndexEquiv.symm k 0 then (1 : ℝ) else 0) else 1) *
          (if u₁ then (if fiveQubitIndexEquiv.symm k 1 then (1 : ℝ) else 0) else 1) *
          (if u₂ then (if fiveQubitIndexEquiv.symm k 2 then (1 : ℝ) else 0) else 1) *
          (if u₃ then (if fiveQubitIndexEquiv.symm k 3 then (1 : ℝ) else 0) else 1) *
          (if u₄ then (if fiveQubitIndexEquiv.symm k 4 then (1 : ℝ) else 0) else 1) := by
  rw [projOrOne_eq_diagonal u₀, projOrOne_eq_diagonal u₁, projOrOne_eq_diagonal u₂,
    projOrOne_eq_diagonal u₃, projOrOne_eq_diagonal u₄, kron5_diagonal]
  congr 1
  funext k
  have hk : k = fiveQubitIndexEquiv (fiveQubitIndexEquiv.symm k) :=
    (Equiv.apply_symm_apply fiveQubitIndexEquiv k).symm
  conv_lhs => rw [hk]
  rw [fin32EquivFiveBits_fiveQubitIndexEquiv]
  simp only [projOrOne_diag_bit]

end FiveQubitKronecker

/-! ### Quick Example Matrix Hamiltonian: Eqs. (9)–(10) and 32×32 Display -/

section QuickHamiltonianMatrix

/-- Exact 32-entry diagonal vector for `2 x₁ x₂ x₄ x₅` (Eq. (10), `main.tex:249`). -/
def term1Diag : Fin 32 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2]

/-- Definitional equality for `term1Diag`. -/
theorem term1Diag_def :
    term1Diag =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2] := by
  rfl

/-- `term1Diag` equals `2` at indices `27` and `31`, and `0` elsewhere. -/
theorem term1Diag_eq_ite (k : Fin 32) :
    term1Diag k = if k = 27 ∨ k = 31 then 2 else 0 := by
  fin_cases k <;> rfl

/-- Verification of Eqs. (9)–(10) (`main.tex:237-250`):
`2 • (P ⊗ P ⊗ I ⊗ P ⊗ P) = Matrix.diagonal term1Diag`. -/
theorem two_smul_kron5_term1_eq_diagonal :
    (2 : ℝ) • kron5 pauliZProjector pauliZProjector 1 pauliZProjector pauliZProjector =
      Matrix.diagonal term1Diag := by
  change (2 : ℝ) •
      kron5 (projOrOne true) (projOrOne true) (projOrOne false) (projOrOne true)
        (projOrOne true) =
    Matrix.diagonal term1Diag
  rw [kron5_projOrOne, ← Matrix.diagonal_smul]
  congr 1
  funext k
  rw [term1Diag_eq_ite]
  fin_cases k <;> norm_num [fin32EquivFiveBits, fiveQubitIndexEquiv, finTwoEquiv]

/-- 5-qubit `32 × 32` Hamiltonian matrix obtained from the 12-term Kronecker expansion of
`quickExpandedPoly` (Section II, `main.tex:237-256`). -/
noncomputable def quickHamiltonianMat : Matrix (Fin 32) (Fin 32) ℝ :=
  (2 : ℝ) • kron5 pauliZProjector pauliZProjector 1 pauliZProjector pauliZProjector -
    (2 : ℝ) • kron5 pauliZProjector 1 pauliZProjector pauliZProjector 1 -
    (2 : ℝ) • kron5 1 pauliZProjector pauliZProjector 1 pauliZProjector -
    (2 : ℝ) • kron5 1 pauliZProjector pauliZProjector 1 1 +
    (6 : ℝ) • kron5 pauliZProjector pauliZProjector 1 1 1 -
    (3 : ℝ) • kron5 pauliZProjector 1 1 pauliZProjector 1 -
    (8 : ℝ) • kron5 1 pauliZProjector 1 pauliZProjector 1 +
    kron5 1 pauliZProjector 1 1 pauliZProjector +
    (3 : ℝ) • kron5 1 pauliZProjector 1 1 1 +
    (4 : ℝ) • kron5 1 1 pauliZProjector pauliZProjector 1 +
    kron5 1 1 pauliZProjector 1 1 +
    (4 : ℝ) • kron5 1 1 1 pauliZProjector 1 + 1

/-- Definitional equality for `quickHamiltonianMat`. -/
theorem quickHamiltonianMat_def :
    quickHamiltonianMat =
      (2 : ℝ) • kron5 pauliZProjector pauliZProjector 1 pauliZProjector pauliZProjector -
        (2 : ℝ) • kron5 pauliZProjector 1 pauliZProjector pauliZProjector 1 -
        (2 : ℝ) • kron5 1 pauliZProjector pauliZProjector 1 pauliZProjector -
        (2 : ℝ) • kron5 1 pauliZProjector pauliZProjector 1 1 +
        (6 : ℝ) • kron5 pauliZProjector pauliZProjector 1 1 1 -
        (3 : ℝ) • kron5 pauliZProjector 1 1 pauliZProjector 1 -
        (8 : ℝ) • kron5 1 pauliZProjector 1 pauliZProjector 1 +
        kron5 1 pauliZProjector 1 1 pauliZProjector +
        (3 : ℝ) • kron5 1 pauliZProjector 1 1 1 +
        (4 : ℝ) • kron5 1 1 pauliZProjector pauliZProjector 1 +
        kron5 1 1 pauliZProjector 1 1 +
        (4 : ℝ) • kron5 1 1 1 pauliZProjector 1 + 1 := by
  rfl

/-- Exact 32-entry eigenvalue vector from the unnumbered `32 × 32` display
(`main.tex:254-256`). -/
def quickHamiltonianDiag : Fin 32 → ℝ :=
  ![1, 1, 5, 5, 2, 2, 10, 10, 4, 5, 0, 1, 3, 2, 3, 2,
    1, 1, 2, 2, 2, 2, 5, 5, 10, 11, 3, 6, 9, 8, 4, 5]

/-- Definitional equality for `quickHamiltonianDiag`. -/
theorem quickHamiltonianDiag_def :
    quickHamiltonianDiag =
      ![1, 1, 5, 5, 2, 2, 10, 10, 4, 5, 0, 1, 3, 2, 3, 2,
        1, 1, 2, 2, 2, 2, 5, 5, 10, 11, 3, 6, 9, 8, 4, 5] := by
  rfl

/-- `quickHamiltonianMat` equals `Matrix.diagonal` of the integer evaluation of
`quickExpandedPoly`. -/
theorem quickHamiltonianMat_eq_eval_diag :
    quickHamiltonianMat =
      Matrix.diagonal fun k : Fin 32 ↦
        (MvPolynomial.eval (fun i ↦ if fiveQubitIndexEquiv.symm k i then (1 : ℤ) else 0)
          quickExpandedPoly : ℝ) := by
  rw [quickHamiltonianMat_def]
  simp_rw [← projOrOne_true, ← projOrOne_false, kron5_projOrOne]
  rw [← Matrix.diagonal_one (n := Fin 32) (α := ℝ)]
  simp only [← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.diagonal_sub]
  congr 1
  funext k
  rw [eval_quickExpandedPoly]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma fiveQubitIndexEquiv_vec (b0 b1 b2 b3 b4 : Bool) :
    fiveQubitIndexEquiv ![b0, b1, b2, b3, b4] =
      ⟨16 * (if b0 then 1 else 0) + 8 * (if b1 then 1 else 0) +
          4 * (if b2 then 1 else 0) + 2 * (if b3 then 1 else 0) + (if b4 then 1 else 0),
        by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩ := by
  ext
  rw [fiveQubitIndexEquiv_val]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Pointwise agreement between `quickHamiltonianDiag` and `quickExpandedPoly` on `{0, 1}^5`. -/
theorem quickHamiltonianDiag_fiveQubitIndexEquiv (x : Fin 5 → Bool) :
    quickHamiltonianDiag (fiveQubitIndexEquiv x) =
      (MvPolynomial.eval (fun i ↦ if x i then (1 : ℤ) else 0) quickExpandedPoly : ℝ) := by
  rw [eval_quickExpandedPoly]
  push_cast
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ :
      ∃ b0 b1 b2 b3 b4 : Bool, x = ![b0, b1, b2, b3, b4] :=
    ⟨x 0, x 1, x 2, x 3, x 4, by ext i; fin_cases i <;> rfl⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    · rw [fiveQubitIndexEquiv_vec]
      norm_num [quickHamiltonianDiag]

/-- Verification of the unnumbered `32 × 32` display (`main.tex:254-256`):
`quickHamiltonianMat = Matrix.diagonal quickHamiltonianDiag`. -/
theorem quickHamiltonianMat_eq_diagonal :
    quickHamiltonianMat = Matrix.diagonal quickHamiltonianDiag := by
  rw [quickHamiltonianMat_eq_eval_diag]
  congr 1
  funext k
  have hk := quickHamiltonianDiag_fiveQubitIndexEquiv (fiveQubitIndexEquiv.symm k)
  rw [Equiv.apply_symm_apply] at hk
  exact hk.symm

end QuickHamiltonianMatrix

/-! ### Ground-State Eigenvalue, Projector, and `QubitSpace 5` Bridge -/

section GroundStateAndOperator

private lemma isBinaryVec_boolIndicator (x : Fin 5 → Bool) :
    IsBinaryVec (fun i ↦ if x i then (1 : ℤ) else 0) :=
  (isBinaryVec_iff _).mpr fun i ↦ by cases x i <;> simp

/-- At index `10`, `quickHamiltonianDiag` attains `0` (`main.tex:254-256`, Eq. (11)). -/
@[simp]
theorem quickHamiltonianDiag_ten : quickHamiltonianDiag 10 = 0 := by
  rfl

/-- `quickHamiltonianDiag` is nonnegative on every computational-basis index `k : Fin 32`. -/
theorem quickHamiltonianDiag_nonneg (k : Fin 32) : 0 ≤ quickHamiltonianDiag k := by
  have hk := quickHamiltonianDiag_fiveQubitIndexEquiv (fiveQubitIndexEquiv.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [hk]
  exact Int.cast_nonneg (eval_quickExpandedPoly_nonneg (isBinaryVec_boolIndicator _))

/-- `quickHamiltonianDiag k = 0` if and only if `k = 10`. -/
theorem quickHamiltonianDiag_eq_zero_iff (k : Fin 32) :
    quickHamiltonianDiag k = 0 ↔ k = 10 := by
  have hk := quickHamiltonianDiag_fiveQubitIndexEquiv (fiveQubitIndexEquiv.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [hk, Int.cast_eq_zero, eval_quickExpandedPoly_eq_zero_iff (isBinaryVec_boolIndicator _)]
  constructor
  · intro h
    have hbool : fiveQubitIndexEquiv.symm k = quickSolutionBool := by
      ext i
      have hi := congrFun h i
      rw [← quickSolutionBool_toInt] at hi
      cases hb : fiveQubitIndexEquiv.symm k i <;> cases hs : quickSolutionBool i <;>
        simp [hb, hs] at hi ⊢
    rw [← Equiv.apply_symm_apply fiveQubitIndexEquiv k, hbool,
      fiveQubitIndexEquiv_quickSolutionBool]
  · intro h
    subst h
    have hsymm : fiveQubitIndexEquiv.symm (10 : Fin 32) = quickSolutionBool :=
      (Equiv.symm_apply_eq fiveQubitIndexEquiv).mpr fiveQubitIndexEquiv_quickSolutionBool.symm
    rw [hsymm, quickSolutionBool_toInt]

/-- Every index `k ≠ 10` has strictly positive eigenvalue in `quickHamiltonianDiag`. -/
theorem quickHamiltonianDiag_pos_of_ne_ten {k : Fin 32} (hk : k ≠ 10) :
    0 < quickHamiltonianDiag k :=
  lt_of_le_of_ne (quickHamiltonianDiag_nonneg k)
    (fun h ↦ hk ((quickHamiltonianDiag_eq_zero_iff k).mp h.symm))

/-- Diagonal entries of the Eq. (11) (`main.tex:262-264`) ground-state projector
(`1` at index `10`). -/
def groundStateProjectorDiag : Fin 32 → ℝ :=
  fun k ↦ if k = 10 then 1 else 0

/-- Definitional equality for `groundStateProjectorDiag`. -/
theorem groundStateProjectorDiag_def :
    groundStateProjectorDiag = fun k : Fin 32 ↦ if k = 10 then 1 else 0 := by
  rfl

/-- Evaluation of `groundStateProjectorDiag`. -/
@[simp, grind =]
theorem groundStateProjectorDiag_apply (k : Fin 32) :
    groundStateProjectorDiag k = if k = 10 then 1 else 0 := by
  rfl

/-- `groundStateProjectorDiag` matches the 32-entry vector from Eq. (11) (`main.tex:262-264`). -/
theorem groundStateProjectorDiag_eq_vecCons :
    groundStateProjectorDiag =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  ext k
  fin_cases k <;> rfl

/-- `32 × 32` ground-state projector matrix from Eq. (11) (`main.tex:262-264`). -/
def groundStateProjectorMat : Matrix (Fin 32) (Fin 32) ℝ :=
  Matrix.diagonal groundStateProjectorDiag

/-- Definitional equality for `groundStateProjectorMat`. -/
theorem groundStateProjectorMat_def :
    groundStateProjectorMat = Matrix.diagonal groundStateProjectorDiag := by
  rfl

/-- `groundStateProjectorMat` is an orthogonal projector: `P ^ 2 = P`. -/
theorem groundStateProjectorMat_sq :
    groundStateProjectorMat ^ 2 = groundStateProjectorMat := by
  rw [sq, groundStateProjectorMat_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = 10 <;> simp [hk]

/-- Trace of `groundStateProjectorMat` equals `1`. -/
theorem groundStateProjectorMat_trace : groundStateProjectorMat.trace = 1 := by
  rw [groundStateProjectorMat_def, Matrix.trace_diagonal]
  simp [groundStateProjectorDiag]

/-- `groundStateProjectorMat` projects onto the zero-energy ground-state subspace of
`quickHamiltonianMat`. -/
theorem quickHamiltonianMat_mul_groundStateProjectorMat :
    quickHamiltonianMat * groundStateProjectorMat = 0 := by
  rw [quickHamiltonianMat_eq_diagonal, groundStateProjectorMat_def, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_zero]
  congr 1
  funext k
  by_cases hk : k = 10 <;> simp [hk]

/-- 5-qubit diagonal Hamiltonian linear operator on `QubitSpace 5`. -/
def quickHamiltonianOp : QubitSpace 5 →ₗ[ℂ] QubitSpace 5 :=
  diagBasisOp (fun x ↦ quickHamiltonianDiag (fiveQubitIndexEquiv x))

/-- Definitional equality for `quickHamiltonianOp`. -/
theorem quickHamiltonianOp_def :
    quickHamiltonianOp = diagBasisOp (fun x ↦ quickHamiltonianDiag (fiveQubitIndexEquiv x)) := by
  rfl

/-- Coordinate evaluation of `quickHamiltonianOp`. -/
@[simp, grind =]
theorem quickHamiltonianOp_apply (ψ : QubitSpace 5) (x : Fin 5 → Bool) :
    (quickHamiltonianOp ψ).ofLp x =
      (quickHamiltonianDiag (fiveQubitIndexEquiv x) : ℂ) * ψ.ofLp x := by
  rfl

/-- `quickHamiltonianOp` equals the 12-term polynomial expression in the sitewise projectors
`binaryProjectorOp 0` through `binaryProjectorOp 4`. -/
theorem quickHamiltonianOp_eq_binaryProjectorOp_poly :
    let p₀ := binaryProjectorOp (0 : Fin 5)
    let p₁ := binaryProjectorOp (1 : Fin 5)
    let p₂ := binaryProjectorOp (2 : Fin 5)
    let p₃ := binaryProjectorOp (3 : Fin 5)
    let p₄ := binaryProjectorOp (4 : Fin 5)
    quickHamiltonianOp =
      (2 : ℂ) • (p₀ ∘ₗ p₁ ∘ₗ p₃ ∘ₗ p₄) - (2 : ℂ) • (p₀ ∘ₗ p₂ ∘ₗ p₃) -
        (2 : ℂ) • (p₁ ∘ₗ p₂ ∘ₗ p₄) - (2 : ℂ) • (p₁ ∘ₗ p₂) +
        (6 : ℂ) • (p₀ ∘ₗ p₁) - (3 : ℂ) • (p₀ ∘ₗ p₃) - (8 : ℂ) • (p₁ ∘ₗ p₃) +
        (p₁ ∘ₗ p₄) + (3 : ℂ) • p₁ + (4 : ℂ) • (p₂ ∘ₗ p₃) + p₂ + (4 : ℂ) • p₃ + LinearMap.id := by
  dsimp only
  ext ψ x
  simp only [quickHamiltonianOp_apply, binaryProjectorOp_eq_diagBasisOp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, diagBasisOp_apply, smul_eq_mul]
  rw [quickHamiltonianDiag_fiveQubitIndexEquiv, eval_quickExpandedPoly]
  push_cast
  ring

/-- `quickHamiltonianOp` is symmetric (Hermitian) on `QubitSpace 5`. -/
theorem isSymmetric_quickHamiltonianOp : quickHamiltonianOp.IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- `|0, 1, 0, 1, 0⟩` is an exact zero-energy ground state of `quickHamiltonianOp`. -/
theorem quickHamiltonianOp_ket_quickSolutionBool :
    quickHamiltonianOp (ket quickSolutionBool) = 0 := by
  rw [quickHamiltonianOp_def, diagBasisOp_ket, fiveQubitIndexEquiv_quickSolutionBool,
    quickHamiltonianDiag_ten, Complex.ofReal_zero, zero_smul]

/-- The quantum expectation value of `quickHamiltonianOp` is nonnegative in every state. -/
theorem expectationValue_quickHamiltonianOp_nonneg (ψ : QubitSpace 5) :
    0 ≤ expectationValue quickHamiltonianOp ψ := by
  rw [quickHamiltonianOp_def, expectationValue_diagBasisOp_eq_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  exact mul_nonneg (quickHamiltonianDiag_nonneg _) (bornProb_nonneg ψ x)

/-- Among computational basis states `|x⟩`, `expectationValue quickHamiltonianOp |x⟩ = 0` iff
`x = quickSolutionBool`. -/
theorem expectationValue_quickHamiltonianOp_ket_eq_zero_iff (x : Fin 5 → Bool) :
    expectationValue quickHamiltonianOp (ket x) = 0 ↔ x = quickSolutionBool := by
  rw [quickHamiltonianOp_def, expectationValue_diagBasisOp_ket, quickHamiltonianDiag_eq_zero_iff,
    ← fiveQubitIndexEquiv_quickSolutionBool, fiveQubitIndexEquiv.apply_eq_iff_eq]

/-- A state `ψ : QubitSpace 5` has zero energy expectation value under `quickHamiltonianOp` iff all
amplitudes away from `quickSolutionBool` vanish. -/
theorem expectationValue_quickHamiltonianOp_eq_zero_iff (ψ : QubitSpace 5) :
    expectationValue quickHamiltonianOp ψ = 0 ↔ ∀ x ≠ quickSolutionBool, ψ.ofLp x = 0 := by
  rw [quickHamiltonianOp_def, expectationValue_diagBasisOp_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      mul_nonneg (quickHamiltonianDiag_nonneg _) (bornProb_nonneg ψ x))]
  constructor
  · intro h x hx
    have hterm := h x (Finset.mem_univ x)
    have hpos : 0 < quickHamiltonianDiag (fiveQubitIndexEquiv x) :=
      quickHamiltonianDiag_pos_of_ne_ten
        (by rwa [← fiveQubitIndexEquiv_quickSolutionBool, ne_eq,
          fiveQubitIndexEquiv.apply_eq_iff_eq])
    rcases mul_eq_zero.mp hterm with hd | hprob
    · exact absurd hd hpos.ne'
    · rw [bornProb_apply, sq_eq_zero_iff, norm_eq_zero] at hprob
      exact hprob
  · intro h x _
    by_cases hx : x = quickSolutionBool
    · subst hx
      simp
    · simp [bornProb_apply, h x hx]

/-- A state `ψ : QubitSpace 5` satisfies `quickHamiltonianOp ψ = 0` iff all amplitudes away from
`quickSolutionBool` vanish. -/
theorem quickHamiltonianOp_eq_zero_iff (ψ : QubitSpace 5) :
    quickHamiltonianOp ψ = 0 ↔ ∀ x ≠ quickSolutionBool, ψ.ofLp x = 0 := by
  constructor
  · intro h x hx
    have hcoord := congrArg (fun φ : QubitSpace 5 ↦ φ.ofLp x) h
    simp only [quickHamiltonianOp_apply, WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero] at hcoord
    have hpos : 0 < quickHamiltonianDiag (fiveQubitIndexEquiv x) :=
      quickHamiltonianDiag_pos_of_ne_ten
        (by rwa [← fiveQubitIndexEquiv_quickSolutionBool, ne_eq,
          fiveQubitIndexEquiv.apply_eq_iff_eq])
    exact hcoord.resolve_left (by exact_mod_cast hpos.ne')
  · intro h
    ext x
    by_cases hx : x = quickSolutionBool
    · subst hx; simp
    · simp [h x hx]

/-- Uniqueness of the ground-state eigenspace on `QubitSpace 5`: a normalized state `ψ` has zero
expected energy iff `ψ` is a unit-modulus scalar multiple of `|0, 1, 0, 1, 0⟩`. -/
theorem groundState_unique_of_isNormalizedState {ψ : QubitSpace 5} (hψ : IsNormalizedState ψ) :
    expectationValue quickHamiltonianOp ψ = 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • ket quickSolutionBool := by
  rw [expectationValue_quickHamiltonianOp_eq_zero_iff]
  constructor
  · intro hzero
    have heq : ψ = ψ.ofLp quickSolutionBool • ket quickSolutionBool := by
      ext x
      by_cases hx : x = quickSolutionBool
      · subst hx; simp
      · simp [hzero x hx, hx]
    refine ⟨ψ.ofLp quickSolutionBool, ?_, heq⟩
    have hnorm : ‖ψ‖ = ‖ψ.ofLp quickSolutionBool‖ := by
      conv_lhs => rw [heq]
      rw [norm_smul, norm_ket, mul_one]
    rw [← hnorm, (isNormalizedState_iff ψ).mp hψ]
  · rintro ⟨c, _, rfl⟩ x hx
    simp [hx]

end GroundStateAndOperator

end Papers.arxiv_1508_04816
