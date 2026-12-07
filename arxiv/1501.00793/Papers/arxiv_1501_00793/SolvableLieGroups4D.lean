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

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Geometry.Manifold.Instances.Quotient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-dimensional unimodular solvable Lie groups, closed quotients, and separable ODE helpers

This module constructs the Lie-theoretic, manifold, and analytic infrastructure for the
four-dimensional solvable geometries studied in Songbo Hou, *Quasi-convergence of the Ricci flow
on locally homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved with standard Lean
axioms:

1. **Unimodular 4D solvable semidirect-product Lie groups `ℝ³ ⋊ ℝ` (classes A1–A6)**:
   Using `TauCeti.SemidirectProdR (-opOfMat3 P)` on `EuclideanSpace ℝ (Fin 3) × ℝ`, every `3 × 3`
   real matrix `P` defines a simply connected real-analytic 4-dimensional solvable Lie group
   `SemidirectR3R P` with canonical Lie algebra basis `solvBasis4 P` (`X₁, X₂, X₃, X₄`) satisfying
   `⁅Xᵢ, Xⱼ⁆ = 0` (`1 ≤ i, j ≤ 3`) and `⁅Xᵢ, X₄⁆ = ∑ⱼ Pᵢⱼ Xⱼ`. We prove the exact unimodularity
   criterion `LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P)) ↔ P.trace = 0`
   and instantiate all six unimodular solvable classes `GroupA1`, `GroupA2 k`, `GroupA3 k`,
   `GroupA4`, `GroupA5`, and `GroupA6` together with their canonical bases and Lie brackets.

2. **Closed non-abelian locally homogeneous 4-manifold witness (`CompactManifoldA4`)**:
   On the nilpotent non-abelian group `GroupA4` (`Nil³ × ℝ`), we prove nilpotency of the
   derivation `N4`, derive the exact polynomial exponential law `expOp N4 t u = u + t • N4 u`,
   construct the cocompact integral lattice `LatticeA4 : Subgroup GroupA4`, prove its left action
   is free, smooth, and properly discontinuous, and establish that the orbit quotient
   `CompactManifoldA4` is a smooth Hausdorff compact 4-manifold (`CompactSpace CompactManifoldA4`)
   equipped with a `C^∞` local diffeomorphism covering from `GroupA4`.

3. **Smooth 1D separable-ODE monotone-integral inversion**:
   We prove general smooth global-forward existence and asymptotic-limit theorems
   `exists_contDiffOn_ode_of_pos_rate`, `exists_contDiffOn_ode_tendsto_top_of_neg_rate`, and
   `exists_contDiffOn_ode_tendsto_lt_of_pos_rate` for separable autonomous scalar ODEs
   `du/dt = ±f(u)` via fundamental-theorem-of-calculus inversion on `OpenPartialHomeomorph ℝ ℝ`.

## Main declarations

* `Papers.«arxiv-1501.00793».E3`, `Papers.«arxiv-1501.00793».I4Solv`,
  `Papers.«arxiv-1501.00793».stdBasisE3`, `Papers.«arxiv-1501.00793».opOfMat3`,
  `Papers.«arxiv-1501.00793».SemidirectR3R`, `Papers.«arxiv-1501.00793».solvBasis4`,
  `Papers.«arxiv-1501.00793».solvStructConst`, `Papers.«arxiv-1501.00793».bracket_solvBasis4`,
  `Papers.«arxiv-1501.00793».isUnimodular_semidirectR3R_iff`.
* `Papers.«arxiv-1501.00793».GroupA1`–`Papers.«arxiv-1501.00793».GroupA6` and canonical bases
  `Papers.«arxiv-1501.00793».basisA1`–`Papers.«arxiv-1501.00793».basisA6`.
* `Papers.«arxiv-1501.00793».N4`, `Papers.«arxiv-1501.00793».expOp_N4_apply`,
  `Papers.«arxiv-1501.00793».LatticeA4`, `Papers.«arxiv-1501.00793».CompactManifoldA4`,
  `Papers.«arxiv-1501.00793».instCompactSpaceCompactManifoldA4`.
* `Papers.«arxiv-1501.00793».exists_contDiffOn_ode_of_pos_rate`,
  `Papers.«arxiv-1501.00793».exists_contDiffOn_ode_tendsto_top_of_neg_rate`,
  `Papers.«arxiv-1501.00793».exists_contDiffOn_ode_tendsto_lt_of_pos_rate`,
  `Papers.«arxiv-1501.00793».exists_contDiffOn_ode_tendsto_lt_of_pos_rate_Iio`.

## Source correspondence

* `main.tex`, Section 1 (unimodular 4-dimensional Lie groups of
  category A and locally homogeneous closed 4-manifolds) and Sections 2–7 (classes **A1**–**A6**
  characteristic Lie brackets and separable Ricci flow ODEs).

## Formalization Notes

None in this module.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1501_00793

/-! ### 1. Four-dimensional solvable semidirect-product Lie groups A1–A6 (`ℝ³ ⋊ ℝ`) -/

/-- Three-dimensional Euclidean horizontal fiber `ℝ³` of a 4D solvable semidirect product. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Model with corners `𝓘(ℝ, ℝ³ × ℝ)` for 4-dimensional solvable semidirect-product Lie groups. -/
abbrev I4Solv : ModelWithCorners ℝ (E3 × ℝ) (E3 × ℝ) := 𝓘(ℝ, E3 × ℝ)

/-- Standard orthonormal basis vectors `e₀, e₁, e₂` of `E3 = EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisE3 (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

theorem stdBasisE3_def (i : Fin 3) : stdBasisE3 i = EuclideanSpace.single i (1 : ℝ) := (rfl)

@[simp, grind =] theorem stdBasisE3_apply (i j : Fin 3) :
    stdBasisE3 i j = if j = i then 1 else 0 := by simp [stdBasisE3, EuclideanSpace.single]

/-- Continuous linear operator on `E3` associated to a `3 × 3` real matrix `P` so that
`opOfMat3 P (stdBasisE3 i) = ∑ j, P i j • stdBasisE3 j`. -/
def opOfMat3 (P : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    P i j • ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (stdBasisE3 j)

theorem opOfMat3_def (P : Matrix (Fin 3) (Fin 3) ℝ) :
    opOfMat3 P = ∑ i : Fin 3, ∑ j : Fin 3,
      P i j • ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (stdBasisE3 j) := (rfl)

@[simp, grind =] theorem opOfMat3_apply_coord (P : Matrix (Fin 3) (Fin 3) ℝ) (u : E3) (j : Fin 3) :
    opOfMat3 P u j = ∑ i : Fin 3, P i j * u i := by
  have hcoord : ∀ v : E3, v j = EuclideanSpace.proj j v := fun _ ↦ rfl
  rw [hcoord, opOfMat3_def, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, map_sum, Finset.sum_eq_single j]
  · change P i j * (u i * stdBasisE3 j j) = P i j * u i; simp
  · intro k _ hkj; change P i k * (u i * stdBasisE3 k j) = 0; simp [hkj.symm]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

@[simp] theorem opOfMat3_stdBasisE3 (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    opOfMat3 P (stdBasisE3 i) = ∑ j : Fin 3, P i j • stdBasisE3 j := by
  ext k
  rw [opOfMat3_apply_coord]
  have hrhs : (∑ j : Fin 3, P i j • stdBasisE3 j) k = ∑ j : Fin 3, P i j * stdBasisE3 j k := by
    have hproj : ∀ v : E3, v k = EuclideanSpace.proj k v := fun _ ↦ rfl
    rw [hproj, map_sum]; rfl
  rw [hrhs, Finset.sum_eq_single i, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  · intro j _ hji; simp [hji]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

@[simp] theorem opOfMat3_zero : opOfMat3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by ext u j; simp

/-- Simply connected real-analytic 4-dimensional solvable Lie group `ℝ³ ⋊_{-P} ℝ` whose canonical
left-invariant frame `(X₁, X₂, X₃, X₄)` satisfies `⁅Xᵢ, X₄⁆ = ∑ⱼ Pᵢⱼ Xⱼ`. -/
abbrev SemidirectR3R (P : Matrix (Fin 3) (Fin 3) ℝ) : Type :=
  TauCeti.SemidirectProdR (-opOfMat3 P)

/-- `SemidirectR3R P` is a locally compact topological space, being homeomorphic to `ℝ³ × ℝ`. -/
instance instLocallyCompactSpaceSemidirectR3R (P : Matrix (Fin 3) (Fin 3) ℝ) :
    LocallyCompactSpace (SemidirectR3R P) :=
  (TauCeti.SemidirectProdR.toProdDiffeomorph (-opOfMat3 P)).toHomeomorph
    |>.isClosedEmbedding.locallyCompactSpace

/-- `SemidirectR3R P` is a topological group via its real-analytic Lie group structure. -/
instance instIsTopologicalGroupSemidirectR3R (P : Matrix (Fin 3) (Fin 3) ℝ) :
    IsTopologicalGroup (SemidirectR3R P) :=
  topologicalGroup_of_lieGroup I4Solv ω

/-- Coordinate linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (E3 × ℝ)` splitting off the 4th coordinate. -/
def fin4EquivE3ProdR : (Fin 4 → ℝ) ≃ₗ[ℝ] (E3 × ℝ) where
  toFun c := ((EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i : Fin 3 ↦ c i.castSucc), c 3)
  invFun p k := if hk : k.val < 3 then p.1 ⟨k.val, hk⟩ else p.2
  map_add' c d := by
    ext i
    · change c i.castSucc + d i.castSucc = c i.castSucc + d i.castSucc; rfl
    · rfl
  map_smul' r c := by
    ext i
    · change r * c i.castSucc = r * c i.castSucc; rfl
    · rfl
  left_inv c := by ext k; fin_cases k <;> rfl
  right_inv p := by
    ext i
    · fin_cases i <;> rfl
    · change (if hk : (3 : ℕ) < 3 then p.1 ⟨3, hk⟩ else p.2) = p.2; simp

/-- Canonical 4-element basis `(X₁, X₂, X₃, X₄)` of `GroupLieAlgebra I4Solv (SemidirectR3R P)`,
mapping `0, 1, 2` to the horizontal generators `horizLie (-opOfMat3 P) (stdBasisE3 i)` and `3` to
the vertical generator `reebLie (-opOfMat3 P)`. -/
def solvBasis4 (P : Matrix (Fin 3) (Fin 3) ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P)) :=
  (Pi.basisFun ℝ (Fin 4)).map
    (fin4EquivE3ProdR.trans (TauCeti.SemidirectProdR.ofProd (-opOfMat3 P)).toLinearEquiv)

theorem solvBasis4_def (P : Matrix (Fin 3) (Fin 3) ℝ) :
    solvBasis4 P = (Pi.basisFun ℝ (Fin 4)).map
      (fin4EquivE3ProdR.trans (TauCeti.SemidirectProdR.ofProd (-opOfMat3 P)).toLinearEquiv) := (rfl)

theorem solvBasis4_castSucc (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    solvBasis4 P i.castSucc = TauCeti.SemidirectProdR.horizLie (-opOfMat3 P) (stdBasisE3 i) := by
  rw [solvBasis4_def, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, TauCeti.SemidirectProdR.horizLie_def]
  refine congrArg (TauCeti.SemidirectProdR.ofProd (-opOfMat3 P)) (Prod.ext ?_ ?_)
  · ext j; fin_cases i <;> fin_cases j <;> simp [fin4EquivE3ProdR, stdBasisE3]
  · fin_cases i <;> simp [fin4EquivE3ProdR]

theorem solvBasis4_zero (P : Matrix (Fin 3) (Fin 3) ℝ) :
    solvBasis4 P 0 = TauCeti.SemidirectProdR.horizLie (-opOfMat3 P) (stdBasisE3 0) :=
  solvBasis4_castSucc P 0

theorem solvBasis4_one (P : Matrix (Fin 3) (Fin 3) ℝ) :
    solvBasis4 P 1 = TauCeti.SemidirectProdR.horizLie (-opOfMat3 P) (stdBasisE3 1) :=
  solvBasis4_castSucc P 1

theorem solvBasis4_two (P : Matrix (Fin 3) (Fin 3) ℝ) :
    solvBasis4 P 2 = TauCeti.SemidirectProdR.horizLie (-opOfMat3 P) (stdBasisE3 2) :=
  solvBasis4_castSucc P 2

theorem solvBasis4_three (P : Matrix (Fin 3) (Fin 3) ℝ) :
    solvBasis4 P 3 = TauCeti.SemidirectProdR.reebLie (-opOfMat3 P) := by
  rw [solvBasis4_def, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, TauCeti.SemidirectProdR.reebLie_def]
  refine congrArg (TauCeti.SemidirectProdR.ofProd (-opOfMat3 P)) (Prod.ext ?_ rfl)
  ext j; fin_cases j <;> simp [fin4EquivE3ProdR]

theorem bracket_solvBasis4_castSucc_castSucc (P : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ⁅solvBasis4 P i.castSucc, solvBasis4 P j.castSucc⁆ = 0 := by
  rw [solvBasis4_castSucc, solvBasis4_castSucc, TauCeti.SemidirectProdR.bracket_horizLie_horizLie]

@[simp] theorem bracket_solvBasis4_zero_one (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 0, solvBasis4 P 1⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 0 1
@[simp] theorem bracket_solvBasis4_zero_two (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 0, solvBasis4 P 2⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 0 2
@[simp] theorem bracket_solvBasis4_one_zero (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 1, solvBasis4 P 0⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 1 0
@[simp] theorem bracket_solvBasis4_one_two (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 1, solvBasis4 P 2⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 1 2
@[simp] theorem bracket_solvBasis4_two_zero (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 2, solvBasis4 P 0⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 2 0
@[simp] theorem bracket_solvBasis4_two_one (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ⁅solvBasis4 P 2, solvBasis4 P 1⁆ = 0 := bracket_solvBasis4_castSucc_castSucc P 2 1

theorem bracket_solvBasis4_castSucc_three (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    ⁅solvBasis4 P i.castSucc, solvBasis4 P 3⁆ =
      ∑ j : Fin 3, P i j • solvBasis4 P j.castSucc := by
  rw [solvBasis4_castSucc, solvBasis4_three, TauCeti.SemidirectProdR.bracket_horizLie_reebLie,
    neg_apply, TauCeti.SemidirectProdR.horizLie_neg, neg_neg, opOfMat3_stdBasisE3,
    Fin.sum_univ_three, TauCeti.SemidirectProdR.horizLie_add,
    TauCeti.SemidirectProdR.horizLie_add, TauCeti.SemidirectProdR.horizLie_smul,
    TauCeti.SemidirectProdR.horizLie_smul, TauCeti.SemidirectProdR.horizLie_smul]
  simp only [Fin.sum_univ_three, solvBasis4_castSucc]

private theorem bracket_solvBasis4_row_eq {P : Matrix (Fin 3) (Fin 3) ℝ} (i : Fin 3) (i' : Fin 4)
    (hi : i.castSucc = i') (a b c : ℝ) (h0 : P i 0 = a) (h1 : P i 1 = b) (h2 : P i 2 = c) :
    ⁅solvBasis4 P i', solvBasis4 P 3⁆ =
      a • solvBasis4 P 0 + b • solvBasis4 P 1 + c • solvBasis4 P 2 := by
  rw [← hi, bracket_solvBasis4_castSucc_three, Fin.sum_univ_three, h0, h1, h2]; rfl

theorem bracket_solvBasis4_three_castSucc (P : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    ⁅solvBasis4 P 3, solvBasis4 P j.castSucc⁆ =
      -∑ k : Fin 3, P j k • solvBasis4 P k.castSucc := by
  rw [← lie_skew, bracket_solvBasis4_castSucc_three]

/-- Structure constants `c_{ij}^k` of `GroupLieAlgebra I4Solv (SemidirectR3R P)` in the canonical
basis `solvBasis4 P`: `⁅solvBasis4 P i, solvBasis4 P j⁆ = ∑ k, solvStructConst P i j k • X_k`. -/
def solvStructConst (P : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 4) : ℝ :=
  if hk : k.val < 3 then
    if hi : i.val < 3 then
      if j = 3 then P ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
    else if hj : j.val < 3 then
      -P ⟨j.val, hj⟩ ⟨k.val, hk⟩
    else 0
  else 0

theorem solvStructConst_def (P : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 4) :
    solvStructConst P i j k =
      if hk : k.val < 3 then
        if hi : i.val < 3 then
          if j = 3 then P ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
        else if hj : j.val < 3 then
          -P ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else 0
      else 0 := (rfl)

@[simp] theorem solvStructConst_three_right (P : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) :
    solvStructConst P i j 3 = 0 := by simp [solvStructConst]

@[simp] theorem solvStructConst_self (P : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 4) :
    solvStructConst P i i k = 0 := by fin_cases i <;> fin_cases k <;> simp [solvStructConst]

/-- General structure-constant expansion of the Lie bracket on `SemidirectR3R P` in `solvBasis4`. -/
theorem bracket_solvBasis4 (P : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) :
    ⁅solvBasis4 P i, solvBasis4 P j⁆ =
      ∑ k : Fin 4, solvStructConst P i j k • solvBasis4 P k := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [solvStructConst]
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [solvStructConst]
  | 0, 3 =>
    rw [bracket_solvBasis4_row_eq 0 0 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]
  | 1, 3 =>
    rw [bracket_solvBasis4_row_eq 1 1 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]
  | 2, 3 =>
    rw [bracket_solvBasis4_row_eq 2 2 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]
  | 3, 0 =>
    rw [← lie_skew, bracket_solvBasis4_row_eq 0 0 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]; abel
  | 3, 1 =>
    rw [← lie_skew, bracket_solvBasis4_row_eq 1 1 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]; abel
  | 3, 2 =>
    rw [← lie_skew, bracket_solvBasis4_row_eq 2 2 rfl _ _ _ rfl rfl rfl, Fin.sum_univ_four]
    simp [solvStructConst]; abel

@[simp] theorem repr_bracket_solvBasis4 (P : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 4) :
    (solvBasis4 P).repr ⁅solvBasis4 P i, solvBasis4 P j⁆ k = solvStructConst P i j k := by
  rw [bracket_solvBasis4, Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul,
    map_smul, map_smul]
  fin_cases k <;> simp

theorem traceAd_solvBasis4_castSucc (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    LieAlgebra.traceAd ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P))
      (solvBasis4 P i.castSucc) = 0 := by
  rw [LieAlgebra.traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ (solvBasis4 P)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
    repr_bracket_solvBasis4]
  fin_cases i <;> simp [Fin.sum_univ_four, solvStructConst]

theorem traceAd_solvBasis4_three (P : Matrix (Fin 3) (Fin 3) ℝ) :
    LieAlgebra.traceAd ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P)) (solvBasis4 P 3) =
      -P.trace := by
  rw [LieAlgebra.traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ (solvBasis4 P)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
    repr_bracket_solvBasis4, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [solvStructConst]; ring

/-- `SemidirectR3R P` has unimodular Lie algebra if and only if `P.trace = 0`. -/
theorem isUnimodular_semidirectR3R_iff (P : Matrix (Fin 3) (Fin 3) ℝ) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P)) ↔ P.trace = 0 := by
  rw [LieAlgebra.isUnimodular_iff_traceAd_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ (solvBasis4 P).ext fun k ↦ ?_⟩
  · have h3 := LinearMap.congr_fun h (solvBasis4 P 3)
    rw [LinearMap.zero_apply, traceAd_solvBasis4_three, neg_eq_zero] at h3
    exact h3
  · rw [LinearMap.zero_apply]
    match k with
    | 0 => exact traceAd_solvBasis4_castSucc P 0
    | 1 => exact traceAd_solvBasis4_castSucc P 1
    | 2 => exact traceAd_solvBasis4_castSucc P 2
    | 3 => rw [traceAd_solvBasis4_three, h, neg_zero]

/-- Sufficient condition for unimodularity of `SemidirectR3R P`: vanishing matrix trace. -/
theorem isUnimodular_semidirectR3R {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.trace = 0) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (SemidirectR3R P)) :=
  (isUnimodular_semidirectR3R_iff P).mpr hP

/-! #### Concrete unimodular 4D solvable Lie groups A1–A6 -/

/-- Structure-constant matrix `P = 0` for class **A1** (`ℝ⁴`, all Lie brackets zero). -/
def matA1 : Matrix (Fin 3) (Fin 3) ℝ := 0

theorem matA1_def : matA1 = 0 := (rfl)
@[simp, grind =] theorem matA1_apply (i j : Fin 3) : matA1 i j = 0 := (rfl)
@[simp] theorem trace_matA1 : matA1.trace = 0 := by simp [matA1]

/-- Simply connected 4D unimodular abelian Lie group of class **A1**. -/
abbrev GroupA1 : Type := SemidirectR3R matA1
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA1`. -/
abbrev basisA1 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA1) := solvBasis4 matA1

instance instIsUnimodularGroupA1 :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA1) :=
  isUnimodular_semidirectR3R trace_matA1

theorem isUnimodular_groupA1 : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA1) :=
  inferInstance

@[simp, grind =] theorem solvStructConst_matA1 (i j k : Fin 4) :
    solvStructConst matA1 i j k = 0 := by simp [solvStructConst]
@[simp] theorem bracket_basisA1 (i j : Fin 4) : ⁅basisA1 i, basisA1 j⁆ = 0 := by
  rw [bracket_solvBasis4]; simp

/-- Diagonal trace-free matrix `P = diag(k, -k - 1, 1)` for class **A2** (`k : ℝ`). -/
def matA2 (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => k | 1, 1 => -k - 1 | 2, 2 => 1 | _, _ => 0

theorem matA2_def (k : ℝ) :
    matA2 k = Matrix.of fun i j ↦
      match i, j with | 0, 0 => k | 1, 1 => -k - 1 | 2, 2 => 1 | _, _ => 0 := (rfl)
@[simp] theorem trace_matA2 (k : ℝ) : (matA2 k).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, matA2]; ring

/-- Simply connected 4D unimodular solvable Lie group of class **A2** with parameter `k : ℝ`. -/
abbrev GroupA2 (k : ℝ) : Type := SemidirectR3R (matA2 k)
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA2 k`. -/
abbrev basisA2 (k : ℝ) : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv (GroupA2 k)) :=
  solvBasis4 (matA2 k)

instance instIsUnimodularGroupA2 (k : ℝ) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (GroupA2 k)) :=
  isUnimodular_semidirectR3R (trace_matA2 k)

theorem isUnimodular_groupA2 (k : ℝ) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (GroupA2 k)) := inferInstance

@[simp] theorem bracket_basisA2_zero_three (k : ℝ) :
    ⁅basisA2 k 0, basisA2 k 3⁆ = k • basisA2 k 0 := by
  simpa only [zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA2 k) 0 0 rfl k 0 0 rfl rfl rfl
@[simp] theorem bracket_basisA2_one_three (k : ℝ) :
    ⁅basisA2 k 1, basisA2 k 3⁆ = (-k - 1) • basisA2 k 1 := by
  simpa only [zero_smul, zero_add, add_zero] using
    bracket_solvBasis4_row_eq (P := matA2 k) 1 1 rfl 0 (-k - 1) 0 rfl rfl rfl
@[simp] theorem bracket_basisA2_two_three (k : ℝ) :
    ⁅basisA2 k 2, basisA2 k 3⁆ = basisA2 k 2 := by
  simpa only [zero_smul, one_smul, zero_add] using
    bracket_solvBasis4_row_eq (P := matA2 k) 2 2 rfl 0 0 1 rfl rfl rfl
@[simp] theorem bracket_basisA2_three_zero (k : ℝ) :
    ⁅basisA2 k 3, basisA2 k 0⁆ = -(k • basisA2 k 0) := by
  rw [← lie_skew, bracket_basisA2_zero_three]
@[simp] theorem bracket_basisA2_three_one (k : ℝ) :
    ⁅basisA2 k 3, basisA2 k 1⁆ = -((-k - 1) • basisA2 k 1) := by
  rw [← lie_skew, bracket_basisA2_one_three]
@[simp] theorem bracket_basisA2_three_two (k : ℝ) :
    ⁅basisA2 k 3, basisA2 k 2⁆ = -basisA2 k 2 := by rw [← lie_skew, bracket_basisA2_two_three]

/-- Structure-constant matrix for class **A3** (`k : ℝ`):
`[X₁, X₄] = k X₁ + X₂`, `[X₂, X₄] = -X₁ + k X₂`, `[X₃, X₄] = -2 k X₃`. -/
def matA3 (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => k | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => k | 2, 2 => -2 * k | _, _ => 0

theorem matA3_def (k : ℝ) :
    matA3 k = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => k | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => k | 2, 2 => -2 * k | _, _ => 0 := (rfl)
@[simp] theorem trace_matA3 (k : ℝ) : (matA3 k).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, matA3]; ring

/-- Simply connected 4D unimodular solvable Lie group of class **A3** with parameter `k : ℝ`. -/
abbrev GroupA3 (k : ℝ) : Type := SemidirectR3R (matA3 k)
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA3 k`. -/
abbrev basisA3 (k : ℝ) : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv (GroupA3 k)) :=
  solvBasis4 (matA3 k)

instance instIsUnimodularGroupA3 (k : ℝ) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (GroupA3 k)) :=
  isUnimodular_semidirectR3R (trace_matA3 k)

theorem isUnimodular_groupA3 (k : ℝ) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv (GroupA3 k)) := inferInstance

@[simp] theorem bracket_basisA3_zero_three (k : ℝ) :
    ⁅basisA3 k 0, basisA3 k 3⁆ = k • basisA3 k 0 + basisA3 k 1 := by
  simpa only [one_smul, zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA3 k) 0 0 rfl k 1 0 rfl rfl rfl
@[simp] theorem bracket_basisA3_one_three (k : ℝ) :
    ⁅basisA3 k 1, basisA3 k 3⁆ = -basisA3 k 0 + k • basisA3 k 1 := by
  simpa only [neg_smul, one_smul, zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA3 k) 1 1 rfl (-1) k 0 rfl rfl rfl
@[simp] theorem bracket_basisA3_two_three (k : ℝ) :
    ⁅basisA3 k 2, basisA3 k 3⁆ = (-2 * k) • basisA3 k 2 := by
  simpa only [zero_smul, zero_add] using
    bracket_solvBasis4_row_eq (P := matA3 k) 2 2 rfl 0 0 (-2 * k) rfl rfl rfl
@[simp] theorem bracket_basisA3_three_zero (k : ℝ) :
    ⁅basisA3 k 3, basisA3 k 0⁆ = -(k • basisA3 k 0 + basisA3 k 1) := by
  rw [← lie_skew, bracket_basisA3_zero_three]
@[simp] theorem bracket_basisA3_three_one (k : ℝ) :
    ⁅basisA3 k 3, basisA3 k 1⁆ = -(-basisA3 k 0 + k • basisA3 k 1) := by
  rw [← lie_skew, bracket_basisA3_one_three]
@[simp] theorem bracket_basisA3_three_two (k : ℝ) :
    ⁅basisA3 k 3, basisA3 k 2⁆ = -((-2 * k) • basisA3 k 2) := by
  rw [← lie_skew, bracket_basisA3_two_three]

/-- Structure-constant matrix for class **A4** (`Nil³ × ℝ`): `[X₁, X₄] = X₂`, all others `0`. -/
def matA4 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | _, _ => 0

theorem matA4_def :
    matA4 = Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | _, _ => 0 := (rfl)
@[simp] theorem trace_matA4 : matA4.trace = 0 := by simp [Matrix.trace, matA4]

/-- Simply connected 4D unimodular nilpotent Lie group of class **A4** (`Nil³ × ℝ`). -/
abbrev GroupA4 : Type := SemidirectR3R matA4
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA4`. -/
abbrev basisA4 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA4) := solvBasis4 matA4

instance instIsUnimodularGroupA4 :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA4) :=
  isUnimodular_semidirectR3R trace_matA4

theorem isUnimodular_groupA4 : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA4) :=
  inferInstance

@[simp] theorem bracket_basisA4_zero_three : ⁅basisA4 0, basisA4 3⁆ = basisA4 1 := by
  simpa only [zero_smul, one_smul, zero_add, add_zero] using
    bracket_solvBasis4_row_eq (P := matA4) 0 0 rfl 0 1 0 rfl rfl rfl
@[simp] theorem bracket_basisA4_one_three : ⁅basisA4 1, basisA4 3⁆ = 0 := by
  simpa only [zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA4) 1 1 rfl 0 0 0 rfl rfl rfl
@[simp] theorem bracket_basisA4_two_three : ⁅basisA4 2, basisA4 3⁆ = 0 := by
  simpa only [zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA4) 2 2 rfl 0 0 0 rfl rfl rfl
@[simp] theorem bracket_basisA4_three_zero : ⁅basisA4 3, basisA4 0⁆ = -basisA4 1 := by
  rw [← lie_skew, bracket_basisA4_zero_three]
@[simp] theorem bracket_basisA4_three_one : ⁅basisA4 3, basisA4 1⁆ = 0 := by
  rw [← lie_skew, bracket_basisA4_one_three, neg_zero]
@[simp] theorem bracket_basisA4_three_two : ⁅basisA4 3, basisA4 2⁆ = 0 := by
  rw [← lie_skew, bracket_basisA4_two_three, neg_zero]

/-- `GroupA4` has a genuinely non-abelian Lie algebra: `⁅X₁, X₄⁆ = X₂ ≠ 0`. -/
theorem bracket_basisA4_zero_three_ne_zero : ⁅basisA4 0, basisA4 3⁆ ≠ 0 := by
  rw [bracket_basisA4_zero_three]; exact basisA4.ne_zero 1

/-- Structure-constant matrix for class **A5**:
`[X₁, X₄] = (1/2) X₁ + X₂`, `[X₂, X₄] = (1/2) X₂`, `[X₃, X₄] = -X₃`. -/
def matA5 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 1 => 1 / 2 | 2, 2 => -1 | _, _ => 0

theorem matA5_def :
    matA5 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 1 => 1 / 2 | 2, 2 => -1 | _, _ => 0 := (rfl)
@[simp] theorem trace_matA5 : matA5.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, matA5]; norm_num

/-- Simply connected 4D unimodular solvable Lie group of class **A5**. -/
abbrev GroupA5 : Type := SemidirectR3R matA5
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA5`. -/
abbrev basisA5 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA5) := solvBasis4 matA5

instance instIsUnimodularGroupA5 :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA5) :=
  isUnimodular_semidirectR3R trace_matA5

theorem isUnimodular_groupA5 : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA5) :=
  inferInstance

@[simp] theorem bracket_basisA5_zero_three :
    ⁅basisA5 0, basisA5 3⁆ = (1 / 2 : ℝ) • basisA5 0 + basisA5 1 := by
  simpa only [one_smul, zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA5) 0 0 rfl (1 / 2) 1 0 rfl rfl rfl
@[simp] theorem bracket_basisA5_one_three : ⁅basisA5 1, basisA5 3⁆ = (1 / 2 : ℝ) • basisA5 1 := by
  simpa only [zero_smul, zero_add, add_zero] using
    bracket_solvBasis4_row_eq (P := matA5) 1 1 rfl 0 (1 / 2) 0 rfl rfl rfl
@[simp] theorem bracket_basisA5_two_three : ⁅basisA5 2, basisA5 3⁆ = -basisA5 2 := by
  simpa only [zero_smul, neg_smul, one_smul, zero_add] using
    bracket_solvBasis4_row_eq (P := matA5) 2 2 rfl 0 0 (-1) rfl rfl rfl
@[simp] theorem bracket_basisA5_three_zero :
    ⁅basisA5 3, basisA5 0⁆ = -((1 / 2 : ℝ) • basisA5 0 + basisA5 1) := by
  rw [← lie_skew, bracket_basisA5_zero_three]
@[simp] theorem bracket_basisA5_three_one :
    ⁅basisA5 3, basisA5 1⁆ = -((1 / 2 : ℝ) • basisA5 1) := by
  rw [← lie_skew, bracket_basisA5_one_three]
@[simp] theorem bracket_basisA5_three_two : ⁅basisA5 3, basisA5 2⁆ = basisA5 2 := by
  rw [← lie_skew, bracket_basisA5_two_three, neg_neg]

/-- Structure-constant matrix for class **A6** (`Nil⁴`):
`[X₁, X₄] = X₂`, `[X₂, X₄] = X₃`, `[X₃, X₄] = 0`. -/
def matA6 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0

theorem matA6_def :
    matA6 = Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0 := (rfl)
@[simp] theorem trace_matA6 : matA6.trace = 0 := by simp [Matrix.trace, matA6]

/-- Simply connected 4D unimodular filiform nilpotent Lie group of class **A6** (`Nil⁴`). -/
abbrev GroupA6 : Type := SemidirectR3R matA6
/-- Canonical Lie algebra basis `(X₁, X₂, X₃, X₄)` of `GroupA6`. -/
abbrev basisA6 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA6) := solvBasis4 matA6

instance instIsUnimodularGroupA6 :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA6) :=
  isUnimodular_semidirectR3R trace_matA6

theorem isUnimodular_groupA6 : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Solv GroupA6) :=
  inferInstance

@[simp] theorem bracket_basisA6_zero_three : ⁅basisA6 0, basisA6 3⁆ = basisA6 1 := by
  simpa only [zero_smul, one_smul, zero_add, add_zero] using
    bracket_solvBasis4_row_eq (P := matA6) 0 0 rfl 0 1 0 rfl rfl rfl
@[simp] theorem bracket_basisA6_one_three : ⁅basisA6 1, basisA6 3⁆ = basisA6 2 := by
  simpa only [zero_smul, one_smul, zero_add] using
    bracket_solvBasis4_row_eq (P := matA6) 1 1 rfl 0 0 1 rfl rfl rfl
@[simp] theorem bracket_basisA6_two_three : ⁅basisA6 2, basisA6 3⁆ = 0 := by
  simpa only [zero_smul, add_zero] using
    bracket_solvBasis4_row_eq (P := matA6) 2 2 rfl 0 0 0 rfl rfl rfl
@[simp] theorem bracket_basisA6_three_zero : ⁅basisA6 3, basisA6 0⁆ = -basisA6 1 := by
  rw [← lie_skew, bracket_basisA6_zero_three]
@[simp] theorem bracket_basisA6_three_one : ⁅basisA6 3, basisA6 1⁆ = -basisA6 2 := by
  rw [← lie_skew, bracket_basisA6_one_three]
@[simp] theorem bracket_basisA6_three_two : ⁅basisA6 3, basisA6 2⁆ = 0 := by
  rw [← lie_skew, bracket_basisA6_two_three, neg_zero]

/-! ### 2. Closed non-abelian locally homogeneous 4-manifold witness `CompactManifoldA4` -/

/-- Nilpotent horizontal derivation `N4 := -opOfMat3 matA4` defining `GroupA4`. -/
abbrev N4 : E3 →L[ℝ] E3 := -opOfMat3 matA4

theorem N4_apply_zero (u : E3) : N4 u 0 = 0 := by
  change -(opOfMat3 matA4 u 0) = 0; simp [matA4]

theorem N4_apply_one (u : E3) : N4 u 1 = -u 0 := by
  change -(opOfMat3 matA4 u 1) = -u 0; simp [Fin.sum_univ_three, matA4]

theorem N4_apply_two (u : E3) : N4 u 2 = 0 := by
  change -(opOfMat3 matA4 u 2) = 0; simp [matA4]

/-- Twofold nilpotency `N4 (N4 u) = 0` of the horizontal derivation of `GroupA4`. -/
theorem N4_apply_N4 (u : E3) : N4 (N4 u) = 0 := by
  ext i
  match i with
  | 0 => exact N4_apply_zero _
  | 1 => change N4 (N4 u) 1 = 0; rw [N4_apply_one, N4_apply_zero, neg_zero]
  | 2 => exact N4_apply_two _

/-- Operator square vanishing `N4 * N4 = 0` in `E3 →L[ℝ] E3`. -/
@[simp] theorem N4_mul_self : N4 * N4 = 0 := by
  ext u i; exact congrArg (fun v : E3 ↦ v i) (N4_apply_N4 u)

private theorem expOp_apply_of_sq_eq_zero {A : E3 →L[ℝ] E3} (hA : ∀ v : E3, A (A v) = 0)
    (t : ℝ) (u : E3) :
    TauCeti.SemidirectProdR.expOp A t u = u + t • A u := by
  let g : ℝ → E3 := fun s ↦ TauCeti.SemidirectProdR.expOp A (-s) (u + s • A u)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hge : g = fun r : ℝ ↦
        TauCeti.SemidirectProdR.expOp A (-r) u +
          r • TauCeti.SemidirectProdR.expOp A (-r) (A u) := by
      funext r; simp [g, map_add, map_smul]
    rw [hge]
    have hd1 : HasDerivAt (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp A (-r) u)
        (-(TauCeti.SemidirectProdR.expOp A (-s) (A u))) s := by
      have h := (TauCeti.SemidirectProdR.hasDerivAt_expOp_apply A u (-s)).scomp s
        (hasDerivAt_neg s)
      rwa [neg_one_smul] at h
    have hd2 : HasDerivAt (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp A (-r) (A u)) 0 s := by
      have h := (TauCeti.SemidirectProdR.hasDerivAt_expOp_apply A (A u) (-s)).scomp s
        (hasDerivAt_neg s)
      rwa [hA u, map_zero, smul_zero] at h
    have hd3 : HasDerivAt (fun r : ℝ ↦ r • TauCeti.SemidirectProdR.expOp A (-r) (A u))
        (TauCeti.SemidirectProdR.expOp A (-s) (A u)) s := by
      have h := (hasDerivAt_id' s).smul hd2
      rwa [one_smul, smul_zero, zero_add] at h
    have hd := hd1.add hd3
    rwa [neg_add_cancel] at hd
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have key : TauCeti.SemidirectProdR.expOp A (-t) (u + t • A u) = u :=
    hg_const.trans (by simp [g])
  have key' := congrArg (TauCeti.SemidirectProdR.expOp A t) key
  rw [TauCeti.SemidirectProdR.expOp_apply_neg] at key'
  exact key'.symm

/-- Exact polynomial formula `exp(t N4) u = u + t • N4 u` on `GroupA4`. -/
theorem expOp_N4_apply (t : ℝ) (u : E3) :
    TauCeti.SemidirectProdR.expOp N4 t u = u + t • N4 u :=
  expOp_apply_of_sq_eq_zero N4_apply_N4 t u

@[simp, grind =] theorem expOp_N4_apply_zero (t : ℝ) (u : E3) :
    TauCeti.SemidirectProdR.expOp N4 t u 0 = u 0 := by
  rw [expOp_N4_apply]; change u 0 + t * N4 u 0 = u 0; rw [N4_apply_zero, mul_zero, add_zero]

@[simp, grind =] theorem expOp_N4_apply_one (t : ℝ) (u : E3) :
    TauCeti.SemidirectProdR.expOp N4 t u 1 = u 1 - t * u 0 := by
  rw [expOp_N4_apply]; change u 1 + t * N4 u 1 = u 1 - t * u 0; rw [N4_apply_one]; ring

@[simp, grind =] theorem expOp_N4_apply_two (t : ℝ) (u : E3) :
    TauCeti.SemidirectProdR.expOp N4 t u 2 = u 2 := by
  rw [expOp_N4_apply]; change u 2 + t * N4 u 2 = u 2; rw [N4_apply_two, mul_zero, add_zero]

/-- Discrete cocompact integral subgroup `LatticeA4 ≤ GroupA4` consisting of elements `mk u m`
whose coordinates `u 0, u 1, u 2, m` all lie in `ℤ ⊆ ℝ`. -/
def LatticeA4 : Subgroup GroupA4 where
  carrier := {p : GroupA4 |
    (∀ i : Fin 3, p.horiz i ∈ range (Int.cast : ℤ → ℝ)) ∧ p.vert ∈ range (Int.cast : ℤ → ℝ)}
  one_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  mul_mem' {p q} hp hq := by
    obtain ⟨mp, hmp⟩ := hp.2; obtain ⟨mq, hmq⟩ := hq.2
    refine ⟨fun i ↦ ?_, ⟨mp + mq, by rw [TauCeti.SemidirectProdR.vert_mul, ← hmp, ← hmq]; simp⟩⟩
    match i with
    | 0 =>
      obtain ⟨a, ha⟩ := hp.1 0; obtain ⟨b, hb⟩ := hq.1 0
      refine ⟨a + b, ?_⟩; rw [TauCeti.SemidirectProdR.horiz_mul]
      change ((a + b : ℤ) : ℝ) = p.horiz 0 + TauCeti.SemidirectProdR.expOp N4 p.vert q.horiz 0
      rw [expOp_N4_apply_zero, ← ha, ← hb, Int.cast_add]
    | 1 =>
      obtain ⟨a1, ha1⟩ := hp.1 1; obtain ⟨b0, hb0⟩ := hq.1 0; obtain ⟨b1, hb1⟩ := hq.1 1
      refine ⟨a1 + b1 - mp * b0, ?_⟩; rw [TauCeti.SemidirectProdR.horiz_mul]
      change ((a1 + b1 - mp * b0 : ℤ) : ℝ) =
        p.horiz 1 + TauCeti.SemidirectProdR.expOp N4 p.vert q.horiz 1
      rw [expOp_N4_apply_one, ← ha1, ← hb0, ← hb1, ← hmp]; push_cast; ring
    | 2 =>
      obtain ⟨a, ha⟩ := hp.1 2; obtain ⟨b, hb⟩ := hq.1 2
      refine ⟨a + b, ?_⟩; rw [TauCeti.SemidirectProdR.horiz_mul]
      change ((a + b : ℤ) : ℝ) = p.horiz 2 + TauCeti.SemidirectProdR.expOp N4 p.vert q.horiz 2
      rw [expOp_N4_apply_two, ← ha, ← hb, Int.cast_add]
  inv_mem' {p} hp := by
    obtain ⟨m, hm⟩ := hp.2
    refine ⟨fun i ↦ ?_, ⟨-m, by rw [TauCeti.SemidirectProdR.vert_inv, ← hm, Int.cast_neg]⟩⟩
    match i with
    | 0 =>
      obtain ⟨a0, ha0⟩ := hp.1 0; refine ⟨-a0, ?_⟩; rw [TauCeti.SemidirectProdR.horiz_inv]
      change ((-a0 : ℤ) : ℝ) = -(TauCeti.SemidirectProdR.expOp N4 (-p.vert) p.horiz 0)
      rw [expOp_N4_apply_zero, ← ha0, Int.cast_neg]
    | 1 =>
      obtain ⟨a0, ha0⟩ := hp.1 0; obtain ⟨a1, ha1⟩ := hp.1 1
      refine ⟨-(a1 + m * a0), ?_⟩; rw [TauCeti.SemidirectProdR.horiz_inv]
      change ((-(a1 + m * a0) : ℤ) : ℝ) =
        -(TauCeti.SemidirectProdR.expOp N4 (-p.vert) p.horiz 1)
      rw [expOp_N4_apply_one, ← ha0, ← ha1, ← hm]; push_cast; ring
    | 2 =>
      obtain ⟨a2, ha2⟩ := hp.1 2; refine ⟨-a2, ?_⟩; rw [TauCeti.SemidirectProdR.horiz_inv]
      change ((-a2 : ℤ) : ℝ) = -(TauCeti.SemidirectProdR.expOp N4 (-p.vert) p.horiz 2)
      rw [expOp_N4_apply_two, ← ha2, Int.cast_neg]

@[simp, grind =] theorem mem_latticeA4_iff {p : GroupA4} :
    p ∈ LatticeA4 ↔
      (∀ i : Fin 3, p.horiz i ∈ range (Int.cast : ℤ → ℝ)) ∧
        p.vert ∈ range (Int.cast : ℤ → ℝ) := Iff.rfl

/-- Left multiplication by `LatticeA4` on `GroupA4` is free (`IsCancelSMul`). -/
instance instIsCancelSMulLatticeA4 : IsCancelSMul LatticeA4 GroupA4 where
  right_cancel' _ _ _ h := Subtype.ext (mul_right_cancel h)

/-- Left multiplication by `LatticeA4` on `GroupA4` acts by `C^∞` (in fact `C^ω`) maps. -/
instance instContMDiffConstSMulLatticeA4 (n : ℕ∞ω) :
    ContMDiffConstSMul I4Solv n LatticeA4 GroupA4 where
  contMDiff_const_smul γ := (contMDiff_const (c := (γ : GroupA4))).mul contMDiff_id

/-- Left multiplication by `LatticeA4` on `GroupA4` is continuous. -/
instance instContinuousConstSMulLatticeA4 : ContinuousConstSMul LatticeA4 GroupA4 :=
  ContMDiffConstSMul.continuousConstSMul (I := I4Solv) ∞

private def realCoordA4 (p : GroupA4) (j : Fin 4) : ℝ :=
  if hj : j.val < 3 then p.horiz ⟨j.val, hj⟩ else p.vert

private def latticeA4IntCoords (γ : LatticeA4) (j : Fin 4) : ℤ :=
  ⌊realCoordA4 (γ : GroupA4) j⌋

private theorem latticeA4IntCoords_injective : Function.Injective latticeA4IntCoords := by
  intro γ₁ γ₂ h
  apply Subtype.ext; apply TauCeti.SemidirectProdR.ext
  · ext i
    obtain ⟨a, ha⟩ := γ₁.2.1 i; obtain ⟨b, hb⟩ := γ₂.2.1 i
    have hi := congrFun h i.castSucc
    have hfloor : ∀ p : GroupA4, realCoordA4 p i.castSucc = p.horiz i := fun p ↦ by
      simp [realCoordA4, i.is_lt]
    simp only [latticeA4IntCoords, hfloor, ← ha, ← hb, Int.floor_intCast] at hi
    rw [← ha, ← hb, hi]
  · obtain ⟨m, hm⟩ := γ₁.2.2; obtain ⟨n, hn⟩ := γ₂.2.2
    have h3 := congrFun h 3
    have hfloor3 : ∀ p : GroupA4, realCoordA4 p 3 = p.vert := fun p ↦ by simp [realCoordA4]
    simp only [latticeA4IntCoords, hfloor3, ← hm, ← hn, Int.floor_intCast] at h3
    rw [← hm, ← hn, h3]

private theorem continuous_realCoordA4 (j : Fin 4) :
    Continuous fun p : GroupA4 ↦ realCoordA4 p j := by
  have hhoriz : Continuous (TauCeti.SemidirectProdR.horiz (A := N4)) := by
    have h : TauCeti.SemidirectProdR.horiz (A := N4) =
        Prod.fst ∘ TauCeti.SemidirectProdR.toProdDiffeomorph N4 :=
      funext fun p ↦ (TauCeti.SemidirectProdR.horiz_def p).trans
        (by rw [← TauCeti.SemidirectProdR.coe_toProdDiffeomorph]; rfl)
    rw [h]; exact continuous_fst.comp (TauCeti.SemidirectProdR.toProdDiffeomorph N4).continuous
  have hvert : Continuous (TauCeti.SemidirectProdR.vert (A := N4)) := by
    have h : TauCeti.SemidirectProdR.vert (A := N4) =
        Prod.snd ∘ TauCeti.SemidirectProdR.toProdDiffeomorph N4 :=
      funext fun p ↦ (TauCeti.SemidirectProdR.vert_def p).trans
        (by rw [← TauCeti.SemidirectProdR.coe_toProdDiffeomorph]; rfl)
    rw [h]; exact continuous_snd.comp (TauCeti.SemidirectProdR.toProdDiffeomorph N4).continuous
  by_cases hj : j.val < 3
  · simp only [realCoordA4, hj, dite_true]
    exact (EuclideanSpace.proj ⟨j.val, hj⟩).continuous.comp hhoriz
  · simp only [realCoordA4, hj, dite_false]; exact hvert

/-- Left multiplication by `LatticeA4` on `GroupA4` is properly discontinuous. -/
instance instProperlyDiscontinuousSMulLatticeA4 : ProperlyDiscontinuousSMul LatticeA4 GroupA4 := by
  refine Subgroup.properlyDiscontinuousSMul_of_tendsto_cofinite LatticeA4 ?_
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  rintro K hK
  rw [Filter.eventually_cofinite]
  simp only [Subgroup.coe_subtype, mem_compl_iff, not_not]
  have hbound : ∀ j : Fin 4, ∃ R : ℝ, ∀ p ∈ K, |realCoordA4 p j| ≤ R := fun j ↦ by
    obtain ⟨R, hR⟩ := (hK.image (continuous_realCoordA4 j)).isBounded.subset_closedBall 0
    exact ⟨R, fun p hp ↦ by simpa [Real.closedBall_eq_Icc, abs_le] using hR ⟨p, hp, rfl⟩⟩
  choose R hR using hbound
  let B : Set (Fin 4 → ℤ) := Set.pi univ fun j ↦ Set.Icc ⌊-R j⌋ ⌊R j⌋
  have hB : B.Finite := Finite.pi fun j ↦ Set.finite_Icc _ _
  refine (hB.preimage latticeA4IntCoords_injective.injOn).subset fun γ hγ j _ ↦ ?_
  have habs := abs_le.mp (hR j (γ : GroupA4) hγ)
  exact ⟨Int.floor_mono habs.1, Int.floor_mono habs.2⟩

/-- Closed non-abelian locally homogeneous 4-manifold `LatticeA4 \ GroupA4` (`Nil³ / ℤ³ × S¹`). -/
abbrev CompactManifoldA4 : Type := MulAction.orbitRel.Quotient LatticeA4 GroupA4

/-- Borel measurable space on `CompactManifoldA4`. -/
instance instMeasurableSpaceCompactManifoldA4 : MeasurableSpace CompactManifoldA4 :=
  borel CompactManifoldA4

/-- `CompactManifoldA4` is a Borel measurable space. -/
instance instBorelSpaceCompactManifoldA4 : BorelSpace CompactManifoldA4 := ⟨rfl⟩

/-- `CompactManifoldA4` is nonempty, being the quotient of `GroupA4`. -/
instance instNonemptyCompactManifoldA4 : Nonempty CompactManifoldA4 :=
  ⟨Quotient.mk _ (1 : GroupA4)⟩

/-- `CompactManifoldA4` is compact: every `GroupA4` point translates under `LatticeA4` into the
unit 4-cube `[0, 1]³ × [0, 1]`. -/
instance instCompactSpaceCompactManifoldA4 : CompactSpace CompactManifoldA4 := by
  let cube : Set GroupA4 :=
    {q : GroupA4 | (∀ i : Fin 3, q.horiz i ∈ Icc (0 : ℝ) 1) ∧ q.vert ∈ Icc (0 : ℝ) 1}
  have hcube_compact : IsCompact cube := by
    let φ : ((Fin 3 → ℝ) × ℝ) ≃ₜ GroupA4 :=
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.prodCongr
        (Homeomorph.refl ℝ)).trans (TauCeti.SemidirectProdR.toProdDiffeomorph N4).symm.toHomeomorph
    have hφ_horiz : ∀ u : Fin 3 → ℝ, ∀ t : ℝ,
        (φ (u, t)).horiz = (EuclideanSpace.equiv (Fin 3) ℝ).symm u := fun u t ↦ by
      change ((TauCeti.SemidirectProdR.toProdDiffeomorph N4).symm
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm u, t)).horiz = _
      rw [TauCeti.SemidirectProdR.coe_toProdDiffeomorph_symm,
        TauCeti.SemidirectProdR.horiz_toProd_symm]
    have hφ_vert : ∀ u : Fin 3 → ℝ, ∀ t : ℝ, (φ (u, t)).vert = t := fun u t ↦ by
      change ((TauCeti.SemidirectProdR.toProdDiffeomorph N4).symm
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm u, t)).vert = _
      rw [TauCeti.SemidirectProdR.coe_toProdDiffeomorph_symm,
        TauCeti.SemidirectProdR.vert_toProd_symm]
    have hcube_eq : cube = φ '' ((Set.pi univ fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
      ext q; constructor
      · intro hq
        refine ⟨(fun i ↦ q.horiz i, q.vert), ⟨fun i _ ↦ hq.1 i, hq.2⟩, ?_⟩
        apply TauCeti.SemidirectProdR.ext
        · rw [hφ_horiz]; ext i; rfl
        · rw [hφ_vert]
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        exact ⟨fun i ↦ by rw [hφ_horiz]; exact hu i (mem_univ i), by rw [hφ_vert]; exact ht⟩
    rw [hcube_eq]
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).image φ.continuous
  refine ⟨?_⟩
  have huniv : (univ : Set CompactManifoldA4) =
      Quotient.mk (MulAction.orbitRel LatticeA4 GroupA4) '' cube := by
    ext x
    simp only [mem_univ, true_iff, mem_image]
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    let m : ℤ := -⌊p.vert⌋
    let w : E3 := TauCeti.SemidirectProdR.expOp N4 (m : ℝ) p.horiz
    let v : E3 := ∑ i : Fin 3, ((-⌊w i⌋ : ℤ) : ℝ) • stdBasisE3 i
    have hv_coord : ∀ i : Fin 3, v i = ((-⌊w i⌋ : ℤ) : ℝ) := fun i ↦ by
      have hproj : v i = EuclideanSpace.proj i v := rfl
      rw [hproj, map_sum, Finset.sum_eq_single i]
      · change ((-⌊w i⌋ : ℤ) : ℝ) * stdBasisE3 i i = _; simp
      · intro j _ hji; change ((-⌊w j⌋ : ℤ) : ℝ) * stdBasisE3 j i = 0; simp [hji.symm]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    let γ : LatticeA4 :=
      ⟨TauCeti.SemidirectProdR.mk v (m : ℝ),
        ⟨fun i ↦ ⟨-⌊w i⌋, by rw [TauCeti.SemidirectProdR.horiz_mk, hv_coord i]⟩,
          ⟨m, by rw [TauCeti.SemidirectProdR.vert_mk]⟩⟩⟩
    refine ⟨γ • p, ⟨fun i ↦ ?_, ?_⟩, Quotient.sound ⟨γ, rfl⟩⟩
    · have hqi : (γ • p).horiz i = Int.fract (w i) := by
        change (TauCeti.SemidirectProdR.mk (A := N4) v (m : ℝ) * p).horiz i = _
        rw [TauCeti.SemidirectProdR.horiz_mul, TauCeti.SemidirectProdR.horiz_mk,
          TauCeti.SemidirectProdR.vert_mk]
        change v i + w i = Int.fract (w i)
        rw [hv_coord i, Int.cast_neg, Int.fract]; ring
      rw [hqi]; exact ⟨Int.fract_nonneg (w i), (Int.fract_lt_one (w i)).le⟩
    · have hqv : (γ • p).vert = Int.fract p.vert := by
        change (TauCeti.SemidirectProdR.mk (A := N4) v (m : ℝ) * p).vert = _
        rw [TauCeti.SemidirectProdR.vert_mul, TauCeti.SemidirectProdR.vert_mk]
        simp only [m, Int.cast_neg, Int.fract]; ring
      rw [hqv]; exact ⟨Int.fract_nonneg p.vert, (Int.fract_lt_one p.vert).le⟩
  rw [huniv]; exact hcube_compact.image continuous_quot_mk

/-- Bundle of manifold, topological, compactness, Borel, and covering properties of
`CompactManifoldA4`. -/
theorem compactManifoldA4_properties :
    T2Space CompactManifoldA4 ∧
    CompactSpace CompactManifoldA4 ∧
    Nonempty CompactManifoldA4 ∧
    BorelSpace CompactManifoldA4 ∧
    IsManifold I4Solv ∞ CompactManifoldA4 ∧
    IsLocalDiffeomorph I4Solv I4Solv ∞
      (Quotient.mk (MulAction.orbitRel LatticeA4 GroupA4)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.isLocalDiffeomorph_quotientMk⟩

/-! ### 3. Smooth 1D separable-ODE monotone-integral inversion helpers -/

private theorem hasDerivAt_integral_inv_rate {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (fun x ↦ ∫ s in u₀..x, (f s)⁻¹) (f u)⁻¹ u := by
  have hg_smooth : ContDiffOn ℝ ∞ (fun s ↦ (f s)⁻¹) I :=
    hf_smooth.inv fun s hs ↦ (hf_pos s hs).ne'
  have hg_cont : ContinuousOn (fun s ↦ (f s)⁻¹) I := hg_smooth.continuousOn
  have hint : IntervalIntegrable (fun s ↦ (f s)⁻¹) MeasureTheory.volume u₀ u :=
    (hg_cont.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable
  have hcontAt : ContinuousAt (fun s ↦ (f s)⁻¹) u := hg_cont.continuousAt (hI_open.mem_nhds hu)
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint
    ⟨I, hI_open.mem_nhds hu, hg_cont.aestronglyMeasurable hI_open.measurableSet⟩ hcontAt).hasDerivAt

private theorem contDiffAt_integral_inv_rate {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) {u : ℝ} (hu : u ∈ I) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ s in u₀..x, (f s)⁻¹) u := by
  have hg_smooth : ContDiffOn ℝ ∞ (fun s ↦ (f s)⁻¹) I :=
    hf_smooth.inv fun s hs ↦ (hf_pos s hs).ne'
  refine contDiffAt_infty.mpr fun n ↦ ?_
  have hsucc : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (fun x ↦ ∫ s in u₀..x, (f s)⁻¹) u := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun v ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f v)⁻¹,
      ⟨I, hI_open.mem_nhds hu, fun v hv ↦
        (hasDerivAt_integral_inv_rate hI_open hI_conv hu₀ hf_smooth hf_pos hv).hasFDerivAt⟩, ?_⟩
    have hclm : ContDiff ℝ (n : ℕ)
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)) := ContinuousLinearMap.contDiff _
    exact hclm.contDiffAt.comp u ((hg_smooth.contDiffAt (hI_open.mem_nhds hu)).of_le (by simp))
  exact hsucc.of_le (by simp)

private def odeIntegralPartialHomeomorph {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) :
    OpenPartialHomeomorph ℝ ℝ := by
  let S : ℝ → ℝ := fun u ↦ ∫ s in u₀..u, (f s)⁻¹
  have hS_deriv : ∀ u ∈ I, HasDerivAt S (f u)⁻¹ u :=
    fun u hu ↦ hasDerivAt_integral_inv_rate hI_open hI_conv hu₀ hf_smooth hf_pos hu
  have hS_contOn : ContinuousOn S I := fun u hu ↦ (hS_deriv u hu).continuousAt.continuousWithinAt
  have hS_strict : StrictMonoOn S I := by
    refine strictMonoOn_of_deriv_pos hI_conv hS_contOn fun u hu ↦ ?_
    have hu' : u ∈ I := interior_subset hu
    rw [(hS_deriv u hu').deriv]; exact inv_pos.mpr (hf_pos u hu')
  have hball_step : ∀ {u r : ℝ}, Metric.ball u r ⊆ I → ∀ {d : ℝ}, 0 < d → d ≤ r / 2 →
      u - d ∈ I ∧ u + d ∈ I := fun {u r} hr {d} hd hd_le ↦ by
    refine ⟨hr ?_, hr ?_⟩ <;> rw [Metric.mem_ball, Real.dist_eq]
    · have h1 : u - d - u = -d := by ring
      rw [h1, abs_neg, abs_of_pos hd]; linarith
    · have h2 : u + d - u = d := by ring
      rw [h2, abs_of_pos hd]; linarith
  have hJ_open : IsOpen (S '' I) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI_open u hu
    obtain ⟨hu₁_mem, hu₂_mem⟩ := hball_step hr_sub (half_pos hr_pos) le_rfl
    have hIcc_sub : Icc (u - r / 2) (u + r / 2) ⊆ I := hI_conv.ordConnected.out hu₁_mem hu₂_mem
    have hivt : Icc (S (u - r / 2)) (S (u + r / 2)) ⊆ S '' Icc (u - r / 2) (u + r / 2) :=
      intermediate_value_Icc (by linarith) (hS_contOn.mono hIcc_sub)
    exact Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨hS_strict hu₁_mem hu (by linarith), hS_strict hu hu₂_mem (by linarith)⟩)
      ((Ioo_subset_Icc_self.trans hivt).trans (image_mono hIcc_sub))
  let invS : ℝ → ℝ := Function.invFunOn S I
  have hleft : LeftInvOn invS S I := hS_strict.injOn.leftInvOn_invFunOn
  have hright : RightInvOn invS S (S '' I) := fun _ hy ↦ Function.invFunOn_eq hy
  have hmaps : MapsTo invS (S '' I) I := fun _ hy ↦ Function.invFunOn_mem hy
  have hinv_contOn : ContinuousOn invS (S '' I) := fun y hy ↦ by
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
    let u := invS y
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI_open u (hmaps hy)
    let δu := min (r / 2) (ε / 2)
    obtain ⟨hu₁, hu₂⟩ :=
      hball_step hr_sub (lt_min (half_pos hr_pos) (half_pos hε)) (min_le_left _ _)
    have hδu : 0 < δu := lt_min (half_pos hr_pos) (half_pos hε)
    have hnhds : (S '' I) ∩ Ioo (S (u - δu)) (S (u + δu)) ∈ 𝓝 y := by
      refine Filter.inter_mem (hJ_open.mem_nhds hy) (isOpen_Ioo.mem_nhds ?_)
      rw [← hright hy]
      exact ⟨hS_strict hu₁ (hmaps hy) (by linarith), hS_strict (hmaps hy) hu₂ (by linarith)⟩
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨η, hη, fun z hz ↦ ?_⟩
    obtain ⟨hzJ, hz1, hz2⟩ := hball hz
    rw [← hright hzJ] at hz1 hz2
    have hlt1 : u - δu < invS z := (hS_strict.lt_iff_lt hu₁ (hmaps hzJ)).mp hz1
    have hlt2 : invS z < u + δu := (hS_strict.lt_iff_lt (hmaps hzJ) hu₂).mp hz2
    have hδ_le : δu ≤ ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by change -ε < invS z - u; linarith, by change invS z - u < ε; linarith⟩
  exact
    { toFun := S
      invFun := invS
      source := I
      target := S '' I
      map_source' := fun x hx ↦ ⟨x, hx, rfl⟩
      map_target' := hmaps
      left_inv' := hleft
      right_inv' := hright
      open_source := hI_open
      open_target := hJ_open
      continuousOn_toFun := hS_contOn
      continuousOn_invFun := hinv_contOn }

private theorem odeIntegralPartialHomeomorph_props {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) :
    let e := odeIntegralPartialHomeomorph hI_open hI_conv hu₀ hf_smooth hf_pos
    e.source = I ∧
    (∀ u, e u = ∫ s in u₀..u, (f s)⁻¹) ∧
    StrictMonoOn e I ∧
    StrictMonoOn e.symm e.target ∧
    e u₀ = 0 ∧
    e.symm 0 = u₀ ∧
    ContDiffOn ℝ ∞ e.symm e.target ∧
    (∀ y ∈ e.target, HasDerivAt e.symm (f (e.symm y)) y) := by
  intro e
  have hsrc : e.source = I := rfl
  have happly : ∀ u, e u = ∫ s in u₀..u, (f s)⁻¹ := fun _ ↦ rfl
  have hderiv : ∀ u ∈ I, HasDerivAt e (f u)⁻¹ u :=
    fun u hu ↦ hasDerivAt_integral_inv_rate hI_open hI_conv hu₀ hf_smooth hf_pos hu
  have hstrict : StrictMonoOn e I := by
    refine strictMonoOn_of_deriv_pos hI_conv e.continuousOn fun u hu ↦ ?_
    have hu' : u ∈ I := interior_subset hu
    rw [(hderiv u hu').deriv]; exact inv_pos.mpr (hf_pos u hu')
  have hstrict_symm : StrictMonoOn e.symm e.target := fun y₁ hy₁ y₂ hy₂ hy ↦ by
    rw [← e.right_inv hy₁, ← e.right_inv hy₂] at hy
    exact (hstrict.lt_iff_lt (e.map_target hy₁) (e.map_target hy₂)).mp hy
  have he0 : e u₀ = 0 := by simp [happly]
  have hsymm0 : e.symm 0 = u₀ := by have h := e.left_inv hu₀; rwa [he0] at h
  have hsymm_smooth : ContDiffOn ℝ ∞ e.symm e.target := fun y hy ↦ by
    have hu : e.symm y ∈ I := e.map_target hy
    exact (e.contDiffAt_symm_deriv (inv_ne_zero (hf_pos _ hu).ne') hy (hderiv _ hu)
      (contDiffAt_integral_inv_rate hI_open hI_conv hu₀ hf_smooth hf_pos hu)).contDiffWithinAt
  have hsymm_deriv : ∀ y ∈ e.target, HasDerivAt e.symm (f (e.symm y)) y := fun y hy ↦ by
    have hu : e.symm y ∈ I := e.map_target hy
    simpa [inv_inv] using e.hasDerivAt_symm hy (inv_ne_zero (hf_pos _ hu).ne') (hderiv _ hu)
  exact ⟨hsrc, happly, hstrict, hstrict_symm, he0, hsymm0, hsymm_smooth, hsymm_deriv⟩

/-- **Global forward smooth solution of a positive separable scalar ODE on `(a, ∞)`**:
if `f : ℝ → ℝ` is `C^∞` and strictly positive on `(a, ∞)`, `u₀ > a`, and `∫_{u₀}^u f(s)⁻¹ ds → ∞`
as `u → ∞`, then there exist `δ > 0` and a `C^∞` strictly increasing curve `U` on `(-δ, ∞)` solving
`U' = f(U)` with `U(0) = u₀`, `U(t) > a`, `U(t) → ∞` as `t → ∞`, and `∫_{u₀}^{U(t)} f(s)⁻¹ ds = t`.
-/
theorem exists_contDiffOn_ode_of_pos_rate {a u₀ : ℝ} (hu₀ : a < u₀) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Ioi a)) (hf_pos : ∀ u ∈ Ioi a, 0 < f u)
    (hdiv : Tendsto (fun u ↦ ∫ s in u₀..u, (f s)⁻¹) atTop atTop) :
    ∃ δ > 0, ∃ U : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ), a < U t) ∧
      U 0 = u₀ ∧
      ContDiffOn ℝ ∞ U (Ioi (-δ)) ∧
      (∀ t ∈ Ioi (-δ), HasDerivAt U (f (U t)) t) ∧
      StrictMonoOn U (Ioi (-δ)) ∧
      Tendsto U atTop atTop ∧
      (∀ t ∈ Ioi (-δ), ∫ s in u₀..(U t), (f s)⁻¹ = t) := by
  let e := odeIntegralPartialHomeomorph isOpen_Ioi (convex_Ioi a) hu₀ hf_smooth hf_pos
  obtain ⟨hsrc, happly, hstrict, hstrict_symm, he0, hsymm0, hsymm_smooth, hsymm_deriv⟩ :=
    odeIntegralPartialHomeomorph_props isOpen_Ioi (convex_Ioi a) hu₀ hf_smooth hf_pos
  let u_left : ℝ := (a + u₀) / 2
  have hu_left : u_left ∈ Ioi a := by simp [u_left]; linarith
  have hu_left_lt : u_left < u₀ := by simp [u_left]; linarith
  let δ : ℝ := -e u_left
  have hδ : 0 < δ := neg_pos.mpr (by rw [← he0]; exact hstrict hu_left hu₀ hu_left_lt)
  have hsub : Ioi (-δ) ⊆ e.target := fun t ht ↦ by
    have ht' : e u_left < t := by simpa [δ] using ht
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp hdiv (t + 1)).exists_forall_of_atTop
    let u_right := max u₀ M
    have hle : u_left ≤ u_right := hu_left_lt.le.trans (le_max_left _ _)
    have ht_right : t < e u_right := by
      have h1 : t + 1 ≤ e u_right := by rw [happly]; exact hM u_right (le_max_right _ _)
      linarith
    have hIcc : Icc u_left u_right ⊆ Ioi a := fun x hx ↦ hu_left.trans_le hx.1
    exact image_mono (by rwa [← hsrc])
      (intermediate_value_Icc hle (e.continuousOn.mono (by rwa [hsrc])) ⟨ht'.le, ht_right.le⟩)
  refine ⟨δ, hδ, e.symm, ?_, hsymm0, hsymm_smooth.mono hsub,
    fun t ht ↦ hsymm_deriv t (hsub ht), hstrict_symm.mono hsub, ?_, ?_⟩
  · intro t ht; have hmem := e.map_target (hsub ht); rwa [hsrc] at hmem
  · rw [tendsto_atTop_atTop]
    intro b
    let u_b := max b u₀
    have hub_mem : u_b ∈ Ioi a := hu₀.trans_le (le_max_right _ _)
    have heb_nonneg : 0 ≤ e u_b := by
      rw [← he0]; exact hstrict.monotoneOn hu₀ hub_mem (le_max_right _ _)
    refine ⟨e u_b, fun t ht ↦ ?_⟩
    have heb_in : e u_b ∈ Ioi (-δ) := by simp only [mem_Ioi]; linarith
    have ht_in : t ∈ Ioi (-δ) := heb_in.trans_le ht
    have hmono : e.symm (e u_b) ≤ e.symm t :=
      (hstrict_symm.mono hsub).monotoneOn heb_in ht_in ht
    rw [e.left_inv (by rwa [hsrc])] at hmono
    exact (le_max_left b u₀).trans hmono
  · intro t ht; rw [← happly]; exact e.right_inv (hsub ht)

/-- **Global forward smooth solution of a negative separable scalar ODE on `(a, ∞)` converging to
`a`**: if `f : ℝ → ℝ` is `C^∞` and strictly positive on `(a, ∞)`, `u₀ > a`, and
`∫_u^{u₀} f(s)⁻¹ ds → ∞` as `u → a⁺`, then there exist `δ > 0` and a `C^∞` strictly decreasing
curve `U` on `(-δ, ∞)` solving `U' = -f(U)` with `U(0) = u₀`, `U(t) > a`, `U(t) → a` as `t → ∞`,
and `∫_{U(t)}^{u₀} f(s)⁻¹ ds = t`. -/
theorem exists_contDiffOn_ode_tendsto_top_of_neg_rate {a u₀ : ℝ} (hu₀ : a < u₀) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Ioi a)) (hf_pos : ∀ u ∈ Ioi a, 0 < f u)
    (hdiv : Tendsto (fun u ↦ ∫ s in u..u₀, (f s)⁻¹) (𝓝[>] a) atTop) :
    ∃ δ > 0, ∃ U : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ), a < U t) ∧
      U 0 = u₀ ∧
      ContDiffOn ℝ ∞ U (Ioi (-δ)) ∧
      (∀ t ∈ Ioi (-δ), HasDerivAt U (-f (U t)) t) ∧
      StrictAntiOn U (Ioi (-δ)) ∧
      Tendsto U atTop (𝓝 a) ∧
      (∀ t ∈ Ioi (-δ), ∫ s in (U t)..u₀, (f s)⁻¹ = t) := by
  let e := odeIntegralPartialHomeomorph isOpen_Ioi (convex_Ioi a) hu₀ hf_smooth hf_pos
  obtain ⟨hsrc, happly, hstrict, hstrict_symm, he0, hsymm0, hsymm_smooth, hsymm_deriv⟩ :=
    odeIntegralPartialHomeomorph_props isOpen_Ioi (convex_Ioi a) hu₀ hf_smooth hf_pos
  let u_right : ℝ := u₀ + 1
  have hu_right : u_right ∈ Ioi a := by simp [u_right]; linarith
  have hu_lt_right : u₀ < u_right := by simp [u_right]
  let δ : ℝ := e u_right
  have hδ : 0 < δ := by rw [← he0]; exact hstrict hu₀ hu_right hu_lt_right
  have hsub_neg : ∀ t ∈ Ioi (-δ), -t ∈ e.target := fun t ht ↦ by
    have ht' : -δ < t := ht
    have hnt : -t < e u_right := by change -t < δ; linarith
    obtain ⟨V, hV, hVsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (tendsto_atTop.mp hdiv (t + 1))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let u_left := min u₀ (a + r / 2)
    have hu_left_gt : a < u_left := lt_min hu₀ (by linarith)
    have hu_left_V : u_left ∈ V ∩ Ioi a := by
      refine ⟨hball ?_, hu_left_gt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_left_gt)]
      have : u_left ≤ a + r / 2 := min_le_right _ _; linarith
    have hle_int : t + 1 ≤ -e u_left := by
      rw [happly, ← intervalIntegral.integral_symm]; exact hVsub hu_left_V
    have hle_u : u_left ≤ u_right := (min_le_left _ _).trans hu_lt_right.le
    have hIcc : Icc u_left u_right ⊆ Ioi a := fun x hx ↦ hu_left_gt.trans_le hx.1
    exact image_mono (by rwa [← hsrc])
      (intermediate_value_Icc hle_u (e.continuousOn.mono (by rwa [hsrc])) ⟨by linarith, hnt.le⟩)
  let U : ℝ → ℝ := fun t ↦ e.symm (-t)
  refine ⟨δ, hδ, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; have hmem := e.map_target (hsub_neg t ht); rwa [hsrc] at hmem
  · change e.symm (-0) = u₀; rw [neg_zero, hsymm0]
  · exact hsymm_smooth.comp contDiff_neg.contDiffOn hsub_neg
  · intro t ht
    have hd := (hsymm_deriv (-t) (hsub_neg t ht)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at hd
    exact hd
  · intro t₁ ht₁ t₂ ht₂ hlt
    exact hstrict_symm (hsub_neg t₂ ht₂) (hsub_neg t₁ ht₁) (neg_lt_neg hlt)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let u_ε := min u₀ (a + ε / 2)
    have hu_ε : u_ε ∈ Ioi a := lt_min hu₀ (by linarith)
    have he_nonpos : e u_ε ≤ 0 := by
      rw [← he0]; exact hstrict.monotoneOn hu_ε hu₀ (min_le_left _ _)
    refine ⟨-e u_ε, fun t ht ↦ ?_⟩
    have ht_in : t ∈ Ioi (-δ) := by simp only [mem_Ioi]; linarith
    have hu_pos : a < U t := by
      have hmem := e.map_target (hsub_neg t ht_in); rwa [hsrc] at hmem
    have hle_U : U t ≤ u_ε := by
      have h1 : e.symm (-t) ≤ e.symm (e u_ε) :=
        hstrict_symm.monotoneOn (hsub_neg t ht_in) (e.map_source (by rwa [hsrc])) (by linarith)
      rwa [e.left_inv (by rwa [hsrc])] at h1
    have hu_ε_lt : u_ε < a + ε := (min_le_right _ _).trans_lt (by linarith)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_pos)]; linarith
  · intro t ht
    rw [intervalIntegral.integral_symm, ← happly, e.right_inv (hsub_neg t ht), neg_neg]

/-- **Global forward smooth solution of a positive separable scalar ODE on `(a, b)` converging to
`b`**: if `f : ℝ → ℝ` is `C^∞` and strictly positive on `(a, b)`, `a < u₀ < b`, and
`∫_{u₀}^u f(s)⁻¹ ds → ∞` as `u → b⁻`, then there exist `δ > 0` and a `C^∞` strictly increasing
curve `U` on `(-δ, ∞)` solving `U' = f(U)` with `U(0) = u₀`, `U(t) ∈ (a, b)`, `U(t) → b` as
`t → ∞`, and `∫_{u₀}^{U(t)} f(s)⁻¹ ds = t`. -/
theorem exists_contDiffOn_ode_tendsto_lt_of_pos_rate {a b u₀ : ℝ} (hau₀ : a < u₀) (hu₀b : u₀ < b)
    {f : ℝ → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f (Ioo a b)) (hf_pos : ∀ u ∈ Ioo a b, 0 < f u)
    (hdiv : Tendsto (fun u ↦ ∫ s in u₀..u, (f s)⁻¹) (𝓝[<] b) atTop) :
    ∃ δ > 0, ∃ U : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ), U t ∈ Ioo a b) ∧
      U 0 = u₀ ∧
      ContDiffOn ℝ ∞ U (Ioi (-δ)) ∧
      (∀ t ∈ Ioi (-δ), HasDerivAt U (f (U t)) t) ∧
      StrictMonoOn U (Ioi (-δ)) ∧
      Tendsto U atTop (𝓝 b) ∧
      (∀ t ∈ Ioi (-δ), ∫ s in u₀..(U t), (f s)⁻¹ = t) := by
  have hu₀ : u₀ ∈ Ioo a b := ⟨hau₀, hu₀b⟩
  let e := odeIntegralPartialHomeomorph isOpen_Ioo (convex_Ioo a b) hu₀ hf_smooth hf_pos
  obtain ⟨hsrc, happly, hstrict, hstrict_symm, he0, hsymm0, hsymm_smooth, hsymm_deriv⟩ :=
    odeIntegralPartialHomeomorph_props isOpen_Ioo (convex_Ioo a b) hu₀ hf_smooth hf_pos
  let u_left : ℝ := (a + u₀) / 2
  have hu_left : u_left ∈ Ioo a b := ⟨by simp [u_left]; linarith, by simp [u_left]; linarith⟩
  have hu_left_lt : u_left < u₀ := by simp [u_left]; linarith
  let δ : ℝ := -e u_left
  have hδ : 0 < δ := neg_pos.mpr (by rw [← he0]; exact hstrict hu_left hu₀ hu_left_lt)
  have hsub : Ioi (-δ) ⊆ e.target := fun t ht ↦ by
    have ht' : e u_left < t := by simpa [δ] using ht
    obtain ⟨V, hV, hVsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (tendsto_atTop.mp hdiv (t + 1))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let u_right := max u₀ (b - r / 2)
    have hu_right_lt : u_right < b := max_lt hu₀b (by linarith)
    have hu_right_mem : u_right ∈ Ioo a b := ⟨hau₀.trans_le (le_max_left _ _), hu_right_lt⟩
    have hu_right_V : u_right ∈ V ∩ Iio b := by
      refine ⟨hball ?_, hu_right_lt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_right_lt)]
      have : b - r / 2 ≤ u_right := le_max_right _ _; linarith
    have ht_right : t + 1 ≤ e u_right := by rw [happly]; exact hVsub hu_right_V
    have hle_u : u_left ≤ u_right := hu_left_lt.le.trans (le_max_left _ _)
    have hIcc : Icc u_left u_right ⊆ Ioo a b :=
      (convex_Ioo a b).ordConnected.out hu_left hu_right_mem
    exact image_mono (by rwa [← hsrc])
      (intermediate_value_Icc hle_u (e.continuousOn.mono (by rwa [hsrc])) ⟨ht'.le, by linarith⟩)
  refine ⟨δ, hδ, e.symm, ?_, hsymm0, hsymm_smooth.mono hsub,
    fun t ht ↦ hsymm_deriv t (hsub ht), hstrict_symm.mono hsub, ?_, ?_⟩
  · intro t ht; have hmem := e.map_target (hsub ht); rwa [hsrc] at hmem
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let u_ε := max u₀ (b - ε / 2)
    have hu_ε_mem : u_ε ∈ Ioo a b :=
      ⟨hau₀.trans_le (le_max_left _ _), max_lt hu₀b (by linarith)⟩
    have he_nonneg : 0 ≤ e u_ε := by
      rw [← he0]; exact hstrict.monotoneOn hu₀ hu_ε_mem (le_max_left _ _)
    refine ⟨e u_ε, fun t ht ↦ ?_⟩
    have ht_in : t ∈ Ioi (-δ) := by simp only [mem_Ioi]; linarith
    have hUt_mem : e.symm t ∈ Ioo a b := by
      have hmem := e.map_target (hsub ht_in); rwa [hsrc] at hmem
    have hge_U : u_ε ≤ e.symm t := by
      have h1 : e.symm (e u_ε) ≤ e.symm t :=
        hstrict_symm.monotoneOn (e.map_source (by rwa [hsrc])) (hsub ht_in) ht
      rwa [e.left_inv (by rwa [hsrc])] at h1
    have hb_sub : b - ε < u_ε := (by linarith : b - ε < b - ε / 2).trans_le (le_max_right _ _)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hUt_mem.2)]; linarith
  · intro t ht; rw [← happly]; exact e.right_inv (hsub ht)

/-- Specialization of `exists_contDiffOn_ode_tendsto_lt_of_pos_rate` to a rate `f` defined on the
entire half-line `(-∞, b)`. -/
theorem exists_contDiffOn_ode_tendsto_lt_of_pos_rate_Iio {b u₀ : ℝ} (hu₀b : u₀ < b) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Iio b)) (hf_pos : ∀ u ∈ Iio b, 0 < f u)
    (hdiv : Tendsto (fun u ↦ ∫ s in u₀..u, (f s)⁻¹) (𝓝[<] b) atTop) :
    ∃ δ > 0, ∃ U : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ), U t < b) ∧
      U 0 = u₀ ∧
      ContDiffOn ℝ ∞ U (Ioi (-δ)) ∧
      (∀ t ∈ Ioi (-δ), HasDerivAt U (f (U t)) t) ∧
      StrictMonoOn U (Ioi (-δ)) ∧
      Tendsto U atTop (𝓝 b) ∧
      (∀ t ∈ Ioi (-δ), ∫ s in u₀..(U t), (f s)⁻¹ = t) := by
  obtain ⟨δ, hδ, U, hmem, hU0, hUsmooth, hUderiv, hUmono, hUtend, hUint⟩ :=
    exists_contDiffOn_ode_tendsto_lt_of_pos_rate (a := u₀ - 1) (by linarith) hu₀b
      (hf_smooth.mono Ioo_subset_Iio_self) (fun u hu ↦ hf_pos u hu.2) hdiv
  exact ⟨δ, hδ, U, fun t ht ↦ (hmem t ht).2, hU0, hUsmooth, hUderiv, hUmono, hUtend, hUint⟩

end Papers.arxiv_1501_00793

end
