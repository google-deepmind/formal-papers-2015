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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1505_01240.NormalizedGramMatrix
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polar Boundary Realizations, Gram Discriminant, and Complex Gram Determinants

Polar boundary lift constructors, characterization of normalized Gram matrices by the quaternionic
and complex Gram discriminants, right-linear dependence at vanishing discriminant, vanishing-angle
lift non-uniqueness, and complex Siegel Gram determinants for Wensheng Cao, *Congruence classes of
points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.polarNormQuadruple`, `gramMatrix_polarNormQuadruple`,
  `isNull_polarNormQuadruple`, `pairwise_mkBoundary_polarNormQuadruple_ne`: polar null-vector
  quadruple realizing `modelGramMatrix κ₁ κ₂ A` from solutions `(α, β)` of the underdetermined
  boundary lift system.
* `Papers.arxiv_1505_01240.quatModuliCond_of_gramMatrix_eq_modelGramMatrix`,
  `tauSharp_mem_rawModuliSet`, `tauSharp_mem_sharpModuliSet`,
  `exists_quadruple_isGramEquiv_modelGramMatrix_iff`,
  `exists_quadruple_normalizedGramMatrix_eq_dim_two_iff`,
  `exists_quadruple_normalizedGramMatrix_eq_of_two_lt_iff`,
  `gramDiscriminantQuat_eq_zero_iff_rightLinearDependent`: characterization of realizable
  normalized Gram matrices and right-linear dependence when `gramDiscriminantQuat κ₁ κ₂ A = 0`.
* `Papers.arxiv_1505_01240.exists_boundary_quadruple_cartanAngle_zero_normprocess_not_unique`:
  explicit boundary quadruple with vanishing Cartan angular invariant exhibiting lift dependence of
  the raw normalization coordinates and non-uniqueness without `sharpModuliCond`.
* `Papers.arxiv_1505_01240.siegelJComplex`, `complexHermGram`,
  `gramMatrix_ofComplex_eq_complexHermGram`, `det_siegelJComplex_three`,
  `det_complexHermGram_three`, `det_complexHermGram_three_eq_zero_iff`,
  `not_linearIndependent_cols_of_det_complexHermGram_eq_zero`: complex Siegel Hermitian Gram
  matrix and determinant identities in dimension `n = 3`.

## Source correspondence

* `\label{findn}`, `\label{s5-condtmain-2}`:
  `polarNormQuadruple`, `exists_quadruple_isGramEquiv_modelGramMatrix_iff`,
  `exists_quadruple_normalizedGramMatrix_eq_dim_two_iff`,
  `exists_quadruple_normalizedGramMatrix_eq_of_two_lt_iff`,
  `gramDiscriminantQuat_eq_zero_iff_rightLinearDependent`.
* `main.tex:1004` (complex Gram determinant remark): `siegelJComplex`, `complexHermGram`,
  `det_siegelJComplex_three`, `det_complexHermGram_three`,
  `det_complexHermGram_three_eq_zero_iff`,
  `not_linearIndependent_cols_of_det_complexHermGram_eq_zero`.

## Formalization notes

* At vanishing Cartan angular invariant `A = 0`, residual real-phase `SO(3)` conjugation fixes
  `-expIQuat 0 = -1`, so `sigmaNormCond` alone leaves multiple normalized matrices in the same
  equivalence class and the raw three-step coordinates depend on the chosen lift
  (`exists_boundary_quadruple_cartanAngle_zero_normprocess_not_unique`); `sharpModuliCond` selects
  a unique canonical representative (used in `ConfigSpaceEquiv`).
-/

public section

open Filter Matrix QuaternionicHyperbolic Real Set Topology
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

private lemma fzl {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma flz {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := (fzl hn).symm

private lemma qext {a b : ℍ[ℝ]} (h1 : a.re = b.re) (h2 : a.imI = b.imI) (h3 : a.imJ = b.imJ)
    (h4 : a.imK = b.imK) : a = b := QuaternionAlgebra.ext h1 h2 h3 h4

private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

private lemma q_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) :=
  map_sum (algebraMap ℝ ℍ[ℝ]) f s

private lemma isLift_mkBoundary_coe {n : ℕ} (z : HVec[n]) (hz : IsNull z) :
    IsLift (cB (mkBoundary z hz)) z := isLift_iff.mpr ⟨hz.ne_zero, by simp⟩

/-! ### 1. Polar Lift Constructor and Discriminant Characterization -/

/-- Polar quadruple of vectors in `Fin (n + 1) → ℍ[ℝ]` associated to `(κ₁, κ₂, A)` and middle
coordinate vectors `α, β : Fin (n - 1) → ℍ[ℝ]` (`λ = 1`). -/
noncomputable def polarNormQuadruple {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : HQuad[n] :=
  ![originLift n,
    Pi.single 0 1,
    fun j ↦ if j = 0 then -expIQuat (-A) else if j = Fin.last n then 1
      else if hj : 0 < j.1 ∧ j.1 < n then α ⟨j.1 - 1, by omega⟩ else 0,
    fun j ↦ if j = 0 then star κ₁ else if j = Fin.last n then star κ₂
      else if hj : 0 < j.1 ∧ j.1 < n then β ⟨j.1 - 1, by omega⟩ else 0]

/-- Defining formula for `polarNormQuadruple`. -/
theorem polarNormQuadruple_def {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β =
      ![originLift n,
        Pi.single 0 1,
        fun j ↦ if j = 0 then -expIQuat (-A) else if j = Fin.last n then 1
          else if hj : 0 < j.1 ∧ j.1 < n then α ⟨j.1 - 1, by omega⟩ else 0,
        fun j ↦ if j = 0 then star κ₁ else if j = Fin.last n then star κ₂
          else if hj : 0 < j.1 ∧ j.1 < n then β ⟨j.1 - 1, by omega⟩ else 0] := by
  rfl

@[simp]
private lemma polar_zero_zero {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 0 0 = 0 := by
  simp [polarNormQuadruple_def, originLift_of_ne_last (fzl hn)]

@[simp]
private lemma polar_zero_last {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 0 (Fin.last n) = 1 := by
  simp [polarNormQuadruple_def]

@[simp]
private lemma polar_zero_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 0 (midIdx k) = 0 := by
  simp [polarNormQuadruple_def, originLift_of_ne_last (midIdx_ne_last k)]

@[simp]
private lemma polar_one_zero {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 1 0 = 1 := by
  simp [polarNormQuadruple_def]

@[simp]
private lemma polar_one_last {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 1 (Fin.last n) = 0 := by
  simp [polarNormQuadruple_def, flz hn]

@[simp]
private lemma polar_one_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 1 (midIdx k) = 0 := by
  simp [polarNormQuadruple_def, midIdx_ne_zero k]

@[simp]
private lemma polar_two_zero {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 2 0 = -expIQuat (-A) := by
  simp [polarNormQuadruple_def]

@[simp]
private lemma polar_two_last {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 2 (Fin.last n) = 1 := by
  simp [polarNormQuadruple_def, flz hn]

@[simp]
private lemma polar_two_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 2 (midIdx k) = α k := by
  have hk : k.1 + 1 < n := by omega
  simp [polarNormQuadruple_def, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

@[simp]
private lemma polar_three_zero {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 3 0 = star κ₁ := by
  simp [polarNormQuadruple_def]

@[simp]
private lemma polar_three_last {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 3 (Fin.last n) = star κ₂ := by
  simp [polarNormQuadruple_def, flz hn]

@[simp]
private lemma polar_three_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 3 (midIdx k) = β k := by
  have hk : k.1 + 1 < n := by omega
  simp [polarNormQuadruple_def, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

/-- Whenever `α, β` solve the underdetermined boundary lift system for `(κ₁, κ₂, A)` (`1 ≤ n`),
`gramMatrix (polarNormQuadruple κ₁ κ₂ A α β)` equals `modelGramMatrix κ₁ κ₂ A`. -/
theorem gramMatrix_polarNormQuadruple {n : ℕ} (hn : 1 ≤ n) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin (n - 1) → ℍ[ℝ]}
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    gramMatrix (polarNormQuadruple κ₁ κ₂ A α β) = mGM κ₁ κ₂ A := by
  set v := polarNormQuadruple κ₁ κ₂ A α β
  have h22 : hF (v 2) (v 2) = 0 := by
    rw [hermForm_eq_fin hn]
    simp only [v, polar_two_zero, polar_two_last hn, polar_two_mid, star_neg, star_expIQuat,
      neg_neg, mul_one, star_one, one_mul, q_star_mul_self, ← q_coe_sum, hα]
    exact qext (by simp [Real.cos_neg]; ring) (by simp [Real.sin_neg]) (by simp) (by simp)
  have h33 : hF (v 3) (v 3) = 0 := by
    rw [hermForm_eq_fin hn]
    simp only [v, polar_three_zero, polar_three_last hn, polar_three_mid, star_star,
      q_star_mul_self, ← q_coe_sum, hβ]
    exact qext (by simp only [QuaternionAlgebra.re_add, Quaternion.re_coe,
        QuaternionAlgebra.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_zero]; ring)
      (by simp only [QuaternionAlgebra.imI_add, Quaternion.imI_coe, QuaternionAlgebra.imI_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        Quaternion.imI_zero]; ring)
      (by simp only [QuaternionAlgebra.imJ_add, Quaternion.imJ_coe, QuaternionAlgebra.imJ_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        Quaternion.imJ_zero]; ring)
      (by simp only [QuaternionAlgebra.imK_add, Quaternion.imK_coe, QuaternionAlgebra.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        Quaternion.imK_zero]; ring)
  have h23 : hF (v 2) (v 3) = 1 := by
    rw [hermForm_eq_fin hn]
    simp only [v, polar_two_zero, polar_two_last hn, polar_two_mid, polar_three_zero,
      polar_three_last hn, polar_three_mid, star_star, mul_one, mul_neg]
    change κ₁ + star β ⬝ᵥ α + -(κ₂ * expIQuat (-A)) = 1
    rw [hαβ]; abel
  have h32 : hF (v 3) (v 2) = 1 := by rw [hermForm_conj_symm, h23, star_one]
  refine Matrix.ext (fin4_cases ?_ ?_ ?_ ?_) <;> refine fin4_cases ?_ ?_ ?_ ?_
  all_goals
    first
    | (simp only [gramMatrix_apply, modelGramMatrix_diag]; exact h22)
    | (simp only [gramMatrix_apply, modelGramMatrix_diag]; exact h33)
    | (simp only [gramMatrix_apply, modelGramMatrix_two_three]; exact h23)
    | (simp only [gramMatrix_apply, modelGramMatrix_three_two]; exact h32)
    | (simp [gramMatrix_apply, hermForm_eq_fin hn, v, polar_zero_zero hn, polar_one_last hn,
        polar_two_last hn, polar_three_last hn])

/-- When `(α, β)` solves the underdetermined system and `κ₁ ≠ 0` (`1 ≤ n`), every vector of
`polarNormQuadruple κ₁ κ₂ A α β` lies in the null cone `IsNull`. -/
theorem isNull_polarNormQuadruple {n : ℕ} (hn : 1 ≤ n) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin (n - 1) → ℍ[ℝ]} (hκ₁ : κ₁ ≠ 0)
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) (i : Fin 4) :
    IsNull (polarNormQuadruple κ₁ κ₂ A α β i) := by
  have hG := gramMatrix_polarNormQuadruple hn hαβ hα hβ
  have hne : polarNormQuadruple κ₁ κ₂ A α β i ≠ 0 :=
    fin4_cases (P := fun k ↦ polarNormQuadruple κ₁ κ₂ A α β k ≠ 0)
      (fun h ↦ (one_ne_zero (α := ℍ[ℝ])) (by simpa using congrFun h (Fin.last n)))
      (fun h ↦ (one_ne_zero (α := ℍ[ℝ])) (by simpa using congrFun h (0 : Fin (n + 1))))
      (fun h ↦ (one_ne_zero (α := ℍ[ℝ]))
        (by simpa [polar_two_last hn] using congrFun h (Fin.last n)))
      (fun h ↦ star_ne_zero.mpr hκ₁ (by simpa using congrFun h 0)) i
  have hq : hermQuad (polarNormQuadruple κ₁ κ₂ A α β i) = 0 := by
    have hii := congrFun (congrFun hG i) i
    simp only [gramMatrix_apply, modelGramMatrix_diag] at hii
    rw [hermQuad_def, hii, Quaternion.re_zero]
  exact isNull_iff.mpr ⟨hne, hq⟩

/-- When `(α, β)` solves the underdetermined system and `κ₁ ≠ 0`, `κ₂ ≠ 0` (`1 ≤ n`), the four
boundary points projected from `polarNormQuadruple κ₁ κ₂ A α β` are pairwise distinct. -/
theorem pairwise_mkBoundary_polarNormQuadruple_ne {n : ℕ} (hn : 1 ≤ n) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    {α β : Fin (n - 1) → ℍ[ℝ]} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) :
    let hN := isNull_polarNormQuadruple hn hκ₁ hαβ hα hβ
    Pairwise fun i j ↦
      mkBoundary (polarNormQuadruple κ₁ κ₂ A α β i) (hN i) ≠
        mkBoundary (polarNormQuadruple κ₁ κ₂ A α β j) (hN j) := by
  intro hN i j hij heq
  have hG := gramMatrix_polarNormQuadruple hn hαβ hα hβ
  obtain ⟨c, _, hvc⟩ := (isLift_mkBoundary_coe _ (hN i)).eq_vecScale
    (congrArg cB heq ▸ isLift_mkBoundary_coe _ (hN j))
  have hzero : mGM κ₁ κ₂ A i j = 0 := by
    rw [← hG, gramMatrix_apply, hvc, hermForm_vecScale_right, hermForm_self_eq_coe,
      (hN i).hermQuad_eq_zero, Quaternion.coe_zero, mul_zero]
  have hoff : ∀ a b : Fin 4, a ≠ b → mGM κ₁ κ₂ A a b ≠ 0 := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hab
    exacts [absurd rfl hab, by simp, by simp [expIQuat_ne_zero], by simp [hκ₁],
      by simp, absurd rfl hab, by simp, by simp [hκ₂],
      by simp [expIQuat_ne_zero], by simp, absurd rfl hab, by simp,
      by simp [hκ₁], by simp [hκ₂], by simp, absurd rfl hab]
  exact hoff i j hij hzero

private lemma exists_sp_mulVec_eq_polarNormQuadruple {n : ℕ} (hn : 1 ≤ n) {nVec : HQuad[n]}
    (hNull : ∀ i, IsNull (nVec i)) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ} (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    ∃ (g : Sp n) (α β : Fin (n - 1) → ℍ[ℝ]),
      (∀ i, g.val *ᵥ nVec i = polarNormQuadruple κ₁ κ₂ A α β i) ∧
      star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁ ∧
      (∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A) ∧
      (∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) := by
  have h01 : hF (nVec 0) (nVec 1) = 1 := by simpa using congrFun (congrFun hG 0) 1
  obtain ⟨g, hg0, hg1⟩ := exists_sp_mulVec_align_zero_one hn (hNull 0) (hNull 1)
    (h01 ▸ one_ne_zero)
  rw [h01, star_one] at hg1
  set m : HQuad[n] := fun i ↦ g.val *ᵥ nVec i
  have hmG : gramMatrix m = mGM κ₁ κ₂ A := by simp [m, hG]
  have hm1 : m 1 = Pi.single 0 1 := funext (fin_cases_zlm
    (by simp [m, hg1]) (by simp [m, hg1, flz hn])
    fun k ↦ by simp [m, hg1, midIdx_ne_zero k])
  have hm_zero : ∀ i, m i 0 = mGM κ₁ κ₂ A i 0 := fun i ↦ by
    have hi0 := congrFun (congrFun hmG i) 0
    rw [gramMatrix_apply, show m 0 = originLift n from hg0, hermForm_eq_fin hn, originLift_last,
      originLift_of_ne_last (fzl hn),
      Finset.sum_eq_zero fun k _ ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]] at hi0
    simpa using hi0
  have hm_last : ∀ i, m i (Fin.last n) = mGM κ₁ κ₂ A i 1 := fun i ↦ by
    have hi1 := congrFun (congrFun hmG i) 1
    rw [gramMatrix_apply, hm1, hermForm_eq_fin hn, Pi.single_eq_same,
      Pi.single_eq_of_ne (flz hn),
      Finset.sum_eq_zero fun k _ ↦ by simp [midIdx_ne_zero k]] at hi1
    simpa using hi1
  set α : Fin (n - 1) → ℍ[ℝ] := fun k ↦ m 2 (midIdx k)
  set β : Fin (n - 1) → ℍ[ℝ] := fun k ↦ m 3 (midIdx k)
  have hm_eq : ∀ i, m i = polarNormQuadruple κ₁ κ₂ A α β i := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · exact hg0
    · exact hm1
    · exact funext (fin_cases_zlm (by simpa using hm_zero 2)
        (by simpa [polar_two_last hn] using hm_last 2) fun k ↦ by simp [α])
    · exact funext (fin_cases_zlm (by simpa using hm_zero 3)
        (by simpa [polar_three_last hn] using hm_last 3) fun k ↦ by simp [β])
  have hm22 : hermQuad (m 2) = 0 := ((isNull_mulVec_iff g).mpr (hNull 2)).hermQuad_eq_zero
  have hm33 : hermQuad (m 3) = 0 := ((isNull_mulVec_iff g).mpr (hNull 3)).hermQuad_eq_zero
  have hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A := by
    rw [hermQuad_eq_fin hn, hm_zero 2, hm_last 2] at hm22
    simp only [modelGramMatrix_two_zero, modelGramMatrix_two_one, star_neg, star_expIQuat,
      neg_neg, mul_one, QuaternionAlgebra.re_neg, re_expIQuat] at hm22
    linarith
  have hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re := by
    rw [hermQuad_eq_fin hn, hm_zero 3, hm_last 3] at hm33
    simp only [modelGramMatrix_three_zero, modelGramMatrix_three_one, star_star] at hm33
    linarith
  have hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁ := by
    have h23 := congrFun (congrFun hmG 2) 3
    rw [gramMatrix_apply, hermForm_eq_fin hn, hm_zero 2, hm_last 2, hm_zero 3, hm_last 3] at h23
    simp only [modelGramMatrix_two_zero, modelGramMatrix_two_one, modelGramMatrix_three_zero,
      modelGramMatrix_three_one, modelGramMatrix_two_three, star_star, mul_one, mul_neg] at h23
    change κ₁ + star β ⬝ᵥ α + -(κ₂ * expIQuat (-A)) = 1 at h23
    exact eq_of_sub_eq_zero (by rw [← h23]; abel)
  exact ⟨g, α, β, hm_eq, hαβ, hα, hβ⟩

/-- **Necessity of the moduli conditions**: if a pairwise distinct boundary quadruple in
`Boundary n` (`2 ≤ n`) has a lift with Gram matrix `modelGramMatrix κ₁ κ₂ A` (`A ∈ [0, π / 2]`),
then `quatModuliCond n κ₁ κ₂ A` holds. -/
theorem quatModuliCond_of_gramMatrix_eq_modelGramMatrix {n : ℕ} (hn : 2 ≤ n)
    {p : Fin 4 → Boundary n} (hp : Pairwise fun i j ↦ p i ≠ p j) {nVec : HQuad[n]}
    (hnLift : ∀ i, IsLift (cB (p i)) (nVec i)) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    quatModuliCond n κ₁ κ₂ A := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hκ₁, hκ₂, _, hre₂⟩ := negreal_i hn1 hp hnLift hG
  obtain ⟨_, hre₁₂⟩ := negreal_iii hn1 hp hnLift hG
  obtain ⟨_, α, β, _, hαβ, hα, hβ⟩ := exists_sp_mulVec_eq_polarNormQuadruple hn1
    (fun i ↦ (hnLift i).isNull_of_boundary) hG
  exact (quatModuliCond_def n κ₁ κ₂ A).mpr ⟨hA, hre₁₂, hre₂, hκ₁, hκ₂,
    (exists_alpha_beta_iff_gramDiscriminantQuat hn hA hre₁₂).mp ⟨α, β, hαβ, hα, hβ⟩⟩

/-- For `2 ≤ n`, `tauSharp` of any pairwise distinct boundary quadruple lies in `rawModuliSet n`. -/
theorem tauSharp_mem_rawModuliSet {n : ℕ} (hn : 2 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) :
    tauSharp (by omega) p hp ∈ rawModuliSet n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hA, ht, _, _⟩ := tauSharp_spec hn1 p hp
  obtain ⟨nVec, hnLift, hnG⟩ := exists_isLift_gramMatrix_eq_normalizedGramMatrix hn1 p hp
  rw [normalizedGramMatrix_def] at hnG
  rcases hq : tauSharp hn1 p hp with ⟨c₁, c₂, c₃, t, A⟩
  rw [hq] at hA ht hnG
  dsimp only at hA ht hnG
  exact (mem_rawModuliSet_iff_quatModuliCond n c₁ c₂ c₃ t A).mpr
    ⟨ht, quatModuliCond_of_gramMatrix_eq_modelGramMatrix hn hp hnLift hA hnG⟩

/-- For `2 ≤ n`, `tauSharp` of any pairwise distinct boundary quadruple lies in
`sharpModuliSet n`. -/
theorem tauSharp_mem_sharpModuliSet {n : ℕ} (hn : 2 ≤ n) (p : Fin 4 → Boundary n)
    (hp : Pairwise fun i j ↦ p i ≠ p j) :
    tauSharp (by omega) p hp ∈ sharpModuliSet n := by
  have hn1 : 1 ≤ n := by omega
  have hraw := tauSharp_mem_rawModuliSet hn p hp
  have hs := (tauSharp_spec hn1 p hp).2.2.1
  rcases hq : tauSharp hn1 p hp with ⟨c₁, c₂, c₃, t, A⟩
  rw [hq] at hraw hs
  exact (mem_sharpModuliSet_iff n c₁ c₂ c₃ t A).mpr ⟨hraw, hs⟩

/-- **Realizability of `modelGramMatrix` (`2 ≤ n`)**: under the sign and nonvanishing conditions on
`(κ₁, κ₂, A)`, `modelGramMatrix κ₁ κ₂ A` is the Gram matrix of a lift of a pairwise distinct
quadruple in `Boundary n` if and only if `gramDiscriminantQuat κ₁ κ₂ A = 0` (`n = 2`) or
`gramDiscriminantQuat κ₁ κ₂ A ≤ 0` (`n ≠ 2`). -/
theorem exists_quadruple_isGramEquiv_modelGramMatrix_iff {n : ℕ} (hn : 2 ≤ n) {κ₁ κ₂ : ℍ[ℝ]}
    {A : ℝ} (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hre₁₂ : (κ₁ * star κ₂).re ≤ 0)
    (hre₂ : κ₂.re ≤ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) :
    (∃ p : Fin 4 → Boundary n, (Pairwise fun i j ↦ p i ≠ p j) ∧
      ∃ nVec : HQuad[n], (∀ i, IsLift (cB (p i)) (nVec i)) ∧
        gramMatrix nVec = mGM κ₁ κ₂ A) ↔
      if n = 2 then gramDiscriminantQuat κ₁ κ₂ A = 0 else gramDiscriminantQuat κ₁ κ₂ A ≤ 0 := by
  refine ⟨fun ⟨p, hp, nVec, hnLift, hG⟩ ↦
    ((quatModuliCond_def n κ₁ κ₂ A).mp
      (quatModuliCond_of_gramMatrix_eq_modelGramMatrix hn hp hnLift hA hG)).2.2.2.2.2,
    fun hD ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_alpha_beta_of_quatModuliCond hn
    ((quatModuliCond_def n κ₁ κ₂ A).mpr ⟨hA, hre₁₂, hre₂, hκ₁, hκ₂, hD⟩)
  let hN := isNull_polarNormQuadruple hn1 hκ₁ hαβ hα hβ
  refine ⟨fun i ↦ mkBoundary (polarNormQuadruple κ₁ κ₂ A α β i) (hN i),
    pairwise_mkBoundary_polarNormQuadruple_ne hn1 hκ₁ hκ₂ hαβ hα hβ,
    polarNormQuadruple κ₁ κ₂ A α β,
    fun i ↦ isLift_mkBoundary_coe _ (hN i),
    gramMatrix_polarNormQuadruple hn1 hαβ hα hβ⟩

/-- **Dimension-two normalized Gram matrix characterization (`n = 2`)**: a sharp gauge-normalized
candidate matrix is `normalizedGramMatrix` of some pairwise distinct quadruple in `Boundary 2` if
and only if `gramDiscriminant c₁ c₂ c₃ t A = 0`. -/
theorem exists_quadruple_normalizedGramMatrix_eq_dim_two_iff {c₁ c₂ c₃ : ℂ} {t A : ℝ}
    (hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hre₁₂ : (c₁ * star c₂).re + t * c₃.re ≤ 0)
    (hre₂ : c₂.re ≤ 0) (ht : 0 ≤ t) (hκ₁ : ‖c₁‖ ^ 2 + t ^ 2 ≠ 0)
    (hκ₂ : ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 ≠ 0) (hs : sharpModuliCond c₁ c₂ c₃ t A) :
    (∃ (p : Fin 4 → Boundary 2) (hp : Pairwise fun i j ↦ p i ≠ p j),
      normalizedGramMatrix (by decide) p hp =
        mGM (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A) ↔
      gramDiscriminant c₁ c₂ c₃ t A = 0 := by
  have hiff := exists_quadruple_isGramEquiv_modelGramMatrix_iff (n := 2) (by decide) hA
    (by rwa [re_κ₁OfCoord_mul_star_κOfComplex]) (by simpa using hre₂)
    (κ₁OfCoord_ne_zero_iff.mpr hκ₁) (κOfComplex_ne_zero_iff.mpr hκ₂)
  simp only [↓reduceIte, ← gramDiscriminant_eq_quat] at hiff
  rw [← hiff]
  refine ⟨fun ⟨p, hp, hN⟩ ↦ ?_, fun ⟨p, hp, nVec, hnLift, hG⟩ ↦ ⟨p, hp, ?_⟩⟩
  · obtain ⟨nVec, hnLift, hnG⟩ := exists_isLift_gramMatrix_eq_normalizedGramMatrix (by decide) p hp
    exact ⟨p, hp, nVec, hnLift, hnG.trans hN⟩
  · have htau := eq_tauSharp_of_sharpModuliCond (by decide) hp hnLift hA ht hs
      (hG ▸ isGramEquiv_refl _)
    rw [normalizedGramMatrix_def, ← htau]

/-- **Higher-dimensional normalized Gram matrix characterization (`2 < n`)**: a sharp
gauge-normalized candidate matrix is `normalizedGramMatrix` of some pairwise distinct quadruple in
`Boundary n` (`2 < n`) if and only if `gramDiscriminant c₁ c₂ c₃ t A ≤ 0`. -/
theorem exists_quadruple_normalizedGramMatrix_eq_of_two_lt_iff {n : ℕ} (hn : 2 < n)
    {c₁ c₂ c₃ : ℂ} {t A : ℝ} (hA : A ∈ Set.Icc 0 (Real.pi / 2))
    (hre₁₂ : (c₁ * star c₂).re + t * c₃.re ≤ 0) (hre₂ : c₂.re ≤ 0) (ht : 0 ≤ t)
    (hκ₁ : ‖c₁‖ ^ 2 + t ^ 2 ≠ 0) (hκ₂ : ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 ≠ 0)
    (hs : sharpModuliCond c₁ c₂ c₃ t A) :
    (∃ (p : Fin 4 → Boundary n) (hp : Pairwise fun i j ↦ p i ≠ p j),
      normalizedGramMatrix (by omega) p hp =
        mGM (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) A) ↔
      gramDiscriminant c₁ c₂ c₃ t A ≤ 0 := by
  have hn2 : n ≠ 2 := by omega
  have hiff := exists_quadruple_isGramEquiv_modelGramMatrix_iff (n := n) (by omega) hA
    (by rwa [re_κ₁OfCoord_mul_star_κOfComplex]) (by simpa using hre₂)
    (κ₁OfCoord_ne_zero_iff.mpr hκ₁) (κOfComplex_ne_zero_iff.mpr hκ₂)
  simp only [hn2, ↓reduceIte, ← gramDiscriminant_eq_quat] at hiff
  rw [← hiff]
  refine ⟨fun ⟨p, hp, hN⟩ ↦ ?_, fun ⟨p, hp, nVec, hnLift, hG⟩ ↦ ⟨p, hp, ?_⟩⟩
  · obtain ⟨nVec, hnLift, hnG⟩ := exists_isLift_gramMatrix_eq_normalizedGramMatrix (by omega) p hp
    exact ⟨p, hp, nVec, hnLift, hnG.trans hN⟩
  · have htau := eq_tauSharp_of_sharpModuliCond (by omega) hp hnLift hA ht hs
      (hG ▸ isGramEquiv_refl _)
    rw [normalizedGramMatrix_def, ← htau]

/-- **Right-linear dependence characterization of vanishing Gram discriminant (`2 ≤ n`)**: for any
lift `nVec` of a pairwise distinct boundary quadruple with
`gramMatrix nVec = modelGramMatrix κ₁ κ₂ A` (`A ∈ [0, π / 2]`), `gramDiscriminantQuat κ₁ κ₂ A = 0`
holds if and only if `nVec` is right `ℍ[ℝ]`-linearly dependent. -/
theorem gramDiscriminantQuat_eq_zero_iff_rightLinearDependent {n : ℕ} (hn : 2 ≤ n)
    {p : Fin 4 → Boundary n} (_hp : Pairwise fun i j ↦ p i ≠ p j) {nVec : HQuad[n]}
    (hnLift : ∀ i, IsLift (cB (p i)) (nVec i)) {κ₁ κ₂ : ℍ[ℝ]}
    {A : ℝ} (_hA : A ∈ Set.Icc 0 (Real.pi / 2)) (hG : gramMatrix nVec = mGM κ₁ κ₂ A) :
    gramDiscriminantQuat κ₁ κ₂ A = 0 ↔
      ∃ lam : Fin 4 → ℍ[ℝ], (∃ i, lam i ≠ 0) ∧ ∑ i : Fin 4, vSc (nVec i) (lam i) = 0 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨g, α, β, hgm, hαβ, hα, hβ⟩ := exists_sp_mulVec_eq_polarNormQuadruple hn1
    (fun i ↦ (hnLift i).isNull_of_boundary) hG
  rw [gramDiscriminantQuat_eq_zero_iff_exists_mul_add_eq_zero hαβ hα hβ]
  set v := polarNormQuadruple κ₁ κ₂ A α β
  have hlin_equiv : ∀ lam : Fin 4 → ℍ[ℝ],
      (∑ i : Fin 4, vSc (nVec i) (lam i) = 0) ↔ (∑ i : Fin 4, vSc (v i) (lam i) = 0) := by
    intro lam
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hg0 : g.val *ᵥ (∑ i : Fin 4, vSc (nVec i) (lam i)) = 0 := by rw [h, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_sum, Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_vecScale, hgm i]] at hg0
    · have hinv : g⁻¹.val *ᵥ (∑ i : Fin 4, vSc (v i) (lam i)) = 0 := by rw [h, Matrix.mulVec_zero]
      rw [Matrix.mulVec_sum] at hinv
      have hterm : ∀ i : Fin 4, g⁻¹.val *ᵥ vSc (v i) (lam i) = vSc (nVec i) (lam i) := fun i ↦ by
        rw [mulVec_vecScale, ← hgm i, Matrix.mulVec_mulVec,
          show g⁻¹.val * g.val = 1 from congrArg Sp.val (inv_mul_cancel g), Matrix.one_mulVec]
      rwa [Finset.sum_congr rfl fun i _ ↦ hterm i] at hinv
  constructor
  · rintro ⟨μ, ν, hne, hrel⟩
    let lam : Fin 4 → ℍ[ℝ] := ![-μ - star κ₂ * ν, expIQuat (-A) * μ - star κ₁ * ν, μ, ν]
    have hlam_ne : ∃ i, lam i ≠ 0 :=
      hne.elim (fun hμ ↦ ⟨2, hμ⟩) (fun hν ↦ ⟨3, hν⟩)
    refine ⟨lam, hlam_ne, (hlin_equiv lam).mpr ?_⟩
    refine funext (fin_cases_zlm ?_ ?_ fun k ↦ ?_)
    · simp only [Fin.sum_univ_four, Pi.add_apply, Pi.zero_apply, vecScale_apply, v,
        polar_zero_zero hn1, polar_one_zero, polar_two_zero, polar_three_zero, lam]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul,
        neg_mul]
      abel
    · simp only [Fin.sum_univ_four, Pi.add_apply, Pi.zero_apply, vecScale_apply, v,
        polar_zero_last, polar_one_last hn1, polar_two_last hn1, polar_three_last hn1, lam]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul]
      abel
    · simp only [Fin.sum_univ_four, Pi.add_apply, Pi.zero_apply, vecScale_apply, v,
        polar_zero_mid, polar_one_mid, polar_two_mid, polar_three_mid, lam]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
      exact hrel k
  · rintro ⟨lam, ⟨i₀, hi₀⟩, hsum⟩
    have hvsum := (hlin_equiv lam).mp hsum
    have hrel : ∀ k : Fin (n - 1), α k * lam 2 + β k * lam 3 = 0 := fun k ↦ by
      have hk := congrFun hvsum (midIdx k)
      simpa [Fin.sum_univ_four, v, polar_zero_mid, polar_one_mid, polar_two_mid, polar_three_mid]
        using hk
    refine ⟨lam 2, lam 3, ?_, hrel⟩
    by_contra! hboth
    rcases hboth with ⟨h2, h3⟩
    have h1 : lam 1 = 0 := by
      have hz := congrFun hvsum 0
      simpa [Fin.sum_univ_four, v, polar_zero_zero hn1, polar_one_zero, polar_two_zero,
        polar_three_zero, h2, h3] using hz
    have h0 : lam 0 = 0 := by
      have hl := congrFun hvsum (Fin.last n)
      simpa [Fin.sum_univ_four, v, polar_zero_last, polar_one_last hn1, polar_two_last hn1,
        polar_three_last hn1, h2, h3] using hl
    exact hi₀ (fin4_cases (P := fun i ↦ lam i = 0) h0 h1 h2 h3 i₀)

/-! ### 2. Vanishing-Angle Lift Dependence and Non-Uniqueness Counterexample -/

/-- At vanishing Cartan angular invariant `A = 0` (`2 ≤ n`), there exists a pairwise distinct
quadruple `p : Fin 4 → Boundary n` admitting two distinct normalized parameter tuples satisfying
`0 ≤ t` and `sigmaNormCond c₃ t` in the same `IsGramEquiv` class, and two lifts `pVec₁, pVec₂` of
`p` on which `stepThreeC₁` takes distinct values `2 - 2i ≠ 2 + 2i`. -/
theorem exists_boundary_quadruple_cartanAngle_zero_normprocess_not_unique {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : Fin 4 → Boundary n) (_hp : Pairwise fun i j ↦ p i ≠ p j)
      (pVec₁ pVec₂ : HQuad[n]),
      cA (by omega) (cB (p 0)) (cB (p 1)) (cB (p 2)) = 0 ∧
      (∀ i, IsLift (cB (p i)) (pVec₁ i)) ∧
      (∀ i, IsLift (cB (p i)) (pVec₂ i)) ∧
      stepThreeC₁ pVec₁ ≠ stepThreeC₁ pVec₂ ∧
      ∃ (c₁ c₂ c₃ c₁' c₂' c₃' : ℂ) (t t' : ℝ),
        (c₁, c₂, c₃, t, (0 : ℝ)) ≠ (c₁', c₂', c₃', t', (0 : ℝ)) ∧
        0 ≤ t ∧ 0 ≤ t' ∧ sigmaNormCond c₃ t ∧ sigmaNormCond c₃' t' ∧
        IsGramEquiv (gramMatrix (fun i ↦ stdLift (by omega) (cB (p i))))
          (mGM (κ₁OfCoord c₁ t) (κOfComplex c₂ c₃) 0) ∧
        IsGramEquiv (gramMatrix (fun i ↦ stdLift (by omega) (cB (p i))))
          (mGM (κ₁OfCoord c₁' t') (κOfComplex c₂' c₃') 0) := by
  have hn1 : 1 ≤ n := by omega
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let κ₁ : ℍ[ℝ] := κ₁OfCoord (2 + 2 * Complex.I) 0
  let κ₂ : ℍ[ℝ] := κOfComplex (-1) 0
  let α : Fin (n - 1) → ℍ[ℝ] := Pi.single i₀ ⟨1, 1, 0, 0⟩
  let β : Fin (n - 1) → ℍ[ℝ] := Pi.single i₀ ⟨-2, 0, 0, 0⟩
  have hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-0) - κ₁ := by
    dsimp only [α, β]
    rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same]
    exact qext (by simp [κ₁, κ₂]) (by simp [κ₁, κ₂]) (by simp [κ₁, κ₂]) (by simp [κ₁, κ₂])
  have hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos 0 := by
    rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [α, hk])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp only [α, Pi.single_eq_same, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Real.cos_zero]
    norm_num
  have hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re := by
    rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [β, hk])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp only [β, Pi.single_eq_same, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', κ₁, κ₂, re_κ₁OfCoord_mul_star_κOfComplex]
    norm_num
  have hκ₁_ne : κ₁ ≠ 0 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; simp [κ₁] at this
  have hκ₂_ne : κ₂ ≠ 0 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; simp [κ₂] at this
  let hN := isNull_polarNormQuadruple hn1 hκ₁_ne hαβ hα hβ
  let pVec₁ : HQuad[n] := polarNormQuadruple κ₁ κ₂ 0 α β
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hqj_ne : qj ≠ 0 := fun h ↦ by have := congrArg QuaternionAlgebra.imJ h; simp [qj] at this
  let pVec₂ : HQuad[n] := fun i ↦ vSc (pVec₁ i) qj
  let p : Fin 4 → Boundary n := fun i ↦ mkBoundary (pVec₁ i) (hN i)
  have hp : Pairwise fun i j ↦ p i ≠ p j :=
    pairwise_mkBoundary_polarNormQuadruple_ne hn1 hκ₁_ne hκ₂_ne hαβ hα hβ
  have hpL₁ : ∀ i, IsLift (cB (p i)) (pVec₁ i) := fun i ↦ isLift_mkBoundary_coe _ (hN i)
  have hpL₂ : ∀ i, IsLift (cB (p i)) (pVec₂ i) := fun i ↦ (hpL₁ i).vecScale hqj_ne
  have hG₁ : gramMatrix pVec₁ = mGM κ₁ κ₂ 0 := gramMatrix_polarNormQuadruple hn1 hαβ hα hβ
  have hCA : cA hn1 (cB (p 0)) (cB (p 1)) (cB (p 2)) = 0 := by
    rw [cartanAngle_eq_liftCartanAngle hn1 (hpL₁ 0) (hpL₁ 1) (hpL₁ 2)]
    exact (somerelations_i ⟨le_rfl, by positivity⟩ hG₁).2.2
  have hstep : ∀ {v : HQuad[n]} {c : ℂ},
      gramMatrix v = mGM (κ₁OfCoord c 0) κ₂ 0 → stepThreeC₁ v = star c := by
    intro v c hGv
    have hE : ∀ i j, hF (v i) (v j) = mGM (κ₁OfCoord c 0) κ₂ 0 i j := fun i j ↦ by
      rw [← gramMatrix_apply, hGv]
    have hl₂ : stepOneLambda₂ v = 1 := by rw [stepOneLambda₂_def, hE 1 0]; simp
    have hl₃ : stepOneLambda₃ v = 1 := by rw [stepOneLambda₃_def, hE 2 1, hE 0 1]; simp
    have hl₄ : stepOneLambda₄ v = 1 := by rw [stepOneLambda₄_def, hE 3 2, hE 1 2, hE 1 0]; simp
    have hw : hF (v 0) (vSc (v 2) (stepOneLambda₃ v)) = -1 := by
      rw [hl₃, vecScale_one, hE 0 2]; simp
    have hl₁ : stepOneLambda₁ v = qj := by
      rw [stepOneLambda₁_def]; dsimp only
      rw [hw, norm_neg, norm_one, Real.sqrt_one, inv_one, one_smul, quatNu_def]
      simp [qj]
    have hqj_inv : (star qj)⁻¹ = qj := by
      rw [Quaternion.inv_def, Quaternion.normSq_def']; exact qext (by simp [qj])
        (by simp [qj]) (by simp [qj]) (by simp [qj])
    set a := star qj * κ₁OfCoord c 0 * qj
    set b := star qj * κ₂ * qj
    have ha_eq : a = κ₁OfCoord (star c) 0 := qext (by simp [a, qj]) (by simp [a, qj])
      (by simp [a, qj]) (by simp [a, qj])
    have hb_eq : b = κ₂ := qext (by simp [b, qj, κ₂]) (by simp [b, qj, κ₂])
      (by simp [b, qj, κ₂]) (by simp [b, qj, κ₂])
    have hμ : stepTwoMu v = 1 := by
      rw [stepTwoMu_def]; dsimp only
      rw [hl₁, hl₂, hl₄, one_mul, hqj_inv, hermForm_vecScale_right, hermForm_vecScale_left,
        hermForm_vecScale_right, hermForm_vecScale_left, hE 0 3, hE 1 3,
        modelGramMatrix_zero_three, modelGramMatrix_one_three, ← mul_assoc, ← mul_assoc]
      change quatSigma a b = 1
      rw [ha_eq, hb_eq, quatSigma_def]; simp [κ₂]
    have hn0 : normLift v 0 = vSc (v 0) qj := by
      rw [normLift_apply, normNu_def]; simp [hl₁, hμ]
    have hn3 : normLift v 3 = vSc (v 3) qj := by
      rw [normLift_apply, normNu_def]; simp [hl₁, hl₄, hqj_inv, hμ]
    rw [stepThreeC₁_def, hn0, hn3, hermForm_vecScale_right, hermForm_vecScale_left, hE 0 3,
      modelGramMatrix_zero_three, ← mul_assoc]
    change Quaternion.cFst a = star c
    rw [ha_eq, cFst_κ₁OfCoord]
  have hG₂ : gramMatrix pVec₂ = mGM (κ₁OfCoord (2 - 2 * Complex.I) 0) κ₂ 0 := by
    refine Matrix.ext fun i r ↦ ?_
    rw [show pVec₂ = fun k ↦ vSc (pVec₁ k) qj from rfl, gramMatrix_vecScale, hG₁]
    revert i r; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      · simp only [modelGramMatrix_diag, modelGramMatrix_zero_one, modelGramMatrix_zero_two,
          modelGramMatrix_zero_three, modelGramMatrix_one_zero, modelGramMatrix_one_two,
          modelGramMatrix_one_three, modelGramMatrix_two_zero, modelGramMatrix_two_one,
          modelGramMatrix_two_three, modelGramMatrix_three_zero, modelGramMatrix_three_one,
          modelGramMatrix_three_two, expIQuat_zero, neg_zero]
        exact qext (by simp [qj, κ₁, κ₂]) (by simp [qj, κ₁, κ₂]) (by simp [qj, κ₁, κ₂])
          (by simp [qj, κ₁, κ₂])
  have hc₁_1 : stepThreeC₁ pVec₁ = 2 - 2 * Complex.I := by
    rw [hstep hG₁]; simp; ring
  have hc₁_2 : stepThreeC₁ pVec₂ = 2 + 2 * Complex.I := by
    rw [hstep hG₂]; simp
  have hne_c : stepThreeC₁ pVec₁ ≠ stepThreeC₁ pVec₂ := by
    rw [hc₁_1, hc₁_2]; intro h
    have him := congrArg Complex.im h; simp at him; norm_num at him
  have hEqStd₁ : IsGramEquiv (gramMatrix (fun i ↦ stdLift hn1 (cB (p i))))
      (mGM (κ₁OfCoord (2 + 2 * Complex.I) 0) (κOfComplex (-1) 0) 0) :=
    hG₁ ▸ isGramEquiv_gramMatrix_of_isLift (fun i ↦ cB (p i))
      (fun i ↦ isLift_stdLift hn1 (cB (p i))) hpL₁
  have hEqStd₂ : IsGramEquiv (gramMatrix (fun i ↦ stdLift hn1 (cB (p i))))
      (mGM (κ₁OfCoord (2 - 2 * Complex.I) 0) (κOfComplex (-1) 0) 0) :=
    hG₂ ▸ isGramEquiv_gramMatrix_of_isLift (fun i ↦ cB (p i))
      (fun i ↦ isLift_stdLift hn1 (cB (p i))) hpL₂
  have hσ₀ : sigmaNormCond 0 0 := (sigmaNormCond_def 0 0).mpr fun _ ↦ ⟨by simp, by simp⟩
  refine ⟨p, hp, pVec₁, pVec₂, hCA, hpL₁, hpL₂, hne_c,
    2 + 2 * Complex.I, -1, 0, 2 - 2 * Complex.I, -1, 0, 0, 0, ?_,
    le_rfl, le_rfl, hσ₀, hσ₀, hEqStd₁, hEqStd₂⟩
  intro h
  have him := congrArg (fun x : ℂ × ℂ × ℂ × ℝ × ℝ ↦ x.1.im) h
  simp at him; norm_num at him

/-! ### 3. Complex Siegel Hermitian Gram Matrix and Determinant Identities -/

/-- Complex signature-`(n, 1)` Siegel Hermitian matrix `J` on `ℂ^{n+1}`. -/
def siegelJComplex (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0

/-- Defining formula for `siegelJComplex`. -/
theorem siegelJComplex_def (n : ℕ) : siegelJComplex n = Matrix.of fun i j ↦
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `siegelJComplex`. -/
@[simp]
theorem siegelJComplex_apply (n : ℕ) (i j : Fin (n + 1)) : siegelJComplex n i j =
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0 := by
  rfl

/-- Embedding `siegelJComplex n` entrywise into `ℍ[ℝ]` recovers `siegelJ n`. -/
theorem ofComplex_siegelJComplex (n : ℕ) (i j : Fin (n + 1)) :
    Quaternion.ofComplex (siegelJComplex n i j) = siegelJ n i j := by
  simp only [siegelJComplex_apply, siegelJ_apply]
  split_ifs <;> simp

/-- `siegelJComplex n` is Hermitian. -/
@[simp]
theorem siegelJComplex_conjTranspose (n : ℕ) : (siegelJComplex n)ᴴ = siegelJComplex n := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, siegelJComplex_apply]
  split_ifs <;> simp <;> grind

/-- Complex `4 × 4` Hermitian Gram matrix `Nᴴ * siegelJComplex n * N` of a `(n + 1) × 4` matrix `N`
of column lifts in `ℂ^{n+1}`. -/
def complexHermGram {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Nᴴ * siegelJComplex n * N

/-- Defining formula for `complexHermGram`. -/
theorem complexHermGram_def {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin 4) ℂ) :
    complexHermGram N = Nᴴ * siegelJComplex n * N := by
  rfl

/-- `complexHermGram N` is Hermitian. -/
@[simp]
theorem complexHermGram_conjTranspose {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin 4) ℂ) :
    (complexHermGram N)ᴴ = complexHermGram N := by
  simp [complexHermGram_def, Matrix.mul_assoc]

private lemma star_ofComplex_eq (z : ℂ) :
    star (Quaternion.ofComplex z) = Quaternion.ofComplex (star z) :=
  qext (by simp) (by simp) (by simp) (by simp)

/-- Relation between `gramMatrix` of embedded complex column lifts and `complexHermGram N`. -/
theorem gramMatrix_ofComplex_eq_complexHermGram {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin 4) ℂ)
    (i j : Fin 4) :
    gramMatrix (fun c r ↦ Quaternion.ofComplex (N r c)) i j =
      Quaternion.ofComplex (star (complexHermGram N i j)) := by
  have hji : star (complexHermGram N i j) = complexHermGram N j i := by
    rw [← Matrix.conjTranspose_apply, complexHermGram_conjTranspose]
  rw [hji, gramMatrix_apply, hermForm_def, dotProduct]
  simp only [complexHermGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply, mulVec,
    dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, ← ofComplex_siegelJComplex,
    star_ofComplex_eq, ← map_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

/-- Determinant of `siegelJComplex 3` equals `-1`. -/
theorem det_siegelJComplex_three : (siegelJComplex 3).det = -1 := by
  have heq : siegelJComplex 3 =
      (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix (Equiv.swap (0 : Fin 4) 3) id := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [siegelJComplex_apply, Equiv.swap_apply_def,
      Matrix.one_apply]
  rw [heq, Matrix.det_permute, Equiv.Perm.sign_swap (by decide), Matrix.det_one]
  norm_num

/-- For any `4 × 4` complex lift matrix `N`, `(complexHermGram N).det = -((‖N.det‖ ^ 2 : ℝ) : ℂ)`
and its real part is `-‖N.det‖ ^ 2 ≤ 0`. -/
theorem det_complexHermGram_three (N : Matrix (Fin 4) (Fin 4) ℂ) :
    (complexHermGram N).det = -((‖N.det‖ ^ 2 : ℝ) : ℂ) ∧
      ((complexHermGram N).det).re = -‖N.det‖ ^ 2 ∧
      ((complexHermGram N).det).re ≤ 0 := by
  have hdet : (complexHermGram N).det = -((‖N.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [complexHermGram_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      det_siegelJComplex_three, mul_neg, mul_one, neg_mul, Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨hdet, ?_, ?_⟩
  · rw [hdet, Complex.neg_re, Complex.ofReal_re]
  · rw [hdet, Complex.neg_re, Complex.ofReal_re]; linarith [sq_nonneg ‖N.det‖]

/-- Vanishing of `(complexHermGram N).det` is equivalent to `N.det = 0`. -/
theorem det_complexHermGram_three_eq_zero_iff (N : Matrix (Fin 4) (Fin 4) ℂ) :
    (complexHermGram N).det = 0 ↔ N.det = 0 := by
  rw [(det_complexHermGram_three N).1, neg_eq_zero, Complex.ofReal_eq_zero, sq_eq_zero_iff,
    norm_eq_zero]

/-- Whenever `(complexHermGram N).det = 0` (`n = 3`), the four columns of `N` are `ℂ`-linearly
dependent. -/
theorem not_linearIndependent_cols_of_det_complexHermGram_eq_zero {N : Matrix (Fin 4) (Fin 4) ℂ}
    (h : (complexHermGram N).det = 0) : ¬ LinearIndependent ℂ (fun j r ↦ N r j) := by
  have hdet : N.det = 0 := (det_complexHermGram_three_eq_zero_iff N).mp h
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  intro hli
  have hsum : ∑ j : Fin 4, v j • (fun r ↦ N r j) = 0 := funext fun r ↦ by
    simpa [mulVec, dotProduct, mul_comm] using congrFun hv0 r
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v hsum))


end Papers.arxiv_1505_01240
