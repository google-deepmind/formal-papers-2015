module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Ariznabarreta, Manuel Mañas,
   "Linear spectral transformations for multivariate orthogonal polynomials and multispectral
   Toda hierarchies", arXiv:1511.09129 (v5), https://arxiv.org/abs/1511.09129. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1511_09129.TodaLaxZS
public import Papers.arxiv_1511_09129.TodaSpectral

/-!
# Polynomial Reductions of the Multispectral 2D Toda Hierarchy

This module formalizes polynomial matrix invariance, Lax and wave-matrix reduction identities,
and the symmetric multi-Hankel / MVOPR reduction from Subsection 4.4 of Gerardo Ariznabarreta and
Manuel Mañas, *Linear spectral transformations for multivariate orthogonal polynomials and
multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `IsPolyInvariant`, `isPolyInvariant_iff_isTodaLinearSpectral`, `isPolyInvariant_iff_gramMatVec`,
  `isPolyInvariant_todaGram`, `isPolyInvariant_pow`: `(Q₁, Q₂)`-invariance, bilinear-form
  equivalence, flow preservation, and power closure (Definition 4.6).
* `evalLax₁_eq_evalLax₂_of_isPolyInvariant`, `evalLax₁_pow_eq_evalLax₂_pow`,
  `sum_zsMat_eq_evalLax₁`, `sum_zsMat_eq_evalLax₂`, `reduction_waveMat₁`, `reduction_waveMat₂`,
  `reduction_laxMat₁`, `reduction_laxMat₂`: Lax equality, Zakharov–Shabat sum identity, and
  wave/Lax reduction systems (Proposition 4.10).
* `isPolyInvariant_momentMat_X`, `isPolyInvariant_momentMat`, `laxMat₁_eq_laxMat₂_momentMat`,
  `isBanded_laxMat₁_momentMat`, `laxMat₁_momentMat_zero`, `laxMat₂_momentMat_zero`,
  `todaGram_momentMat_eq_vacuumWave_sub_mul`, `pderivBlockMat_add_waveMat₁_momentMat`,
  `pderivBlockMat_add_waveMat₂_momentMat`, `pderivBlockMat_add_laxMat₁_momentMat`,
  `pderivBlockMat_add_laxMat₂_momentMat`: multi-Hankel / MVOPR reduction, block tridiagonality,
  Jacobi identification at `t = 0`, single-flow collapse, and differential invariance.

## Source correspondence

* `main.tex`, Subsection 4.4 (lines 2285–2354): Definition 4.6
  (`\label{eq:invariance_polynomial}`), Proposition 4.10 (`\label{eq:q1_q2_invariance_Lax}`,
  `\label{eq:reduction_wave}`, `\label{eq:reduction_lax}`), and MVOPR reduction (lines 2344–2354).

## Formalization Notes

* In the proof of Proposition 4.10(2) (`main.tex`, line 2335), the second identity prints
  `\sum_q Q^n_{2,q} B_{2,q} = ((Q_1(L_2))^n)_-` with `Q_1` instead of `Q_2`; the intended identity
  uses `Q_2(L_2)` (`sum_zsMat₂_eq_strictLowerPart_evalLax₂`), which matches `Q_1(L_1)` by
  Proposition 4.10(1). See `Papers/arxiv-1511.09129/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1511_09129

open GradedBlockMat (IsBanded IsRowFinite IsColFinite isLowerUnitriangular_unitriInv
  isColFinite_transpose_iff unitriInv_mul add_mul_of_isRowFinite mul_add_of_isRowFinite
  add_mul_of_isColFinite)
open scoped Matrix Topology

variable {D : ℕ}

/-! ### Internal finite-sum, projection, and commutator helpers -/

private theorem finset_sum_pred_map {ι : Type*} (P : GradedBlockMat D ℂ → Prop)
    (F : GradedBlockMat D ℂ → GradedBlockMat D ℂ)
    (hP0 : P 0) (hPadd : ∀ {A B}, P A → P B → P (A + B))
    (hF0 : F 0 = 0) (hFadd : ∀ {A B}, P A → P B → F (A + B) = F A + F B)
    (s : Finset ι) (f : ι → GradedBlockMat D ℂ) (hf : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) ∧ F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hP0, by simpa using hF0⟩
  | insert a s ha ih =>
    have haP := hf a (Finset.mem_insert_self a s)
    have ⟨hsP, hsF⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hPadd haP hsP, (hFadd haP hsP).trans (congrArg _ hsF)⟩

private theorem finset_sum_map {ι : Type*} (F : GradedBlockMat D ℂ → GradedBlockMat D ℂ)
    (h0 : F 0 = 0) (hadd : ∀ A B, F (A + B) = F A + F B) (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) : F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) :=
  (finset_sum_pred_map (fun _ ↦ True) F trivial (fun _ _ ↦ trivial) h0 (fun _ _ ↦ hadd _ _) s f
    fun _ _ ↦ trivial).2

private theorem isRowFinite_smul (c : ℂ) {A : GradedBlockMat D ℂ} (hA : A.IsRowFinite) :
    (c • A).IsRowFinite := fun k ↦
  let ⟨N, hN⟩ := hA k; ⟨N, fun l hl ↦ by rw [GradedBlockMat.smul_apply, hN l hl, smul_zero]⟩

private theorem isColFinite_smul (c : ℂ) {A : GradedBlockMat D ℂ} (hA : A.IsColFinite) :
    (c • A).IsColFinite := fun l ↦
  let ⟨N, hN⟩ := hA l; ⟨N, fun k hk ↦ by rw [GradedBlockMat.smul_apply, hN k hk, smul_zero]⟩

private theorem sum_mul_of_isRowFinite {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) (hf : ∀ i ∈ s, (f i).IsRowFinite) (B : GradedBlockMat D ℂ) :
    (∑ i ∈ s, f i).IsRowFinite ∧ (∑ i ∈ s, f i).mul B = ∑ i ∈ s, (f i).mul B :=
  finset_sum_pred_map IsRowFinite (·.mul B) (fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩)
    (fun hA hB k ↦ let ⟨N₁, h₁⟩ := hA k; let ⟨N₂, h₂⟩ := hB k; ⟨max N₁ N₂, fun l hl ↦ by
      rw [GradedBlockMat.add_apply, h₁ l (le_trans (le_max_left _ _) hl),
        h₂ l (le_trans (le_max_right _ _) hl), add_zero]⟩)
    (GradedBlockMat.zero_mul B) (fun hA hB ↦ add_mul_of_isRowFinite hA hB B) s f hf

private theorem mul_sum_of_isRowFinite {ι : Type*} (s : Finset ι) {A : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (f : ι → GradedBlockMat D ℂ) :
    A.mul (∑ i ∈ s, f i) = ∑ i ∈ s, A.mul (f i) :=
  finset_sum_map (A.mul ·) (GradedBlockMat.mul_zero A) (mul_add_of_isRowFinite hA) s f

private theorem sum_mul_of_isColFinite {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) {B : GradedBlockMat D ℂ} (hB : B.IsColFinite) :
    (∑ i ∈ s, f i).mul B = ∑ i ∈ s, (f i).mul B :=
  finset_sum_map (·.mul B) (GradedBlockMat.zero_mul B) (fun _ _ ↦ add_mul_of_isColFinite _ _ hB) s f

private theorem mul_sum_of_isColFinite {ι : Type*} (s : Finset ι) (A : GradedBlockMat D ℂ)
    (f : ι → GradedBlockMat D ℂ) (hf : ∀ i ∈ s, (f i).IsColFinite) :
    (∑ i ∈ s, f i).IsColFinite ∧ A.mul (∑ i ∈ s, f i) = ∑ i ∈ s, A.mul (f i) :=
  finset_sum_pred_map IsColFinite (A.mul ·) (fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩)
    (fun hA hB l ↦ let ⟨N₁, h₁⟩ := hA l; let ⟨N₂, h₂⟩ := hB l; ⟨max N₁ N₂, fun k hk ↦ by
      rw [GradedBlockMat.add_apply, h₁ k (le_trans (le_max_left _ _) hk),
        h₂ k (le_trans (le_max_right _ _) hk), add_zero]⟩)
    (GradedBlockMat.mul_zero A) (fun hA hB ↦ mul_add_of_isColFinite A hA hB) s f hf

private theorem transpose_finset_sum {ι : Type*} (s : Finset ι) (f : ι → GradedBlockMat D ℂ) :
    (∑ i ∈ s, f i).transpose = ∑ i ∈ s, (f i).transpose :=
  finset_sum_map GradedBlockMat.transpose GradedBlockMat.transpose_zero
    GradedBlockMat.transpose_add s f

private theorem upperPart_finset_sum {ι : Type*} (s : Finset ι) (f : ι → GradedBlockMat D ℂ) :
    (∑ i ∈ s, f i).upperPart = ∑ i ∈ s, (f i).upperPart :=
  finset_sum_map GradedBlockMat.upperPart
    (GradedBlockMat.ext fun k l ↦ by by_cases hkl : k ≤ l <;> simp [hkl])
    (fun _ _ ↦ GradedBlockMat.ext fun k l ↦ by by_cases hkl : k ≤ l <;> simp [hkl]) s f

private theorem strictLowerPart_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) :
    (∑ i ∈ s, f i).strictLowerPart = ∑ i ∈ s, (f i).strictLowerPart :=
  finset_sum_map GradedBlockMat.strictLowerPart
    (GradedBlockMat.ext fun k l ↦ by by_cases hlk : l < k <;> simp [hlk])
    (fun _ _ ↦ GradedBlockMat.ext fun k l ↦ by by_cases hlk : l < k <;> simp [hlk]) s f

private theorem commutator_smul_left (c : ℂ) (A B : GradedBlockMat D ℂ) :
    GradedBlockMat.commutator (c • A) B = c • GradedBlockMat.commutator A B := by
  rw [GradedBlockMat.commutator_def, GradedBlockMat.commutator_def, GradedBlockMat.smul_mul,
    GradedBlockMat.mul_smul, smul_sub]

private theorem commutator_sum_left_of_isRowFinite {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) (hf : ∀ i ∈ s, (f i).IsRowFinite)
    {C : GradedBlockMat D ℂ} (hC : C.IsRowFinite) :
    GradedBlockMat.commutator (∑ i ∈ s, f i) C = ∑ i ∈ s, GradedBlockMat.commutator (f i) C := by
  simp only [GradedBlockMat.commutator_def]
  rw [(sum_mul_of_isRowFinite s f hf C).2, mul_sum_of_isRowFinite s hC f, Finset.sum_sub_distrib]

private theorem commutator_sum_left_of_isColFinite {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) (hf : ∀ i ∈ s, (f i).IsColFinite)
    {C : GradedBlockMat D ℂ} (hC : C.IsColFinite) :
    GradedBlockMat.commutator (∑ i ∈ s, f i) C = ∑ i ∈ s, GradedBlockMat.commutator (f i) C := by
  simp only [GradedBlockMat.commutator_def]
  rw [sum_mul_of_isColFinite s f hC, (mul_sum_of_isColFinite s C f hf).2, Finset.sum_sub_distrib]

/-! ### Definition 4.6: Polynomial invariance of semi-infinite Gram matrices -/

/-- A semi-infinite matrix `G` is `(Q₁, Q₂)`-invariant if `Q₁(Λ) G = G Q₂(Λ)ᵀ`
(Definition 4.6, `\label{eq:invariance_polynomial}`). -/
def IsPolyInvariant (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (G : GradedBlockMat D ℂ) : Prop :=
  (evalSpectral Q₁).mul G = G.mul (evalSpectral Q₂).transpose

theorem isPolyInvariant_def (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (G : GradedBlockMat D ℂ) :
    IsPolyInvariant Q₁ Q₂ G = ((evalSpectral Q₁).mul G = G.mul (evalSpectral Q₂).transpose) := by
  rfl

@[simp, grind =] theorem isPolyInvariant_iff (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (G : GradedBlockMat D ℂ) :
    IsPolyInvariant Q₁ Q₂ G ↔ (evalSpectral Q₁).mul G = G.mul (evalSpectral Q₂).transpose :=
  Iff.rfl

/-- Polynomial invariance `Q₁(Λ) G = G Q₂(Λ)ᵀ` is the self-transformation case `Ĝ = G` of
`IsTodaLinearSpectral`. -/
theorem isPolyInvariant_iff_isTodaLinearSpectral (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (G : GradedBlockMat D ℂ) :
    IsPolyInvariant Q₁ Q₂ G ↔ IsTodaLinearSpectral Q₁ Q₂ G G := by
  rw [isPolyInvariant_iff, isTodaLinearSpectral_iff, eq_comm]

/-- Bilinear-form reformulation `⟨Q₁(x) χ(x), χ(x)ᵀ⟩_G = ⟨χ(x), χ(x)ᵀ Q₂(x)⟩_G` of
`(Q₁, Q₂)`-invariance (`main.tex`, lines 2298–2301). -/
theorem isPolyInvariant_iff_gramMatVec (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (G : GradedBlockMat D ℂ) :
    IsPolyInvariant Q₁ Q₂ G ↔
      gramMatVec G (polyVecMul Q₁ (monomialPolyVec D)) (monomialPolyVec D) =
        gramMatVec G (monomialPolyVec D) (polyVecMul Q₂ (monomialPolyVec D)) := by
  rw [isPolyInvariant_iff, evalSpectral_mul_eq_gramMatVec, mul_evalSpectral_transpose_eq_gramMatVec]

/-- Preservation of `(Q₁, Q₂)`-invariance under the Toda flow `G ↦ G(t₁, t₂)`. -/
theorem isPolyInvariant_todaGram {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hinv : IsPolyInvariant Q₁ Q₂ G) :
    IsPolyInvariant Q₁ Q₂ (todaGram G t₁ t₂) :=
  (isPolyInvariant_iff_isTodaLinearSpectral _ _ _).mpr
    (todaLinearSpectral_todaGram hG hG ht₁ ht₂
      ((isPolyInvariant_iff_isTodaLinearSpectral _ _ _).mp hinv))

/-- Identity polynomial invariance `IsPolyInvariant 1 1 G`. -/
theorem isPolyInvariant_one (G : GradedBlockMat D ℂ) : IsPolyInvariant 1 1 G := by
  simp [isPolyInvariant_iff]

/-- Multiplicative closure of polynomial invariance. -/
theorem isPolyInvariant_mul {P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hP : IsPolyInvariant P₁ P₂ G) (hQ : IsPolyInvariant Q₁ Q₂ G) :
    IsPolyInvariant (P₁ * Q₁) (P₂ * Q₂) G := by
  have hP₁ := isRowFinite_evalSpectral P₁; have hQ₁ := isRowFinite_evalSpectral Q₁
  have hP₂T := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral P₂)
  have hQ₂T := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)
  rw [isPolyInvariant_iff, evalSpectral_mul, GradedBlockMat.mul_assoc (Or.inl ⟨hP₁, hQ₁⟩),
    (isPolyInvariant_iff _ _ _).mp hQ, ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hP₁, hQ₂T⟩)),
    (isPolyInvariant_iff _ _ _).mp hP, GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hP₂T, hQ₂T⟩)),
    ← GradedBlockMat.transpose_mul, ← evalSpectral_mul, mul_comm Q₂ P₂]

/-- Power closure: if `G` is `(Q₁, Q₂)`-invariant then `G` is `(Q₁ ^ n, Q₂ ^ n)`-invariant for all
`n : ℕ`. -/
theorem isPolyInvariant_pow {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hinv : IsPolyInvariant Q₁ Q₂ G) : ∀ n : ℕ, IsPolyInvariant (Q₁ ^ n) (Q₂ ^ n) G
  | 0 => by simp [pow_zero]
  | n + 1 => by rw [pow_succ, pow_succ]; exact isPolyInvariant_mul (isPolyInvariant_pow hinv n) hinv

/-! ### Proposition 4.10: Lax equality, ZS sum decomposition, and wave/Lax reductions -/

/-- Monomial-sum expansion of `Q(L₁)` in terms of multi-index Lax powers `(L₁)^α`. -/
theorem evalLax₁_eq_sum_laxPow₁ (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (P : MvPolynomial (Fin D) ℂ) :
    evalLax₁ G t₁ t₂ P = ∑ α ∈ P.support, P.coeff α • laxPow₁ G t₁ t₂ α := by
  have hS₁ := (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite
  rw [evalLax₁_def, evalSpectral_def, mul_sum_of_isRowFinite P.support hS₁,
    (sum_mul_of_isRowFinite P.support _ (fun α _ ↦ by
      rw [GradedBlockMat.mul_smul]
      exact isRowFinite_smul _ (hS₁.mul (isBanded_spectralPow D α).isRowFinite)) _).2]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [GradedBlockMat.mul_smul, GradedBlockMat.smul_mul, laxPow₁_def]

/-- Monomial-sum expansion of `Q(L₂)` in terms of multi-index Lax powers `(L₂)^α`. -/
theorem evalLax₂_eq_sum_laxPow₂ (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (P : MvPolynomial (Fin D) ℂ) :
    evalLax₂ G t₁ t₂ P = ∑ α ∈ P.support, P.coeff α • laxPow₂ G t₁ t₂ α := by
  have hU₂i := (isUpperTriangular_tildeS₂Inv G t₁ t₂).isColFinite
  rw [evalLax₂_def, evalSpectral_def, transpose_finset_sum,
    (mul_sum_of_isColFinite P.support _ _ fun α _ ↦ by
      rw [GradedBlockMat.transpose_smul]
      exact isColFinite_smul _
        (isColFinite_transpose_iff.mpr (isBanded_spectralPow D α).isRowFinite)).2,
    sum_mul_of_isColFinite P.support _ hU₂i]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [GradedBlockMat.transpose_smul, GradedBlockMat.mul_smul, GradedBlockMat.smul_mul,
      laxPow₂_def]

/-- Proposition 4.10(1) (`\label{eq:q1_q2_invariance_Lax}`): for a `(Q₁, Q₂)`-invariant initial
Gram matrix `G`, the Lax matrices satisfy `Q₁(L₁) = Q₂(L₂)`. -/
theorem evalLax₁_eq_evalLax₂_of_isPolyInvariant {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) :
    evalLax₁ G t₁ t₂ Q₁ = evalLax₂ G t₁ t₂ Q₂ := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂; have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hQ₁ := isRowFinite_evalSpectral Q₁
  have hQ₂T := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)
  have hleft : (todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂) = tildeS₂ G t₁ t₂ :=
    (isGaussBorelFactorization_of_isQuasiDefiniteMat hqd).left_mul_eq
  have hGt_inv : (todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂) = (todaS₁ G t₁ t₂).unitriInv := by
    have hGt : todaGram G t₁ t₂ = (todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂) := by
      rw [← hleft, ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
        unitriInv_mul hS₁, GradedBlockMat.one_mul]
    rw [hGt, GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hU₂i.isColFinite⟩)),
      tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.mul_one]
  rw [evalLax₁_def, ← hGt_inv,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.1.isRowFinite.mul hQ₁, hU₂i.isColFinite⟩)),
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, hQ₁⟩),
    (isPolyInvariant_iff _ _ _).mp (isPolyInvariant_todaGram hG ht₁ ht₂ hinv),
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.1.isRowFinite, hQ₂T⟩)), hleft, evalLax₂_def]

/-- Power consequence of Proposition 4.10(1): `(Q₁(L₁))^n = (Q₂(L₂))^n` for all `n : ℕ`. -/
theorem evalLax₁_pow_eq_evalLax₂_pow {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ) :
    evalLax₁ G t₁ t₂ (Q₁ ^ n) = evalLax₂ G t₁ t₂ (Q₂ ^ n) :=
  evalLax₁_eq_evalLax₂_of_isPolyInvariant hG ht₁ ht₂ hqd (isPolyInvariant_pow hinv n)

/-- First Zakharov–Shabat linear combination `∑_α P_α B_{1,α} = (P(L₁))_+`. -/
theorem sum_zsMat₁_eq_upperPart_evalLax₁ (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (P : MvPolynomial (Fin D) ℂ) :
    (∑ α ∈ P.support, P.coeff α • zsMat₁ G t₁ t₂ α) = (evalLax₁ G t₁ t₂ P).upperPart := by
  rw [evalLax₁_eq_sum_laxPow₁, upperPart_finset_sum]
  exact Finset.sum_congr rfl fun α _ ↦ GradedBlockMat.ext fun k l ↦ by
    rw [zsMat₁_def]; by_cases hkl : k ≤ l <;> simp [hkl]

/-- Second Zakharov–Shabat linear combination `∑_α P_α B_{2,α} = (P(L₂))_-`. -/
theorem sum_zsMat₂_eq_strictLowerPart_evalLax₂ (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (P : MvPolynomial (Fin D) ℂ) :
    (∑ α ∈ P.support, P.coeff α • zsMat₂ G t₁ t₂ α) = (evalLax₂ G t₁ t₂ P).strictLowerPart := by
  rw [evalLax₂_eq_sum_laxPow₂, strictLowerPart_finset_sum]
  exact Finset.sum_congr rfl fun α _ ↦ GradedBlockMat.ext fun k l ↦ by
    rw [zsMat₂_def]; by_cases hlk : l < k <;> simp [hlk]

/-- Zakharov–Shabat sum identity `∑ Q^n_{1,α} B_{1,α} + ∑ Q^n_{2,α} B_{2,α} = (Q₁(L₁))^n`
(`main.tex`, lines 2338–2340). -/
theorem sum_zsMat_eq_evalLax₁ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ) :
    (∑ α ∈ (Q₁ ^ n).support, (Q₁ ^ n).coeff α • zsMat₁ G t₁ t₂ α) +
        (∑ α ∈ (Q₂ ^ n).support, (Q₂ ^ n).coeff α • zsMat₂ G t₁ t₂ α) =
      evalLax₁ G t₁ t₂ (Q₁ ^ n) := by
  rw [sum_zsMat₁_eq_upperPart_evalLax₁, sum_zsMat₂_eq_strictLowerPart_evalLax₂,
    ← evalLax₁_pow_eq_evalLax₂_pow hG ht₁ ht₂ hqd hinv n,
    ← GradedBlockMat.eq_upperPart_add_strictLowerPart]

/-- Zakharov–Shabat sum identity `∑ Q^n_{1,α} B_{1,α} + ∑ Q^n_{2,α} B_{2,α} = (Q₂(L₂))^n`
(`main.tex`, lines 2338–2340). -/
theorem sum_zsMat_eq_evalLax₂ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ) :
    (∑ α ∈ (Q₁ ^ n).support, (Q₁ ^ n).coeff α • zsMat₁ G t₁ t₂ α) +
        (∑ α ∈ (Q₂ ^ n).support, (Q₂ ^ n).coeff α • zsMat₂ G t₁ t₂ α) =
      evalLax₂ G t₁ t₂ (Q₂ ^ n) :=
  (sum_zsMat_eq_evalLax₁ hG ht₁ ht₂ hqd hinv n).trans
    (evalLax₁_pow_eq_evalLax₂_pow hG ht₁ ht₂ hqd hinv n)

private theorem reduction_wave_combine {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    {P₁ P₂ : MvPolynomial (Fin D) ℂ} {W : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ}
    (h1 : ∀ α ∈ P₁.support, pderivBlockMat₁ α W t₁ t₂ = (zsMat₁ G t₁ t₂ α).mul (W t₁ t₂))
    (h2 : ∀ α ∈ P₂.support, pderivBlockMat₂ α W t₁ t₂ = (zsMat₂ G t₁ t₂ α).mul (W t₁ t₂)) :
    (∑ α ∈ P₁.support, P₁.coeff α • pderivBlockMat₁ α W t₁ t₂) +
        (∑ α ∈ P₂.support, P₂.coeff α • pderivBlockMat₂ α W t₁ t₂) =
      ((∑ α ∈ P₁.support, P₁.coeff α • zsMat₁ G t₁ t₂ α) +
        (∑ α ∈ P₂.support, P₂.coeff α • zsMat₂ G t₁ t₂ α)).mul (W t₁ t₂) := by
  have hs1 := sum_mul_of_isRowFinite P₁.support
    (fun α ↦ P₁.coeff α • zsMat₁ G t₁ t₂ α)
    (fun α _ ↦ isRowFinite_smul _ (isBanded_zsMat₁ G t₁ t₂ α).isRowFinite) (W t₁ t₂)
  have hs2 := sum_mul_of_isRowFinite P₂.support
    (fun α ↦ P₂.coeff α • zsMat₂ G t₁ t₂ α)
    (fun α _ ↦ isRowFinite_smul _ (isBanded_zsMat₂ G t₁ t₂ α).isRowFinite) (W t₁ t₂)
  rw [add_mul_of_isRowFinite hs1.1 hs2.1, hs1.2, hs2.2]
  congr 1
  · exact Finset.sum_congr rfl fun α hα ↦ by rw [h1 α hα, GradedBlockMat.smul_mul]
  · exact Finset.sum_congr rfl fun α hα ↦ by rw [h2 α hα, GradedBlockMat.smul_mul]

private theorem evalLax₁_mul_waveMat₁ (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (P : MvPolynomial (Fin D) ℂ) :
    (evalLax₁ G t₁ t₂ P).mul (waveMat₁ G t₁ t₂) = (waveMat₁ G t₁ t₂).mul (evalSpectral P) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hP := isRowFinite_evalSpectral P
  rw [evalLax₁_def, waveMat₁_def,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite.mul hP, hS₁i.1.isRowFinite⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
    unitriInv_mul hS₁, GradedBlockMat.one_mul,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, hP⟩),
    ← vacuumWave_comm_evalSpectral,
    ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inr ⟨hS₁.1.isRowFinite, isColFinite_evalSpectral P⟩))]

private theorem evalLax₁_mul_waveMat₂ {P₁ P₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant P₁ P₂ G) :
    (evalLax₁ G t₁ t₂ P₁).mul (waveMat₂ G t₁ t₂) =
      (waveMat₂ G t₁ t₂).mul (evalSpectral P₂).transpose := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hP₁ := isRowFinite_evalSpectral P₁
  have hP₂T := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral P₂)
  have hW₂ : waveMat₂ G t₁ t₂ = (todaS₁ G t₁ t₂).mul (todaGram G t₁ 0) := by
    rw [← waveMat₁_mul_gram hG ht₁ ht₂ hqd, waveMat₁_def, todaGram_right_zero,
      mul_assoc_of_isRowFinite_summable' hS₁.1.isRowFinite (summable_vacuumWave_mul_gram hG ht₁)]
  have hLS : (evalLax₁ G t₁ t₂ P₁).mul (todaS₁ G t₁ t₂) =
      (todaS₁ G t₁ t₂).mul (evalSpectral P₁) := by
    rw [evalLax₁_def, GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite.mul hP₁,
      hS₁i.1.isRowFinite⟩), unitriInv_mul hS₁, GradedBlockMat.mul_one]
  rw [hW₂, ← GradedBlockMat.mul_assoc (Or.inl ⟨isRowFinite_evalLax₁ G t₁ t₂ P₁, hS₁.1.isRowFinite⟩),
    hLS, GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, hP₁⟩),
    evalSpectral_mul_todaGram hG ht₁ isEntireTime_zero P₁,
    (isPolyInvariant_iff _ _ _).mp hinv,
    ← todaGram_mul_evalSpectral_transpose hG ht₁ isEntireTime_zero P₂,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.1.isRowFinite, hP₂T⟩))]

/-- Proposition 4.10(2) (`\label{eq:reduction_wave}`, first equation): wave-matrix invariance
`∑ Q^n_{1,α} ∂W₁/∂t_{1,α} + ∑ Q^n_{2,α} ∂W₁/∂t_{2,α} = W₁ (Q₁(Λ))^n`. -/
theorem reduction_waveMat₁ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ) :
    (∑ α ∈ (Q₁ ^ n).support, (Q₁ ^ n).coeff α • pderivBlockMat₁ α (waveMat₁ G) t₁ t₂) +
        (∑ α ∈ (Q₂ ^ n).support, (Q₂ ^ n).coeff α • pderivBlockMat₂ α (waveMat₁ G) t₁ t₂) =
      (waveMat₁ G t₁ t₂).mul (evalSpectral (Q₁ ^ n)) := by
  rw [reduction_wave_combine (fun α _ ↦ pderivBlockMat₁_waveMat₁ hG ht₁ ht₂ hqd α)
    (fun α _ ↦ pderivBlockMat₂_waveMat₁ hG ht₁ ht₂ hqd α),
    sum_zsMat_eq_evalLax₁ hG ht₁ ht₂ hqd hinv n, evalLax₁_mul_waveMat₁]

/-- Proposition 4.10(2) (`\label{eq:reduction_wave}`, second equation): wave-matrix invariance
`∑ Q^n_{1,α} ∂W₂/∂t_{1,α} + ∑ Q^n_{2,α} ∂W₂/∂t_{2,α} = W₂ (Q₂(Λᵀ))^n`. -/
theorem reduction_waveMat₂ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ)
    (hqd₁ : ∀ α ∈ (Q₁ ^ n).support, ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α + s)) t₂))
    (hqd₂ : ∀ α ∈ (Q₂ ^ n).support, ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α + s)))) :
    (∑ α ∈ (Q₁ ^ n).support, (Q₁ ^ n).coeff α • pderivBlockMat₁ α (waveMat₂ G) t₁ t₂) +
        (∑ α ∈ (Q₂ ^ n).support, (Q₂ ^ n).coeff α • pderivBlockMat₂ α (waveMat₂ G) t₁ t₂) =
      (waveMat₂ G t₁ t₂).mul (evalSpectral (Q₂ ^ n)).transpose := by
  rw [reduction_wave_combine (fun α hα ↦ pderivBlockMat₁_waveMat₂ hG ht₁ ht₂ α (hqd₁ α hα))
    (fun α hα ↦ pderivBlockMat₂_waveMat₂ hG ht₁ ht₂ α (hqd₂ α hα)),
    sum_zsMat_eq_evalLax₁ hG ht₁ ht₂ hqd hinv n,
    evalLax₁_mul_waveMat₂ hG ht₁ ht₂ hqd (isPolyInvariant_pow hinv n)]

/-- Proposition 4.10(2) (`\label{eq:reduction_lax}`, first equation): first Lax invariance
`∑ Q^n_{1,α} ∂L_{1,a}/∂t_{1,α} + ∑ Q^n_{2,α} ∂L_{1,a}/∂t_{2,α} = 0`. -/
theorem reduction_laxMat₁ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ)
    (a : Fin D) :
    (∑ α ∈ (Q₁ ^ n).support,
          (Q₁ ^ n).coeff α • pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₁ G s₁ s₂ a) t₁ t₂) +
        (∑ α ∈ (Q₂ ^ n).support,
          (Q₂ ^ n).coeff α • pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₁ G s₁ s₂ a) t₁ t₂) = 0 := by
  have hL₁ := isRowFinite_laxMat₁ G t₁ t₂ a
  have hrf1 : ∀ α ∈ (Q₁ ^ n).support, ((Q₁ ^ n).coeff α • zsMat₁ G t₁ t₂ α).IsRowFinite :=
    fun α _ ↦ isRowFinite_smul _ (isBanded_zsMat₁ G t₁ t₂ α).isRowFinite
  have hrf2 : ∀ α ∈ (Q₂ ^ n).support, ((Q₂ ^ n).coeff α • zsMat₂ G t₁ t₂ α).IsRowFinite :=
    fun α _ ↦ isRowFinite_smul _ (isBanded_zsMat₂ G t₁ t₂ α).isRowFinite
  have hadd : ∀ {A B : GradedBlockMat D ℂ}, A.IsRowFinite → B.IsRowFinite →
      (A + B).commutator (laxMat₁ G t₁ t₂ a) =
        A.commutator (laxMat₁ G t₁ t₂ a) + B.commutator (laxMat₁ G t₁ t₂ a) := fun hA hB ↦ by
    simp only [GradedBlockMat.commutator_def]
    rw [add_mul_of_isRowFinite hA hB, mul_add_of_isRowFinite hL₁]; abel
  have hzero : (evalLax₁ G t₁ t₂ (Q₁ ^ n)).commutator (laxMat₁ G t₁ t₂ a) = 0 := by
    rw [evalLax₁_eq_sum_laxPow₁, commutator_sum_left_of_isRowFinite _ _
      (fun α _ ↦ isRowFinite_smul _ (isRowFinite_laxPow₁ G t₁ t₂ α)) hL₁]
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [commutator_smul_left]; change (Q₁ ^ n).coeff α •
        (laxPow₁ G t₁ t₂ α).commutator (laxPow₁ G t₁ t₂ (Finsupp.single a 1)) = 0
      rw [commutator_laxPow₁, smul_zero]
  rw [← hzero, ← sum_zsMat_eq_evalLax₁ hG ht₁ ht₂ hqd hinv n,
    hadd (sum_mul_of_isRowFinite _ _ hrf1 0).1 (sum_mul_of_isRowFinite _ _ hrf2 0).1,
    commutator_sum_left_of_isRowFinite _ _ hrf1 hL₁,
    commutator_sum_left_of_isRowFinite _ _ hrf2 hL₁]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun α _ ↦ by
      rw [pderivBlockMat₁_laxMat₁ hG ht₁ ht₂ hqd α a, commutator_smul_left])
    (Finset.sum_congr rfl fun α _ ↦ by
      rw [pderivBlockMat₂_laxMat₁ hG ht₁ ht₂ hqd α a, commutator_smul_left])

/-- Proposition 4.10(2) (`\label{eq:reduction_lax}`, second equation): second Lax invariance
`∑ Q^n_{1,α} ∂L_{2,a}/∂t_{1,α} + ∑ Q^n_{2,α} ∂L_{2,a}/∂t_{2,α} = 0`. -/
theorem reduction_laxMat₂ {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (hinv : IsPolyInvariant Q₁ Q₂ G) (n : ℕ)
    (a : Fin D) :
    (∑ α ∈ (Q₁ ^ n).support,
          (Q₁ ^ n).coeff α • pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₂ G s₁ s₂ a) t₁ t₂) +
        (∑ α ∈ (Q₂ ^ n).support,
          (Q₂ ^ n).coeff α • pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₂ G s₁ s₂ a) t₁ t₂) = 0 := by
  have hL₂ := isColFinite_laxMat₂ G t₁ t₂ a
  have hcf1 : ∀ α ∈ (Q₁ ^ n).support, ((Q₁ ^ n).coeff α • zsMat₁ G t₁ t₂ α).IsColFinite :=
    fun α _ ↦ isColFinite_smul _ (isBanded_zsMat₁ G t₁ t₂ α).isColFinite
  have hcf2 : ∀ α ∈ (Q₂ ^ n).support, ((Q₂ ^ n).coeff α • zsMat₂ G t₁ t₂ α).IsColFinite :=
    fun α _ ↦ isColFinite_smul _ (isBanded_zsMat₂ G t₁ t₂ α).isColFinite
  have hadd : ∀ {A B : GradedBlockMat D ℂ}, A.IsColFinite → B.IsColFinite →
      (A + B).commutator (laxMat₂ G t₁ t₂ a) =
        A.commutator (laxMat₂ G t₁ t₂ a) + B.commutator (laxMat₂ G t₁ t₂ a) := fun hA hB ↦ by
    simp only [GradedBlockMat.commutator_def]
    rw [add_mul_of_isColFinite _ _ hL₂, mul_add_of_isColFinite _ hA hB]; abel
  have hzero : (evalLax₂ G t₁ t₂ (Q₂ ^ n)).commutator (laxMat₂ G t₁ t₂ a) = 0 := by
    rw [evalLax₂_eq_sum_laxPow₂, commutator_sum_left_of_isColFinite _ _
      (fun α _ ↦ isColFinite_smul _ (isColFinite_laxPow₂ G t₁ t₂ α)) hL₂]
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [commutator_smul_left]; change (Q₂ ^ n).coeff α •
        (laxPow₂ G t₁ t₂ α).commutator (laxPow₂ G t₁ t₂ (Finsupp.single a 1)) = 0
      rw [commutator_laxPow₂ hqd, smul_zero]
  rw [← hzero, ← sum_zsMat_eq_evalLax₂ hG ht₁ ht₂ hqd hinv n,
    hadd (mul_sum_of_isColFinite _ 0 _ hcf1).1 (mul_sum_of_isColFinite _ 0 _ hcf2).1,
    commutator_sum_left_of_isColFinite _ _ hcf1 hL₂,
    commutator_sum_left_of_isColFinite _ _ hcf2 hL₂]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun α _ ↦ by
      rw [pderivBlockMat₁_laxMat₂ hG ht₁ ht₂ hqd α a, commutator_smul_left])
    (Finset.sum_congr rfl fun α _ ↦ by
      rw [pderivBlockMat₂_laxMat₂ hG ht₁ ht₂ hqd α a, commutator_smul_left])

/-! ### Multi-Hankel / MVOPR reduction (`main.tex`, lines 2344–2354) -/

/-- A multi-Hankel moment matrix `momentMat u` is `(X_a, X_a)`-invariant for every coordinate. -/
theorem isPolyInvariant_momentMat_X (u : MomentFunctional D) (a : Fin D) :
    IsPolyInvariant (MvPolynomial.X a) (MvPolynomial.X a) (momentMat u) := by
  rw [isPolyInvariant_iff, evalSpectral_X]
  exact spectralMat_mul_momentMat u a

/-- A multi-Hankel moment matrix `momentMat u` is `(Q, Q)`-invariant for every polynomial `Q`. -/
theorem isPolyInvariant_momentMat (u : MomentFunctional D) (Q : MvPolynomial (Fin D) ℂ) :
    IsPolyInvariant Q Q (momentMat u) := by
  rw [isPolyInvariant_iff]
  exact (momentMat_polyMulFunctional Q u).1.symm.trans (momentMat_polyMulFunctional Q u).2

/-- In the multi-Hankel / MVOPR reduction, the two Lax matrices coincide: `L_{1,a} = L_{2,a}`. -/
theorem laxMat₁_eq_laxMat₂_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (a : Fin D) :
    laxMat₁ (momentMat u) t₁ t₂ a = laxMat₂ (momentMat u) t₁ t₂ a := by
  have h := evalLax₁_eq_evalLax₂_of_isPolyInvariant hG ht₁ ht₂ hqd (isPolyInvariant_momentMat_X u a)
  simpa only [evalLax₁_def, evalLax₂_def, evalSpectral_X, laxMat₁_def, laxMat₂_def] using h

/-- In the multi-Hankel / MVOPR reduction, the common Lax matrix `L_{1,a} = L_{2,a}` is
block-tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_laxMat₁_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (a : Fin D) :
    (laxMat₁ (momentMat u) t₁ t₂ a).IsBanded 1 1 :=
  ⟨fun k l hkl ↦ by
     have h := (isBanded_zsMat₁ (momentMat u) t₁ t₂ (Finsupp.single a 1)).1 k l (by simpa using hkl)
     rwa [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left (by omega)] at h,
   fun _ _ hlk ↦ by
     rw [laxMat₁_eq_laxMat₂_momentMat hG ht₁ ht₂ hqd a]
     exact laxMat₂_eq_zero_of_lt (momentMat u) t₁ t₂ a hlk⟩

/-- At `t₁ = 0, t₂ = 0`, `L_{1,a}(0, 0)` equals the MVOPR Jacobi block matrix `J_a`. -/
theorem laxMat₁_momentMat_zero (u : MomentFunctional D) (a : Fin D) :
    laxMat₁ (momentMat u) 0 0 a = jacobiMat u a := by
  rw [laxMat₁_def, todaS₁_def, todaGram_right_zero, vacuumWave_zero, GradedBlockMat.one_mul,
    jacobiMat_def]; rfl

/-- At `t₁ = 0, t₂ = 0`, `L_{2,a}(0, 0) = J_a` for exponentially bounded quasidefinite `u`. -/
theorem laxMat₂_momentMat_zero {u : MomentFunctional D} (hG : IsExpBoundedMat (momentMat u))
    (hu : IsQuasiDefiniteFunctional u) (a : Fin D) :
    laxMat₂ (momentMat u) 0 0 a = jacobiMat u a := by
  have hqd : IsQuasiDefiniteMat (todaGram (momentMat u) 0 0) := by
    rwa [todaGram_right_zero, vacuumWave_zero, GradedBlockMat.one_mul]
  rw [← laxMat₁_eq_laxMat₂_momentMat hG isEntireTime_zero isEntireTime_zero hqd a,
    laxMat₁_momentMat_zero]

private theorem vacuumWave_mul_momentMat_transpose {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {s : TimeSeq D} (hs : IsEntireTime s) :
    ((vacuumWave s).mul (momentMat u)).transpose = (vacuumWave s).mul (momentMat u) := by
  obtain ⟨C, R, hC, hR, hb⟩ := id hG; have hR0 : 0 ≤ R := by linarith
  obtain ⟨hw_sum, _⟩ := waveCoeff_norm_summable s hR (fun _ ↦ le_rfl) (hs R hR0)
  have htsum_eq : ∀ (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l),
      ((vacuumWave s).mul (momentMat u)) k l α β =
        ∑' δ : Fin D →₀ ℕ, waveCoeff s δ * u (MvPolynomial.monomial (α.val + β.val + δ) 1) := by
    intro k l α β
    let sigEquiv : (Σ m : ℕ, GradeIdx D m) ≃ (Fin D →₀ ℕ) :=
      ⟨fun p ↦ p.2.val, fun γ ↦ ⟨γ.degree, ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩⟩,
       fun ⟨m, ⟨γ, hγ⟩⟩ ↦ by
         have hm : γ.degree = m := (Finsupp.degree_eq_sum γ).trans hγ; subst hm; rfl, fun _ ↦ rfl⟩
    let F : (Fin D →₀ ℕ) → ℂ := fun γ ↦
      if α.val ≤ γ then waveCoeff s (γ - α.val) * u (MvPolynomial.monomial (γ + β.val) 1) else 0
    have hF_supp : ∀ γ ∉ Set.range (fun δ ↦ α.val + δ), F γ = 0 := fun γ hnot ↦
      ite_eq_right_iff.mpr fun hle ↦ False.elim (hnot ⟨γ - α.val, add_tsub_cancel_of_le hle⟩)
    have hF_app : ∀ δ : Fin D →₀ ℕ, F (α.val + δ) =
        waveCoeff s δ * u (MvPolynomial.monomial (α.val + β.val + δ) 1) := fun δ ↦ by
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_self_add h, add_tsub_cancel_left,
        add_right_comm α.val δ β.val]
    have hF_norm : Summable fun γ ↦ ‖F γ‖ :=
      ((add_right_injective α.val).summable_iff fun γ hnot ↦ by
        rw [hF_supp γ hnot, norm_zero]).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun δ ↦ by
          dsimp only [Function.comp_apply]; rw [hF_app, norm_mul]
          let η : GradeIdx D (k + δ.degree) :=
            ⟨α.val + δ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
          have hm : momentMat u (k + δ.degree) l η β =
              u (MvPolynomial.monomial (α.val + β.val + δ) 1) := by
            rw [momentMat_apply, show η.val = α.val + δ from rfl, add_right_comm α.val δ β.val]
          exact (mul_le_mul_of_nonneg_left (hm ▸ hb (k + δ.degree) l η β)
            (norm_nonneg _)).trans_eq (by rw [pow_add, pow_add, pow_add]; ring))
        (hw_sum.mul_left (C * R ^ (k + l))))
    have hsig_eq : ∀ p : Σ m : ℕ, GradeIdx D m,
        vacuumWave s k p.1 α p.2 * momentMat u p.1 l p.2 β = F (sigEquiv p) := fun ⟨m, γ⟩ ↦ by
      change vacuumWave s k m α γ * momentMat u m l γ β = F γ.val
      rw [vacuumWave_apply, momentMat_apply]; dsimp only [F]; split_ifs <;> simp
    have hsig_sum := (sigEquiv.summable_iff.mpr (Summable.of_norm hF_norm)).congr
      fun p ↦ (hsig_eq p).symm
    rw [((norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (hs R hR0) k l).2 α β).1,
      show (fun m : ℕ ↦ (vacuumWave s k m * momentMat u m l) α β) =
        fun m ↦ ∑' γ : GradeIdx D m, vacuumWave s k m α γ * momentMat u m l γ β from
        funext fun m ↦ (Matrix.mul_apply).trans (tsum_fintype _).symm,
      ← hsig_sum.tsum_sigma' fun _ ↦ Summable.of_finite, tsum_congr hsig_eq, sigEquiv.tsum_eq,
      ← (add_right_injective α.val).tsum_eq (Function.support_subset_iff'.mpr hF_supp)]
    exact tsum_congr hF_app
  refine GradedBlockMat.ext_entry fun k l α β ↦ ?_
  rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, htsum_eq l k β α, htsum_eq k l α β]
  exact tsum_congr fun δ ↦ by rw [add_comm β.val α.val]

/-- Flow collapse `G(t₁, t₂) = W₁^{(0)}(t₁ - t₂) G` (`main.tex`, line 2349). -/
theorem todaGram_momentMat_eq_vacuumWave_sub_mul {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    todaGram (momentMat u) t₁ t₂ = (vacuumWave (t₁ - t₂)).mul (momentMat u) := by
  have hcomm : (momentMat u).mul (vacuumWave (-t₂)).transpose =
      (vacuumWave (-t₂)).mul (momentMat u) := by
    have htr := vacuumWave_mul_momentMat_transpose hG ht₂.neg
    rwa [GradedBlockMat.transpose_mul, momentMat_transpose] at htr
  rw [todaGram_def, vacuumWave_mul_transpose_assoc hG ht₁ ht₂.neg, hcomm,
    vacuumWave_mul_assoc_expBounded hG ht₁ ht₂.neg, ← sub_eq_add_neg]

/-- Differential wave invariance `(∂_{1,α} + ∂_{2,α}) W₁ = W₁ Λ^α` (`main.tex`, line 2351). -/
theorem pderivBlockMat_add_waveMat₁_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (waveMat₁ (momentMat u)) t₁ t₂ +
        pderivBlockMat₂ α (waveMat₁ (momentMat u)) t₁ t₂ =
      (waveMat₁ (momentMat u) t₁ t₂).mul (spectralPow D α) := by
  simpa only [pow_one, MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, one_smul, evalSpectral_monomial] using reduction_waveMat₁ hG ht₁
      ht₂ hqd (isPolyInvariant_momentMat u (MvPolynomial.monomial α 1)) 1

/-- Differential wave invariance `(∂_{1,α} + ∂_{2,α}) W₂ = W₂ (Λ^α)ᵀ` (`main.tex`, line 2351). -/
theorem pderivBlockMat_add_waveMat₂_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (α : Fin D →₀ ℕ)
    (hqd₁ : ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram (momentMat u) (Function.update t₁ α (t₁ α + s)) t₂))
    (hqd₂ : ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram (momentMat u) t₁ (Function.update t₂ α (t₂ α + s)))) :
    pderivBlockMat₁ α (waveMat₂ (momentMat u)) t₁ t₂ +
        pderivBlockMat₂ α (waveMat₂ (momentMat u)) t₁ t₂ =
      (waveMat₂ (momentMat u) t₁ t₂).mul (spectralPow D α).transpose := by
  simpa only [pow_one, MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, one_smul, evalSpectral_monomial] using reduction_waveMat₂ hG ht₁
      ht₂ hqd (isPolyInvariant_momentMat u (MvPolynomial.monomial α 1)) 1
      (fun β hβ ↦ (by simpa [pow_one, MvPolynomial.support_monomial] using hβ : β = α) ▸ hqd₁)
      (fun β hβ ↦ (by simpa [pow_one, MvPolynomial.support_monomial] using hβ : β = α) ▸ hqd₂)

/-- Differential Lax invariance `(∂_{1,α} + ∂_{2,α}) L_{1,a} = 0` (`main.tex`, line 2352). -/
theorem pderivBlockMat_add_laxMat₁_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₁ (momentMat u) s₁ s₂ a) t₁ t₂ +
        pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₁ (momentMat u) s₁ s₂ a) t₁ t₂ = 0 := by
  simpa only [pow_one, MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, one_smul] using reduction_laxMat₁ hG ht₁ ht₂ hqd
      (isPolyInvariant_momentMat u (MvPolynomial.monomial α 1)) 1 a

/-- Differential Lax invariance `(∂_{1,α} + ∂_{2,α}) L_{2,a} = 0` (`main.tex`, line 2352). -/
theorem pderivBlockMat_add_laxMat₂_momentMat {u : MomentFunctional D}
    (hG : IsExpBoundedMat (momentMat u)) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₂ (momentMat u) s₁ s₂ a) t₁ t₂ +
        pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₂ (momentMat u) s₁ s₂ a) t₁ t₂ = 0 := by
  simpa only [pow_one, MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, one_smul] using reduction_laxMat₂ hG ht₁ ht₂ hqd
      (isPolyInvariant_momentMat u (MvPolynomial.monomial α 1)) 1 a

end Papers.arxiv_1511_09129
