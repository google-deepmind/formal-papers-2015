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

public import Papers.arxiv_1511_09129.TodaSatoWilson
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multicomponent 2D Toda Lattice PDE, Baker Functions, and Integrable Hierarchy

This module formalizes the multicomponent 2D Toda lattice nonlinear PDE, Lax wave conjugations,
commutativity and spectral equations, multivariate Cauchy kernel series identities, Gram power
series representations of the Baker and adjoint Baker functions, and the integrable hierarchy
(evolutionary wave and Baker/adjoint-Baker linear systems, Lax equations, and Zakharov–Shabat
zero-curvature equations) from Subsection 4.2 of Gerardo Ariznabarreta and Manuel Mañas, *Linear
spectral transformations for multivariate orthogonal polynomials and multispectral Toda
hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `pderiv_todaH_mul_inv_zero`, `pderiv_todaH_mul_inv_succ`, `pderiv_firstSubdiag_todaS₁`,
  `multicomponent_toda_lattice_zero`, `multicomponent_toda_lattice_succ`: logarithmic `H_{[k]}`
  and subdiagonal `β_{[k]}` time-derivative identities and the multicomponent 2D Toda lattice PDE.
* `laxPow₁_eq_waveMat₁_conj`, `laxPow₂_eq_waveMat₂_conj`, `laxMat₁_eq_waveMat₁_conj`,
  `laxMat₂_eq_waveMat₂_conj`, `evalLax₁_eq_waveMat₁_conj`, `evalLax₂_eq_waveMat₂_conj`,
  `commutator_laxPow₁`, `commutator_laxMat₁`, `commutator_laxPow₂`, `commutator_laxMat₂`,
  `laxMat₁_tsumVec_baker₁`, `laxMat₂_transpose_tsumVec_adjBaker₂`, `tsum_monomialEval_mul_star`:
  Lax wave conjugations, commutativity, spectral equations, and Cauchy kernel expansion.
* `baker₁Series`, `adjBaker₂Series`, `gram_mul_waveMat₂Inv`, `baker₂_eq_gramVecSeries`,
  `adjBaker₁_eq_gramSeriesVec`: formal Baker power series, unconditional inverse-wave Gram
  factorization, and Cauchy-kernel Gram series representations of `Ψ₂` and `Ψ₁*`.
* `pderivBlockMat₁_waveMat₁`, `pderivBlockMat₂_waveMat₁`, `pderivBlockMat₁_waveMat₂`,
  `pderivBlockMat₂_waveMat₂`, `pderivBlockVec₁_baker₁`, `pderivBlockVec₂_baker₁`,
  `pderivBlockVec₁_adjBaker₂`, `pderivBlockVec₂_adjBaker₂`, `pderivBlockVec₁_baker₂`,
  `pderivBlockVec₂_baker₂`, `pderivBlockVec₁_adjBaker₁`, `pderivBlockVec₂_adjBaker₁`,
  `pderivBlockMat₁_laxPow₁`, `pderivBlockMat₂_laxPow₁`, `pderivBlockMat₁_laxPow₂`,
  `pderivBlockMat₂_laxPow₂`, `zakharov_shabat₁₁`, `zakharov_shabat₂₂`, `zakharov_shabat₁₂`,
  `zakharov_shabat₂₁`: evolutionary wave/Baker systems, Lax equations, and Zakharov–Shabat
  zero-curvature equations.

## Source correspondence

* `main.tex`, Subsection 4.2 (lines 2024–2163):
  - Proposition 4.5 (lines 2024–2042): multicomponent 2D Toda lattice PDE and proof identities.
  - Definition 4.3 (`\label{def:integrable}`, lines 2045–2066): Lax, Zakharov–Shabat, Baker,
    adjoint Baker, and Cauchy kernel carriers (`TodaWave.lean`; `baker₁Series`, `adjBaker₂Series`).
  - Proposition 4.6 (`\label{eq:lax_wave}`, `\label{eq:Cauchy}`, lines 2067–2086): Lax wave
    conjugation, commutativity, spectral equations, and Cauchy kernel expansion.
  - Theorem 4.1 (`\label{eq:Baker2}`, `\label{eq:Baker1*}`, lines 2088–2134): Cauchy-kernel Gram
    series representations of `Ψ₂(t, z)` and `Ψ₁*(t, z)`.
  - Proposition 4.7 (`\label{pro:integrable}`, lines 2137–2163): wave, Baker, adjoint Baker, Lax,
    and Zakharov–Shabat equations of the integrable hierarchy.

## Formalization Notes

* Proposition 4.7 (`main.tex`, line 2147) omits two `*` superscripts in the adjoint Baker system:
  `∂Ψ₁*/∂t_{1,α} = -(B_{1,α})ᵀ Ψ₁` (missing `*` on RHS) and `∂Ψ₁/∂t_{2,α} = -(B_{2,α})ᵀ Ψ₁*`
  (missing `*` on LHS; line 2145 already states `∂Ψ₁/∂t_{2,α} = B_{2,α} Ψ₁`). Both govern
  `adjBaker₁` (`pderivBlockVec₁_adjBaker₁`, `pderivBlockVec₂_adjBaker₁`).
* Proposition 4.7 (`main.tex`, line 2156) prints `+ [B_{i,α}, B_{i',α'}]` instead of
  `- [B_{i,α}, B_{i',α'}]` in `∂_i B_{i',α'} - ∂_{i'} B_{i,α} - [B_{i,α}, B_{i',α'}] = 0`.
  Compatibility of `∂W₁/∂t_{i,α} = B_{i,α} W₁` and Proposition 4.5 require `- [B_{i,α}, B_{i',α'}]`,
  proved in `zakharov_shabat₁₁`–`zakharov_shabat₂₁` and witnessed nonzero with `+` at
  `D = 1, G = 1, t = 0` in `zakharov_shabat_printed_sign_ne_zero`.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Finite-order Gauss–Borel and Sato–Wilson helpers -/

private theorem sum_range_mul_eq_rowBlock_trunc {D : ℕ} (A G : GradedBlockMat D ℂ)
    {k m : ℕ} (hmk : m < k) (α : GradeIdx D k) (β : GradeIdx D m) :
    (∑ r ∈ Finset.range k, (A k r * G r m) α β) =
      (A.rowBlock k k * G.trunc k) α (⟨⟨m, hmk⟩, β⟩ : TruncIdx D k) := by
  let j₀ : TruncIdx D k := ⟨⟨m, hmk⟩, β⟩
  let f : ℕ → ℂ := fun r ↦ (A k r * G r m) α β
  change (∑ r ∈ Finset.range k, f r) = (A.rowBlock k k * G.trunc k) α j₀
  rw [← Fin.sum_univ_eq_sum_range f k, Matrix.mul_apply]
  exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin k, GradeIdx D r.1 ↦
    A k j.1.1 α j.2 * G j.1.1 m j.2 β)).trans
    (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := A k r.1) (N := G r.1 m)).symm)).symm

private theorem sum_range_mul_eq_rowBlock_colBlock {D : ℕ} (A G : GradedBlockMat D ℂ)
    (k : ℕ) (α β : GradeIdx D k) :
    (∑ r ∈ Finset.range k, (A k r * G r k) α β) = (A.rowBlock k k * G.colBlock k k) α β := by
  let f : ℕ → ℂ := fun r ↦ (A k r * G r k) α β
  change (∑ r ∈ Finset.range k, f r) = (A.rowBlock k k * G.colBlock k k) α β
  rw [← Fin.sum_univ_eq_sum_range f k, Matrix.mul_apply]
  exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin k, GradeIdx D r.1 ↦
    A k j.1.1 α j.2 * G j.1.1 k j.2 β)).trans
    (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := A k r.1) (N := G r.1 k)).symm)).symm

private theorem gaussBorel_upTo_identities {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {N : ℕ} (hqd : ∀ r < N + 1, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    (∀ k < N, ∀ l < N, ((todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂)) k l = tildeS₂ G t₁ t₂ k l) ∧
    (∀ k < N, ∀ l < N,
      ((tildeS₂ G t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l = (1 : GradedBlockMat D ℂ) k l) ∧
    (∀ k < N, ∀ l < N,
      ((todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l = (todaS₁ G t₁ t₂).unitriInv k l) := by
  let A := todaGram G t₁ t₂
  have hqdT : ∀ r < N + 1, (A.transpose.trunc r).det ≠ 0 := fun r hr ↦ by
    rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd r hr
  have hregH : ∀ k < N, IsUnit (todaH G t₁ t₂ k k).det := fun k hk ↦ by
    rw [todaH_def, gaussBorelH_diag]
    have hdet := Matrix.det_reindex_self (TruncIdx.splitSuccEquiv D k) (A.trunc (k + 1))
    rw [GradedBlockMat.reindex_trunc_succ, det_fromBlocks_eq_det_mul_det_quasiDetLast _ _ _ _
      (Ne.isUnit (hqd k (by omega)))] at hdet
    exact Ne.isUnit fun h0 ↦ hqd (k + 1) (by omega) (by rw [← hdet, h0, mul_zero])
  have hlt₁ : ∀ {B : GradedBlockMat D ℂ}, (∀ r < N + 1, (B.trunc r).det ≠ 0) →
      ∀ k ≤ N, ∀ m < k, ((gaussBorelS₁ B).mul B) k m = 0 := fun {B} hB k hk m hmk ↦ by
    have hL₁ := isLowerUnitriangular_gaussBorelS₁ B
    refine Matrix.ext fun α β ↦ ?_
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
      hL₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
      sum_range_mul_eq_rowBlock_trunc _ B hmk α β, gaussBorelS₁_rowBlock,
      Matrix.nonsing_inv_mul_cancel_right (B.trunc k) (-B.rowBlock k k)
        (Ne.isUnit (hB k (by omega)))]
    exact neg_add_cancel (B k m α β)
  have hdiag₁ : ∀ k : ℕ, ((gaussBorelS₁ A).mul A) k k = gaussBorelH A k k := fun k ↦
    Matrix.ext fun α β ↦ by
      have hL₁ := isLowerUnitriangular_gaussBorelS₁ A
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
        hL₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, gaussBorelH_diag,
        quasiDetLast_eq_sub_mul, sum_range_mul_eq_rowBlock_colBlock _ A k α β,
        gaussBorelS₁_rowBlock]
      simp [sub_eq_add_neg, add_comm, Matrix.neg_mul]
  have hU₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_todaS₂ G t₁ t₂).1
  have hU₂iT := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₂ G t₁ t₂)).1
  have hcleared : ∀ k < N, ∀ m < N,
      (((todaS₁ G t₁ t₂).mul A).mul (todaS₂ G t₁ t₂).transpose) k m = todaH G t₁ t₂ k m :=
    fun k hk m hm ↦ by
      have hL₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · rw [GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁.1.isRowFinite, hU₂T.isColFinite⟩)),
          GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1,
          isBlockDiag_todaH G t₁ t₂ k m (Nat.ne_of_lt hkm)]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have htr := congrArg Matrix.transpose
          (hlt₁ hqdT m (by omega) r (lt_of_lt_of_le (Finset.mem_range.mp hr) hkm))
        rw [Matrix.transpose_zero, ← GradedBlockMat.transpose_apply, GradedBlockMat.transpose_mul,
          GradedBlockMat.transpose_transpose] at htr
        rw [todaS₂_def, show gaussBorelS₂ (todaGram G t₁ t₂) = gaussBorelS₁ A.transpose from rfl,
          htr, Matrix.mul_zero]
      · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂T, Finset.sum_range_succ,
          GradedBlockMat.transpose_apply, (isLowerUnitriangular_todaS₂ G t₁ t₂).2 k,
          Matrix.transpose_one, Matrix.mul_one, todaS₁_def, hdiag₁ k, todaH_def,
          Finset.sum_eq_zero fun r hr ↦ by
            rw [hlt₁ hqd k (by omega) r (Finset.mem_range.mp hr), Matrix.zero_mul], zero_add]
      · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂T,
          isBlockDiag_todaH G t₁ t₂ k m (Nat.ne_of_gt hmk), todaS₁_def]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [hlt₁ hqd k (by omega) r (lt_of_lt_of_le (Finset.mem_range.mp hr) hmk),
            Matrix.zero_mul]
  have hleft : ∀ k < N, ∀ l < N, ((todaS₁ G t₁ t₂).mul A) k l = tildeS₂ G t₁ t₂ k l :=
    fun k hk l _ ↦ by
      have hid : (todaS₂ G t₁ t₂).transpose.mul (todaS₂ G t₁ t₂).unitriInv.transpose = 1 := by
        rw [← GradedBlockMat.transpose_mul,
          GradedBlockMat.unitriInv_mul (isLowerUnitriangular_todaS₂ G t₁ t₂),
          GradedBlockMat.transpose_one]
      conv_lhs => rw [← GradedBlockMat.mul_one ((todaS₁ G t₁ t₂).mul A), ← hid,
        ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂T.isColFinite, hU₂iT.isColFinite⟩))]
      rw [tildeS₂_def, GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂iT,
        GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂iT]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [hcleared k hk m (by have := Finset.mem_range.mp hm; omega)]
  have hU₂_inv : ∀ k < N, ∀ l < N,
      ((tildeS₂ G t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l = (1 : GradedBlockMat D ℂ) k l :=
    fun k _ l hl ↦ by
      have hH := isBlockDiag_todaH G t₁ t₂
      have hHi := GradedBlockMat.isBlockDiag_blockDiagInv (todaH G t₁ t₂)
      rw [tildeS₂_def, tildeS₂Inv_def,
        GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂iT.isColFinite,
          (hU₂T.mul hHi.isUpperTriangular).isColFinite⟩)),
        ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂T.isColFinite,
          hHi.isUpperTriangular.isColFinite⟩)),
        ← GradedBlockMat.transpose_mul,
        GradedBlockMat.mul_unitriInv (isLowerUnitriangular_todaS₂ G t₁ t₂),
        GradedBlockMat.transpose_one, GradedBlockMat.one_mul,
        GradedBlockMat.mul_of_isBlockDiag_left hH]
      by_cases hkl : k = l
      · subst hkl; rw [GradedBlockMat.blockDiagInv_apply_diag, GradedBlockMat.one_apply_diag,
          Matrix.mul_nonsing_inv _ (hregH k hl)]
      · rw [GradedBlockMat.blockDiagInv_apply_of_ne _ hkl, GradedBlockMat.one_apply_of_ne hkl,
          Matrix.mul_zero]
  refine ⟨hleft, hU₂_inv, fun k hk l hl ↦ ?_⟩
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hA_eq : ∀ q ≤ l, A k q = ((todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂)) k q :=
    fun q _ ↦ by
      conv_lhs => rw [← GradedBlockMat.one_mul A, ← GradedBlockMat.unitriInv_mul hS₁,
        GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩)]
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hS₁i.1,
        GradedBlockMat.mul_apply_of_isLowerTriangular_left hS₁i.1]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [hleft r (by have := Finset.mem_range.mp hr; omega) q (by omega)]
  calc (A.mul (tildeS₂Inv G t₁ t₂)) k l
      = (((todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂)).mul (tildeS₂Inv G t₁ t₂)) k l := by
        rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i,
          GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i]
        exact Finset.sum_congr rfl fun q hq ↦ by
          rw [hA_eq q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
    _ = (todaS₁ G t₁ t₂).unitriInv k l := by
        rw [GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hU₂i.isColFinite⟩))]
        conv_rhs => rw [← GradedBlockMat.mul_one (todaS₁ G t₁ t₂).unitriInv]
        rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hS₁i.1,
          GradedBlockMat.mul_apply_of_isLowerTriangular_left hS₁i.1]
        exact Finset.sum_congr rfl fun r hr ↦ by
          rw [hU₂_inv r (by have := Finset.mem_range.mp hr; omega) l hl]

private theorem contDiff_trunc_det_stepGram {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ) (r : ℕ) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      ((todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).trunc r).det) := by
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ (contDiff_const (c := (σ.sign : ℂ))).smul ?_
  classical
  have hprod : ∀ s : Finset (TruncIdx D r), ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦ ∏ i ∈ s,
        ((todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).trunc r) (σ i) i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℂ)))
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha, GradedBlockMat.trunc_apply]
      exact (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ (σ a).grade.1 a.grade.1 (σ a).idx a.idx).mul ih
  exact hprod Finset.univ

private theorem step₁_eq {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) (s : ℂ) :
    Function.update t₁ α (t₁ α + s) = stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) ∧
      t₂ = stepTime t₂ Fin.elim0 0 :=
  ⟨by ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h], by ext ξ; simp [stepTime_def]⟩

private theorem step₂_eq {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) (s : ℂ) :
    t₁ = stepTime t₁ Fin.elim0 0 ∧
      Function.update t₂ α (t₂ α + s) = stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) :=
  ⟨by ext ξ; simp [stepTime_def], by ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h]⟩

private theorem hqdUpTo_step₁0 {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    IsQuasiDefiniteUpTo
      (todaGram G (stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0)) (stepTime t₂ Fin.elim0 0)) N := by
  rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, stepTime_zero, stepTime_zero]
  exact (isQuasiDefiniteUpTo_iff _ _).mpr hqd

private theorem hqdUpTo_step₂0 {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    IsQuasiDefiniteUpTo
      (todaGram G (stepTime t₁ Fin.elim0 0) (stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0))) N := by
  rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, stepTime_zero, stepTime_zero]
  exact (isQuasiDefiniteUpTo_iff _ _).mpr hqd

private theorem differentiableAt_of_step₁ {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → ℂ)
    (hF : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) ↦
      F (stepTime t₁ (fun _ ↦ α) w.1) (stepTime t₂ Fin.elim0 w.2)) ((fun _ ↦ 0), 0)) :
    DifferentiableAt ℂ (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂) 0 := by
  have hfn : (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂) =
      (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) ↦
        F (stepTime t₁ (fun _ ↦ α) w.1) (stepTime t₂ Fin.elim0 w.2)) ∘
      fun s : ℂ ↦ ((fun _ : Fin 1 ↦ s), (0 : Fin 0 → ℂ)) :=
    funext fun s ↦ by dsimp only [Function.comp_apply]; rw [(step₁_eq t₁ t₂ α s).1, stepTime_zero]
  rw [hfn]
  exact (hF.differentiableAt (by simp)).comp (0 : ℂ)
    ((differentiableAt_pi.mpr fun _ ↦ differentiableAt_id).prodMk (differentiableAt_const 0))

private theorem differentiableAt_of_step₂ {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → ℂ)
    (hF : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) ↦
      F (stepTime t₁ Fin.elim0 w.1) (stepTime t₂ (fun _ ↦ α) w.2)) (0, (fun _ ↦ 0))) :
    DifferentiableAt ℂ (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s))) 0 := by
  have hfn : (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s))) =
      (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) ↦
        F (stepTime t₁ Fin.elim0 w.1) (stepTime t₂ (fun _ ↦ α) w.2)) ∘
      fun s : ℂ ↦ ((0 : Fin 0 → ℂ), (fun _ : Fin 1 ↦ s)) :=
    funext fun s ↦ by dsimp only [Function.comp_apply]; rw [(step₂_eq t₁ t₂ α s).2, stepTime_zero]
  rw [hfn]
  exact (hF.differentiableAt (by simp)).comp (0 : ℂ)
    ((differentiableAt_const 0).prodMk (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id))

private theorem contAt_trunc_det_update₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ) (m : ℕ) :
    ContinuousAt (fun s : ℂ ↦ ((todaGram G (Function.update t₁ α (t₁ α + s)) t₂).trunc m).det) 0 :=
  (differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ ((todaGram G s₁ s₂).trunc m).det)
    (contDiff_trunc_det_stepGram hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0 m).contDiffAt
    ).continuousAt

private theorem contAt_trunc_det_update₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ) (m : ℕ) :
    ContinuousAt (fun s : ℂ ↦ ((todaGram G t₁ (Function.update t₂ α (t₂ α + s))).trunc m).det) 0 :=
  (differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ ((todaGram G s₁ s₂).trunc m).det)
    (contDiff_trunc_det_stepGram hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α) m).contDiffAt
    ).continuousAt

private theorem eventually_trunc_det_ne_zero₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    ∀ᶠ s : ℂ in 𝓝 0, ∀ r < N,
      ((todaGram G (Function.update t₁ α (t₁ α + s)) t₂).trunc r).det ≠ 0 := by
  have hall : ∀ᶠ s : ℂ in 𝓝 0, ∀ r ∈ Finset.range N,
      ((todaGram G (Function.update t₁ α (t₁ α + s)) t₂).trunc r).det ≠ 0 := by
    rw [Filter.eventually_all_finset]; intro r hr
    refine (contAt_trunc_det_update₁ hG ht₁ ht₂ α r).eventually_ne ?_
    simpa using hqd r (Finset.mem_range.mp hr)
  exact hall.mono fun _ hs r hr ↦ hs r (Finset.mem_range.mpr hr)

private theorem eventually_trunc_det_ne_zero₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    ∀ᶠ s : ℂ in 𝓝 0, ∀ r < N,
      ((todaGram G t₁ (Function.update t₂ α (t₂ α + s))).trunc r).det ≠ 0 := by
  have hall : ∀ᶠ s : ℂ in 𝓝 0, ∀ r ∈ Finset.range N,
      ((todaGram G t₁ (Function.update t₂ α (t₂ α + s))).trunc r).det ≠ 0 := by
    rw [Filter.eventually_all_finset]; intro r hr
    refine (contAt_trunc_det_update₂ hG ht₁ ht₂ α r).eventually_ne ?_
    simpa using hqd r (Finset.mem_range.mp hr)
  exact hall.mono fun _ hs r hr ↦ hs r (Finset.mem_range.mpr hr)

private theorem isStrictlyLowerTriangular_pderiv_todaS₁ {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular ∧
    (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular := by
  have hconst : ∀ s₁ s₂ r c δ η, r ≤ c →
      todaS₁ G s₁ s₂ r c δ η = (1 : GradedBlockMat D ℂ) r c δ η := fun s₁ s₂ r c δ η hrc ↦ by
    by_cases h : r = c
    · subst h; rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_todaS₁ _ _ _).2 r]
    · rw [GradedBlockMat.one_apply_of_ne h, (isLowerUnitriangular_todaS₁ _ _ _).1 r c (by omega)]
  refine ⟨fun r c hrc ↦ Matrix.ext fun δ η ↦ ?_, fun r c hrc ↦ Matrix.ext fun δ η ↦ ?_⟩
  · rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply,
      show (fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) =
        fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun _ ↦ hconst _ _ r c δ η hrc,
      deriv_const]
  · rw [pderivBlockMat₂_apply, pderivTime₂_apply, Matrix.zero_apply,
      show (fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) =
        fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun _ ↦ hconst _ _ r c δ η hrc,
      deriv_const]

private theorem isUpperTriangular_pderiv_tildeS₂ {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    (pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).IsUpperTriangular ∧
    (pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).IsUpperTriangular := by
  refine ⟨fun r c hrc ↦ Matrix.ext fun δ η ↦ ?_, fun r c hrc ↦ Matrix.ext fun δ η ↦ ?_⟩
  · rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply,
      show (fun s ↦ tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
      deriv_const]
  · rw [pderivBlockMat₂_apply, pderivTime₂_apply, Matrix.zero_apply,
      show (fun s ↦ tildeS₂ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
      deriv_const]

private theorem pderiv_sato_wilson_dir {D : ℕ} {G dS₁ dG dU₂ : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {M k q : ℕ} (hkM : k < M) (hqM : q < M)
    (hqdM : ∀ r < M + 1, ((todaGram G t₁ t₂).trunc r).det ≠ 0) (hdS₁_lt : dS₁.IsLowerTriangular)
    (f₁ f₂ : ℂ → TimeSeq D) (hf₁0 : f₁ 0 = t₁) (hf₂0 : f₂ 0 = t₂)
    (hdS₁ : ∀ p c β γ, dS₁ p c β γ = deriv (fun s ↦ todaS₁ G (f₁ s) (f₂ s) p c β γ) 0)
    (hdG : ∀ p c β γ, dG p c β γ = deriv (fun s ↦ todaGram G (f₁ s) (f₂ s) p c β γ) 0)
    (hdU₂ : ∀ β γ, dU₂ k q β γ = deriv (fun s ↦ tildeS₂ G (f₁ s) (f₂ s) k q β γ) 0)
    (hcont_det : ∀ m, ContinuousAt (fun s : ℂ ↦ ((todaGram G (f₁ s) (f₂ s)).trunc m).det) 0)
    (hdiff_S₁ : ∀ r ≤ k, ∀ β η,
      DifferentiableAt ℂ (fun s : ℂ ↦ todaS₁ G (f₁ s) (f₂ s) k r β η) 0)
    (hdiff_G : ∀ r η γ, DifferentiableAt ℂ (fun s : ℂ ↦ todaGram G (f₁ s) (f₂ s) r q η γ) 0) :
    (dS₁.mul (todaGram G t₁ t₂) + (todaS₁ G t₁ t₂).mul dG) k q = dU₂ k q := by
  refine Matrix.ext fun β γ ↦ ?_
  have hev : ∀ᶠ s : ℂ in 𝓝 0,
      ((todaS₁ G (f₁ s) (f₂ s)).mul (todaGram G (f₁ s) (f₂ s))) k q β γ =
      tildeS₂ G (f₁ s) (f₂ s) k q β γ := by
    have hall : ∀ᶠ s : ℂ in 𝓝 0, ∀ m ∈ Finset.range (M + 1),
        ((todaGram G (f₁ s) (f₂ s)).trunc m).det ≠ 0 := by
      rw [Filter.eventually_all_finset]; intro m hm
      refine (hcont_det m).eventually_ne ?_; rw [hf₁0, hf₂0]; exact hqdM m (Finset.mem_range.mp hm)
    exact hall.mono fun s hs ↦ by
      rw [(gaussBorel_upTo_identities (N := M)
        (fun m hm ↦ hs m (Finset.mem_range.mpr hm))).1 k hkM q hqM]
  rw [GradedBlockMat.add_apply, Matrix.add_apply, hdU₂ β γ, ← Filter.EventuallyEq.deriv_eq hev,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left hdS₁_lt,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_todaS₁ _ _ _).1,
    Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
  have hlhs : (fun s : ℂ ↦ ((todaS₁ G (f₁ s) (f₂ s)).mul (todaGram G (f₁ s) (f₂ s))) k q β γ) =
      fun s ↦ ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        todaS₁ G (f₁ s) (f₂ s) k r β η * todaGram G (f₁ s) (f₂ s) r q η γ := funext fun _ ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_todaS₁ _ _ _).1,
      Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  rw [hlhs, (HasDerivAt.fun_sum fun r hr ↦ HasDerivAt.fun_sum fun η _ ↦ by
      change HasDerivAt ((fun s ↦ todaS₁ G (f₁ s) (f₂ s) k r β η) *
        (fun s ↦ todaGram G (f₁ s) (f₂ s) r q η γ))
        (dS₁ k r β η * todaGram G t₁ t₂ r q η γ + todaS₁ G t₁ t₂ k r β η * dG r q η γ) 0
      exact ((hdiff_S₁ r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) β η).hasDerivAt.mul
        (hdiff_G r η γ).hasDerivAt).congr_deriv (by rw [hf₁0, hf₂0, ← hdS₁, ← hdG])).deriv]
  exact Finset.sum_congr rfl fun r _ ↦ (congrArg₂ (· + ·) Matrix.mul_apply Matrix.mul_apply).trans
    Finset.sum_add_distrib.symm

private theorem sato_wilson_block_of_upTo {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ) {k l : ℕ}
    (hqd : ∀ r < max k l + α.degree + 3, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    (((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv) k l =
      -(laxPow₁ G t₁ t₂ α).strictLowerPart k l) ∧
    (((pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv) k l =
      zsMat₂ G t₁ t₂ α k l) ∧
    (((pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l =
      zsMat₁ G t₁ t₂ α k l) ∧
    (((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l =
      -(laxPow₂ G t₁ t₂ α).upperPart k l) := by
  let M := max k l + α.degree + 2
  obtain ⟨hS₁G, _, hGtU₂⟩ := gaussBorel_upTo_identities (N := M) hqd
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  obtain ⟨hdS₁_slt₁, hdS₁_slt₂⟩ := isStrictlyLowerTriangular_pderiv_todaS₁ G t₁ t₂ α
  obtain ⟨hdU₂_ut₁, hdU₂_ut₂⟩ := isUpperTriangular_pderiv_tildeS₂ G t₁ t₂ α
  have hpderiv₁ : ∀ q ≤ l,
      ((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
        (todaS₁ G t₁ t₂).mul (pderivBlockMat₁ α (todaGram G) t₁ t₂)) k q =
      pderivBlockMat₁ α (tildeS₂ G) t₁ t₂ k q := fun q hql ↦
    pderiv_sato_wilson_dir (M := M) (by omega) (by omega) hqd hdS₁_slt₁.isLowerTriangular
      (fun s ↦ Function.update t₁ α (t₁ α + s)) (fun _ ↦ t₂) (by simp) rfl
      (fun _ _ _ _ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
      (fun _ _ _ _ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
      (fun _ _ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
      (contAt_trunc_det_update₁ hG ht₁ ht₂ α)
      (fun r _ β η ↦ differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ todaS₁ G s₁ s₂ k r β η)
        (contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
          (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α hqd) k (by omega) r β η))
      (fun r η γ ↦ (hasDerivAt_todaGram₁ hG ht₁ ht₂ α r q η γ).differentiableAt)
  have hpderiv₂ : ∀ q ≤ l,
      ((pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
        (todaS₁ G t₁ t₂).mul (pderivBlockMat₂ α (todaGram G) t₁ t₂)) k q =
      pderivBlockMat₂ α (tildeS₂ G) t₁ t₂ k q := fun q hql ↦
    pderiv_sato_wilson_dir (M := M) (by omega) (by omega) hqd hdS₁_slt₂.isLowerTriangular
      (fun _ ↦ t₁) (fun s ↦ Function.update t₂ α (t₂ α + s)) rfl (by simp)
      (fun _ _ _ _ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
      (fun _ _ _ _ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
      (fun _ _ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
      (contAt_trunc_det_update₂ hG ht₁ ht₂ α)
      (fun r _ β η ↦ differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ todaS₁ G s₁ s₂ k r β η)
        (contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
          (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α hqd) k (by omega) r β η))
      (fun r η γ ↦ (hasDerivAt_todaGram₂ hG ht₁ ht₂ α r q η γ).differentiableAt)
  have hmul_lt : ∀ {X : GradedBlockMat D ℂ}, X.IsLowerTriangular →
      (X.mul ((todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂))) k l =
        (X.mul (todaS₁ G t₁ t₂).unitriInv) k l := fun hX ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hX,
      GradedBlockMat.mul_apply_of_isLowerTriangular_left hX]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [hGtU₂ r (by have := Finset.mem_range.mp hr; omega) l (by omega)]
  have heq₁ : ((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv) k l +
      laxPow₁ G t₁ t₂ α k l =
      ((pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l := by
    have hmul : (((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
        (todaS₁ G t₁ t₂).mul (pderivBlockMat₁ α (todaGram G) t₁ t₂)).mul
          (tildeS₂Inv G t₁ t₂)) k l =
        ((pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l := by
      rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i,
        GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [hpderiv₁ q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
    rw [GradedBlockMat.add_mul_of_isColFinite _ _ hU₂i.isColFinite,
      pderivBlockMat₁_todaGram hG ht₁ ht₂ α, GradedBlockMat.add_apply,
      GradedBlockMat.mul_assoc (Or.inr (Or.inr
        ⟨hdS₁_slt₁.isLowerTriangular.isRowFinite, hU₂i.isColFinite⟩)),
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite,
        (isBanded_spectralPow D α).isRowFinite⟩),
      GradedBlockMat.mul_assoc (Or.inr (Or.inr
        ⟨hS₁.1.isRowFinite.mul (isBanded_spectralPow D α).isRowFinite, hU₂i.isColFinite⟩)),
      hmul_lt hdS₁_slt₁.isLowerTriangular] at hmul
    have hvan : ∀ r : ℕ, k + α.degree + 1 ≤ r →
        ((todaS₁ G t₁ t₂).mul (spectralPow D α)) k r = 0 := fun r hr ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hS₁.1]
      exact Finset.sum_eq_zero fun m hm ↦ by
        rw [(isBanded_spectralPow D α).1 m r (by have := Finset.mem_range.mp hm; omega),
          Matrix.mul_zero]
    have ht₂_term : (((todaS₁ G t₁ t₂).mul (spectralPow D α)).mul
        ((todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂))) k l = laxPow₁ G t₁ t₂ α k l := by
      rw [laxPow₁_def, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan,
        GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [hGtU₂ r (by have := Finset.mem_range.mp hr; omega) l (by omega)]
    rwa [ht₂_term] at hmul
  have heq₂ : ((pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv) k l -
      laxPow₂ G t₁ t₂ α k l =
      ((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l := by
    have hmul : (((pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
        (todaS₁ G t₁ t₂).mul (pderivBlockMat₂ α (todaGram G) t₁ t₂)).mul
          (tildeS₂Inv G t₁ t₂)) k l =
        ((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l := by
      rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i,
        GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [hpderiv₂ q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
    rw [GradedBlockMat.add_mul_of_isColFinite _ _ hU₂i.isColFinite,
      pderivBlockMat₂_todaGram hG ht₁ ht₂ α, GradedBlockMat.mul_neg, GradedBlockMat.neg_mul,
      GradedBlockMat.add_apply, GradedBlockMat.neg_apply,
      GradedBlockMat.mul_assoc (Or.inr (Or.inr
        ⟨hdS₁_slt₂.isLowerTriangular.isRowFinite, hU₂i.isColFinite⟩)),
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.1.isRowFinite,
        (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).isColFinite⟩)),
      hmul_lt hdS₁_slt₂.isLowerTriangular, ← sub_eq_add_neg] at hmul
    have ht₂_term : ((((todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂)).mul
        (spectralPow D α).transpose).mul (tildeS₂Inv G t₁ t₂)) k l = laxPow₂ G t₁ t₂ α k l := by
      rw [laxPow₂_def, GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i,
        GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂i]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hql := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hvan : ∀ r : ℕ, q + α.degree + 1 ≤ r → (spectralPow D α).transpose r q = 0 :=
        fun r _ ↦ (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).2 r q
          (by omega)
      rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ hvan,
        GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ hvan]
      congr 1; exact Finset.sum_congr rfl fun r hr ↦ by
        rw [hS₁G k (by omega) r (by have := Finset.mem_range.mp hr; omega)]
    rwa [ht₂_term] at hmul
  have hslt_mul : ∀ {X : GradedBlockMat D ℂ}, X.IsStrictlyLowerTriangular →
      (X.mul (todaS₁ G t₁ t₂).unitriInv).IsStrictlyLowerTriangular := fun hX r c hrc ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hX.isLowerTriangular]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hmc : m < c
      · rw [hS₁i.1 m c hmc, Matrix.mul_zero]
      · rw [hX r m (by omega), Matrix.zero_mul]
  have hslt₁ := hslt_mul hdS₁_slt₁; have hslt₂ := hslt_mul hdS₁_slt₂
  have hut₁ := hdU₂_ut₁.mul hU₂i; have hut₂ := hdU₂_ut₂.mul hU₂i
  by_cases hkl : k ≤ l
  · exact ⟨by rw [hslt₁ k l hkl, GradedBlockMat.strictLowerPart_apply,
        ite_eq_right (Nat.not_lt_of_ge hkl), neg_zero],
      by rw [hslt₂ k l hkl, zsMat₂_def, GradedBlockMat.strictLowerPart_apply,
        ite_eq_right (Nat.not_lt_of_ge hkl)],
      by rw [← heq₁, hslt₁ k l hkl, zero_add, zsMat₁_def, GradedBlockMat.upperPart_apply,
        ite_eq_left hkl],
      by rw [← heq₂, hslt₂ k l hkl, zero_sub, GradedBlockMat.upperPart_apply, ite_eq_left hkl]⟩
  · have hlk : l < k := Nat.lt_of_not_ge hkl
    rw [hut₁ k l hlk] at heq₁; rw [hut₂ k l hlk, sub_eq_zero] at heq₂
    exact ⟨by rw [GradedBlockMat.strictLowerPart_apply, ite_eq_left hlk]
              exact eq_neg_of_add_eq_zero_left heq₁,
      by rw [heq₂, zsMat₂_def, GradedBlockMat.strictLowerPart_apply, ite_eq_left hlk],
      by rw [hut₁ k l hlk, zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_right hkl],
      by rw [hut₂ k l hlk, GradedBlockMat.upperPart_apply, ite_eq_right hkl, neg_zero]⟩

/-! ### Multicomponent 2D Toda lattice equations -/

private theorem zsMat₁_single_diag {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a : Fin D) :
    (zsMat₁ G t₁ t₂ (Finsupp.single a 1) 0 0 =
      -(spectralMat D a 0 1 * (todaS₁ G t₁ t₂).firstSubdiag 0)) ∧
    (∀ k : ℕ, zsMat₁ G t₁ t₂ (Finsupp.single a 1) (k + 1) (k + 1) =
      (todaS₁ G t₁ t₂).firstSubdiag k * spectralMat D a k (k + 1) -
        spectralMat D a (k + 1) (k + 2) * (todaS₁ G t₁ t₂).firstSubdiag (k + 1)) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hSL_zero : ((todaS₁ G t₁ t₂).mul (spectralMat D a)) 0 0 = 0 :=
    GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0)
      (fun _ _ ↦ spectralMat_eq_zero_of_ne a (by omega))
  have hSL_succ : ∀ m q : ℕ, ((todaS₁ G t₁ t₂).mul (spectralMat D a)) m (q + 1) =
      todaS₁ G t₁ t₂ m q * spectralMat D a q (q + 1) := fun m q ↦ by
    rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := q + 1)
      (fun _ hr ↦ spectralMat_eq_zero_of_ne a (by omega)),
      Finset.sum_eq_single q (fun _ _ _ ↦ by rw [spectralMat_eq_zero_of_ne a (by omega),
        Matrix.mul_zero]) (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) h)]
  have hSL_van : ∀ m r : ℕ, m + 2 ≤ r → ((todaS₁ G t₁ t₂).mul (spectralMat D a)) m r = 0 :=
    fun m r hr ↦ by
      rcases r with _ | q; · omega
      rw [hSL_succ, hS₁.1 m q (by omega), Matrix.zero_mul]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left le_rfl, laxPow₁_def,
      ← spectralMat_def, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (hSL_van 0),
      Finset.sum_range_succ, Finset.sum_range_one, hSL_zero, Matrix.zero_mul, zero_add,
      hSL_succ 0 0, hS₁.2 0, Matrix.one_mul, GradedBlockMat.unitriInv_succ_self,
      GradedBlockMat.firstSubdiag_apply, Matrix.mul_neg]
  · rw [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left le_rfl, laxPow₁_def,
      ← spectralMat_def, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (hSL_van (k + 1)),
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun r hr ↦ by
        rw [hS₁i.1 r (k + 1) (Finset.mem_range.mp hr), Matrix.mul_zero]),
      zero_add, hSL_succ (k + 1) k, hS₁i.2 (k + 1), Matrix.mul_one, hSL_succ (k + 1) (k + 1),
      hS₁.2 (k + 1), Matrix.one_mul, GradedBlockMat.unitriInv_succ_self,
      GradedBlockMat.firstSubdiag_apply, GradedBlockMat.firstSubdiag_apply, Matrix.mul_neg,
      ← sub_eq_add_neg]

private theorem pderiv_todaH_mul_inv_of_upTo {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (a : Fin D) (m : ℕ) (hqd : ∀ r < m + 4, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁ t₂ m m * (todaH G t₁ t₂ m m)⁻¹ =
      zsMat₁ G t₁ t₂ (Finsupp.single a 1) m m := by
  have hdU₂_ut := (isUpperTriangular_pderiv_tildeS₂ G t₁ t₂ (Finsupp.single a 1)).1
  have hd_diag : pderivBlockMat₁ (Finsupp.single a 1) (tildeS₂ G) t₁ t₂ m m =
      pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁ t₂ m m :=
    Matrix.ext fun _ _ ↦ by simp only [pderivBlockMat₁_apply, pderivTime₁_apply, tildeS₂_diag_eq]
  have hsw := (sato_wilson_block_of_upTo hG ht₁ ht₂ (Finsupp.single a 1) (k := m) (l := m)
    (by simpa using hqd)).2.2.1
  rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_tildeS₂Inv G t₁ t₂),
    Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦ by
      rw [hdU₂_ut m r (Finset.mem_range.mp hr), Matrix.zero_mul]),
    zero_add, hd_diag, tildeS₂Inv_diag_eq] at hsw
  exact hsw

/-- Grade-zero logarithmic `t_{1,e_a}`-derivative `(∂H_{[0]}/∂t_{1,e_a}) H_{[0]}⁻¹ =
- (Λ_a)_{[0],[1]} β_{[1]}`. -/
theorem pderiv_todaH_mul_inv_zero {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a : Fin D) :
    pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁ t₂ 0 0 * (todaH G t₁ t₂ 0 0)⁻¹ =
      -(spectralMat D a 0 1 * (todaS₁ G t₁ t₂).firstSubdiag 0) :=
  (pderiv_todaH_mul_inv_of_upTo hG ht₁ ht₂ a 0 fun r _ ↦ hqd r).trans
    (zsMat₁_single_diag G t₁ t₂ a).1

/-- Positive-grade logarithmic `t_{1,e_a}`-derivative `(∂H_{[k+1]}/∂t_{1,e_a}) H_{[k+1]}⁻¹ =
β_{[k+1]} (Λ_a)_{[k],[k+1]} - (Λ_a)_{[k+1],[k+2]} β_{[k+2]}`. -/
theorem pderiv_todaH_mul_inv_succ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a : Fin D) (k : ℕ) :
    pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁ t₂ (k + 1) (k + 1) *
        (todaH G t₁ t₂ (k + 1) (k + 1))⁻¹ =
      (todaS₁ G t₁ t₂).firstSubdiag k * spectralMat D a k (k + 1) -
        spectralMat D a (k + 1) (k + 2) * (todaS₁ G t₁ t₂).firstSubdiag (k + 1) :=
  (pderiv_todaH_mul_inv_of_upTo hG ht₁ ht₂ a (k + 1) fun r _ ↦ hqd r).trans
    ((zsMat₁_single_diag G t₁ t₂ a).2 k)

/-- Subdiagonal `t_{2,e_b}`-derivative `∂β_{[k+1]}/∂t_{2,e_b} =
H_{[k+1]} ((Λ_b)_{[k],[k+1]})ᵀ H_{[k]}⁻¹`. -/
theorem pderiv_firstSubdiag_todaS₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (b : Fin D) (k : ℕ) :
    pderivBlockMat₂ (Finsupp.single b 1) (todaS₁ G) t₁ t₂ (k + 1) k =
      todaH G t₁ t₂ (k + 1) (k + 1) * (spectralMat D b k (k + 1))ᵀ * (todaH G t₁ t₂ k k)⁻¹ := by
  have hdS₁_slt := (isStrictlyLowerTriangular_pderiv_todaS₁ G t₁ t₂ (Finsupp.single b 1)).2
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hsw := congrArg (fun M : GradedBlockMat D ℂ ↦ M (k + 1) k)
    (sato_wilson hG ht₁ ht₂ hqd (Finsupp.single b 1)).2.1
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hdS₁_slt.isLowerTriangular,
    Finset.sum_range_succ, hdS₁_slt (k + 1) (k + 1) le_rfl, Matrix.zero_mul, add_zero,
    Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦ by
      rw [hS₁i.1 r k (Finset.mem_range.mp hr), Matrix.mul_zero]),
    zero_add, hS₁i.2 k, Matrix.mul_one, zsMat₂_def, GradedBlockMat.strictLowerPart_apply,
    ite_eq_left (Nat.lt_succ_self k), laxPow₂_def, ← spectralMat_def,
    GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_tildeS₂Inv G t₁ t₂)]
    at hsw
  have hSU : ∀ r : ℕ, ((tildeS₂ G t₁ t₂).mul (spectralMat D b).transpose) (k + 1) r =
      tildeS₂ G t₁ t₂ (k + 1) (r + 1) * (spectralMat D b r (r + 1))ᵀ := fun r ↦ by
    rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := r + 2) (fun _ _ ↦ by
      rw [GradedBlockMat.transpose_apply, spectralMat_eq_zero_of_ne b (by omega),
        Matrix.transpose_zero]),
      Finset.sum_eq_single (r + 1) (fun _ _ _ ↦ by
        rw [GradedBlockMat.transpose_apply, spectralMat_eq_zero_of_ne b (by omega),
          Matrix.transpose_zero, Matrix.mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
      GradedBlockMat.transpose_apply]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦ by
    rw [hSU r, isUpperTriangular_tildeS₂ G t₁ t₂ (k + 1) (r + 1)
      (Nat.succ_lt_succ (Finset.mem_range.mp hr)), Matrix.zero_mul, Matrix.zero_mul]),
    zero_add, hSU k, tildeS₂_diag_eq, tildeS₂Inv_diag_eq] at hsw
  exact hsw

private theorem hasDerivAt_const_mul_firstSubdiag₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (b : Fin D) (r : ℕ) :
    ∀ β γ, HasDerivAt (fun s : ℂ ↦
      (todaS₁ G t₁ (Function.update t₂ (Finsupp.single b 1)
        (t₂ (Finsupp.single b 1) + s))).firstSubdiag r β γ)
      ((todaH G t₁ t₂ (r + 1) (r + 1) * (spectralMat D b r (r + 1))ᵀ *
        (todaH G t₁ t₂ r r)⁻¹) β γ) 0 := fun β γ ↦ by
  simp_rw [GradedBlockMat.firstSubdiag_apply]
  exact (differentiableAt_of_step₂ t₁ t₂ (Finsupp.single b 1)
    (fun s₁ s₂ ↦ todaS₁ G s₁ s₂ (r + 1) r β γ) (contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ Fin.elim0
      (fun _ : Fin 1 ↦ Finsupp.single b 1) (w₀ := (0, (fun _ : Fin 1 ↦ 0)))
      (hqdUpTo_step₂0 _ fun m _ ↦ hqd m) (r + 1) (Nat.lt_succ_self _) r β
      γ)).hasDerivAt.congr_deriv (by
        rw [← pderivTime₂_apply (F := fun s₁ s₂ ↦ todaS₁ G s₁ s₂ (r + 1) r),
          ← pderivBlockMat₂_apply, pderiv_firstSubdiag_todaS₁ hG ht₁ ht₂ hqd b r])

/-- Grade-zero multicomponent 2D Toda lattice equation
`∂_{2,e_b}((∂_{1,e_a} H_{[0]}) H_{[0]}⁻¹) + (Λ_a)_{[0],[1]} H_{[1]} ((Λ_b)_{[0],[1]})ᵀ H_{[0]}⁻¹
= 0`. -/
theorem multicomponent_toda_lattice_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) :
    pderivTime₂ (Finsupp.single b 1)
        (fun s₁ s₂ ↦ pderivBlockMat₁ (Finsupp.single a 1) (todaH G) s₁ s₂ 0 0 *
          (todaH G s₁ s₂ 0 0)⁻¹) t₁ t₂ +
      spectralMat D a 0 1 * todaH G t₁ t₂ 1 1 * (spectralMat D b 0 1)ᵀ *
        (todaH G t₁ t₂ 0 0)⁻¹ = 0 := by
  refine Matrix.ext fun β γ ↦ ?_
  let eb := Finsupp.single b 1
  have hev : ∀ᶠ s : ℂ in 𝓝 0,
      (pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁
        (Function.update t₂ eb (t₂ eb + s)) 0 0 *
        (todaH G t₁ (Function.update t₂ eb (t₂ eb + s)) 0 0)⁻¹) β γ =
      (-(spectralMat D a 0 1 *
        (todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag 0)) β γ :=
    (eventually_trunc_det_ne_zero₂ hG ht₁ ht₂ eb (N := 4) fun m _ ↦ hqd m).mono fun s hs ↦ by
      rw [pderiv_todaH_mul_inv_of_upTo hG ht₁ (ht₂.update eb (t₂ eb + s)) a 0 hs,
        (zsMat₁_single_diag G _ _ a).1]
  have hd : HasDerivAt (fun s : ℂ ↦
      (-(spectralMat D a 0 1 *
        (todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag 0)) β γ)
      (-((spectralMat D a 0 1 * (todaH G t₁ t₂ 1 1 * (spectralMat D b 0 1)ᵀ *
        (todaH G t₁ t₂ 0 0)⁻¹)) β γ)) 0 := by
    simp_rw [Matrix.neg_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun η _ ↦ (hasDerivAt_const_mul_firstSubdiag₂ hG ht₁ ht₂ hqd b 0
      η γ).const_mul (spectralMat D a 0 1 β η)).neg
  rw [Matrix.add_apply, Matrix.zero_apply, pderivTime₂_apply, Filter.EventuallyEq.deriv_eq hev,
    hd.deriv]
  simp only [Matrix.mul_assoc, neg_add_cancel]

/-- Positive-grade multicomponent 2D Toda lattice equation
`∂_{2,e_b}((∂_{1,e_a} H_{[k+1]}) H_{[k+1]}⁻¹) + (Λ_a)_{[k+1],[k+2]} H_{[k+2]}
((Λ_b)_{[k+1],[k+2]})ᵀ H_{[k+1]}⁻¹ - H_{[k+1]} ((Λ_b)_{[k],[k+1]})ᵀ H_{[k]}⁻¹
(Λ_a)_{[k],[k+1]} = 0`. -/
theorem multicomponent_toda_lattice_succ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) (k : ℕ) :
    pderivTime₂ (Finsupp.single b 1)
        (fun s₁ s₂ ↦ pderivBlockMat₁ (Finsupp.single a 1) (todaH G) s₁ s₂ (k + 1) (k + 1) *
          (todaH G s₁ s₂ (k + 1) (k + 1))⁻¹) t₁ t₂ +
      spectralMat D a (k + 1) (k + 2) * todaH G t₁ t₂ (k + 2) (k + 2) *
        (spectralMat D b (k + 1) (k + 2))ᵀ * (todaH G t₁ t₂ (k + 1) (k + 1))⁻¹ -
      todaH G t₁ t₂ (k + 1) (k + 1) * (spectralMat D b k (k + 1))ᵀ *
        (todaH G t₁ t₂ k k)⁻¹ * spectralMat D a k (k + 1) = 0 := by
  refine Matrix.ext fun β γ ↦ ?_
  let eb := Finsupp.single b 1
  have hev : ∀ᶠ s : ℂ in 𝓝 0,
      (pderivBlockMat₁ (Finsupp.single a 1) (todaH G) t₁
        (Function.update t₂ eb (t₂ eb + s)) (k + 1) (k + 1) *
        (todaH G t₁ (Function.update t₂ eb (t₂ eb + s)) (k + 1) (k + 1))⁻¹) β γ =
      ((todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag k *
          spectralMat D a k (k + 1) -
        spectralMat D a (k + 1) (k + 2) *
          (todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag (k + 1)) β γ :=
    (eventually_trunc_det_ne_zero₂ hG ht₁ ht₂ eb (N := k + 5) fun m _ ↦ hqd m).mono fun s hs ↦ by
      rw [pderiv_todaH_mul_inv_of_upTo hG ht₁ (ht₂.update eb (t₂ eb + s)) a (k + 1) hs,
        (zsMat₁_single_diag G _ _ a).2 k]
  have hd : HasDerivAt (fun s : ℂ ↦
      ((todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag k *
          spectralMat D a k (k + 1) -
        spectralMat D a (k + 1) (k + 2) *
          (todaS₁ G t₁ (Function.update t₂ eb (t₂ eb + s))).firstSubdiag (k + 1)) β γ)
      (((todaH G t₁ t₂ (k + 1) (k + 1) * (spectralMat D b k (k + 1))ᵀ *
          (todaH G t₁ t₂ k k)⁻¹) * spectralMat D a k (k + 1) -
        spectralMat D a (k + 1) (k + 2) *
          (todaH G t₁ t₂ (k + 2) (k + 2) * (spectralMat D b (k + 1) (k + 2))ᵀ *
            (todaH G t₁ t₂ (k + 1) (k + 1))⁻¹)) β γ) 0 := by
    simp_rw [Matrix.sub_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun η _ ↦ (hasDerivAt_const_mul_firstSubdiag₂ hG ht₁ ht₂ hqd b k
      β η).mul_const (spectralMat D a k (k + 1) η γ)).sub
      (HasDerivAt.fun_sum fun η _ ↦ (hasDerivAt_const_mul_firstSubdiag₂ hG ht₁ ht₂ hqd b (k + 1)
        η γ).const_mul (spectralMat D a (k + 1) (k + 2) β η))
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, pderivTime₂_apply,
    Filter.EventuallyEq.deriv_eq hev, hd.deriv]
  simp only [Matrix.sub_apply, Matrix.mul_assoc]; ring

/-! ### Lax wave conjugations, commutativity, spectral equations, and Cauchy kernel -/

private theorem matrix_tsum_apply_aux {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem matrix_mul_tsum_aux {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (f : ℕ → Matrix J K ℂ) (hf : ∀ j k, Summable fun m : ℕ ↦ f m j k) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m := by
  refine Matrix.ext fun i k ↦ ?_
  have hts : ∀ j, (∑' m : ℕ, f m) j k = ∑' m : ℕ, f m j k := fun j ↦
    matrix_tsum_apply_aux (Pi.summable.mpr fun j' ↦ Pi.summable.mpr fun k' ↦ hf j' k') j k
  have hts2 : (∑' m : ℕ, A * f m) i k = ∑' m : ℕ, (A * f m) i k :=
    matrix_tsum_apply_aux (Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun k' ↦ by
      simp_rw [Matrix.mul_apply]; exact summable_sum fun j _ ↦ (hf j k').mul_left _) i k
  rw [Matrix.mul_apply, hts2]; simp_rw [hts, ← tsum_mul_left, Matrix.mul_apply]
  exact (Summable.tsum_finsetSum fun j _ ↦ (hf j k).mul_left _).symm

private theorem mul_assoc_of_isRowFinite_summable_aux {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite)
    (hBC : ∀ r l, ∀ α β, Summable fun m : ℕ ↦ (B r m * C m l) α β) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  GradedBlockMat.ext fun k l ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (B.mul C) hN]
    simp_rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_mul]
    have hsum : ∀ r ∈ Finset.range N, Summable fun m : ℕ ↦ A k r * B r m * C m l := fun r _ ↦
      Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hBC r l γ β).mul_left (A k r α γ)
    rw [Summable.tsum_finsetSum hsum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_aux (A k r) _ (hBC r l)]
    exact tsum_congr fun m ↦ Matrix.mul_assoc _ _ _

private theorem summable_vacuumWave_mul_of_col_bound {D : ℕ} {s : TimeSeq D} (hs : IsEntireTime s)
    {X : GradedBlockMat D ℂ} {l : ℕ}
    (hX : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ r γ β, ‖X r l γ β‖ ≤ C * R ^ r)
    (r : ℕ) (γ : GradeIdx D r) (β : GradeIdx D l) :
    Summable fun m : ℕ ↦ (vacuumWave s r m * X m l) γ β := by
  obtain ⟨C, R, hC, hR, hb⟩ := hX
  let Col : GradedBlockMat D ℂ := fun m q ↦ if h : q = l then h ▸ X m l else 0
  have hCol_b : ∀ m q η δ, ‖Col m q η δ‖ ≤ C * R ^ (m + q) := fun m q η δ ↦ by
    dsimp only [Col]; split_ifs with hql
    · subst hql; exact (hb m η δ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m q)) hC)
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  exact (Pi.summable.mp (Pi.summable.mp
    (norm_vacuumWave_mul_le hC hR hCol_b (fun _ ↦ le_rfl) (hs R (by linarith)) r l).1 γ) β).congr
    fun m ↦ by dsimp only [Col]; rw [dite_eq_left rfl]

private theorem rowFinite_mul_vacuumWave_mul_inv_full {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) {s : TimeSeq D} (hs : IsEntireTime s)
    (hB_col : ∀ l, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖B k l α β‖ ≤ C * R ^ k) :
    (∀ k l, Summable fun m : ℕ ↦ (A.mul (vacuumWave s)) k m * ((vacuumWave (-s)).mul B) m l) ∧
    (A.mul (vacuumWave s)).mul ((vacuumWave (-s)).mul B) = A.mul B := by
  have hentry : ∀ k l,
      (Summable fun m : ℕ ↦ (A.mul (vacuumWave s)) k m * ((vacuumWave (-s)).mul B) m l) ∧
      ((A.mul (vacuumWave s)).mul ((vacuumWave (-s)).mul B)) k l = (A.mul B) k l := fun k l ↦ by
    obtain ⟨N, hN⟩ := hA k
    obtain ⟨C, R, hC, hR, hb⟩ := hB_col l
    have hR0 : 0 ≤ R := by linarith
    let Col : GradedBlockMat D ℂ := fun m r ↦ if h : r = l then h ▸ B m l else 0
    have hCol_eq : ∀ p : ℕ, Col p l = B p l := fun _ ↦ dite_eq_left rfl
    have hCol_b : ∀ m q α β, ‖Col m q α β‖ ≤ C * R ^ (m + q) := fun m q α β ↦ by
      dsimp only [Col]; split_ifs with hql
      · subst hql; exact (hb m α β).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m q)) hC)
      · simp only [Matrix.zero_apply, norm_zero]; positivity
    have hW_Col : (vacuumWave s).mul ((vacuumWave (-s)).mul Col) = Col := by
      rw [vacuumWave_mul_assoc_expBounded ⟨C, R, hC, hR, hCol_b⟩ hs hs.neg, add_neg_cancel,
        vacuumWave_zero, GradedBlockMat.one_mul]
    have hcol_inv : ∀ m, ((vacuumWave (-s)).mul B) m l = ((vacuumWave (-s)).mul Col) m l :=
      fun _ ↦ tsum_congr fun _ ↦ by rw [hCol_eq]
    obtain ⟨C', hC', hb'⟩ := vacuumWave_mul_expBounded hC hR hCol_b hs.neg
    have hsum_Col : ∀ (r : ℕ) (α : GradeIdx D r) (β : GradeIdx D l),
        Summable fun m : ℕ ↦ (vacuumWave s r m * (vacuumWave (-s)).mul B m l) α β := fun r α β ↦
      (Pi.summable.mp (Pi.summable.mp
        (norm_vacuumWave_mul_le hC' hR hb' (fun _ ↦ le_rfl) (hs R hR0) r l).1 α) β).congr
        fun m ↦ by rw [hcol_inv m]
    have hAwv : ∀ m : ℕ, (A.mul (vacuumWave s)) k m =
        ∑ r ∈ Finset.range N, A k r * vacuumWave s r m :=
      fun _ ↦ GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (vacuumWave s) hN
    have hsum_m : ∀ r ∈ Finset.range N, Summable fun m : ℕ ↦
        (A k r * vacuumWave s r m) * ((vacuumWave (-s)).mul B m l) := fun r _ ↦
      Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hsum_Col r γ β).mul_left (A k r α γ)
    refine ⟨(summable_sum hsum_m).congr fun m ↦ by rw [hAwv m, Matrix.sum_mul], ?_⟩
    rw [GradedBlockMat.mul_def,
      tsum_congr fun m ↦ by rw [hAwv m, Matrix.sum_mul], Summable.tsum_finsetSum hsum_m,
      GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN]
    calc ∑ r ∈ Finset.range N, ∑' m : ℕ, A k r * vacuumWave s r m * (vacuumWave (-s)).mul B m l
        = ∑ r ∈ Finset.range N, A k r * ((vacuumWave s).mul ((vacuumWave (-s)).mul Col)) r l :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [GradedBlockMat.mul_def, matrix_mul_tsum_aux _ _ fun α β ↦
              Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC' hR hb' (fun _ ↦ le_rfl)
                (hs R hR0) r l).1 α) β]
            exact tsum_congr fun m ↦ by rw [← hcol_inv m, Matrix.mul_assoc]
      _ = ∑ r ∈ Finset.range N, A k r * B r l := by
          rw [hW_Col]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hCol_eq]
  exact ⟨fun k l ↦ (hentry k l).1, GradedBlockMat.ext fun k l ↦ (hentry k l).2⟩

private theorem mul_spectralPow_mul_assoc {D : ℕ} (X Y : GradedBlockMat D ℂ) (γ : Fin D →₀ ℕ) :
    (X.mul (spectralPow D γ)).mul Y = X.mul ((spectralPow D γ).mul Y) :=
  GradedBlockMat.ext fun k l ↦ by
    let d := γ.degree
    have hL_lt : ∀ m : ℕ, m < d → (X.mul (spectralPow D γ)) k m = 0 := fun m hm ↦
      GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0)
        (fun r _ ↦ spectralPow_eq_zero_of_ne (by omega))
    have hL_add : ∀ r : ℕ, (X.mul (spectralPow D γ)) k (r + d) =
        X k r * spectralPow D γ r (r + d) := fun r ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := r + 1)
        (fun q hq ↦ spectralPow_eq_zero_of_ne (by omega)),
        Finset.sum_eq_single r
          (fun q _ hqr ↦ by rw [spectralPow_eq_zero_of_ne (by omega), Matrix.mul_zero])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot)]
    have hR : ∀ r : ℕ, ((spectralPow D γ).mul Y) r l =
        spectralPow D γ r (r + d) * Y (r + d) l := fun r ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := r + d + 1)
        (fun q hq ↦ spectralPow_eq_zero_of_ne (by omega)),
        Finset.sum_eq_single (r + d)
          (fun q _ hqr ↦ by rw [spectralPow_eq_zero_of_ne hqr, Matrix.zero_mul])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot)]
    have hsupp : Function.support (fun m : ℕ ↦ (X.mul (spectralPow D γ)) k m * Y m l) ⊆
        Set.range (fun r : ℕ ↦ r + d) := fun m hm ↦ by
      by_cases hdm : d ≤ m
      · exact ⟨m - d, Nat.sub_add_cancel hdm⟩
      · refine absurd ?_ hm; dsimp only; rw [hL_lt m (Nat.lt_of_not_ge hdm), Matrix.zero_mul]
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def, ← (add_left_injective d).tsum_eq hsupp]
    exact tsum_congr fun r ↦ by rw [hL_add r, hR r, Matrix.mul_assoc]

private theorem spectralPow_mul_entry {D : ℕ} (γ : Fin D →₀ ℕ) (B : GradedBlockMat D ℂ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ((spectralPow D γ).mul B) k l α β =
      B (k + γ.degree) l ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩ β := by
  let δ : GradeIdx D (k + γ.degree) :=
    ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  have hδ : (if α.val + γ = δ.val then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + γ.degree + 1)
    (fun q hq ↦ spectralPow_eq_zero_of_ne (by omega)), Matrix.sum_apply,
    Finset.sum_eq_single (k + γ.degree)
      (fun q _ hq ↦ by rw [spectralPow_eq_zero_of_ne hq, Matrix.zero_mul, Matrix.zero_apply])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
    Matrix.mul_apply, Fintype.sum_eq_single δ (fun η hη ↦ by
      rw [spectralPow_apply, ite_eq_right fun h ↦ hη (GradeIdx.ext h.symm), zero_mul]),
    spectralPow_apply, hδ, one_mul]

private theorem spectralPow_col_expBounded {D : ℕ} (γ : Fin D →₀ ℕ) {B : GradedBlockMat D ℂ}
    (hB_col : ∀ l, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ r α β, ‖B r l α β‖ ≤ C * R ^ r) (l : ℕ) :
    ∃ C' R : ℝ, 0 ≤ C' ∧ 1 ≤ R ∧
      ∀ k α β, ‖((spectralPow D γ).mul B) k l α β‖ ≤ C' * R ^ k := by
  obtain ⟨C, R, hC, hR, hb⟩ := hB_col l
  have hR0 : 0 ≤ R := by linarith
  refine ⟨C * R ^ γ.degree, R, by positivity, hR, fun k α β ↦ ?_⟩
  rw [spectralPow_mul_entry]
  exact (hb (k + γ.degree) _ β).trans_eq (by rw [pow_add]; ring)

/-- Polynomial first Lax wave conjugation `Q(L₁) = W₁(t) Q(Λ) W₁(t)⁻¹`. -/
theorem evalLax₁_eq_waveMat₁_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (Q : MvPolynomial (Fin D) ℂ) :
    evalLax₁ G t₁ t₂ Q = ((waveMat₁ G t₁ t₂).mul (evalSpectral Q)).mul (waveMat₁Inv G t₁ t₂) := by
  have hS₁ := (isLowerUnitriangular_todaS₁ G t₁ t₂).1
  have hstep : (waveMat₁ G t₁ t₂).mul (evalSpectral Q) =
      ((todaS₁ G t₁ t₂).mul (evalSpectral Q)).mul (vacuumWave t₁) := by
    rw [waveMat₁_def,
      GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.isRowFinite, isColFinite_evalSpectral Q⟩)),
      vacuumWave_comm_evalSpectral,
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.isRowFinite, isRowFinite_evalSpectral Q⟩)]
  rw [hstep, waveMat₁Inv_def,
    (rowFinite_mul_vacuumWave_mul_inv_full (hS₁.isRowFinite.mul (isRowFinite_evalSpectral Q))
      ht₁ (unitriInv_todaS₁_col_expBounded hG ht₁ ht₂ hqd)).2, evalLax₁_def]

/-- Multi-index first Lax wave conjugation `(L₁)^α = W₁(t) Λ^α W₁(t)⁻¹`. -/
theorem laxPow₁_eq_waveMat₁_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    laxPow₁ G t₁ t₂ α = ((waveMat₁ G t₁ t₂).mul (spectralPow D α)).mul (waveMat₁Inv G t₁ t₂) := by
  simpa [evalLax₁_def, laxPow₁_def, evalSpectral_monomial] using
    evalLax₁_eq_waveMat₁_conj hG ht₁ ht₂ hqd (MvPolynomial.monomial α 1)

/-- Coordinate first Lax wave conjugation `L_{1,a}(t) = W₁(t) Λ_a W₁(t)⁻¹`. -/
theorem laxMat₁_eq_waveMat₁_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a : Fin D) :
    laxMat₁ G t₁ t₂ a = ((waveMat₁ G t₁ t₂).mul (spectralMat D a)).mul (waveMat₁Inv G t₁ t₂) :=
  laxPow₁_eq_waveMat₁_conj hG ht₁ ht₂ hqd (Finsupp.single a 1)

private theorem gradedBlockMat_sum_apply_aux {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) (k l : ℕ) :
    (∑ i ∈ s, f i) k l = ∑ i ∈ s, f i k l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, GradedBlockMat.add_apply, ih]

private theorem evalSpectral_mul_eq_sum {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (X : GradedBlockMat D ℂ) :
    (evalSpectral Q).mul X = ∑ γ ∈ Q.support, Q.coeff γ • ((spectralPow D γ).mul X) :=
  GradedBlockMat.ext fun k l ↦ by
    let N := k + Q.totalDegree + 1
    rw [gradedBlockMat_sum_apply_aux, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := N)
      (fun m hm ↦ (isBanded_evalSpectral (le_refl Q.totalDegree)).1 k m (by omega))]
    simp_rw [evalSpectral_def, gradedBlockMat_sum_apply_aux, GradedBlockMat.smul_apply,
      Matrix.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hdeg : γ.degree ≤ Q.totalDegree :=
      Finset.le_sup (f := fun s : Fin D →₀ ℕ ↦ s.sum fun _ e ↦ e) hγ
    rw [← Finset.smul_sum, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := N)
      (fun m hm ↦ (isBanded_spectralPow D γ).1 k m (by omega))]

private theorem waveMat₂_transpose_conj_pow {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (γ : Fin D →₀ ℕ) :
    (∀ l k, Summable fun m : ℕ ↦
      (waveMat₂Inv G t₁ t₂).transpose l m *
        ((spectralPow D γ).mul (waveMat₂ G t₁ t₂).transpose) m k) ∧
    (waveMat₂Inv G t₁ t₂).transpose.mul
      ((spectralPow D γ).mul (waveMat₂ G t₁ t₂).transpose) = (laxPow₂ G t₁ t₂ γ).transpose := by
  let B := (tildeS₂ G t₁ t₂).transpose
  have hB_col : ∀ l, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ r α β, ‖B r l α β‖ ≤ C * R ^ r := fun l ↦ by
    obtain ⟨C, R, hC, hR, hb⟩ := tildeS₂_row_expBounded hG ht₁ ht₂ hqd l
    exact ⟨C, R, hC, hR, fun r α β ↦ hb r β α⟩
  have hsum_wt : ∀ r l α β, Summable fun m : ℕ ↦ (vacuumWave t₂ r m * B m l) α β :=
    fun r l ↦ summable_vacuumWave_mul_of_col_bound ht₂ (hB_col l) r
  have hstep : (spectralPow D γ).mul (waveMat₂ G t₁ t₂).transpose =
      (vacuumWave (- -t₂)).mul ((spectralPow D γ).mul B) := by
    rw [neg_neg, waveMat₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
      ← mul_assoc_of_isRowFinite_summable_aux (isBanded_spectralPow D γ).isRowFinite hsum_wt,
      ← vacuumWave_comm_spectralPow, mul_spectralPow_mul_assoc]
  have hinv_tr : (waveMat₂Inv G t₁ t₂).transpose =
      (tildeS₂Inv G t₁ t₂).transpose.mul (vacuumWave (-t₂)) := by
    rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hfull := rowFinite_mul_vacuumWave_mul_inv_full
    (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv G t₁ t₂)).isRowFinite
    ht₂.neg (spectralPow_col_expBounded γ hB_col)
  rw [hstep, hinv_tr]
  refine ⟨hfull.1, hfull.2.trans ?_⟩
  rw [laxPow₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
    GradedBlockMat.transpose_transpose]

/-- Multi-index second Lax wave conjugation `(L₂)^α = W₂(t) (Λ^α)ᵀ W₂(t)⁻¹`. -/
theorem laxPow₂_eq_waveMat₂_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    laxPow₂ G t₁ t₂ α =
      ((waveMat₂ G t₁ t₂).mul (spectralPow D α).transpose).mul (waveMat₂Inv G t₁ t₂) := by
  have htr : (((waveMat₂ G t₁ t₂).mul (spectralPow D α).transpose).mul
      (waveMat₂Inv G t₁ t₂)).transpose = (laxPow₂ G t₁ t₂ α).transpose := by
    simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
    exact (waveMat₂_transpose_conj_pow hG ht₁ ht₂ hqd α).2
  rw [← GradedBlockMat.transpose_transpose
    (((waveMat₂ G t₁ t₂).mul (spectralPow D α).transpose).mul (waveMat₂Inv G t₁ t₂)),
    htr, GradedBlockMat.transpose_transpose]

/-- Polynomial second Lax wave conjugation `Q(L₂) = W₂(t) Q(Λ)ᵀ W₂(t)⁻¹`. -/
theorem evalLax₂_eq_waveMat₂_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (Q : MvPolynomial (Fin D) ℂ) :
    evalLax₂ G t₁ t₂ Q =
      ((waveMat₂ G t₁ t₂).mul (evalSpectral Q).transpose).mul (waveMat₂Inv G t₁ t₂) := by
  have htr : (((waveMat₂ G t₁ t₂).mul (evalSpectral Q).transpose).mul
      (waveMat₂Inv G t₁ t₂)).transpose = (evalLax₂ G t₁ t₂ Q).transpose := by
    simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
    refine GradedBlockMat.ext fun l k ↦ ?_
    have hpow := fun γ : Fin D →₀ ℕ ↦ waveMat₂_transpose_conj_pow hG ht₁ ht₂ hqd γ
    rw [evalSpectral_mul_eq_sum, GradedBlockMat.mul_def]
    simp_rw [gradedBlockMat_sum_apply_aux, GradedBlockMat.smul_apply, Matrix.mul_sum,
      Matrix.mul_smul]
    rw [Summable.tsum_finsetSum fun γ _ ↦ ((hpow γ).1 l k).const_smul (Q.coeff γ)]
    have hlhs : (∑ γ ∈ Q.support, ∑' m : ℕ, Q.coeff γ •
        ((waveMat₂Inv G t₁ t₂).transpose l m *
          ((spectralPow D γ).mul (waveMat₂ G t₁ t₂).transpose) m k)) =
        ∑ γ ∈ Q.support, Q.coeff γ • (laxPow₂ G t₁ t₂ γ).transpose l k :=
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [tsum_const_smul'', ← GradedBlockMat.mul_def, (hpow γ).2]
    rw [hlhs, evalLax₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose]
    have hrf := (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv G t₁ t₂)).isRowFinite
    obtain ⟨N, hN⟩ := hrf l
    rw [evalSpectral_mul_eq_sum, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hN]
    simp_rw [gradedBlockMat_sum_apply_aux, GradedBlockMat.smul_apply, Matrix.mul_sum,
      Matrix.mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.smul_sum, ← GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hN,
      laxPow₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose]
  rw [← GradedBlockMat.transpose_transpose
    (((waveMat₂ G t₁ t₂).mul (evalSpectral Q).transpose).mul (waveMat₂Inv G t₁ t₂)),
    htr, GradedBlockMat.transpose_transpose]

/-- Coordinate second Lax wave conjugation `L_{2,a}(t) = W₂(t) (Λ_a)ᵀ W₂(t)⁻¹`. -/
theorem laxMat₂_eq_waveMat₂_conj {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a : Fin D) :
    laxMat₂ G t₁ t₂ a =
      ((waveMat₂ G t₁ t₂).mul (spectralMat D a).transpose).mul (waveMat₂Inv G t₁ t₂) :=
  laxPow₂_eq_waveMat₂_conj hG ht₁ ht₂ hqd (Finsupp.single a 1)

/-- Multiplicativity `(L₁)^α (L₁)^β = (L₁)^{α + β}` of multi-index first Lax powers. -/
theorem laxPow₁_mul {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (α β : Fin D →₀ ℕ) :
    (laxPow₁ G t₁ t₂ α).mul (laxPow₁ G t₁ t₂ β) = laxPow₁ G t₁ t₂ (α + β) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hA := isBanded_spectralPow D α; have hB := isBanded_spectralPow D β
  rw [laxPow₁_def, laxPow₁_def, laxPow₁_def,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite.mul hA.isRowFinite, hS₁i.1.isRowFinite⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite.mul hB.isRowFinite⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.one_mul,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, hA.isRowFinite⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hA.isRowFinite, hB.isRowFinite⟩), spectralPow_mul,
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite,
      (isBanded_spectralPow D (α + β)).isRowFinite⟩)]

/-- Commutativity `[(L₁)^α, (L₁)^β] = 0` of multi-index first Lax powers. -/
theorem commutator_laxPow₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α β : Fin D →₀ ℕ) :
    GradedBlockMat.commutator (laxPow₁ G t₁ t₂ α) (laxPow₁ G t₁ t₂ β) = 0 := by
  rw [GradedBlockMat.commutator_def, laxPow₁_mul, laxPow₁_mul, add_comm α β, sub_self]

/-- Commutativity `[L_{1,a}(t), L_{1,b}(t)] = 0` of coordinate first Lax matrices. -/
theorem commutator_laxMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    GradedBlockMat.commutator (laxMat₁ G t₁ t₂ a) (laxMat₁ G t₁ t₂ b) = 0 :=
  commutator_laxPow₁ G t₁ t₂ (Finsupp.single a 1) (Finsupp.single b 1)

/-- Multiplicativity `(L₂)^α (L₂)^β = (L₂)^{α + β}` of multi-index second Lax powers. -/
theorem laxPow₂_mul {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    (laxPow₂ G t₁ t₂ α).mul (laxPow₂ G t₁ t₂ β) = laxPow₂ G t₁ t₂ (α + β) := by
  have htr : ((laxPow₂ G t₁ t₂ α).mul (laxPow₂ G t₁ t₂ β)).transpose =
      (laxPow₂ G t₁ t₂ (α + β)).transpose := by
    have hL := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂ G t₁ t₂)
    have hLi := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv G t₁ t₂)
    have hA := isBanded_spectralPow D α; have hB := isBanded_spectralPow D β
    have hid : (tildeS₂ G t₁ t₂).transpose.mul (tildeS₂Inv G t₁ t₂).transpose = 1 := by
      rw [← GradedBlockMat.transpose_mul, tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.transpose_one]
    simp only [laxPow₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
    rw [GradedBlockMat.mul_assoc (Or.inl ⟨hLi.isRowFinite, hB.isRowFinite.mul hL.isRowFinite⟩),
      GradedBlockMat.mul_assoc (Or.inl ⟨hB.isRowFinite, hL.isRowFinite⟩),
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hL.isRowFinite, hLi.isRowFinite⟩), hid,
      GradedBlockMat.one_mul, ← GradedBlockMat.mul_assoc (Or.inl ⟨hB.isRowFinite, hA.isRowFinite⟩),
      spectralPow_mul, add_comm β α]
  rw [← GradedBlockMat.transpose_transpose ((laxPow₂ G t₁ t₂ α).mul (laxPow₂ G t₁ t₂ β)),
    htr, GradedBlockMat.transpose_transpose]

/-- Commutativity `[(L₂)^α, (L₂)^β] = 0` of multi-index second Lax powers. -/
theorem commutator_laxPow₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    GradedBlockMat.commutator (laxPow₂ G t₁ t₂ α) (laxPow₂ G t₁ t₂ β) = 0 := by
  rw [GradedBlockMat.commutator_def, laxPow₂_mul hqd, laxPow₂_mul hqd, add_comm α β, sub_self]

/-- Commutativity `[L_{2,a}(t), L_{2,b}(t)] = 0` of coordinate second Lax matrices. -/
theorem commutator_laxMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) :
    GradedBlockMat.commutator (laxMat₂ G t₁ t₂ a) (laxMat₂ G t₁ t₂ b) = 0 :=
  commutator_laxPow₂ hqd (Finsupp.single a 1) (Finsupp.single b 1)

/-- Upper Hessenberg-type block vanishing `((L₁)^α)_{[k],[l]} = 0` for `k + α.degree < l`. -/
theorem laxPow₁_eq_zero_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) {k l : ℕ} (hkl : k + α.degree < l) : laxPow₁ G t₁ t₂ α k l = 0 := by
  have h := (isBanded_zsMat₁ G t₁ t₂ α).1 k l hkl
  rwa [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left (by omega)] at h

/-- Block Hessenberg vanishing `L_{1,a}(t)_{[k],[l]} = 0` for `k + 1 < l`. -/
theorem laxMat₁_eq_zero_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a : Fin D) {k l : ℕ} (hkl : k + 1 < l) : laxMat₁ G t₁ t₂ a k l = 0 :=
  laxPow₁_eq_zero_of_lt G t₁ t₂ (Finsupp.single a 1) (by simpa using hkl)

/-- Every multi-index first Lax power `(L₁)^α` is block row-finite. -/
theorem isRowFinite_laxPow₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : (laxPow₁ G t₁ t₂ α).IsRowFinite :=
  fun k ↦ ⟨k + α.degree + 1, fun _ hl ↦ laxPow₁_eq_zero_of_lt G t₁ t₂ α (by omega)⟩

/-- Every coordinate first Lax matrix `L_{1,a}(t)` is block row-finite. -/
theorem isRowFinite_laxMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    (laxMat₁ G t₁ t₂ a).IsRowFinite :=
  isRowFinite_laxPow₁ G t₁ t₂ (Finsupp.single a 1)

/-- Every polynomial first Lax evaluation `Q(L₁)` is block row-finite. -/
theorem isRowFinite_evalLax₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) : (evalLax₁ G t₁ t₂ Q).IsRowFinite :=
  ((isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite.mul (isRowFinite_evalSpectral Q)).mul
    (GradedBlockMat.isLowerUnitriangular_unitriInv _).1.isRowFinite

/-- Lower Hessenberg-type block vanishing `((L₂)^α)_{[k],[l]} = 0` for `l + α.degree < k`. -/
theorem laxPow₂_eq_zero_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) {k l : ℕ} (hlk : l + α.degree < k) : laxPow₂ G t₁ t₂ α k l = 0 := by
  have h := (isBanded_zsMat₂ G t₁ t₂ α).2 k l hlk
  rwa [zsMat₂_def, GradedBlockMat.strictLowerPart_apply, ite_eq_left (by omega)] at h

/-- Block Hessenberg vanishing `L_{2,a}(t)_{[k],[l]} = 0` for `l + 1 < k`. -/
theorem laxMat₂_eq_zero_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a : Fin D) {k l : ℕ} (hlk : l + 1 < k) : laxMat₂ G t₁ t₂ a k l = 0 :=
  laxPow₂_eq_zero_of_lt G t₁ t₂ (Finsupp.single a 1) (by simpa using hlk)

/-- Every multi-index second Lax power `(L₂)^α` is block column-finite. -/
theorem isColFinite_laxPow₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : (laxPow₂ G t₁ t₂ α).IsColFinite :=
  fun l ↦ ⟨l + α.degree + 1, fun _ hk ↦ laxPow₂_eq_zero_of_lt G t₁ t₂ α (by omega)⟩

/-- Every coordinate second Lax matrix `L_{2,a}(t)` is block column-finite. -/
theorem isColFinite_laxMat₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    (laxMat₂ G t₁ t₂ a).IsColFinite :=
  isColFinite_laxPow₂ G t₁ t₂ (Finsupp.single a 1)

/-- Every polynomial second Lax evaluation `Q(L₂)` is block column-finite. -/
theorem isColFinite_evalLax₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) : (evalLax₂ G t₁ t₂ Q).IsColFinite :=
  ((isUpperTriangular_tildeS₂ G t₁ t₂).isColFinite.mul
    (GradedBlockMat.isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q))).mul
    (isUpperTriangular_tildeS₂Inv G t₁ t₂).isColFinite

/-- Spectral eigenvalue equation `(L₁)^α Ψ₁(t, z) = z^α Ψ₁(t, z)` for first Lax powers. -/
theorem laxPow₁_tsumVec_baker₁ {D : ℕ} (G : GradedBlockMat D ℂ) {t₁ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (t₂ : TimeSeq D) (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    (laxPow₁ G t₁ t₂ α).tsumVec (baker₁ G t₁ t₂ z) =
      MvPolynomial.eval z (MvPolynomial.monomial α 1) • baker₁ G t₁ t₂ z := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hsp := isBanded_spectralPow D α
  have hev := evalSpectral_mulVec_monomialEvalVec (MvPolynomial.monomial α (1 : ℂ)) z
  rw [evalSpectral_monomial, one_smul] at hev
  rw [GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite (isRowFinite_laxPow₁ G t₁ t₂ α),
    baker₁_eq_exp_smul_todaEval₁ G ht₁ t₂ z,
    GradedBlockMat.mulVec_smul_of_isRowFinite (isRowFinite_laxPow₁ G t₁ t₂ α),
    todaEval₁_def, todaPoly₁_def, evalPolyVec_mulVec_of_isRowFinite hS₁.1.isRowFinite,
    evalPolyVec_monomialPolyVec, laxPow₁_def,
    ← GradedBlockMat.mulVec_mulVec ((hS₁.1.isRowFinite.mul hsp.isRowFinite).mul hS₁i.1.isRowFinite)
      hS₁.1.isRowFinite,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite.mul hsp.isRowFinite, hS₁i.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.mul_one,
    GradedBlockMat.mulVec_mulVec hS₁.1.isRowFinite hsp.isRowFinite, hev,
    GradedBlockMat.mulVec_smul_of_isRowFinite hS₁.1.isRowFinite, smul_comm]

/-- Spectral eigenvalue equation `L_{1,a}(t) Ψ₁(t, z) = z_a Ψ₁(t, z)` for `Ψ₁`. -/
theorem laxMat₁_tsumVec_baker₁ {D : ℕ} (G : GradedBlockMat D ℂ) {t₁ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (t₂ : TimeSeq D) (a : Fin D) (z : Fin D → ℂ) :
    (laxMat₁ G t₁ t₂ a).tsumVec (baker₁ G t₁ t₂ z) = z a • baker₁ G t₁ t₂ z := by
  simpa [laxMat₁_def, laxPow₁_def, spectralMat_def, MvPolynomial.eval_monomial] using
    laxPow₁_tsumVec_baker₁ G ht₁ t₂ (Finsupp.single a 1) z

/-- Spectral eigenvalue equation `((L₂)^α)ᵀ Ψ₂*(t, z) = z^α Ψ₂*(t, z)` for second adjoint Baker. -/
theorem laxPow₂_transpose_tsumVec_adjBaker₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (ht₂ : IsEntireTime t₂) (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    (laxPow₂ G t₁ t₂ α).transpose.tsumVec (adjBaker₂ G t₁ t₂ z) =
      MvPolynomial.eval z (MvPolynomial.monomial α 1) • adjBaker₂ G t₁ t₂ z := by
  have hrf_L₂T := GradedBlockMat.isRowFinite_transpose_iff.mpr (isColFinite_laxPow₂ G t₁ t₂ α)
  have hrf_U₂T := GradedBlockMat.isRowFinite_transpose_iff.mpr
    (isUpperTriangular_tildeS₂ G t₁ t₂).isColFinite
  have hrf_U₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr
    (isUpperTriangular_tildeS₂Inv G t₁ t₂).isColFinite
  have hsp := (isBanded_spectralPow D α).isRowFinite
  have hev := evalSpectral_mulVec_monomialEvalVec (MvPolynomial.monomial α (1 : ℂ)) z
  rw [evalSpectral_monomial, one_smul] at hev
  have hU₂iT_vec : (todaH G t₁ t₂).blockDiagInv.transpose.mulVec (todaEval₂ G t₁ t₂ z) =
      (tildeS₂Inv G t₁ t₂).transpose.mulVec (monomialEvalVec z) := by
    rw [todaEval₂_def, todaPoly₂_def,
      evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite,
      evalPolyVec_monomialPolyVec, ← GradedBlockMat.mulVec_mulVec
        (GradedBlockMat.isBlockDiag_transpose_iff.mpr
          (GradedBlockMat.isBlockDiag_blockDiagInv _)).isLowerTriangular.isRowFinite
        (isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite,
      tildeS₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hid : (tildeS₂ G t₁ t₂).transpose.mul (tildeS₂Inv G t₁ t₂).transpose = 1 := by
    rw [← GradedBlockMat.transpose_mul, tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.transpose_one]
  rw [GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hrf_L₂T,
    adjBaker₂_eq_exp_smul_todaEval₂ G t₁ ht₂ z, hU₂iT_vec,
    GradedBlockMat.mulVec_smul_of_isRowFinite hrf_L₂T,
    ← GradedBlockMat.mulVec_mulVec hrf_L₂T hrf_U₂iT,
    laxPow₂_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
    GradedBlockMat.transpose_transpose,
    GradedBlockMat.mul_assoc (Or.inl ⟨hrf_U₂iT, hsp.mul hrf_U₂T⟩),
    GradedBlockMat.mul_assoc (Or.inl ⟨hsp, hrf_U₂T⟩), hid, GradedBlockMat.mul_one,
    GradedBlockMat.mulVec_mulVec hrf_U₂iT hsp, hev,
    GradedBlockMat.mulVec_smul_of_isRowFinite hrf_U₂iT, smul_comm]

/-- Spectral eigenvalue equation `(L_{2,a}(t))ᵀ Ψ₂*(t, z) = z_a Ψ₂*(t, z)` for `Ψ₂*`. -/
theorem laxMat₂_transpose_tsumVec_adjBaker₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (ht₂ : IsEntireTime t₂) (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (a : Fin D) (z : Fin D → ℂ) :
    (laxMat₂ G t₁ t₂ a).transpose.tsumVec (adjBaker₂ G t₁ t₂ z) = z a • adjBaker₂ G t₁ t₂ z := by
  simpa [laxMat₂_def, laxPow₂_def, spectralMat_def, MvPolynomial.eval_monomial] using
    laxPow₂_transpose_tsumVec_adjBaker₂ ht₂ hqd (Finsupp.single a 1) z

private theorem summable_and_tsum_pi_pow {d : ℕ} {r : Fin d → ℂ} (hr : ∀ i : Fin d, ‖r i‖ < 1) :
    (Summable fun f : Fin d → ℕ ↦ ∏ i : Fin d, ‖r i‖ ^ f i) ∧
    (∑' f : Fin d → ℕ, ∏ i : Fin d, r i ^ f i) = ∏ i : Fin d, (1 - r i)⁻¹ := by
  induction d with
  | zero =>
    have _ : Unique (Fin 0 → ℕ) := inferInstance
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]; simp
  | succ d ih =>
    let eqv : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ @Fin.cons d (fun _ ↦ ℕ) p.1 p.2
        invFun := fun f ↦ (f 0, @Fin.tail d (fun _ ↦ ℕ) f)
        left_inv := fun ⟨a, g⟩ ↦ by
          change (@Fin.cons d (fun _ ↦ ℕ) a g 0,
            @Fin.tail d (fun _ ↦ ℕ) (@Fin.cons d (fun _ ↦ ℕ) a g)) = (a, g)
          rw [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun f ↦ Fin.cons_self_tail f }
    obtain ⟨ih_sum, ih_eq⟩ := ih (r := fun j : Fin d ↦ r j.succ) (fun j ↦ hr j.succ)
    have h0_norm : Summable fun n : ℕ ↦ ‖r 0‖ ^ n :=
      summable_geometric_of_lt_one (norm_nonneg _) (hr 0)
    have hprod_norm : Summable fun p : ℕ × (Fin d → ℕ) ↦
        ‖r 0‖ ^ p.1 * ∏ j : Fin d, ‖r j.succ‖ ^ p.2 j :=
      Summable.mul_of_nonneg h0_norm ih_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hnorm_eqv : Summable fun f : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), ‖r i‖ ^ f i :=
      (eqv.symm.summable_iff.mpr hprod_norm).congr fun f ↦ by
        simp [eqv, Fin.prod_univ_succ, Fin.tail]
    refine ⟨hnorm_eqv, ?_⟩
    rw [← eqv.tsum_eq]
    simp_rw [show ∀ p : ℕ × (Fin d → ℕ), (∏ i : Fin (d + 1), r i ^ eqv p i) =
        r 0 ^ p.1 * ∏ j : Fin d, r j.succ ^ p.2 j from fun p ↦ by simp [eqv, Fin.prod_univ_succ]]
    calc ∑' p : ℕ × (Fin d → ℕ), r 0 ^ p.1 * ∏ j : Fin d, r j.succ ^ p.2 j
        = (∑' n : ℕ, r 0 ^ n) * (∑' g : Fin d → ℕ, ∏ j : Fin d, r j.succ ^ g j) :=
          (tsum_mul_tsum_of_summable_norm (h0_norm.congr fun n ↦ (norm_pow (r 0) n).symm)
            (ih_sum.congr fun g ↦ by
              rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦
                (norm_pow (r j.succ) (g j)).symm)).symm
      _ = (1 - r 0)⁻¹ * ∏ j : Fin d, (1 - r j.succ)⁻¹ := by
          rw [(hasSum_geometric_of_norm_lt_one (hr 0)).tsum_eq, ih_eq]
      _ = ∏ i : Fin (d + 1), (1 - r i)⁻¹ := (Fin.prod_univ_succ fun i ↦ (1 - r i)⁻¹).symm

/-- Absolute grade-summability and Cauchy kernel expansion
`∑'_{k = 0}^∞ ∑_{α ∈ [k]} χ(x)_{[k],α} χ*(z)_{[k],α} = C(z, x)` for `∀ i, ‖x i‖ < ‖z i‖`. -/
theorem tsum_monomialEval_mul_star {D : ℕ} {x z : Fin D → ℂ} (hz : ∀ i : Fin D, ‖x i‖ < ‖z i‖) :
    (Summable fun k : ℕ ↦ ∑ α : GradeIdx D k, ‖monomialEvalVec x k α * monomialStarVec z k α‖) ∧
    (∑' k : ℕ, ∑ α : GradeIdx D k, monomialEvalVec x k α * monomialStarVec z k α) =
      cauchyKernel z x := by
  have hz_ne : ∀ i : Fin D, z i ≠ 0 := fun i h0 ↦ by
    have := hz i; rw [h0, norm_zero] at this; exact absurd this (not_lt_of_ge (norm_nonneg _))
  let r : Fin D → ℂ := fun i ↦ x i * (z i)⁻¹
  have hr : ∀ i : Fin D, ‖r i‖ < 1 := fun i ↦ by
    dsimp only [r]; rw [norm_mul, norm_inv]
    exact (mul_lt_mul_of_pos_right (hz i) (inv_pos.mpr (norm_pos_iff.mpr (hz_ne i)))).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz_ne i)))
  obtain ⟨hpi_norm, hpi_eq⟩ := summable_and_tsum_pi_pow hr
  let sigEquiv : (Σ k : ℕ, GradeIdx D k) ≃ (Fin D → ℕ) :=
    ({ toFun := fun p ↦ p.2.val
       invFun := fun γ ↦ ⟨γ.degree, ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩⟩
       left_inv := fun ⟨k, ⟨γ, hγ⟩⟩ ↦ by
         have hk : γ.degree = k := (Finsupp.degree_eq_sum γ).trans hγ; subst hk; rfl
       right_inv := fun _ ↦ rfl } : (Σ k : ℕ, GradeIdx D k) ≃ (Fin D →₀ ℕ)).trans
      Finsupp.equivFunOnFinite
  let cz : ℂ := ∏ i : Fin D, (z i)⁻¹
  have hterm : ∀ p : Σ k : ℕ, GradeIdx D k,
      monomialEvalVec x p.1 p.2 * monomialStarVec z p.1 p.2 =
        cz * ∏ i : Fin D, r i ^ sigEquiv p i := fun ⟨k, α⟩ ↦ by
    rw [monomialStarVec_apply, ← monomialEvalVec_apply, monomialEvalVec_eq_prod,
      monomialEvalVec_eq_prod, ← mul_assoc, mul_comm (∏ i : Fin D, x i ^ α.val i), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (x i) (z i)⁻¹ (α.val i)).symm
  have hsig_norm : Summable fun p : Σ k : ℕ, GradeIdx D k ↦
      ‖monomialEvalVec x p.1 p.2 * monomialStarVec z p.1 p.2‖ := by
    refine (sigEquiv.summable_iff.mpr (hpi_norm.mul_left ‖cz‖)).congr fun p ↦ ?_
    rw [Function.comp_apply, hterm p, norm_mul]; congr 1; rw [norm_prod]
    exact (Finset.prod_congr rfl fun i _ ↦ norm_pow (r i) (sigEquiv p i)).symm
  have hpart := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hsig_norm
  refine ⟨hpart.2.congr fun _ ↦ tsum_fintype _, ?_⟩
  rw [show (fun k : ℕ ↦ ∑ α : GradeIdx D k, monomialEvalVec x k α * monomialStarVec z k α) =
      fun k : ℕ ↦ ∑' α : GradeIdx D k, monomialEvalVec x k α * monomialStarVec z k α from
      funext fun _ ↦ (tsum_fintype _).symm,
    ← (Summable.of_norm hsig_norm).tsum_sigma' fun _ ↦ Summable.of_finite,
    tsum_congr hterm, tsum_mul_left,
    sigEquiv.tsum_eq (fun f : Fin D → ℕ ↦ ∏ i : Fin D, r i ^ f i), hpi_eq, cauchyKernel_def,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_inv]; congr 1
  dsimp only [r]; rw [mul_sub, mul_one, mul_comm (z i), mul_assoc, inv_mul_cancel₀ (hz_ne i),
    mul_one]

end Papers.arxiv_1511_09129
