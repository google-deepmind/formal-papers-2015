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

public import Papers.arxiv_1511_09129.TodaFlowSmoothness

/-!
# Gauss–Borel Flow Smoothness and Sato–Wilson Evolution Equations

This module establishes genuine complex `C^∞` differentiability of all Gauss–Borel factors
(`S₁(t)`, `S₁(t)⁻¹`, `H(t)`, `H(t)⁻¹`, `S₂(t)`, `S̃₂(t)`, `S̃₂(t)⁻¹`) along arbitrary finite-tuple
time shifts and proves the Sato–Wilson evolution equations (Proposition 4.4,
`\label{pro:evolution S}`) from Subsection 4.2 of Gerardo Ariznabarreta and Manuel Mañas, *Linear
spectral transformations for multivariate orthogonal polynomials and multispectral Toda hierarchies*
(`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `IsQuasiDefiniteUpTo`: finite-order principal minor regularity `∀ r < N, det(A^{[r]}) ≠ 0`.
* `contDiffAt_stepGram_todaS₁`, `contDiffAt_stepGram_todaS₂`, `contDiffAt_stepGram_todaH`,
  `contDiffAt_stepGram_todaH_inv`, `contDiffAt_stepGram_unitriInv_todaS₁`,
  `contDiffAt_stepGram_tildeS₂`, `contDiffAt_stepGram_tildeS₂Inv`: `C^∞` smoothness of Gauss–Borel
  factors along finite-tuple time shifts.
* `sato_wilson`: Sato–Wilson evolution equations for `S₁(t)` and `S̃₂(t)` (Proposition 4.4,
  `\label{pro:evolution S}`).

## Source correspondence

* `main.tex`, Subsection 4.2 (`\label{pro:evolution S}`, lines
  1998–2023).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

private theorem gaussBorelS₂_eq' {D : ℕ} (G : GradedBlockMat D ℂ) :
    gaussBorelS₂ G = gaussBorelS₁ G.transpose := rfl

private theorem contDiff_finset_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset α} {g : α → E → ℂ} {n : WithTop ℕ∞}
    (hg : ∀ i ∈ s, ContDiff ℂ n (g i)) :
    ContDiff ℂ n (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℂ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem contDiff_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {f : E → Matrix ι ι ℂ} {n : WithTop ℕ∞}
    (hf : ∀ i j, ContDiff ℂ n (fun x ↦ f x i j)) :
    ContDiff ℂ n (fun x ↦ (f x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ ↦
    (contDiff_const (c := (σ.sign : ℂ))).smul
      (contDiff_finset_prod fun i _ ↦ hf (σ i) i)

private theorem contDiffAt_finset_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset α} {g : α → E → ℂ} {x₀ : E} {n : WithTop ℕ∞}
    (hg : ∀ i ∈ s, ContDiffAt ℂ n (g i) x₀) :
    ContDiffAt ℂ n (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℂ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem contDiffAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {f : E → Matrix ι ι ℂ} {x₀ : E} {n : WithTop ℕ∞}
    (hf : ∀ i j, ContDiffAt ℂ n (fun x ↦ f x i j) x₀) :
    ContDiffAt ℂ n (fun x ↦ (f x).det) x₀ := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦
    (contDiffAt_const (c := (σ.sign : ℂ))).smul
      (contDiffAt_finset_prod fun i _ ↦ hf (σ i) i)

private theorem contDiffAt_matrix_inv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {f : E → Matrix ι ι ℂ} {x₀ : E} {n : WithTop ℕ∞}
    (hf : ∀ i j, ContDiffAt ℂ n (fun x ↦ f x i j) x₀) (hdet : (f x₀).det ≠ 0) (i j : ι) :
    ContDiffAt ℂ n (fun x ↦ (f x)⁻¹ i j) x₀ := by
  rw [show (fun x ↦ (f x)⁻¹ i j) = fun x ↦ ((f x).det)⁻¹ * (f x).adjugate i j from
    funext fun x ↦ by rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  refine ((contDiffAt_matrix_det hf).inv hdet).mul ?_
  simp_rw [Matrix.adjugate_apply]
  refine contDiffAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, contDiffAt_const]
  · simp [Matrix.updateRow_ne hr, hf r c]

private theorem gaussBorelS₁_apply_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) {k l : ℕ} (hlk : l < k)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    gaussBorelS₁ G k l α β = (-G.rowBlock k k * (G.trunc k)⁻¹) α ⟨⟨l, hlk⟩, β⟩ :=
  (GradedBlockMat.rowBlock_apply (gaussBorelS₁ G) k k α ⟨⟨l, hlk⟩, β⟩).symm.trans
    (congrArg (fun M : Matrix (GradeIdx D k) (TruncIdx D k) ℂ ↦ M α ⟨⟨l, hlk⟩, β⟩)
      (gaussBorelS₁_rowBlock G k))

private theorem gaussBorelS₁_apply_sum_of_lt {D : ℕ} (G : GradedBlockMat D ℂ) {k l : ℕ}
    (hlk : l < k) (α : GradeIdx D k) (β : GradeIdx D l) :
    gaussBorelS₁ G k l α β =
      -∑ r : TruncIdx D k, G k r.grade.1 α r.idx * (G.trunc k)⁻¹ r ⟨⟨l, hlk⟩, β⟩ := by
  refine (gaussBorelS₁_apply_of_lt G hlk α β).trans
    ((Matrix.mul_apply (M := -G.rowBlock k k) (N := (G.trunc k)⁻¹)
      (i := α) (k := ⟨⟨l, hlk⟩, β⟩)).trans ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Matrix.neg_apply, GradedBlockMat.rowBlock_apply, neg_mul]

/-- Finite-order principal minor regularity `∀ r < N, det(A^{[r]}) ≠ 0`. -/
def IsQuasiDefiniteUpTo {D : ℕ} (A : GradedBlockMat D ℂ) (N : ℕ) : Prop :=
  ∀ r < N, (A.trunc r).det ≠ 0

@[simp, grind =] theorem isQuasiDefiniteUpTo_iff {D : ℕ} (A : GradedBlockMat D ℂ) (N : ℕ) :
    IsQuasiDefiniteUpTo A N ↔ ∀ r < N, (A.trunc r).det ≠ 0 := by rfl

private def padMat {D : ℕ} (A : GradedBlockMat D ℂ) (N : ℕ) : GradedBlockMat D ℂ :=
  fun k l ↦ if k < N ∧ l < N then A k l else (1 : GradedBlockMat D ℂ) k l

private theorem isQuasiDefiniteMat_padMat {D : ℕ} {A : GradedBlockMat D ℂ} {N : ℕ}
    (hA : ∀ m ∈ Finset.range (N + 1), (A.trunc m).det ≠ 0) :
    IsQuasiDefiniteMat (padMat A N) := by
  have htr : ∀ m ≤ N, (padMat A N).trunc m = A.trunc m := fun m hm ↦
    Matrix.ext fun i j ↦ by
      rw [GradedBlockMat.trunc_apply, GradedBlockMat.trunc_apply]
      have hi := i.grade.2; have hj := j.grade.2
      dsimp only [padMat]; rw [ite_eq_left ⟨by omega, by omega⟩]
  have hstep : ∀ m ≥ N, ((padMat A N).trunc (m + 1)).det = ((padMat A N).trunc m).det :=
    fun m hm ↦ by
      have hcol : (padMat A N).colBlock m m = 0 := Matrix.ext fun i β ↦ by
        rw [GradedBlockMat.colBlock_apply, Matrix.zero_apply]
        have hi := i.grade.2
        dsimp only [padMat]
        rw [ite_eq_right (by omega), GradedBlockMat.one_apply_of_ne (by omega), Matrix.zero_apply]
      have hrow : (padMat A N).rowBlock m m = 0 := Matrix.ext fun α j ↦ by
        rw [GradedBlockMat.rowBlock_apply, Matrix.zero_apply]
        have hj := j.grade.2
        dsimp only [padMat]
        rw [ite_eq_right (by omega), GradedBlockMat.one_apply_of_ne (by omega), Matrix.zero_apply]
      have hdiag : padMat A N m m = 1 := by
        dsimp only [padMat]; rw [ite_eq_right (by omega), GradedBlockMat.one_apply_diag]
      have hdet :=
        Matrix.det_reindex_self (TruncIdx.splitSuccEquiv D m) ((padMat A N).trunc (m + 1))
      rw [GradedBlockMat.reindex_trunc_succ, hcol, hrow, hdiag,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet
      exact hdet.symm
  intro m; by_cases hm : m ≤ N
  · rw [htr m hm]; exact hA m (Finset.mem_range.mpr (by omega))
  · induction m with
    | zero => omega
    | succ m ih =>
      rw [hstep m (by omega)]
      by_cases hm' : m ≤ N
      · rw [htr m hm']; exact hA m (Finset.mem_range.mpr (by omega))
      · exact ih (by omega)

private theorem gaussBorel_padMat_left {D : ℕ} (A : GradedBlockMat D ℂ) (N : ℕ) :
    (∀ r c, r < N → c < N → gaussBorelS₁ (padMat A N) r c = gaussBorelS₁ A r c) ∧
    (∀ (d r c : ℕ), r - c ≤ d → r < N → c < N →
      (gaussBorelS₁ (padMat A N)).unitriInv r c = (gaussBorelS₁ A).unitriInv r c) ∧
    (∀ r < N, gaussBorelH (padMat A N) r r = gaussBorelH A r r) := by
  let P := padMat A N
  have htr : ∀ m ≤ N, P.trunc m = A.trunc m := fun m hm ↦
    Matrix.ext fun i j ↦ by
      rw [GradedBlockMat.trunc_apply, GradedBlockMat.trunc_apply]
      have hi := i.grade.2; have hj := j.grade.2
      dsimp only [P, padMat]; rw [ite_eq_left ⟨by omega, by omega⟩]
  have hrow : ∀ r < N, P.rowBlock r r = A.rowBlock r r := fun r hr ↦
    Matrix.ext fun α j ↦ by
      rw [GradedBlockMat.rowBlock_apply, GradedBlockMat.rowBlock_apply]
      have hj := j.grade.2
      dsimp only [P, padMat]; rw [ite_eq_left ⟨hr, by omega⟩]
  have hS₁ : ∀ r c, r < N → c < N → gaussBorelS₁ P r c = gaussBorelS₁ A r c := fun r c hr hc ↦ by
    by_cases hcr : c < r
    · refine Matrix.ext fun α β ↦ ?_
      rw [gaussBorelS₁_apply_of_lt _ hcr, gaussBorelS₁_apply_of_lt _ hcr,
        htr r (by omega), hrow r hr]
    · by_cases hrc : r = c
      · subst hrc
        rw [(isLowerUnitriangular_gaussBorelS₁ P).2 r, (isLowerUnitriangular_gaussBorelS₁ A).2 r]
      · rw [(isLowerUnitriangular_gaussBorelS₁ P).1 r c (by omega),
          (isLowerUnitriangular_gaussBorelS₁ A).1 r c (by omega)]
  have hS₁i : ∀ (d r c : ℕ), r - c ≤ d → r < N → c < N →
      (gaussBorelS₁ P).unitriInv r c = (gaussBorelS₁ A).unitriInv r c := by
    intro d; induction d with
    | zero =>
      intro r c hd hr hc
      by_cases hrc : r < c
      · rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 r c hrc,
          (GradedBlockMat.isLowerUnitriangular_unitriInv _).1 r c hrc]
      · have heq : r = c := by omega
        subst heq; rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).2 r,
          (GradedBlockMat.isLowerUnitriangular_unitriInv _).2 r]
    | succ d ih =>
      intro r c hd hr hc
      by_cases hle : r - c ≤ d
      · exact ih r c hle hr hc
      · have h1 := congrArg (fun M : GradedBlockMat D ℂ ↦ M r c)
          (GradedBlockMat.mul_unitriInv (isLowerUnitriangular_gaussBorelS₁ P))
        have h2 := congrArg (fun M : GradedBlockMat D ℂ ↦ M r c)
          (GradedBlockMat.mul_unitriInv (isLowerUnitriangular_gaussBorelS₁ A))
        rw [GradedBlockMat.one_apply_of_ne (by omega),
          GradedBlockMat.mul_apply_of_isLowerTriangular_left
            (isLowerUnitriangular_gaussBorelS₁ _).1,
          Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
          (isLowerUnitriangular_gaussBorelS₁ _).2 r, Matrix.one_mul] at h1 h2
        have hsum_eq : ∑ x ∈ Finset.range r,
            gaussBorelS₁ P r x * (gaussBorelS₁ P).unitriInv x c =
            ∑ x ∈ Finset.range r, gaussBorelS₁ A r x * (gaussBorelS₁ A).unitriInv x c := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxr := Finset.mem_range.mp hx
          rw [hS₁ r x hr (by omega)]
          by_cases hcx : c ≤ x
          · rw [ih x c (by omega) (by omega) hc]
          · rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 x c (by omega),
              (GradedBlockMat.isLowerUnitriangular_unitriInv _).1 x c (by omega)]
        rw [hsum_eq] at h1; exact add_right_cancel (h1.trans h2.symm)
  have hH : ∀ r < N, gaussBorelH P r r = gaussBorelH A r r := fun r hr ↦ by
    rw [gaussBorelH_diag, gaussBorelH_diag, quasiDetLast_def, quasiDetLast_def,
      htr r (by omega), hrow r hr]
    have hc : P.colBlock r r = A.colBlock r r := Matrix.ext fun i α ↦ by
      rw [GradedBlockMat.colBlock_apply, GradedBlockMat.colBlock_apply]
      have hi := i.grade.2
      dsimp only [P, padMat]; rw [ite_eq_left ⟨by omega, hr⟩]
    have hd : P r r = A r r := by dsimp only [P, padMat]; rw [ite_eq_left ⟨hr, hr⟩]
    rw [hc, hd]
  exact ⟨hS₁, hS₁i, hH⟩

private theorem gaussBorel_padMat_eq {D : ℕ} (A : GradedBlockMat D ℂ) (N : ℕ) :
    (∀ r c, r < N → c < N → gaussBorelS₁ (padMat A N) r c = gaussBorelS₁ A r c) ∧
    (∀ r < N, gaussBorelH (padMat A N) r r = gaussBorelH A r r) ∧
    (∀ (d r c : ℕ), r - c ≤ d → r < N → c < N →
      (gaussBorelS₂ (padMat A N)).unitriInv r c = (gaussBorelS₂ A).unitriInv r c) := by
  have htr_pad : (padMat A N).transpose = padMat A.transpose N := GradedBlockMat.ext fun r c ↦ by
    rw [GradedBlockMat.transpose_apply]
    by_cases h : r < N ∧ c < N
    · dsimp only [padMat]; rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]; rfl
    · have h' : ¬(c < N ∧ r < N) := by omega
      have h1 : padMat A N c r = (1 : GradedBlockMat D ℂ) c r := by
        dsimp only [padMat]; exact ite_eq_right h'
      have h2 : padMat A.transpose N r c = (1 : GradedBlockMat D ℂ) r c := by
        dsimp only [padMat]; exact ite_eq_right h
      rw [h1, h2, ← GradedBlockMat.transpose_apply, GradedBlockMat.transpose_one]
  obtain ⟨hS₁, _, hH⟩ := gaussBorel_padMat_left A N
  obtain ⟨_, hS₁iT, _⟩ := gaussBorel_padMat_left A.transpose N
  refine ⟨hS₁, hH, fun d r c hd hr hc ↦ ?_⟩
  rw [gaussBorelS₂_eq', gaussBorelS₂_eq', htr_pad]
  exact hS₁iT d r c hd hr hc

private theorem det_gaussBorelH_ne_zero_of_upTo {D : ℕ} {A : GradedBlockMat D ℂ} {k : ℕ}
    (hqd : IsQuasiDefiniteUpTo A (k + 2)) : (gaussBorelH A k k).det ≠ 0 := by
  have hP := isQuasiDefiniteMat_padMat (N := k + 1) fun m hm ↦ hqd m (Finset.mem_range.mp hm)
  have hfP := isGaussBorelFactorization_of_isQuasiDefiniteMat hP
  rw [← (gaussBorel_padMat_left A (k + 1)).2.2 k (Nat.lt_succ_self k)]
  exact IsUnit.ne_zero (hfP.regularH k)

private theorem contDiffAt_gaussBorelS₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : ℕ} {A : E → GradedBlockMat D ℂ} {w₀ : E} {n : WithTop ℕ∞}
    (hA : ∀ r c α β, ContDiffAt ℂ n (fun w ↦ A w r c α β) w₀)
    {N : ℕ} (hqd : IsQuasiDefiniteUpTo (A w₀) N) (k : ℕ) (hkN : k < N) (l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiffAt ℂ n (fun w ↦ gaussBorelS₁ (A w) k l α β) w₀ := by
  by_cases hlk : l < k
  · have hfn : (fun w ↦ gaussBorelS₁ (A w) k l α β) =
        fun w ↦ -∑ r : TruncIdx D k, A w k r.grade.1 α r.idx *
          ((A w).trunc k)⁻¹ r ⟨⟨l, hlk⟩, β⟩ :=
      funext fun w ↦ gaussBorelS₁_apply_sum_of_lt (A w) hlk α β
    rw [hfn]
    refine (ContDiffAt.sum fun r _ ↦ (hA k r.grade.1 α r.idx).mul ?_).neg
    exact contDiffAt_matrix_inv (f := fun w ↦ (A w).trunc k) (fun a b ↦ by
      simp_rw [GradedBlockMat.trunc_apply]
      exact hA a.grade.1 b.grade.1 a.idx b.idx)
      (hqd k hkN) r ⟨⟨l, hlk⟩, β⟩
  · have hfn : (fun w ↦ gaussBorelS₁ (A w) k l α β) =
        fun _ ↦ (1 : GradedBlockMat D ℂ) k l α β := funext fun w ↦ by
      by_cases hkl : k = l
      · subst hkl
        rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_gaussBorelS₁ _).2 k]
      · rw [GradedBlockMat.one_apply_of_ne hkl,
          (isLowerUnitriangular_gaussBorelS₁ _).1 k l (by omega)]
    rw [hfn]; exact contDiffAt_const

private theorem contDiffAt_gaussBorelH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : ℕ} {A : E → GradedBlockMat D ℂ} {w₀ : E} {n : WithTop ℕ∞}
    (hA : ∀ r c α β, ContDiffAt ℂ n (fun w ↦ A w r c α β) w₀)
    {N : ℕ} (hqd : IsQuasiDefiniteUpTo (A w₀) N) (k : ℕ) (hkN : k < N)
    (α β : GradeIdx D k) :
    ContDiffAt ℂ n (fun w ↦ gaussBorelH (A w) k k α β) w₀ := by
  have hfn : (fun w ↦ gaussBorelH (A w) k k α β) =
      fun w ↦ A w k k α β - ∑ c : TruncIdx D k,
        (∑ r : TruncIdx D k, A w k r.grade.1 α r.idx * ((A w).trunc k)⁻¹ r c) *
          A w c.grade.1 k c.idx β := funext fun w ↦ by
    rw [gaussBorelH_diag, quasiDetLast_eq_sub_mul, Matrix.sub_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]; rfl
  rw [hfn]
  refine (hA k k α β).sub (ContDiffAt.sum fun c _ ↦ ?_)
  exact (ContDiffAt.sum fun r _ ↦ (hA k r.grade.1 α r.idx).mul
    (contDiffAt_matrix_inv (f := fun w ↦ (A w).trunc k) (fun a b ↦ by
      simp_rw [GradedBlockMat.trunc_apply]
      exact hA a.grade.1 b.grade.1 a.idx b.idx)
      (hqd k hkN) r c)).mul (hA c.grade.1 k c.idx β)

private theorem contDiffAt_unitriInv_gaussBorelS₁ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : ℕ} {A : E → GradedBlockMat D ℂ} {w₀ : E} {n : WithTop ℕ∞}
    (hA : ∀ r c α β, ContDiffAt ℂ n (fun w ↦ A w r c α β) w₀)
    {N : ℕ} (hqd : IsQuasiDefiniteUpTo (A w₀) N) (d k l : ℕ) (hkN : k < N)
    (α : GradeIdx D k) (β : GradeIdx D l) (hd : k - l ≤ d) :
    ContDiffAt ℂ n (fun w ↦ (gaussBorelS₁ (A w)).unitriInv k l α β) w₀ := by
  induction d generalizing k l with
  | zero =>
    by_cases hlt : k < l
    · have hfn : (fun w ↦ (gaussBorelS₁ (A w)).unitriInv k l α β) = fun _ ↦ 0 := funext fun w ↦ by
        rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 k l hlt, Matrix.zero_apply]
      rw [hfn]; exact contDiffAt_const
    · have hkl : k = l := by omega
      subst hkl
      have hfn : (fun w ↦ (gaussBorelS₁ (A w)).unitriInv k k α β) =
          fun _ ↦ (1 : Matrix (GradeIdx D k) (GradeIdx D k) ℂ) α β := funext fun w ↦ by
        rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).2 k]
      rw [hfn]; exact contDiffAt_const
  | succ d ih =>
    by_cases hle : k - l ≤ d
    · exact ih k l hkN α β hle
    · have hlk : l < k := by omega
      have hrec : (fun w ↦ (gaussBorelS₁ (A w)).unitriInv k l α β) =
          fun w ↦ -∑ r ∈ Finset.Ico l k, ∑ γ : GradeIdx D r,
            gaussBorelS₁ (A w) k r α γ * (gaussBorelS₁ (A w)).unitriInv r l γ β := by
        ext w
        have hmul := congrArg (fun M : GradedBlockMat D ℂ ↦ M k l)
          (GradedBlockMat.mul_unitriInv (isLowerUnitriangular_gaussBorelS₁ (A w)))
        rw [GradedBlockMat.one_apply_of_ne hlk.ne',
          GradedBlockMat.mul_apply_of_isLowerTriangular_left
            (isLowerUnitriangular_gaussBorelS₁ _).1,
          Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
          (isLowerUnitriangular_gaussBorelS₁ _).2 k, Matrix.one_mul,
          Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) hlk.le,
          Finset.sum_eq_zero fun x hx ↦ by
            rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 x l
              (Finset.mem_Ico.mp hx).2, Matrix.mul_zero], zero_add] at hmul
        have hmat : (gaussBorelS₁ (A w)).unitriInv k l =
            -∑ r ∈ Finset.Ico l k, gaussBorelS₁ (A w) k r * (gaussBorelS₁ (A w)).unitriInv r l :=
          eq_neg_of_add_eq_zero_left hmul
        simpa only [Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply] using
          congrFun (congrFun hmat α) β
      rw [hrec]
      refine (ContDiffAt.sum fun r hr ↦ ContDiffAt.sum fun γ _ ↦ ?_).neg
      have hrk : r < k := (Finset.mem_Ico.mp hr).2
      exact (contDiffAt_gaussBorelS₁ hA hqd k hkN r α γ).mul
        (ih r l (by omega) γ β (by omega))

/-- Smoothness (`C^∞` at `w₀`) of `todaS₁` entries along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_todaS₁ {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k : ℕ) (hkN : k < N) (l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      todaS₁ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) w₀ := by
  simp_rw [todaS₁_def]
  exact contDiffAt_gaussBorelS₁
    (fun r c a b ↦ (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ r c a b).contDiffAt)
    hqd k hkN l α β

/-- Smoothness (`C^∞` at `w₀`) of `todaS₂` entries along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_todaS₂ {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k : ℕ) (hkN : k < N) (l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      todaS₂ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) w₀ := by
  simp_rw [todaS₂_def, gaussBorelS₂_eq']
  have hqdT : IsQuasiDefiniteUpTo
      ((todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)).transpose) N :=
    fun r hr ↦ by rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd r hr
  have hAT : ∀ r c a b, ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      (todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).transpose r c a b) w₀ :=
    fun r c a b ↦ by
      simp_rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply]
      exact (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ c r b a).contDiffAt
  exact contDiffAt_gaussBorelS₁ hAT hqdT k hkN l α β

/-- Smoothness (`C^∞` at `w₀`) of `todaH` diagonal blocks along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_todaH {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k : ℕ) (hkN : k < N) (α β : GradeIdx D k) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      todaH G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k k α β) w₀ := by
  simp_rw [todaH_def]
  exact contDiffAt_gaussBorelH
    (fun r c a b ↦ (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ r c a b).contDiffAt)
    hqd k hkN α β

/-- Smoothness (`C^∞` at `w₀`) of `(todaH ... k k)⁻¹` along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_todaH_inv {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k : ℕ) (hkN : k + 1 < N) (α β : GradeIdx D k) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      (todaH G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k k)⁻¹ α β) w₀ :=
  contDiffAt_matrix_inv
    (fun a b ↦ contDiffAt_stepGram_todaH hG ht₁ ht₂ γs₁ γs₂ hqd k (by omega) a b)
    (by rw [todaH_def]; exact det_gaussBorelH_ne_zero_of_upTo fun r hr ↦ hqd r (by omega)) α β

/-- Smoothness (`C^∞` at `w₀`) of `(todaS₁).unitriInv` entries along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_unitriInv_todaS₁ {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (d k l : ℕ) (hkN : k < N) (α : GradeIdx D k) (β : GradeIdx D l) (hd : k - l ≤ d) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      (todaS₁ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).unitriInv k l α β) w₀ := by
  simp_rw [todaS₁_def]
  exact contDiffAt_unitriInv_gaussBorelS₁
    (fun r c a b ↦ (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ r c a b).contDiffAt) hqd d k l hkN α β hd

/-- Smoothness (`C^∞` at `w₀`) of `tildeS₂` entries along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_tildeS₂ {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k l : ℕ) (hlN : l < N) (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      tildeS₂ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) w₀ := by
  by_cases hkl : k ≤ l
  · have hfn : (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        tildeS₂ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) =
        fun w ↦ ∑ γ : GradeIdx D k,
          todaH G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k k α γ *
            (gaussBorelS₁
              (todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).transpose).unitriInv
              l k β γ := funext fun w ↦ by
      rw [tildeS₂_def, GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_todaH _ _ _),
        GradedBlockMat.transpose_apply, todaS₂_def, gaussBorelS₂_eq', Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply]
    rw [hfn]
    have hqdT : IsQuasiDefiniteUpTo
        ((todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)).transpose) N :=
      fun r hr ↦ by rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd r hr
    have hAT : ∀ r c a b, ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        (todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2)).transpose r c a b) w₀ :=
      fun r c a b ↦ by
        simp_rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply]
        exact (contDiff_stepGram hG ht₁ ht₂ γs₁ γs₂ c r b a).contDiffAt
    exact ContDiffAt.sum fun γ _ ↦
      (contDiffAt_stepGram_todaH hG ht₁ ht₂ γs₁ γs₂ hqd k (by omega) α γ).mul
        (contDiffAt_unitriInv_gaussBorelS₁ hAT hqdT (l - k) l k hlN β γ le_rfl)
  · have hfn : (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        tildeS₂ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) = fun _ ↦ 0 :=
      funext fun w ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ k l (by omega), Matrix.zero_apply]
    rw [hfn]; exact contDiffAt_const

/-- Smoothness (`C^∞` at `w₀`) of `tildeS₂Inv` entries along finite-tuple time shifts. -/
theorem contDiffAt_stepGram_tildeS₂Inv {D n m : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ)
    {w₀ : (Fin n → ℂ) × (Fin m → ℂ)} {N : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ γs₁ w₀.1) (stepTime t₂ γs₂ w₀.2)) N)
    (k l : ℕ) (hlN : l + 1 < N) (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      tildeS₂Inv G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) w₀ := by
  by_cases hkl : k ≤ l
  · have hfn : (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        tildeS₂Inv G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) =
        fun w ↦ ∑ γ : GradeIdx D l,
          todaS₂ G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) l k γ α *
            (todaH G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) l l)⁻¹ γ β := funext fun w ↦ by
      rw [tildeS₂Inv_def, GradedBlockMat.mul_of_isBlockDiag_right _
        (GradedBlockMat.isBlockDiag_blockDiagInv _), GradedBlockMat.transpose_apply,
        GradedBlockMat.blockDiagInv_apply_diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply]
    rw [hfn]
    exact ContDiffAt.sum fun γ _ ↦
      (contDiffAt_stepGram_todaS₂ hG ht₁ ht₂ γs₁ γs₂ hqd l (by omega) k γ α).mul
        (contDiffAt_stepGram_todaH_inv hG ht₁ ht₂ γs₁ γs₂ hqd l hlN γ β)
  · have hfn : (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        tildeS₂Inv G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) = fun _ ↦ 0 :=
      funext fun w ↦ by rw [isUpperTriangular_tildeS₂Inv _ _ _ k l (by omega), Matrix.zero_apply]
    rw [hfn]; exact contDiffAt_const

private theorem todaS₁_mul_todaGram_of_trunc_det_ne_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {k l : ℕ}
    (hdet : ∀ m ∈ Finset.range (max k l + 2), ((todaGram G t₁ t₂).trunc m).det ≠ 0) :
    ((todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂)) k l = tildeS₂ G t₁ t₂ k l := by
  let N := max k l + 1; let A := todaGram G t₁ t₂; let P := padMat A N
  have hfP := isGaussBorelFactorization_of_isQuasiDefiniteMat (isQuasiDefiniteMat_padMat hdet)
  obtain ⟨hS₁_eq, hH_eq, hS₂i_eq⟩ := gaussBorel_padMat_eq A N
  rw [todaS₁_def, tildeS₂_def, todaH_def, todaS₂_def,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_gaussBorelS₁ A).1,
    GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_gaussBorelH A),
    GradedBlockMat.transpose_apply, ← hH_eq k (by omega), ← hS₂i_eq (l - k) l k le_rfl
      (by omega) (by omega), ← GradedBlockMat.transpose_apply,
    ← GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_gaussBorelH P),
    ← congrArg (fun M : GradedBlockMat D ℂ ↦ M k l) hfP.left_mul_eq,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_gaussBorelS₁ P).1]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hAr : P r l = A r l := by dsimp only [P, padMat]; rw [ite_eq_left ⟨by omega, by omega⟩]
  rw [hS₁_eq k r (by omega) (by omega)]; congr 1; exact hAr.symm

private theorem pderiv_todaS₁_mul_todaGram_block {D : ℕ} {G dS₁ dG dU₂ : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {k l : ℕ}
    (hqd : IsQuasiDefiniteUpTo (todaGram G t₁ t₂) (max k l + 2))
    (f₁ f₂ : ℂ → TimeSeq D) (hf₁0 : f₁ 0 = t₁) (hf₂0 : f₂ 0 = t₂)
    (hdS₁ : ∀ p q β γ, dS₁ p q β γ = deriv (fun s ↦ todaS₁ G (f₁ s) (f₂ s) p q β γ) 0)
    (hdG : ∀ p q β γ, dG p q β γ = deriv (fun s ↦ todaGram G (f₁ s) (f₂ s) p q β γ) 0)
    (hdU₂ : ∀ β γ, dU₂ k l β γ = deriv (fun s ↦ tildeS₂ G (f₁ s) (f₂ s) k l β γ) 0)
    (hcont_det : ∀ m, ContinuousAt (fun s : ℂ ↦ ((todaGram G (f₁ s) (f₂ s)).trunc m).det) 0)
    (hdiff_S₁ : ∀ r ≤ k, ∀ β η,
      DifferentiableAt ℂ (fun s : ℂ ↦ todaS₁ G (f₁ s) (f₂ s) k r β η) 0)
    (hdiff_G : ∀ r q η γ, DifferentiableAt ℂ (fun s : ℂ ↦ todaGram G (f₁ s) (f₂ s) r q η γ) 0) :
    (dS₁.mul (todaGram G t₁ t₂) + (todaS₁ G t₁ t₂).mul dG) k l = dU₂ k l := by
  refine Matrix.ext fun β γ ↦ ?_
  have hev : ∀ᶠ s : ℂ in 𝓝 0,
      ((todaS₁ G (f₁ s) (f₂ s)).mul (todaGram G (f₁ s) (f₂ s))) k l β γ =
      tildeS₂ G (f₁ s) (f₂ s) k l β γ := by
    have hall : ∀ᶠ s : ℂ in 𝓝 0, ∀ m ∈ Finset.range (max k l + 2),
        ((todaGram G (f₁ s) (f₂ s)).trunc m).det ≠ 0 := by
      rw [Filter.eventually_all_finset]; intro m hm
      refine (hcont_det m).eventually_ne ?_; rw [hf₁0, hf₂0]; exact hqd m (Finset.mem_range.mp hm)
    exact hall.mono fun s hs ↦ by rw [todaS₁_mul_todaGram_of_trunc_det_ne_zero hs]
  have hlt_d : dS₁.IsLowerTriangular := fun r c hrc ↦ Matrix.ext fun δ η ↦ by
    rw [hdS₁ r c δ η, Matrix.zero_apply,
      show (fun s : ℂ ↦ todaS₁ G (f₁ s) (f₂ s) r c δ η) = fun _ ↦ 0 from
        funext fun s ↦ by rw [(isLowerUnitriangular_todaS₁ _ _ _).1 r c hrc, Matrix.zero_apply],
      deriv_const]
  rw [GradedBlockMat.add_apply, Matrix.add_apply, hdU₂ β γ,
    ← Filter.EventuallyEq.deriv_eq hev,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left hlt_d,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_todaS₁ _ _ _).1,
    Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
  have hlhs : (fun s : ℂ ↦ ((todaS₁ G (f₁ s) (f₂ s)).mul (todaGram G (f₁ s) (f₂ s))) k l β γ) =
      fun s ↦ ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        todaS₁ G (f₁ s) (f₂ s) k r β η * todaGram G (f₁ s) (f₂ s) r l η γ := funext fun s ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_todaS₁ _ _ _).1,
      Matrix.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Matrix.mul_apply
  have hderiv : deriv
      (fun s : ℂ ↦ ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        todaS₁ G (f₁ s) (f₂ s) k r β η * todaGram G (f₁ s) (f₂ s) r l η γ) 0 =
      ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        (dS₁ k r β η * todaGram G t₁ t₂ r l η γ + todaS₁ G t₁ t₂ k r β η * dG r l η γ) := by
    refine (HasDerivAt.fun_sum fun r hr ↦ HasDerivAt.fun_sum fun η _ ↦ ?_).deriv
    have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    change HasDerivAt ((fun s ↦ todaS₁ G (f₁ s) (f₂ s) k r β η) *
      (fun s ↦ todaGram G (f₁ s) (f₂ s) r l η γ)) _ 0
    exact ((hdiff_S₁ r hrk β η).hasDerivAt.mul (hdiff_G r l η γ).hasDerivAt).congr_deriv
      (by rw [hf₁0, hf₂0, ← hdS₁, ← hdG])
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (congrArg (fun f ↦ deriv f 0) hlhs ▸ hderiv.symm)
  exact (congrArg₂ (· + ·)
    (Matrix.mul_apply (M := dS₁ k r) (N := todaGram G t₁ t₂ r l) (i := β) (k := γ))
    (Matrix.mul_apply (M := todaS₁ G t₁ t₂ k r) (N := dG r l) (i := β) (k := γ))).trans
    Finset.sum_add_distrib.symm

private theorem pderivBlockMat₁_todaS₁_mul_todaGram {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
      (todaS₁ G t₁ t₂).mul (pderivBlockMat₁ α (todaGram G) t₁ t₂) =
      pderivBlockMat₁ α (tildeS₂ G) t₁ t₂ := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  have hs₁_eq : ∀ s : ℂ, Function.update t₁ α (t₁ α + s) =
      stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) := fun s ↦ by
    ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h]
  have hs₂_eq : t₂ = stepTime t₂ Fin.elim0 0 := by ext ξ; simp [stepTime_def]
  have hqd0 : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0))
      (stepTime t₂ Fin.elim0 0)) (max k l + 2) := by
    have hz : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
    rw [hz, stepTime_zero, stepTime_zero]; exact fun r _ ↦ hqd r
  have hg_cont : Continuous (fun s : ℂ ↦ ((fun _ : Fin 1 ↦ s), (0 : Fin 0 → ℂ))) :=
    (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
  have hg_diff : DifferentiableAt ℂ
      (fun s : ℂ ↦ ((fun _ : Fin 1 ↦ s), (0 : Fin 0 → ℂ))) 0 :=
    (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id).prodMk (differentiableAt_const 0)
  exact pderiv_todaS₁_mul_todaGram_block (fun r _ ↦ hqd r)
    (fun s ↦ Function.update t₁ α (t₁ α + s)) (fun _ ↦ t₂)
    (by ext ξ; by_cases h : ξ = α <;> simp [h]) rfl
    (fun p q β γ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
    (fun p q β γ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
    (fun β γ ↦ by rw [pderivBlockMat₁_apply, pderivTime₁_apply])
    (fun m ↦ by
      simp_rw [hs₁_eq]
      rw [hs₂_eq]
      have hdet_cd : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) ↦
          ((todaGram G (stepTime t₁ (fun _ : Fin 1 ↦ α) w.1)
            (stepTime t₂ Fin.elim0 w.2)).trunc m).det) :=
        contDiff_matrix_det fun r c ↦ by
          simp_rw [GradedBlockMat.trunc_apply]
          exact contDiff_stepGram hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
            r.grade.1 c.grade.1 r.idx c.idx
      exact (hdet_cd.continuous.comp hg_cont).continuousAt)
    (fun r _ β η ↦ by
      simp_rw [hs₁_eq]
      rw [hs₂_eq]
      exact ((contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
        (w₀ := ((fun _ : Fin 1 ↦ 0), (0 : Fin 0 → ℂ))) hqd0 k (by omega) r β η).differentiableAt
        (by simp)).comp (0 : ℂ) hg_diff)
    (fun r q η γ ↦ (hasDerivAt_todaGram₁ hG ht₁ ht₂ α r q η γ).differentiableAt)

private theorem pderivBlockMat₂_todaS₁_mul_todaGram {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ t₂) +
      (todaS₁ G t₁ t₂).mul (pderivBlockMat₂ α (todaGram G) t₁ t₂) =
      pderivBlockMat₂ α (tildeS₂ G) t₁ t₂ := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  have hs₁_eq : t₁ = stepTime t₁ Fin.elim0 0 := by ext ξ; simp [stepTime_def]
  have hs₂_eq : ∀ s : ℂ, Function.update t₂ α (t₂ α + s) =
      stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) := fun s ↦ by
    ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h]
  have hqd0 : IsQuasiDefiniteUpTo (todaGram G (stepTime t₁ Fin.elim0 0)
      (stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0))) (max k l + 2) := by
    have hz : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
    rw [hz, stepTime_zero, stepTime_zero]; exact fun r _ ↦ hqd r
  have hg_cont : Continuous (fun s : ℂ ↦ ((0 : Fin 0 → ℂ), (fun _ : Fin 1 ↦ s))) :=
    continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)
  have hg_diff : DifferentiableAt ℂ
      (fun s : ℂ ↦ ((0 : Fin 0 → ℂ), (fun _ : Fin 1 ↦ s))) 0 :=
    (differentiableAt_const 0).prodMk (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id)
  exact pderiv_todaS₁_mul_todaGram_block (fun r _ ↦ hqd r)
    (fun _ ↦ t₁) (fun s ↦ Function.update t₂ α (t₂ α + s))
    rfl (by ext ξ; by_cases h : ξ = α <;> simp [h])
    (fun p q β γ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
    (fun p q β γ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
    (fun β γ ↦ by rw [pderivBlockMat₂_apply, pderivTime₂_apply])
    (fun m ↦ by
      simp_rw [hs₂_eq]
      rw [hs₁_eq]
      have hdet_cd : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) ↦
          ((todaGram G (stepTime t₁ Fin.elim0 w.1)
            (stepTime t₂ (fun _ : Fin 1 ↦ α) w.2)).trunc m).det) :=
        contDiff_matrix_det fun r c ↦ by
          simp_rw [GradedBlockMat.trunc_apply]
          exact contDiff_stepGram hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
            r.grade.1 c.grade.1 r.idx c.idx
      exact (hdet_cd.continuous.comp hg_cont).continuousAt)
    (fun r _ β η ↦ by
      simp_rw [hs₂_eq]
      rw [hs₁_eq]
      exact ((contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
        (w₀ := ((0 : Fin 0 → ℂ), (fun _ : Fin 1 ↦ 0))) hqd0 k (by omega) r β η).differentiableAt
        (by simp)).comp (0 : ℂ) hg_diff)
    (fun r q η γ ↦ (hasDerivAt_todaGram₂ hG ht₁ ht₂ α r q η γ).differentiableAt)

private theorem isStrictlyLowerTriangular_mul_isLowerTriangular {D : ℕ}
    {A B : GradedBlockMat D ℂ} (hA : A.IsStrictlyLowerTriangular) (hB : B.IsLowerTriangular) :
    (A.mul B).IsStrictlyLowerTriangular := fun r c hrc ↦ by
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA.isLowerTriangular]
  exact Finset.sum_eq_zero fun m hm ↦ by
    have hmr := Finset.mem_range.mp hm
    by_cases hmc : m < c
    · rw [hB m c hmc, Matrix.mul_zero]
    · rw [hA r m (by omega), Matrix.zero_mul]

/-- Sato–Wilson evolution equations for the Gauss–Borel factors `S₁(t)` and `S̃₂(t)`. -/
theorem sato_wilson {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    ((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv =
      -(laxPow₁ G t₁ t₂ α).strictLowerPart) ∧
    ((pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv =
      zsMat₂ G t₁ t₂ α) ∧
    ((pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂) =
      zsMat₁ G t₁ t₂ α) ∧
    ((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂) =
      -(laxPow₂ G t₁ t₂ α).upperPart) := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hS₁G : (todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂) = tildeS₂ G t₁ t₂ := by
    rw [todaS₁_def, hf.left_mul_eq, ← todaH_def, ← todaS₂_def, ← tildeS₂_def]
  have hGtU₂ : (todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂) = (todaS₁ G t₁ t₂).unitriInv := by
    have hGt : todaGram G t₁ t₂ = (todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂) := by
      rw [← hS₁G, ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
        GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.one_mul]
    rw [hGt, GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hU₂i.isColFinite⟩)),
      tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.mul_one]
  have hdS₁_slt : (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular :=
    fun r c hrc ↦ by
      ext δ η; rw [pderivBlockMat₁_apply, pderivTime₁_apply,
        show (fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) =
          fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun s ↦ by
          by_cases h : r = c
          · subst h; rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_todaS₁ _ _ _).2 r]
          · rw [GradedBlockMat.one_apply_of_ne h,
              (isLowerUnitriangular_todaS₁ _ _ _).1 r c (by omega)], deriv_const]; rfl
  have hdS₁_slt₂ : (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular :=
    fun r c hrc ↦ by
      ext δ η; rw [pderivBlockMat₂_apply, pderivTime₂_apply,
        show (fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) =
          fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun s ↦ by
          by_cases h : r = c
          · subst h; rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_todaS₁ _ _ _).2 r]
          · rw [GradedBlockMat.one_apply_of_ne h,
              (isLowerUnitriangular_todaS₁ _ _ _).1 r c (by omega)], deriv_const]; rfl
  have hdU₂_ut : (pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
    ext δ η; rw [pderivBlockMat₁_apply, pderivTime₁_apply,
      show (fun s ↦ tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) = fun _ ↦ 0 from
        funext fun s ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
      deriv_const]; rfl
  have hdU₂_ut₂ : (pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
    ext δ η; rw [pderivBlockMat₂_apply, pderivTime₂_apply,
      show (fun s ↦ tildeS₂ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) = fun _ ↦ 0 from
        funext fun s ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
      deriv_const]; rfl
  have h1 := congrArg (fun M : GradedBlockMat D ℂ ↦ M.mul (tildeS₂Inv G t₁ t₂))
    (pderivBlockMat₁_todaS₁_mul_todaGram hG ht₁ ht₂ hqd α)
  rw [GradedBlockMat.add_mul_of_isColFinite _ _ hU₂i.isColFinite,
    pderivBlockMat₁_todaGram hG ht₁ ht₂ α,
    GradedBlockMat.mul_assoc (Or.inr (Or.inr
      ⟨hdS₁_slt.isLowerTriangular.isRowFinite, hU₂i.isColFinite⟩)),
    hGtU₂, ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite,
      (isBanded_spectralPow D α).isRowFinite⟩),
    GradedBlockMat.mul_assoc (Or.inr (Or.inr
      ⟨hS₁.1.isRowFinite.mul (isBanded_spectralPow D α).isRowFinite, hU₂i.isColFinite⟩)),
    hGtU₂, ← laxPow₁_def] at h1
  have h1' : laxPow₁ G t₁ t₂ α =
      (pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂) +
      -((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv) := by
    rw [← h1]; abel
  have hL₁_neg : (-((pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul
      (todaS₁ G t₁ t₂).unitriInv)).IsStrictlyLowerTriangular := fun r c hrc ↦ by
    have h0 := isStrictlyLowerTriangular_mul_isLowerTriangular hdS₁_slt hS₁i.1 r c hrc
    simp [h0]
  obtain ⟨h1u, h1l⟩ := GradedBlockMat.eq_upperPart_and_strictLowerPart_of_add
    (hdU₂_ut.mul hU₂i) hL₁_neg h1'
  have h2 := congrArg (fun M : GradedBlockMat D ℂ ↦ M.mul (tildeS₂Inv G t₁ t₂))
    (pderivBlockMat₂_todaS₁_mul_todaGram hG ht₁ ht₂ hqd α)
  rw [GradedBlockMat.add_mul_of_isColFinite _ _ hU₂i.isColFinite,
    pderivBlockMat₂_todaGram hG ht₁ ht₂ α, GradedBlockMat.mul_neg, GradedBlockMat.neg_mul,
    GradedBlockMat.mul_assoc (Or.inr (Or.inr
      ⟨hdS₁_slt₂.isLowerTriangular.isRowFinite, hU₂i.isColFinite⟩)),
    hGtU₂, ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁.1.isRowFinite,
      (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).isColFinite⟩)),
    hS₁G, ← laxPow₂_def] at h2
  have h2' : laxPow₂ G t₁ t₂ α =
      -((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) +
      (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaS₁ G t₁ t₂).unitriInv := by
    rw [← h2]; abel
  have hU₂_neg : (-((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul
      (tildeS₂Inv G t₁ t₂))).IsUpperTriangular := fun r c hrc ↦ by
    have h0 := (hdU₂_ut₂.mul hU₂i) r c hrc
    simp [h0]
  obtain ⟨h2u, h2l⟩ := GradedBlockMat.eq_upperPart_and_strictLowerPart_of_add
    hU₂_neg (isStrictlyLowerTriangular_mul_isLowerTriangular hdS₁_slt₂ hS₁i.1) h2'
  exact ⟨neg_eq_iff_eq_neg.mp h1l, h2l.trans (zsMat₂_def G t₁ t₂ α).symm,
    h1u.trans (zsMat₁_def G t₁ t₂ α).symm, neg_eq_iff_eq_neg.mp h2u⟩

end Papers.arxiv_1511_09129
