module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Nguyen Anh Tuan,
   Cao Tran Tu Hai, Nguyen Thi Mong Tuyen, "Classification of Real Solvable Lie Algebras Whose
   Simply Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits",
   arXiv:1504.04431 (v2), https://arxiv.org/abs/1504.04431. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1504_04431.GL4Classification

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.LinearAlgebra.Charpoly.RealFactorization
import PaperLib.LinearAlgebra.Eigenspace.Fitting

/-!
# Exhaustive Classification of $\mathrm{GL}_4(\mathbb{R})$ up to Proportional Similarity

This module proves under standard Lean axioms the exhaustive classification theorem
`exists_isPropSimilar_fin_four` for invertible $4 \times 4$ real matrices up to proportional
similarity: every $A \in \mathrm{GL}_4(\mathbb{R})$ is proportionally similar to at least one
matrix in the union of the fourteen families `InPaperMD54MatrixList` from Proposition 3.4(4.1--4.14)
of `arXiv:1504.04431v2` and the five omitted invertible real Jordan families
`InOmittedMD54MatrixList` established in `Papers.arxiv_1504_04431.GL4Classification`.

The proof factors the degree-$4$ real characteristic polynomial $\chi_A \in \mathbb{R}[X]$ into
monic linear factors and monic irreducible quadratic factors over $\mathbb{R}$:
1. **Four linear factors ($\chi_A$ splits over $\mathbb{R}$)**: Jordan normal form reduction,
   block permutation, and nonzero scalar rescaling classify all partitions of $4$ (`[4]`, `[1, 3]`,
   `[2, 2]`, `[1, 1, 2]`, and `[1, 1, 1, 1]`) and eigenvalue equality patterns into `mat54_1`
   through `mat54_10` together with `mat54_omitted_1` through `mat54_omitted_4`.
2. **One irreducible quadratic and two linear factors**: polar rescaling normalizes the quadratic
   factor to $X^2 - 2\cos\varphi\,X + 1$ ($\varphi \in (0, \pi)$), and Bézout coprime kernel
   splitting decomposes $\mathbb{R}^4$ into complementary invariant planes yielding `mat54_11`,
   `mat54_12`, or `mat54_13`.
3. **Two irreducible quadratics**: after normalizing the first quadratic factor to
   $X^2 - 2\cos\varphi\,X + 1$, distinct factors split $\mathbb{R}^4$ into two invariant planes
   giving `mat54_14`, while a repeated factor $q_1^2$ yields either `mat54_14` (semisimple case
   $q_1(g) = 0$) or `mat54_omitted_5` (non-semisimple case $q_1(g) \neq 0$, $q_1(g)^2 = 0$).

## Main declarations

* `Papers.arxiv_1504_04431.exists_isPropSimilar_fin_four`

## Source correspondence

* Proposition 3.4(4.1--4.14) (repaired exhaustive statement): `exists_isPropSimilar_fin_four`.

## Formalization notes

See `Papers.arxiv_1504_04431.GL4Classification` and `README.md` (`## Formalization Notes`) for the
five invertible real Jordan families in `InOmittedMD54MatrixList` absent from Proposition 3.4 of
`arXiv:1504.04431v2`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1504_04431

/-! ### 1. Characteristic-polynomial scaling, basis similarity, and coprime plane splitting -/

private theorem root_ne_zero_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {r : ℝ} (hr : r ∈ A.charpoly.roots) : r ≠ 0 := by
  intro h0
  subst h0
  have hev0 : A.charpoly.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.isRoot_of_mem_roots hr
  have hdet0 : A.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hev0, mul_zero]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det A |>.mp hA) hdet0

private theorem charpoly_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).charpoly =
      Polynomial.C c ^ n *
        Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X : ℝ[X]) A.charpoly := by
  let ψ : ℝ[X] →+* ℝ[X] :=
    (Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X : ℝ[X])).toRingHom
  have hcm : (c • A).charmatrix =
      Matrix.diagonal (fun _ : Fin n ↦ Polynomial.C c) * A.charmatrix.map ψ := by
    ext i j
    rw [Matrix.diagonal_mul]
    obtain rfl | hij := eq_or_ne i j
    · simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ψ,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.algebraMap_eq]
      rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul,
        ← Polynomial.C_mul]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, Polynomial.aeval_C,
        Polynomial.algebraMap_eq]
      rw [mul_neg, ← Polynomial.C_mul]
  rw [Matrix.charpoly, hcm, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

private theorem scale_linear_factor {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    Polynomial.C c *
        Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X : ℝ[X])
          (Polynomial.X - Polynomial.C r) =
      Polynomial.X - Polynomial.C (c * r) := by
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
  rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul,
    ← Polynomial.C_mul]

private theorem scale_quadratic_factor {c : ℝ} (hc : c ≠ 0) (b d : ℝ) :
    Polynomial.C c ^ 2 *
        Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X : ℝ[X])
          (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C d) =
      Polynomial.X ^ 2 + Polynomial.C (c * b) * Polynomial.X + Polynomial.C (c ^ 2 * d) := by
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.algebraMap_eq]
  have hcc : Polynomial.C c * Polynomial.C c⁻¹ = (1 : ℝ[X]) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
  linear_combination (Polynomial.X ^ 2 * (Polynomial.C c * Polynomial.C c⁻¹ + 1) +
    Polynomial.C c * Polynomial.C b * Polynomial.X) * hcc

private theorem monic_quadratic_eq_sum_coeff {q : ℝ[X]} (hq_mon : q.Monic)
    (hq_deg : q.natDegree = 2) :
    q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
  ext k; rcases k with _ | _ | _ | k
  · simp
  · simp
  · have hc2 : q.coeff 2 = 1 := by
      simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, hq_deg] using hq_mon
    simp [hc2]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg]; omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_quadratic_add]; omega)]

private theorem unit_rot_poly_props {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) {q₁ : ℝ[X]}
    (hq₁ : q₁ = Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos φ) * Polynomial.X + 1) :
    q₁.Monic ∧ Irreducible q₁ ∧ q₁.natDegree = 2 ∧
      q₁ = (Polynomial.X - Polynomial.C (Real.cos φ)) ^ 2 + Polynomial.C (Real.sin φ ^ 2) := by
  have hq₁_add : q₁ = Polynomial.X ^ 2 + Polynomial.C (-2 * Real.cos φ) * Polynomial.X +
      Polynomial.C 1 := by simp [hq₁, sub_eq_add_neg]
  have hdisc : (-2 * Real.cos φ) ^ 2 - 4 * (1 : ℝ) < 0 := by
    have htrig := Real.cos_sq_add_sin_sq φ
    nlinarith [sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hφ)]
  refine ⟨hq₁_add ▸ Polynomial.monic_quadratic_add _ _,
    hq₁_add ▸ Polynomial.irreducible_quadratic_of_discriminant_neg hdisc,
    hq₁_add ▸ Polynomial.natDegree_quadratic_add _ _, ?_⟩
  have h1 : (1 : ℝ[X]) = Polynomial.C (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
    rw [Real.cos_sq_add_sin_sq, Polynomial.C_1]
  simp only [hq₁, h1, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_mul, Polynomial.C_ofNat]
  ring

private theorem isSimilar_of_toMatrix_eq {n : ℕ} {C B : Matrix (Fin n) (Fin n) ℝ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hmat : LinearMap.toMatrix b b C.mulVecLin = B) :
    Matrix.IsSimilar C B := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := b.equivFun
  refine Matrix.IsSimilar.linearEquiv_conj.mpr ⟨e, ?_⟩
  apply (Pi.basisFun ℝ (Fin n)).ext; intro j
  have he_b : e (b j) = Pi.basisFun ℝ (Fin n) j := by
    ext i
    obtain rfl | hij := eq_or_ne i j
    · simp [e, Pi.basisFun_apply]
    · simp [e, Pi.basisFun_apply, hij, hij.symm]
  have he_symm : e.symm (Pi.basisFun ℝ (Fin n) j) = b j := e.symm_apply_eq.mpr he_b.symm
  ext i
  rw [LinearEquiv.conj_apply_apply, he_symm]
  have hl : e (C.mulVecLin (b j)) i = LinearMap.toMatrix b b C.mulVecLin i j := by
    simp [e, LinearMap.toMatrix_apply]
  have hr : B.mulVecLin (Pi.basisFun ℝ (Fin n) j) i = B i j := by simp [Pi.basisFun_apply]
  rw [hl, hr, hmat]

private theorem invt_ker_aeval (g : Module.End ℝ (Fin 4 → ℝ)) (P : ℝ[X]) :
    ∀ x ∈ LinearMap.ker (Polynomial.aeval g P), g x ∈ LinearMap.ker (Polynomial.aeval g P) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hcomm := g.commute_aeval_left (Commute.refl g) P
  have happ := LinearMap.congr_fun hcomm.eq x
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at happ
  change (Polynomial.aeval g P) (g x) = g ((Polynomial.aeval g P) x) at happ
  rw [happ, hx, map_zero]

private theorem coe_aeval_restrict (g : Module.End ℝ (Fin 4 → ℝ))
    {W : Submodule ℝ (Fin 4 → ℝ)} (hgW : ∀ x ∈ W, g x ∈ W) (p : ℝ[X]) (x : W) :
    ((Polynomial.aeval (g.restrict hgW) p) x : Fin 4 → ℝ) = (Polynomial.aeval g p) x.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    have hpow : ∀ m : ℕ, (((g.restrict hgW) ^ m) x : Fin 4 → ℝ) = (g ^ m) x.1 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.restrict_apply]
        exact congrArg g ih
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow k]

private theorem isCompl_and_charpoly_restrict_of_mul (g : Module.End ℝ (Fin 4 → ℝ))
    {P₁ P₂ : ℝ[X]} (hP₁ : P₁.Monic) (hcop : IsCoprime P₁ P₂)
    (hchar : g.charpoly = P₁ * P₂) :
    let W₁ := LinearMap.ker (Polynomial.aeval g P₁)
    let W₂ := LinearMap.ker (Polynomial.aeval g P₂)
    IsCompl W₁ W₂ ∧
      (g.restrict (invt_ker_aeval g P₁)).charpoly = P₁ ∧
      (g.restrict (invt_ker_aeval g P₂)).charpoly = P₂ ∧
      Module.finrank ℝ W₁ = P₁.natDegree ∧
      Module.finrank ℝ W₂ = P₂.natDegree := by
  intro W₁ W₂
  have hann : Polynomial.aeval g (P₁ * P₂) = 0 := hchar ▸ g.aeval_self_charpoly
  have hcompl : IsCompl W₁ W₂ := g.isCompl_ker_aeval_of_isCoprime_of_aeval_mul_eq_zero hcop hann
  let g₁ := g.restrict (invt_ker_aeval g P₁)
  let g₂ := g.restrict (invt_ker_aeval g P₂)
  let eW : (W₁ × W₂) ≃ₗ[ℝ] (Fin 4 → ℝ) := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  have heW_conj : eW.conj (g₁.prodMap g₂) = g := by
    apply LinearMap.ext; intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := eW.surjective v
    rw [LinearEquiv.conj_apply_apply, eW.symm_apply_apply]
    simp [eW, Submodule.coe_prodEquivOfIsCompl', g₁, g₂]
  have hchar_prod : g.charpoly = g₁.charpoly * g₂.charpoly :=
    (congrArg LinearMap.charpoly heW_conj.symm).trans
      ((LinearEquiv.charpoly_conj eW (g₁.prodMap g₂)).trans (LinearMap.charpoly_prodMap g₁ g₂))
  have haeval₁ : Polynomial.aeval g₁ P₁ = 0 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    rw [coe_aeval_restrict]; exact LinearMap.mem_ker.mp x.2
  have haeval₂ : Polynomial.aeval g₂ P₂ = 0 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    rw [coe_aeval_restrict]; exact LinearMap.mem_ker.mp x.2
  have hdvd₁ : minpoly ℝ g₁ ∣ P₁ := minpoly.dvd ℝ g₁ haeval₁
  have hdvd₂ : minpoly ℝ g₂ ∣ P₂ := minpoly.dvd ℝ g₂ haeval₂
  have hcop₁ : IsCoprime g₁.charpoly P₂ := by
    rw [LinearMap.isCoprime_charpoly_left_iff]
    obtain ⟨u, hu⟩ := hdvd₁
    have hcop' := hcop; rw [hu] at hcop'; exact hcop'.of_mul_left_left
  have hcop₂ : IsCoprime P₁ g₂.charpoly := by
    rw [LinearMap.isCoprime_charpoly_iff]
    obtain ⟨u, hu⟩ := hdvd₂
    have hcop' := hcop; rw [hu] at hcop'; exact hcop'.of_mul_right_left
  have hprod_eq : P₁ * P₂ = g₁.charpoly * g₂.charpoly := hchar.symm.trans hchar_prod
  have hP₁_dvd : P₁ ∣ g₁.charpoly := hcop₂.dvd_of_dvd_mul_right ⟨P₂, hprod_eq.symm⟩
  have hg₁_dvd : g₁.charpoly ∣ P₁ := hcop₁.dvd_of_dvd_mul_right ⟨g₂.charpoly, hprod_eq⟩
  have hdeg_le : P₁.natDegree ≤ g₁.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hP₁_dvd g₁.charpoly_monic.ne_zero
  have hg₁_eq : g₁.charpoly = P₁ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le g₁.charpoly_monic hP₁ hg₁_dvd hdeg_le).symm
  have hprod_eq' : P₁ * P₂ = P₁ * g₂.charpoly := by rwa [hg₁_eq] at hprod_eq
  have hg₂_eq : g₂.charpoly = P₂ := mul_left_cancel₀ hP₁.ne_zero hprod_eq'.symm
  have hdim₁ : Module.finrank ℝ W₁ = P₁.natDegree := by rw [← g₁.charpoly_natDegree, hg₁_eq]
  have hdim₂ : Module.finrank ℝ W₂ = P₂.natDegree := by rw [← g₂.charpoly_natDegree, hg₂_eq]
  exact ⟨hcompl, hg₁_eq, hg₂_eq, hdim₁, hdim₂⟩

private theorem isSimilar_fromBlocks_of_isCompl {C B : Matrix (Fin 4) (Fin 4) ℝ}
    {W₁ W₂ : Submodule ℝ (Fin 4 → ℝ)} (hcompl : IsCompl W₁ W₂)
    (hg₁ : ∀ x ∈ W₁, C.mulVecLin x ∈ W₁) (hg₂ : ∀ x ∈ W₂, C.mulVecLin x ∈ W₂)
    (b₁ : Module.Basis (Fin 2) ℝ W₁) (b₂ : Module.Basis (Fin 2) ℝ W₂)
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : LinearMap.toMatrix b₁ b₁ (C.mulVecLin.restrict hg₁) = M₁)
    (hM₂ : LinearMap.toMatrix b₂ b₂ (C.mulVecLin.restrict hg₂) = M₂)
    (hB : B = (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :
    Matrix.IsSimilar C B := by
  let g := C.mulVecLin
  let g₁ := g.restrict hg₁
  let g₂ := g.restrict hg₂
  let eW : (W₁ × W₂) ≃ₗ[ℝ] (Fin 4 → ℝ) := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  have heW_g : ∀ p : W₁ × W₂, g (eW p) = eW ((g₁.prodMap g₂) p) := fun ⟨x, y⟩ ↦ by
    simp [eW, Submodule.coe_prodEquivOfIsCompl', g₁, g₂]
  let b₀ : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (W₁ × W₂) := b₁.prod b₂
  let b' : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Fin 4 → ℝ) := b₀.map eW
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := b'.reindex finSumFinEquiv
  have hmat₀ : LinearMap.toMatrix b₀ b₀ (g₁.prodMap g₂) = Matrix.fromBlocks M₁ 0 0 M₂ := by
    rw [LinearMap.toMatrix_prodMap, hM₁, hM₂]
  have hmat' : LinearMap.toMatrix b' b' g = Matrix.fromBlocks M₁ 0 0 M₂ := by
    rw [← hmat₀]
    ext i j
    simp [b', LinearMap.toMatrix_apply, heW_g]
  have hmat : LinearMap.toMatrix b b g = B := by
    rw [hB, ← hmat']
    ext i j
    simp [b, LinearMap.toMatrix_apply]
  exact isSimilar_of_toMatrix_eq b hmat

/-! ### 2. Concrete `4 × 4` Jordan normal matrix identifications and Case 1 helpers -/

private theorem isPropSimilar_of_isSimilar_jordanNormalMatrix {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin p → ℕ} {μ : Fin p → ℝ} (hsum : ∑ i, r i = n)
    (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum)) {c : ℝ} (hc : c ≠ 0) :
    IsPropSimilar A (Matrix.jordanNormalMatrix r (fun i ↦ c * μ i) hsum) := by
  rw [isPropSimilar_iff_isSimilar_smul]
  refine ⟨c, hc, ?_⟩
  have h1 : Matrix.IsSimilar (c • A) (c • Matrix.jordanNormalMatrix r μ hsum) := by
    obtain ⟨P, hP⟩ := hsim
    exact ⟨P, by rw [← hP]; simp [mul_assoc]⟩
  exact h1.trans (isSimilar_smul_jordanNormalMatrix r μ hsum hc)

private theorem jordanNormalMatrix_blocks_13 (a b : ℝ) :
    Matrix.jordanNormalMatrix ![1, 3] ![a, b] (by decide : ∑ i : Fin 2, (![1, 3] i) = 4) =
      !![a, 0, 0, 0; 0, b, 1, 0; 0, 0, b, 1; 0, 0, 0, b] := by
  let hsum : ∑ i : Fin 2, (![1, 3] i) = 4 := by decide
  have i0 : (0 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have i1 : (1 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have i2 : (2 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨1, by decide⟩⟩) := by decide
  have i3 : (3 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨2, by decide⟩⟩) := by decide
  ext x y
  fin_cases x <;> fin_cases y <;>
    rw [eval_jordanNormalMatrix_entry ![1, 3] ![a, b] hsum _ _ _ _ _ _
      (by first | exact i0 | exact i1 | exact i2 | exact i3)
      (by first | exact i0 | exact i1 | exact i2 | exact i3)] <;>
    simp

private theorem jordanNormalMatrix_blocks_22 (a b : ℝ) :
    Matrix.jordanNormalMatrix ![2, 2] ![a, b] (by decide : ∑ i : Fin 2, (![2, 2] i) = 4) =
      !![a, 1, 0, 0; 0, a, 0, 0; 0, 0, b, 1; 0, 0, 0, b] := by
  let hsum : ∑ i : Fin 2, (![2, 2] i) = 4 := by decide
  have i0 : (0 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have i1 : (1 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩) := by decide
  have i2 : (2 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have i3 : (3 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨1, by decide⟩⟩) := by decide
  ext x y
  fin_cases x <;> fin_cases y <;>
    rw [eval_jordanNormalMatrix_entry ![2, 2] ![a, b] hsum _ _ _ _ _ _
      (by first | exact i0 | exact i1 | exact i2 | exact i3)
      (by first | exact i0 | exact i1 | exact i2 | exact i3)] <;>
    simp

private theorem jordanNormalMatrix_blocks_112 (a b d : ℝ) :
    Matrix.jordanNormalMatrix ![1, 1, 2] ![a, b, d]
        (by decide : ∑ i : Fin 3, (![1, 1, 2] i) = 4) =
      !![a, 0, 0, 0; 0, b, 0, 0; 0, 0, d, 1; 0, 0, 0, d] := by
  let hsum : ∑ i : Fin 3, (![1, 1, 2] i) = 4 := by decide
  have i0 : (0 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have i1 : (1 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have i2 : (2 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨2, ⟨0, by decide⟩⟩) := by decide
  have i3 : (3 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨2, ⟨1, by decide⟩⟩) := by decide
  ext x y
  fin_cases x <;> fin_cases y <;>
    rw [eval_jordanNormalMatrix_entry ![1, 1, 2] ![a, b, d] hsum _ _ _ _ _ _
      (by first | exact i0 | exact i1 | exact i2 | exact i3)
      (by first | exact i0 | exact i1 | exact i2 | exact i3)] <;>
    simp

private theorem jordanNormalMatrix_blocks_1111 (μ : Fin 4 → ℝ) :
    Matrix.jordanNormalMatrix ![1, 1, 1, 1] μ
        (by decide : ∑ i : Fin 4, (![1, 1, 1, 1] i) = 4) =
      !![μ 0, 0, 0, 0; 0, μ 1, 0, 0; 0, 0, μ 2, 0; 0, 0, 0, μ 3] := by
  let hsum : ∑ i : Fin 4, (![1, 1, 1, 1] i) = 4 := by decide
  have i0 : (0 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have i1 : (1 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have i2 : (2 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨2, ⟨0, by decide⟩⟩) := by decide
  have i3 : (3 : Fin 4) = Fin.cast hsum (finSigmaFinEquiv ⟨3, ⟨0, by decide⟩⟩) := by decide
  ext x y
  fin_cases x <;> fin_cases y <;>
    rw [eval_jordanNormalMatrix_entry ![1, 1, 1, 1] μ hsum _ _ _ _ _ _
      (by first | exact i0 | exact i1 | exact i2 | exact i3)
      (by first | exact i0 | exact i1 | exact i2 | exact i3)] <;>
    simp

private theorem exists_perm_pair_last {μ : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j)
    (heq : μ i = μ j) :
    ∃ σ : Equiv.Perm (Fin 4), μ (σ 2) = μ (σ 3) := by
  have chk : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4),
      σ 2 = a → σ 3 = b → μ a = μ b → μ (σ 2) = μ (σ 3) :=
    fun _ _ _ ha hb h ↦ by rw [ha, hb]; exact h
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, chk _ 0 1 (by decide) (by decide) heq⟩
  · exact ⟨Equiv.swap 0 3, chk _ 2 0 (by decide) (by decide) heq.symm⟩
  · exact ⟨Equiv.swap 0 2, chk _ 0 3 (by decide) (by decide) heq⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, chk _ 0 1 (by decide) (by decide) heq.symm⟩
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 1 3, chk _ 2 1 (by decide) (by decide) heq.symm⟩
  · exact ⟨Equiv.swap 1 2, chk _ 1 3 (by decide) (by decide) heq⟩
  · exact ⟨Equiv.swap 0 3, chk _ 2 0 (by decide) (by decide) heq⟩
  · exact ⟨Equiv.swap 1 3, chk _ 2 1 (by decide) (by decide) heq⟩
  · exact absurd rfl hij
  · exact ⟨Equiv.refl _, heq⟩
  · exact ⟨Equiv.swap 0 2, chk _ 0 3 (by decide) (by decide) heq.symm⟩
  · exact ⟨Equiv.swap 1 2, chk _ 1 3 (by decide) (by decide) heq.symm⟩
  · exact ⟨Equiv.refl _, heq.symm⟩
  · exact absurd rfl hij

private theorem classify_split_case {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A)
    (hsplit : A.charpoly.Splits) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      (InPaperMD54MatrixList B ∨ InOmittedMD54MatrixList B) ∧ IsPropSimilar A B := by
  obtain ⟨p, r, μ, hsum, hr_pos, hsim⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top A
      (iSup_maxGenEigenspace_eq_top_of_splits A hsplit)
  have hJ_unit : IsUnit (Matrix.jordanNormalMatrix r μ hsum) := hsim.isUnit_iff.mp hA
  have hμ_ne : ∀ i, μ i ≠ 0 := jordanNormalMatrix_ne_zero hsum hr_pos hJ_unit
  have hp_le : p ≤ 4 := by
    have h1 : p = ∑ _i : Fin p, 1 := by simp
    have h2 : ∑ _i : Fin p, 1 ≤ ∑ i : Fin p, r i := Finset.sum_le_sum fun i _ ↦ hr_pos i
    omega
  have hp_pos : 0 < p := by
    by_contra hp0; have hpz : p = 0 := by omega
    subst hpz; simp at hsum
  let hsum13 : ∑ i : Fin 2, (![1, 3] i) = 4 := by decide
  let hsum22 : ∑ i : Fin 2, (![2, 2] i) = 4 := by decide
  let hsum112 : ∑ i : Fin 3, (![1, 1, 2] i) = 4 := by decide
  let hsum1111 : ∑ i : Fin 4, (![1, 1, 1, 1] i) = 4 := by decide
  interval_cases p
  · -- p = 1: single 4 × 4 Jordan block → mat54_10
    have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum hsim (inv_ne_zero (hμ_ne 0))
    have hJ : Matrix.jordanNormalMatrix r (fun i ↦ (μ 0)⁻¹ * μ i) hsum = mat54_10 := by
      rw [Matrix.jordanNormalMatrix_fin_one r _ hsum, inv_mul_cancel₀ (hμ_ne 0)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat54_10_def, Matrix.upperJordanBlock_apply]
    rw [hJ] at hps
    refine ⟨mat54_10, Or.inl ?_, hps⟩
    rw [inPaperMD54MatrixList_def]
    right; right; right; right; right; right; right; right; right; left; rfl
  · -- p = 2: block sizes {1, 3} or [2, 2]
    have hsum2 : r 0 + r 1 = 4 := by rw [← Fin.sum_univ_two, hsum]
    have hr0_pos := hr_pos 0; have hr1_pos := hr_pos 1
    rcases (by omega : ((r 0 = 1 ∧ r 1 = 3) ∨ (r 0 = 3 ∧ r 1 = 1)) ∨ (r 0 = 2 ∧ r 1 = 2)) with
      h13 | ⟨hr0, hr1⟩
    · have hperm : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
            (Matrix.jordanNormalMatrix ![1, 3] ![a, b] hsum13) := by
        rcases h13 with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
        · exact ⟨μ 0, μ 1, hμ_ne 0, hμ_ne 1,
            Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum13 (Equiv.refl (Fin 2))
              (fun i ↦ by fin_cases i <;> simp [hr0, hr1]) (fun i ↦ by fin_cases i <;> simp)⟩
        · exact ⟨μ 1, μ 0, hμ_ne 1, hμ_ne 0,
            Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum13 (Equiv.swap 0 1)
              (fun i ↦ by fin_cases i <;> simp [hr0, hr1])
              (fun i ↦ by fin_cases i <;> simp)⟩
      obtain ⟨a, b, ha, hb, hsimJ⟩ := hperm
      let lam := b⁻¹ * a
      have hlam0 : lam ≠ 0 := mul_ne_zero (inv_ne_zero hb) ha
      have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum13 (hsim.trans hsimJ)
        (inv_ne_zero hb)
      have hvec : (fun i : Fin 2 ↦ b⁻¹ * (![a, b] i)) = ![lam, 1] := by
        ext i; fin_cases i <;> simp [lam, inv_mul_cancel₀ hb]
      rw [hvec, jordanNormalMatrix_blocks_13] at hps
      by_cases hlam1 : lam = 1
      · rw [hlam1] at hps
        refine ⟨mat54_omitted_4, Or.inr ?_, hps⟩
        rw [inOmittedMD54MatrixList_def]; right; right; right; left; rfl
      · refine ⟨mat54_9 lam, Or.inl ?_, hps⟩
        rw [inPaperMD54MatrixList_def]
        right; right; right; right; right; right; right; right; left
        exact ⟨lam, hlam0, hlam1, rfl⟩
    · have hsimJ : Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
          (Matrix.jordanNormalMatrix ![2, 2] ![μ 0, μ 1] hsum22) :=
        Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum22 (Equiv.refl (Fin 2))
          (fun i ↦ by fin_cases i <;> simp [hr0, hr1]) (fun i ↦ by fin_cases i <;> simp)
      let lam := (μ 1)⁻¹ * μ 0
      have hlam0 : lam ≠ 0 := mul_ne_zero (inv_ne_zero (hμ_ne 1)) (hμ_ne 0)
      have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum22 (hsim.trans hsimJ)
        (inv_ne_zero (hμ_ne 1))
      have hvec : (fun i : Fin 2 ↦ (μ 1)⁻¹ * (![μ 0, μ 1] i)) = ![lam, 1] := by
        ext i; fin_cases i <;> simp [lam, inv_mul_cancel₀ (hμ_ne 1)]
      rw [hvec, jordanNormalMatrix_blocks_22] at hps
      by_cases hlam1 : lam = 1
      · rw [hlam1] at hps
        refine ⟨mat54_omitted_3, Or.inr ?_, hps⟩
        rw [inOmittedMD54MatrixList_def]; right; right; left; rfl
      · refine ⟨mat54_8 lam, Or.inl ?_, hps⟩
        rw [inPaperMD54MatrixList_def]
        right; right; right; right; right; right; right; left
        exact ⟨lam, hlam0, hlam1, rfl⟩
  · -- p = 3: block sizes {1, 1, 2}
    have hsum3 : r 0 + r 1 + r 2 = 4 := by rw [← Fin.sum_univ_three, hsum]
    have hr0_pos := hr_pos 0; have hr1_pos := hr_pos 1; have hr2_pos := hr_pos 2
    have hperm : ∃ a b d : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧
        Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
          (Matrix.jordanNormalMatrix ![1, 1, 2] ![a, b, d] hsum112) := by
      rcases (by omega : (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 2) ∨ (r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 1) ∨
          (r 0 = 2 ∧ r 1 = 1 ∧ r 2 = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨μ 0, μ 1, μ 2, hμ_ne 0, hμ_ne 1, hμ_ne 2,
          Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum112 (Equiv.refl (Fin 3))
            (fun i ↦ by fin_cases i <;> simp [h0, h1, h2]) (fun i ↦ by fin_cases i <;> simp)⟩
      · exact ⟨μ 0, μ 2, μ 1, hμ_ne 0, hμ_ne 2, hμ_ne 1,
          Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum112 (Equiv.swap 1 2)
            (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def])
            (fun i ↦ by fin_cases i <;> simp [Equiv.swap_apply_def])⟩
      · exact ⟨μ 2, μ 1, μ 0, hμ_ne 2, hμ_ne 1, hμ_ne 0,
          Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum112 (Equiv.swap 0 2)
            (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def])
            (fun i ↦ by fin_cases i <;> simp [Equiv.swap_apply_def])⟩
    obtain ⟨a, b, d, ha, hb, hd, hsimJ⟩ := hperm
    let lam₁ := d⁻¹ * a
    let lam₂ := d⁻¹ * b
    have hlam₁0 : lam₁ ≠ 0 := mul_ne_zero (inv_ne_zero hd) ha
    have hlam₂0 : lam₂ ≠ 0 := mul_ne_zero (inv_ne_zero hd) hb
    have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum112 (hsim.trans hsimJ)
      (inv_ne_zero hd)
    have hvec : (fun i : Fin 3 ↦ d⁻¹ * (![a, b, d] i)) = ![lam₁, lam₂, 1] := by
      ext i; fin_cases i <;> simp [lam₁, lam₂, inv_mul_cancel₀ hd]
    rw [hvec] at hps
    by_cases h1 : lam₁ = 1
    · by_cases h2 : lam₂ = 1
      · rw [h1, h2, jordanNormalMatrix_blocks_112] at hps
        refine ⟨mat54_omitted_2, Or.inr ?_, hps⟩
        rw [inOmittedMD54MatrixList_def]; right; left; rfl
      · have hswap : Matrix.IsSimilar
            (Matrix.jordanNormalMatrix ![1, 1, 2] ![lam₁, lam₂, 1] hsum112)
            (Matrix.jordanNormalMatrix ![1, 1, 2] ![lam₂, lam₁, 1] hsum112) :=
          Matrix.isSimilar_jordanNormalMatrix_equiv hsum112 hsum112 (Equiv.swap 0 1)
            (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
        have hps' := hps.trans (IsPropSimilar.of_isSimilar hswap)
        rw [h1, jordanNormalMatrix_blocks_112] at hps'
        refine ⟨mat54_omitted_1 lam₂, Or.inr ?_, hps'⟩
        rw [inOmittedMD54MatrixList_def]; left; exact ⟨lam₂, hlam₂0, h2, rfl⟩
    · by_cases h2 : lam₂ = 1
      · rw [h2, jordanNormalMatrix_blocks_112] at hps
        refine ⟨mat54_omitted_1 lam₁, Or.inr ?_, hps⟩
        rw [inOmittedMD54MatrixList_def]; left; exact ⟨lam₁, hlam₁0, h1, rfl⟩
      · rw [jordanNormalMatrix_blocks_112] at hps
        by_cases h12 : lam₁ = lam₂
        · rw [← h12] at hps
          refine ⟨mat54_7 lam₁, Or.inl ?_, hps⟩
          rw [inPaperMD54MatrixList_def]; right; right; right; right; right; right; left
          exact ⟨lam₁, hlam₁0, h1, rfl⟩
        · refine ⟨mat54_6 lam₁ lam₂, Or.inl ?_, hps⟩
          rw [inPaperMD54MatrixList_def]; right; right; right; right; right; left
          exact ⟨lam₁, lam₂, hlam₁0, h1, hlam₂0, h2, h12, rfl⟩
  · -- p = 4: diagonal [1, 1, 1, 1]
    have hsum4 : r 0 + r 1 + r 2 + r 3 = 4 := by rw [← Fin.sum_univ_four, hsum]
    have hall1 : ∀ u : Fin 4, (![1, 1, 1, 1] : Fin 4 → ℕ) u = 1 := fun u ↦ by
      fin_cases u <;> rfl
    have hr_all : ∀ i : Fin 4, r i = 1 := by
      have p0 := hr_pos 0; have p1 := hr_pos 1; have p2 := hr_pos 2; have p3 := hr_pos 3
      have hall : r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1 ∧ r 3 = 1 := by omega
      intro i; fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2
    have hsim1 : Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
        (Matrix.jordanNormalMatrix ![1, 1, 1, 1] μ hsum1111) :=
      Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum1111 (Equiv.refl (Fin 4))
        (fun i ↦ by rw [Equiv.refl_apply, hall1, hr_all]) (fun _ ↦ rfl)
    by_cases hinj : Function.Injective μ
    · have hc : (μ 3)⁻¹ ≠ 0 := inv_ne_zero (hμ_ne 3)
      let l₁ := (μ 3)⁻¹ * μ 0; let l₂ := (μ 3)⁻¹ * μ 1; let l₃ := (μ 3)⁻¹ * μ 2
      have hne_mul : ∀ {i j : Fin 4}, i ≠ j → (μ 3)⁻¹ * μ i ≠ (μ 3)⁻¹ * μ j := fun hij h ↦
        hij (hinj (mul_left_cancel₀ hc h))
      have hl₁_1 : l₁ ≠ 1 := by
        simpa [l₁, inv_mul_cancel₀ (hμ_ne 3)] using hne_mul (by decide : (0 : Fin 4) ≠ 3)
      have hl₂_1 : l₂ ≠ 1 := by
        simpa [l₂, inv_mul_cancel₀ (hμ_ne 3)] using hne_mul (by decide : (1 : Fin 4) ≠ 3)
      have hl₃_1 : l₃ ≠ 1 := by
        simpa [l₃, inv_mul_cancel₀ (hμ_ne 3)] using hne_mul (by decide : (2 : Fin 4) ≠ 3)
      have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum1111 (hsim.trans hsim1) hc
      rw [jordanNormalMatrix_blocks_1111] at hps
      have hmat : !![(μ 3)⁻¹ * μ 0, 0, 0, 0; 0, (μ 3)⁻¹ * μ 1, 0, 0;
          0, 0, (μ 3)⁻¹ * μ 2, 0; 0, 0, 0, (μ 3)⁻¹ * μ 3] = mat54_1 l₁ l₂ l₃ := by
        simp [mat54_1_def, l₁, l₂, l₃, inv_mul_cancel₀ (hμ_ne 3)]
      rw [hmat] at hps
      refine ⟨mat54_1 l₁ l₂ l₃, Or.inl ?_, hps⟩
      rw [inPaperMD54MatrixList_def]; left
      exact ⟨l₁, l₂, l₃, mul_ne_zero hc (hμ_ne 0), hl₁_1, mul_ne_zero hc (hμ_ne 1), hl₂_1,
        mul_ne_zero hc (hμ_ne 2), hl₃_1, hne_mul (by decide), hne_mul (by decide),
        hne_mul (by decide), rfl⟩
    · unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨i, j, heq, hij⟩ := hinj
      obtain ⟨σ, hσ23⟩ := exists_perm_pair_last hij heq
      let ν : Fin 4 → ℝ := fun k ↦ μ (σ k)
      have hsimσ : Matrix.IsSimilar (Matrix.jordanNormalMatrix ![1, 1, 1, 1] μ hsum1111)
          (Matrix.jordanNormalMatrix ![1, 1, 1, 1] ν hsum1111) :=
        Matrix.isSimilar_jordanNormalMatrix_equiv hsum1111 hsum1111 σ.symm
          (fun k ↦ by rw [hall1, hall1]) (fun k ↦ by simp [ν])
      have hc : (ν 3)⁻¹ ≠ 0 := inv_ne_zero (hμ_ne (σ 3))
      let x := (ν 3)⁻¹ * ν 0; let y := (ν 3)⁻¹ * ν 1
      have hx0 : x ≠ 0 := mul_ne_zero hc (hμ_ne (σ 0))
      have hy0 : y ≠ 0 := mul_ne_zero hc (hμ_ne (σ 1))
      have hps := isPropSimilar_of_isSimilar_jordanNormalMatrix hsum1111
        ((hsim.trans hsim1).trans hsimσ) hc
      have hvec : (fun k : Fin 4 ↦ (ν 3)⁻¹ * ν k) = ![x, y, 1, 1] := by
        ext k; fin_cases k
        · rfl
        · rfl
        · simp [ν, hσ23, inv_mul_cancel₀ (hμ_ne (σ 3))]
        · simp [ν, inv_mul_cancel₀ (hμ_ne (σ 3))]
      rw [hvec] at hps
      by_cases hx1 : x = 1
      · by_cases hy1 : y = 1
        · rw [hx1, hy1, jordanNormalMatrix_blocks_1111] at hps
          refine ⟨mat54_5, Or.inl ?_, hps⟩
          rw [inPaperMD54MatrixList_def]; right; right; right; right; left; rfl
        · have hswap : Matrix.IsSimilar
              (Matrix.jordanNormalMatrix ![1, 1, 1, 1] ![x, y, 1, 1] hsum1111)
              (Matrix.jordanNormalMatrix ![1, 1, 1, 1] ![y, x, 1, 1] hsum1111) :=
            Matrix.isSimilar_jordanNormalMatrix_equiv hsum1111 hsum1111 (Equiv.swap 0 1)
              (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
          have hps' := hps.trans (IsPropSimilar.of_isSimilar hswap)
          rw [hx1, jordanNormalMatrix_blocks_1111] at hps'
          refine ⟨mat54_4 y, Or.inl ?_, hps'⟩
          rw [inPaperMD54MatrixList_def]; right; right; right; left; exact ⟨y, hy0, hy1, rfl⟩
      · rw [jordanNormalMatrix_blocks_1111] at hps
        by_cases hy1 : y = 1
        · rw [hy1] at hps
          refine ⟨mat54_4 x, Or.inl ?_, hps⟩
          rw [inPaperMD54MatrixList_def]; right; right; right; left; exact ⟨x, hx0, hx1, rfl⟩
        · by_cases hxy : x = y
          · rw [← hxy] at hps
            refine ⟨mat54_3 x, Or.inl ?_, hps⟩
            rw [inPaperMD54MatrixList_def]; right; right; left; exact ⟨x, hx0, hx1, rfl⟩
          · refine ⟨mat54_2 x y, Or.inl ?_, hps⟩
            rw [inPaperMD54MatrixList_def]; right; left; exact ⟨x, y, hx0, hx1, hy0, hy1, hxy, rfl⟩

/-! ### 3. Two-dimensional invariant plane canonical basis helpers -/

private theorem linearIndependent_of_skew_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Module.End ℝ V) {u v : V} {μ : ℝ} (hμ : μ ≠ 0) (hu : u ≠ 0)
    (hDu : D u = μ • v) (hDv : D v = -(μ • u)) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have hD := congrArg D ha
  rw [map_add, map_smul, map_smul, hDu, hDv, map_zero] at hD
  have hD' : μ • (a 0 • v - a 1 • u) = 0 := by
    rw [← hD]
    module
  have hrel : a 0 • v - a 1 • u = 0 := (smul_eq_zero.mp hD').resolve_left hμ
  have hsq : (a 0 ^ 2 + a 1 ^ 2) • u = 0 := by
    have hcomb : (a 0 ^ 2 + a 1 ^ 2) • u =
        a 0 • (a 0 • u + a 1 • v) - a 1 • (a 0 • v - a 1 • u) := by module
    rw [hcomb, ha, hrel]; simp
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hu
  have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  intro i; fin_cases i <;> assumption

private theorem exists_basis_sim_rotation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hdim : Module.finrank ℝ V = 2) (f : Module.End ℝ V)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hquad : (f - lam • (1 : Module.End ℝ V)) ^ 2 + (μ ^ 2) • (1 : Module.End ℝ V) = 0) :
    ∃ b : Module.Basis (Fin 2) ℝ V, LinearMap.toMatrix b b f = !![lam, -μ; μ, lam] := by
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let D : Module.End ℝ V := f - lam • (1 : Module.End ℝ V)
  let v₁ : V := μ⁻¹ • D v₀
  have hD_sq : ∀ x : V, D (D x) = -((μ ^ 2) • x) := fun x ↦ by
    have hx := LinearMap.congr_fun hquad x
    change D (D x) + (μ ^ 2) • x = 0 at hx; exact eq_neg_of_add_eq_zero_left hx
  have hDv₀ : D v₀ = μ • v₁ := by dsimp only [v₁]; rw [smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
  have hDv₁ : D v₁ = -(μ • v₀) := by
    dsimp only [v₁]; rw [map_smul, hD_sq v₀, smul_neg, smul_smul, sq, inv_mul_cancel_left₀ hμ_ne]
  have hind := linearIndependent_of_skew_action D hμ_ne hv₀ hDv₀ hDv₁
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hdim])
  have hb0 : b 0 = v₀ := by simp [b]
  have hb1 : b 1 = v₁ := by simp [b]
  have hfv₀ : f v₀ = lam • v₀ + μ • v₁ := by
    have hfD : f v₀ = D v₀ + lam • v₀ := by simp [D]
    rw [hfD, hDv₀, add_comm]
  have hfv₁ : f v₁ = -μ • v₀ + lam • v₁ := by
    have hfD : f v₁ = D v₁ + lam • v₁ := by simp [D]
    rw [hfD, hDv₁, neg_smul]
  refine ⟨b, ?_⟩
  have hcol0 : (b.repr (f (b 0))) 0 = lam ∧ (b.repr (f (b 0))) 1 = μ := by
    rw [hb0, hfv₀, ← hb0, ← hb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; simp
  have hcol1 : (b.repr (f (b 1))) 0 = -μ ∧ (b.repr (f (b 1))) 1 = lam := by
    rw [hb1, hfv₁, ← hb0, ← hb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; simp
  ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j
  · exact hcol0.1
  · exact hcol1.1
  · exact hcol0.2
  · exact hcol1.2

private theorem exists_basis_diag_two_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (f : Module.End ℝ V)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (hchar : f.charpoly = (Polynomial.X - Polynomial.C lam₁) *
      (Polynomial.X - Polynomial.C lam₂)) :
    ∃ b : Module.Basis (Fin 2) ℝ V, LinearMap.toMatrix b b f = !![lam₁, 0; 0, lam₂] := by
  have heig₁ : f.HasEigenvalue lam₁ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar]; simp
  have heig₂ : f.HasEigenvalue lam₂ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar]; simp
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := heig₁.exists_hasEigenvector
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := heig₂.exists_hasEigenvector
  have hfv₀ : f v₀ = lam₁ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
  have hfv₁ : f v₁ = lam₂ • v₁ := Module.End.mem_eigenspace_iff.mp hv₁_mem
  have hind : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    have hf : (a 0 * (lam₁ - lam₂)) • v₀ = 0 := by
      calc (a 0 * (lam₁ - lam₂)) • v₀
          = a 0 • (lam₁ • v₀) + a 1 • (lam₂ • v₁) - lam₂ • (a 0 • v₀ + a 1 • v₁) := by module
        _ = f (a 0 • v₀ + a 1 • v₁) - lam₂ • (a 0 • v₀ + a 1 • v₁) := by
            rw [map_add, map_smul, map_smul, hfv₀, hfv₁]
        _ = 0 := by rw [ha, map_zero, smul_zero, sub_self]
    have ha0_mul : a 0 * (lam₁ - lam₂) = 0 := (smul_eq_zero.mp hf).resolve_right hv₀_ne
    have ha0 : a 0 = 0 := (mul_eq_zero.mp ha0_mul).resolve_right (sub_ne_zero.mpr hne)
    rw [ha0, zero_smul, zero_add] at ha
    have ha1 : a 1 = 0 := (smul_eq_zero.mp ha).resolve_right hv₁_ne
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hdim])
  have hb0 : b 0 = v₀ := by simp [b]
  have hb1 : b 1 = v₁ := by simp [b]
  refine ⟨b, ?_⟩
  have hcol0 : (b.repr (f (b 0))) 0 = lam₁ ∧ (b.repr (f (b 0))) 1 = 0 := by
    rw [hb0, hfv₀, ← hb0, map_smul, b.repr_self]; simp
  have hcol1 : (b.repr (f (b 1))) 0 = 0 ∧ (b.repr (f (b 1))) 1 = lam₂ := by
    rw [hb1, hfv₁, ← hb1, map_smul, b.repr_self]; simp
  ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j
  · exact hcol0.1
  · exact hcol1.1
  · exact hcol0.2
  · exact hcol1.2

private theorem exists_basis_rep_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (f : Module.End ℝ V) (lam : ℝ)
    (hchar : f.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2) :
    (∃ b : Module.Basis (Fin 2) ℝ V, LinearMap.toMatrix b b f = !![lam, 0; 0, lam]) ∨
      (∃ b : Module.Basis (Fin 2) ℝ V, LinearMap.toMatrix b b f = !![lam, 1; 0, lam]) := by
  let D : Module.End ℝ V := f - lam • (1 : Module.End ℝ V)
  have hD_sq : D ^ 2 = 0 := by
    have hch := f.aeval_self_charpoly; rw [hchar] at hch
    simpa [D, Algebra.algebraMap_eq_smul_one] using hch
  by_cases hD0 : D = 0
  · left
    let b : Module.Basis (Fin 2) ℝ V := (Module.finBasis ℝ V).reindex (finCongr hdim)
    have hfb : ∀ j : Fin 2, f (b j) = lam • b j := fun j ↦ by
      simpa [D, sub_eq_zero] using LinearMap.congr_fun hD0 (b j)
    refine ⟨b, ?_⟩
    ext i j; rw [LinearMap.toMatrix_apply, hfb j, map_smul, b.repr_self]
    fin_cases i <;> fin_cases j <;> simp
  · right
    have hex : ∃ v₁ : V, D v₁ ≠ 0 := by by_contra! hall; exact hD0 (LinearMap.ext hall)
    obtain ⟨v₁, hv₀_ne⟩ := hex
    let v₀ : V := D v₁
    have hDv₀ : D v₀ = 0 := by simpa [sq, v₀] using LinearMap.congr_fun hD_sq v₁
    have hind : LinearIndependent ℝ ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      rw [Fin.sum_univ_two] at ha
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have hD := congrArg D ha
      rw [map_add, map_smul, map_smul, hDv₀, smul_zero, zero_add, map_zero] at hD
      have ha1 : a 1 = 0 := (smul_eq_zero.mp hD).resolve_right hv₀_ne
      rw [ha1, zero_smul, add_zero] at ha
      have ha0 : a 0 = 0 := (smul_eq_zero.mp ha).resolve_right hv₀_ne
      intro i; fin_cases i <;> assumption
    let b : Module.Basis (Fin 2) ℝ V :=
      basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hdim])
    have hb0 : b 0 = v₀ := by simp [b]
    have hb1 : b 1 = v₁ := by simp [b]
    have hfv₀ : f v₀ = lam • v₀ := by
      have hfD : f v₀ = D v₀ + lam • v₀ := by simp [D]
      rw [hfD, hDv₀, zero_add]
    have hfv₁ : f v₁ = v₀ + lam • v₁ := by simp [D, v₀]
    refine ⟨b, ?_⟩
    have hcol0 : (b.repr (f (b 0))) 0 = lam ∧ (b.repr (f (b 0))) 1 = 0 := by
      rw [hb0, hfv₀, ← hb0, map_smul, b.repr_self]; simp
    have hcol1 : (b.repr (f (b 1))) 0 = 1 ∧ (b.repr (f (b 1))) 1 = lam := by
      rw [hb1, hfv₁, ← hb0, ← hb1, map_add, map_smul, b.repr_self, b.repr_self]; simp
    ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j
    · exact hcol0.1
    · exact hcol1.1
    · exact hcol0.2
    · exact hcol1.2

/-! ### 4. Repeated irreducible quadratic on `ℝ⁴` (Subcase 3b) -/

private theorem exists_basis_repeated_rot_four (g : Module.End ℝ (Fin 4 → ℝ))
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi)
    (hQ_sq : ((g - Real.cos φ • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ 2 +
      (Real.sin φ ^ 2) • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ 2 = 0) :
    (∃ b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ),
        LinearMap.toMatrix b b g = mat54_14 (Real.cos φ) (Real.sin φ) φ) ∨
      (∃ b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ),
        LinearMap.toMatrix b b g = mat54_omitted_5 φ) := by
  let c := Real.cos φ
  let s := Real.sin φ
  have hs_pos : 0 < s := Real.sin_pos_of_mem_Ioo hφ
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let D : Module.End ℝ (Fin 4 → ℝ) := g - c • (1 : Module.End ℝ (Fin 4 → ℝ))
  let Q : Module.End ℝ (Fin 4 → ℝ) := D ^ 2 + (s ^ 2) • (1 : Module.End ℝ (Fin 4 → ℝ))
  have hQ_sq' : Q ^ 2 = 0 := hQ_sq
  have hQ2 : ∀ x, Q (Q x) = 0 := fun x ↦ by
    have hx := LinearMap.congr_fun hQ_sq' x
    rwa [sq, mul_apply_eq_comp] at hx
  have hg_eq : ∀ x, g x = D x + c • x := fun x ↦ by simp [D]
  by_cases hQ0 : Q = 0
  · left
    have hD_sq : ∀ x, D (D x) = -((s ^ 2) • x) := fun x ↦ by
      have hx := LinearMap.congr_fun hQ0 x
      change D (D x) + (s ^ 2) • x = 0 at hx
      exact eq_neg_of_add_eq_zero_left hx
    let b₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have hb₀_ne : b₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    let b₁ : Fin 4 → ℝ := s⁻¹ • D b₀
    have hDb₀ : D b₀ = s • b₁ := by
      dsimp only [b₁]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hDb₁ : D b₁ = -(s • b₀) := by
      dsimp only [b₁]; rw [map_smul, hD_sq b₀, smul_neg, smul_smul, sq, inv_mul_cancel_left₀ hs_ne]
    have hind₀₁ := linearIndependent_of_skew_action D hs_ne hb₀_ne hDb₀ hDb₁
    let P₁ : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range ![b₀, b₁])
    have hP₁_dim : Module.finrank ℝ P₁ = 2 := by
      rw [finrank_span_eq_card hind₀₁, Fintype.card_fin]
    have hex_b₂ : ∃ b₂ : Fin 4 → ℝ, b₂ ∉ P₁ := by
      by_contra! hall
      have htop : P₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
      rw [htop, finrank_top, Module.finrank_fin_fun] at hP₁_dim
      omega
    obtain ⟨b₂, hb₂_notMem⟩ := hex_b₂
    let b₃ : Fin 4 → ℝ := s⁻¹ • D b₂
    have hDb₂ : D b₂ = s • b₃ := by
      dsimp only [b₃]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hDb₃ : D b₃ = -(s • b₂) := by
      dsimp only [b₃]; rw [map_smul, hD_sq b₂, smul_neg, smul_smul, sq, inv_mul_cancel_left₀ hs_ne]
    have hb₀_P₁ : b₀ ∈ P₁ := Submodule.subset_span ⟨0, rfl⟩
    have hb₁_P₁ : b₁ ∈ P₁ := Submodule.subset_span ⟨1, rfl⟩
    have hind : LinearIndependent ℝ ![b₀, b₁, b₂, b₃] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_four] at ha
      change a 0 • b₀ + a 1 • b₁ + a 2 • b₂ + a 3 • b₃ = 0 at ha
      have hw_P₁ : a 0 • b₀ + a 1 • b₁ ∈ P₁ :=
        P₁.add_mem (P₁.smul_mem _ hb₀_P₁) (P₁.smul_mem _ hb₁_P₁)
      have hDw_P₁ : D (a 0 • b₀ + a 1 • b₁) ∈ P₁ := by
        rw [map_add, map_smul, map_smul, hDb₀, hDb₁]
        exact P₁.add_mem (P₁.smul_mem _ (P₁.smul_mem _ hb₁_P₁))
          (P₁.smul_mem _ (P₁.neg_mem (P₁.smul_mem _ hb₀_P₁)))
      have hu_eq : a 2 • b₂ + a 3 • b₃ = -(a 0 • b₀ + a 1 • b₁) := by
        have hgrp : (a 0 • b₀ + a 1 • b₁) + (a 2 • b₂ + a 3 • b₃) = 0 := by
          rw [← ha]; abel
        exact eq_neg_of_add_eq_zero_right hgrp
      have hu_P₁ : a 2 • b₂ + a 3 • b₃ ∈ P₁ := hu_eq ▸ P₁.neg_mem hw_P₁
      have hDu : D (a 2 • b₂ + a 3 • b₃) = s • (a 2 • b₃ - a 3 • b₂) := by
        rw [map_add, map_smul, map_smul, hDb₂, hDb₃]
        module
      have hv_P₁ : a 2 • b₃ - a 3 • b₂ ∈ P₁ := by
        have hs_mem : s • (a 2 • b₃ - a 3 • b₂) ∈ P₁ := by
          rw [← hDu, hu_eq, map_neg]
          exact P₁.neg_mem hDw_P₁
        have hinv := P₁.smul_mem s⁻¹ hs_mem
        rwa [inv_smul_smul₀ hs_ne] at hinv
      have hsq_mem : (a 2 ^ 2 + a 3 ^ 2) • b₂ ∈ P₁ := by
        have hcomb : (a 2 ^ 2 + a 3 ^ 2) • b₂ =
            a 2 • (a 2 • b₂ + a 3 • b₃) - a 3 • (a 2 • b₃ - a 3 • b₂) := by
          module
        rw [hcomb]
        exact P₁.sub_mem (P₁.smul_mem _ hu_P₁) (P₁.smul_mem _ hv_P₁)
      have ha23_sq : a 2 ^ 2 + a 3 ^ 2 = 0 := by
        by_contra hne
        have hmem := P₁.smul_mem (a 2 ^ 2 + a 3 ^ 2)⁻¹ hsq_mem
        rw [inv_smul_smul₀ hne] at hmem
        exact hb₂_notMem hmem
      have ha2 : a 2 = 0 := by nlinarith [sq_nonneg (a 2), sq_nonneg (a 3)]
      have ha3 : a 3 = 0 := by nlinarith [sq_nonneg (a 2), sq_nonneg (a 3)]
      rw [ha2, ha3, zero_smul, zero_smul, add_zero, add_zero] at ha
      have ha01 := Fintype.linearIndependent_iff.mp hind₀₁ ![a 0, a 1]
        (by simpa [Fin.sum_univ_two] using ha)
      intro i; fin_cases i
      · exact ha01 0
      · exact ha01 1
      · exact ha2
      · exact ha3
    let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hind
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hb_at : b 0 = b₀ ∧ b 1 = b₁ ∧ b 2 = b₂ ∧ b 3 = b₃ := by simp [b]
    rcases hb_at with ⟨hb0, hb1, hb2, hb3⟩
    have hgb0 : g (b 0) = c • b 0 + s • b 1 := by rw [hb0, hg_eq, hDb₀, hb1, add_comm]
    have hgb1 : g (b 1) = -s • b 0 + c • b 1 := by rw [hb1, hg_eq, hDb₁, hb0, neg_smul]
    have hgb2 : g (b 2) = c • b 2 + s • b 3 := by rw [hb2, hg_eq, hDb₂, hb3, add_comm]
    have hgb3 : g (b 3) = -s • b 2 + c • b 3 := by rw [hb3, hg_eq, hDb₃, hb2, neg_smul]
    refine ⟨b, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · change (b.repr (g (b 0))) i = mat54_14 (Real.cos φ) (Real.sin φ) φ i 0
      rw [hgb0, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_14_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 1))) i = mat54_14 (Real.cos φ) (Real.sin φ) φ i 1
      rw [hgb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_14_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 2))) i = mat54_14 (Real.cos φ) (Real.sin φ) φ i 2
      rw [hgb2, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_14_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 3))) i = mat54_14 (Real.cos φ) (Real.sin φ) φ i 3
      rw [hgb3, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_14_def]
      fin_cases i <;> simp [c, s]
  · right
    have hex : ∃ b₂ : Fin 4 → ℝ, Q b₂ ≠ 0 := by
      by_contra! hall; exact hQ0 (LinearMap.ext hall)
    obtain ⟨b₂, hQb₂_ne⟩ := hex
    have h2s_ne : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    let b₁ : Fin 4 → ℝ := (2 * s)⁻¹ • Q b₂
    have hb₁_ne : b₁ ≠ 0 := smul_ne_zero (inv_ne_zero h2s_ne) hQb₂_ne
    have hQb₂ : Q b₂ = (2 * s) • b₁ := by
      dsimp only [b₁]; rw [smul_smul, mul_inv_cancel₀ h2s_ne, one_smul]
    let b₀ : Fin 4 → ℝ := -(s⁻¹ • D b₁)
    let b₃ : Fin 4 → ℝ := s⁻¹ • (D b₂ - b₀)
    have hDQ_comm : ∀ x, Q (D x) = D (Q x) := fun x ↦ by
      change D (D (D x)) + (s ^ 2) • D x = D (D (D x) + (s ^ 2) • x); rw [map_add, map_smul]
    have hQb₁ : Q b₁ = 0 := by dsimp only [b₁]; rw [map_smul, hQ2 b₂, smul_zero]
    have hQb₀ : Q b₀ = 0 := by
      dsimp only [b₀]; rw [map_neg, map_smul, hDQ_comm, hQb₁, map_zero, smul_zero, neg_zero]
    have hD2b₁ : D (D b₁) = -((s ^ 2) • b₁) := eq_neg_of_add_eq_zero_left hQb₁
    have hDb₁ : D b₁ = -(s • b₀) := by
      dsimp only [b₀]; rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hDb₀ : D b₀ = s • b₁ := by
      dsimp only [b₀]
      rw [map_neg, map_smul, hD2b₁, smul_neg, neg_neg, smul_smul, sq, inv_mul_cancel_left₀ hs_ne]
    have hb₀_ne : b₀ ≠ 0 := by
      intro h0
      rw [h0, smul_zero, neg_zero] at hDb₁; rw [hDb₁, map_zero] at hD2b₁
      exact hb₁_ne
        ((smul_eq_zero.mp (neg_eq_zero.mp hD2b₁.symm)).resolve_left (pow_ne_zero 2 hs_ne))
    have hind₀₁ := linearIndependent_of_skew_action D hs_ne hb₀_ne hDb₀ hDb₁
    have hDb₂ : D b₂ = b₀ + s • b₃ := by
      dsimp only [b₃]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul, add_sub_cancel]
    have hD2b₂ : D (D b₂) = (2 * s) • b₁ - (s ^ 2) • b₂ := eq_sub_of_add_eq hQb₂
    have hDb₃ : D b₃ = b₁ - s • b₂ := by
      dsimp only [b₃]; rw [map_smul, map_sub, hD2b₂, hDb₀]
      have halg : s⁻¹ • ((2 * s) • b₁ - (s ^ 2) • b₂ - s • b₁) = (s⁻¹ * s) • (b₁ - s • b₂) := by
        rw [sq]; module
      rw [halg, inv_mul_cancel₀ hs_ne, one_smul]
    have hQb₃ : Q b₃ = -((2 * s) • b₀) := by
      dsimp only [b₃]
      rw [map_smul, map_sub, hDQ_comm, hQb₀, sub_zero, hQb₂, map_smul, hDb₁, smul_smul]
      have hcoef : s⁻¹ * (2 * s) = 2 := by field_simp [hs_ne]
      rw [hcoef]; module
    have hind : LinearIndependent ℝ ![b₀, b₁, b₂, b₃] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      rw [Fin.sum_univ_four] at ha
      change a 0 • b₀ + a 1 • b₁ + a 2 • b₂ + a 3 • b₃ = 0 at ha
      have hQ := congrArg Q ha
      simp only [map_add, map_smul, hQb₀, hQb₁, hQb₂, hQb₃, smul_zero, zero_add, map_zero] at hQ
      have hQ' : (2 * s) • ((-a 3) • b₀ + a 2 • b₁) = 0 := by rw [← hQ]; module
      have hrel := (smul_eq_zero.mp hQ').resolve_left h2s_ne
      have ha32 := Fintype.linearIndependent_iff.mp hind₀₁ ![-a 3, a 2]
        (by simpa [Fin.sum_univ_two] using hrel)
      have ha3 : a 3 = 0 := neg_eq_zero.mp (ha32 0)
      have ha2 : a 2 = 0 := ha32 1
      rw [ha2, ha3, zero_smul, zero_smul, add_zero, add_zero] at ha
      have ha01 := Fintype.linearIndependent_iff.mp hind₀₁ ![a 0, a 1]
        (by simpa [Fin.sum_univ_two] using ha)
      intro i; fin_cases i
      · exact ha01 0
      · exact ha01 1
      · exact ha2
      · exact ha3
    let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hind
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hb_at : b 0 = b₀ ∧ b 1 = b₁ ∧ b 2 = b₂ ∧ b 3 = b₃ := by simp [b]
    rcases hb_at with ⟨hb0, hb1, hb2, hb3⟩
    have hgb0 : g (b 0) = c • b 0 + s • b 1 := by rw [hb0, hg_eq, hDb₀, hb1, add_comm]
    have hgb1 : g (b 1) = -s • b 0 + c • b 1 := by rw [hb1, hg_eq, hDb₁, hb0, neg_smul]
    have hgb2 : g (b 2) = b 0 + c • b 2 + s • b 3 := by rw [hb2, hg_eq, hDb₂, hb0, hb3]; abel
    have hgb3 : g (b 3) = b 1 - s • b 2 + c • b 3 := by rw [hb3, hg_eq, hDb₃, hb1, hb2]
    refine ⟨b, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · change (b.repr (g (b 0))) i = mat54_omitted_5 φ i 0
      rw [hgb0, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_omitted_5_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 1))) i = mat54_omitted_5 φ i 1
      rw [hgb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self, mat54_omitted_5_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 2))) i = mat54_omitted_5 φ i 2
      rw [hgb2, map_add, map_add, map_smul, map_smul, b.repr_self, b.repr_self, b.repr_self,
        mat54_omitted_5_def]
      fin_cases i <;> simp [c, s]
    · change (b.repr (g (b 3))) i = mat54_omitted_5 φ i 3
      rw [hgb3, sub_eq_add_neg, ← neg_smul, map_add, map_add, map_smul, map_smul,
        b.repr_self, b.repr_self, b.repr_self, mat54_omitted_5_def]
      fin_cases i <;> simp [c, s]

/-! ### 5. Main exhaustive classification theorem -/

/-- **Exhaustive classification of $\mathrm{GL}_4(\mathbb{R})$ up to proportional similarity.**
Every invertible $4 \times 4$ real matrix $A$ is proportionally similar to at least one matrix in
`InPaperMD54MatrixList` or `InOmittedMD54MatrixList`. -/
theorem exists_isPropSimilar_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsUnit A) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      (InPaperMD54MatrixList B ∨ InOmittedMD54MatrixList B) ∧ IsPropSimilar A B := by
  classical
  let f : Module.End ℝ (Fin 4 → ℝ) := A.mulVecLin
  obtain ⟨Q, hQ_irr, hQ_fac⟩ := LinearMap.exists_charpoly_eq_prod_linear_mul_quadratics f
  have hdeg_sum : f.charpoly.roots.card + 2 * Q.card = 4 := by
    have hdeg := congrArg Polynomial.natDegree hQ_fac
    have hprod1_ne : (f.charpoly.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod ≠ 0 :=
      (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r).ne_zero
    have hprod2_monic : Q.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic Q id (fun q hq ↦ (hQ_irr q hq).1)
    rw [f.charpoly_natDegree, Module.finrank_fin_fun,
      Polynomial.natDegree_mul hprod1_ne hprod2_monic.ne_zero,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hdeg
    have hQ_deg : Q.prod.natDegree = 2 * Q.card := by
      rw [Polynomial.natDegree_multiset_prod_of_monic (t := Q) (fun q hq ↦ (hQ_irr q hq).1)]
      have hmap : Q.map Polynomial.natDegree = Multiset.replicate Q.card 2 :=
        Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ by
          obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
          exact (hQ_irr q hq).2.2⟩
      rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    omega
  have hQ_le : Q.card ≤ 2 := by omega
  interval_cases hQc : Q.card
  · -- Case 1: 0 irreducible quadratics (4 real roots counted with multiplicity)
    have hQ_emp : Q = 0 := Multiset.card_eq_zero.mp hQc
    rw [hQ_emp, Multiset.prod_zero, mul_one] at hQ_fac
    have hsplit : A.charpoly.Splits := by
      rw [← Matrix.charpoly_mulVecLin A]
      change f.charpoly.Splits; rw [hQ_fac]
      exact Polynomial.Splits.multisetProd fun p hp ↦ by
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.Splits.X_sub_C r
    exact classify_split_case hA hsplit
  · -- Case 2: 1 irreducible quadratic + 2 real roots
    have hroots2 : f.charpoly.roots.card = 2 := by omega
    obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp hQc
    obtain ⟨r₁, r₂, hr_eq⟩ := Multiset.card_eq_two.mp hroots2
    have hq_info := hQ_irr q (Multiset.mem_singleton_self q)
    have hA_char : A.charpoly =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * q := by
      rw [← Matrix.charpoly_mulVecLin A]; change f.charpoly = _
      rw [hQ_fac, hr_eq]; simp [Multiset.insert_eq_cons, mul_assoc]
    have hr₁_ne : r₁ ≠ 0 := root_ne_zero_of_isUnit hA (by
      rw [← Matrix.charpoly_mulVecLin A]; change r₁ ∈ f.charpoly.roots; simp [hr_eq])
    have hr₂_ne : r₂ ≠ 0 := root_ne_zero_of_isUnit hA (by
      rw [← Matrix.charpoly_mulVecLin A]; change r₂ ∈ f.charpoly.roots; simp [hr_eq])
    have hq_quad := monic_quadratic_eq_sum_coeff hq_info.1 hq_info.2.2
    have hdisc : q.coeff 1 ^ 2 - 4 * q.coeff 0 < 0 :=
      Polynomial.irreducible_quadratic_iff_discriminant_neg.mp (hq_quad ▸ hq_info.2.1)
    obtain ⟨rad, hrad_pos, φ, hφ_mem, hb_eq, hc_eq⟩ := exists_polar_of_discriminant_neg hdisc
    have hrad_ne : rad ≠ 0 := hrad_pos.ne'
    have hinv_ne : rad⁻¹ ≠ 0 := inv_ne_zero hrad_ne
    let C := rad⁻¹ • A
    let g : Module.End ℝ (Fin 4 → ℝ) := C.mulVecLin
    let lam₁ : ℝ := rad⁻¹ * r₁; let lam₂ : ℝ := rad⁻¹ * r₂
    have hlam₁_ne : lam₁ ≠ 0 := mul_ne_zero hinv_ne hr₁_ne
    have hlam₂_ne : lam₂ ≠ 0 := mul_ne_zero hinv_ne hr₂_ne
    let q₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos φ) * Polynomial.X + 1
    let p_lin : ℝ[X] := (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂)
    obtain ⟨hq₁_mon, hq₁_irr, hq₁_deg, hq₁_sq⟩ := unit_rot_poly_props hφ_mem (q₁ := q₁) rfl
    have hg_char : g.charpoly = q₁ * p_lin := by
      let ψ : ℝ[X] →ₐ[ℝ] ℝ[X] := Polynomial.aeval (Polynomial.C rad⁻¹⁻¹ * Polynomial.X : ℝ[X])
      let q_raw : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
        Polynomial.C (rad ^ 2)
      rw [Matrix.charpoly_mulVecLin C, charpoly_smul_matrix A hinv_ne, hA_char, hq_quad,
        hb_eq, hc_eq]
      change Polynomial.C rad⁻¹ ^ 4 *
        ψ ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * q_raw) = _
      rw [map_mul, map_mul]
      have hexp : Polynomial.C rad⁻¹ ^ 4 *
          (ψ (Polynomial.X - Polynomial.C r₁) * ψ (Polynomial.X - Polynomial.C r₂) * ψ q_raw) =
          (Polynomial.C rad⁻¹ * ψ (Polynomial.X - Polynomial.C r₁)) *
            (Polynomial.C rad⁻¹ * ψ (Polynomial.X - Polynomial.C r₂)) *
            (Polynomial.C rad⁻¹ ^ 2 * ψ q_raw) := by ring
      rw [hexp, scale_linear_factor hinv_ne r₁, scale_linear_factor hinv_ne r₂,
        scale_quadratic_factor hinv_ne]
      have hcb : rad⁻¹ * (-2 * rad * Real.cos φ) = -(2 * Real.cos φ) := by field_simp [hrad_ne]
      have hcd : rad⁻¹ ^ 2 * rad ^ 2 = 1 := by field_simp [hrad_ne]
      rw [hcb, hcd, Polynomial.C_neg, Polynomial.C_1, neg_mul, ← sub_eq_add_neg]
      dsimp only [q₁, p_lin, lam₁, lam₂]; ring
    have hp_deg : p_lin.natDegree = 2 := by
      dsimp only [p_lin]
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C lam₁).ne_zero
        (Polynomial.monic_X_sub_C lam₂).ne_zero, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C]
    have hcop : IsCoprime q₁ p_lin := by
      have hnot_root : ∀ t : ℝ, ¬ q₁.IsRoot t := fun t ht ↦ by
        rw [Polynomial.IsRoot.def, hq₁_sq] at ht
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at ht
        nlinarith [sq_nonneg (t - Real.cos φ), sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hφ_mem)]
      have hc1 : IsCoprime q₁ (Polynomial.X - Polynomial.C lam₁) :=
        ((Irreducible.coprime_iff_not_dvd (Polynomial.irreducible_X_sub_C lam₁)).mpr
          fun hd ↦ hnot_root lam₁ (Polynomial.dvd_iff_isRoot.mp hd)).symm
      have hc2 : IsCoprime q₁ (Polynomial.X - Polynomial.C lam₂) :=
        ((Irreducible.coprime_iff_not_dvd (Polynomial.irreducible_X_sub_C lam₂)).mpr
          fun hd ↦ hnot_root lam₂ (Polynomial.dvd_iff_isRoot.mp hd)).symm
      exact hc1.mul_right hc2
    obtain ⟨hcompl, hg₁_char, hg₂_char, hdim₁, hdim₂⟩ :=
      isCompl_and_charpoly_restrict_of_mul g hq₁_mon hcop hg_char
    rw [hq₁_deg] at hdim₁; rw [hp_deg] at hdim₂
    let g₁ := g.restrict (invt_ker_aeval g q₁)
    let g₂ := g.restrict (invt_ker_aeval g p_lin)
    have hg₁_quad : (g₁ - Real.cos φ • (1 : Module.End ℝ _)) ^ 2 +
        (Real.sin φ ^ 2) • (1 : Module.End ℝ _) = 0 := by
      have hchar₁ := hg₁_char.trans hq₁_sq
      have hch₁ := g₁.aeval_self_charpoly
      rw [hchar₁] at hch₁
      simpa [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow] using hch₁
    obtain ⟨b₁, hb₁⟩ := exists_basis_plane_rotation hdim₁ g₁ hφ_mem hg₁_quad
    by_cases hlam_eq : lam₁ = lam₂
    · have hg₂_sq : g₂.charpoly = (Polynomial.X - Polynomial.C lam₁) ^ 2 := by
        rw [hg₂_char]; dsimp only [p_lin]; rw [← hlam_eq, sq]
      rcases exists_basis_rep_two hdim₂ g₂ lam₁ hg₂_sq with ⟨b₂, hb₂⟩ | ⟨b₂, hb₂⟩
      · have hsimC : Matrix.IsSimilar C (mat54_12 lam₁ φ) :=
          isSimilar_fromBlocks_of_isCompl hcompl _ _ b₁ b₂ hb₁ hb₂
            (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
        refine ⟨mat54_12 lam₁ φ, Or.inl ?_,
          isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
        rw [inPaperMD54MatrixList_def]
        right; right; right; right; right; right; right; right; right; right; right; left
        exact ⟨lam₁, φ, hlam₁_ne, hφ_mem, rfl⟩
      · have hsimC : Matrix.IsSimilar C (mat54_13 lam₁ φ) :=
          isSimilar_fromBlocks_of_isCompl hcompl _ _ b₁ b₂ hb₁ hb₂
            (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
        refine ⟨mat54_13 lam₁ φ, Or.inl ?_,
          isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
        rw [inPaperMD54MatrixList_def]
        right; right; right; right; right; right; right; right; right; right; right; right; left
        exact ⟨lam₁, φ, hlam₁_ne, hφ_mem, rfl⟩
    · obtain ⟨b₂, hb₂⟩ := exists_basis_diag_two_of_ne hdim₂ g₂ hlam_eq hg₂_char
      have hsimC : Matrix.IsSimilar C (mat54_11 lam₁ lam₂ φ) :=
        isSimilar_fromBlocks_of_isCompl hcompl _ _ b₁ b₂ hb₁ hb₂
          (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      refine ⟨mat54_11 lam₁ lam₂ φ, Or.inl ?_,
        isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
      rw [inPaperMD54MatrixList_def]
      right; right; right; right; right; right; right; right; right; right; left
      exact ⟨lam₁, lam₂, φ, hlam₁_ne, hlam₂_ne, hlam_eq, hφ_mem, rfl⟩
  · -- Case 3: 2 irreducible quadratics
    have hroots0 : f.charpoly.roots = 0 := Multiset.card_eq_zero.mp (by omega)
    obtain ⟨qa, qb, hQ_eq⟩ := Multiset.card_eq_two.mp hQc
    have hqa_info := hQ_irr qa (by simp [hQ_eq])
    have hqb_info := hQ_irr qb (by simp [hQ_eq])
    have hA_char : A.charpoly = qa * qb := by
      rw [← Matrix.charpoly_mulVecLin A]; change f.charpoly = _
      rw [hQ_fac, hroots0, hQ_eq]; simp [Multiset.insert_eq_cons]
    have hqa_quad := monic_quadratic_eq_sum_coeff hqa_info.1 hqa_info.2.2
    have hqb_quad := monic_quadratic_eq_sum_coeff hqb_info.1 hqb_info.2.2
    have hdisc_a : qa.coeff 1 ^ 2 - 4 * qa.coeff 0 < 0 :=
      Polynomial.irreducible_quadratic_iff_discriminant_neg.mp (hqa_quad ▸ hqa_info.2.1)
    have hdisc_b : qb.coeff 1 ^ 2 - 4 * qb.coeff 0 < 0 :=
      Polynomial.irreducible_quadratic_iff_discriminant_neg.mp (hqb_quad ▸ hqb_info.2.1)
    obtain ⟨rad, hrad_pos, φ, hφ_mem, hb_eq, hc_eq⟩ := exists_polar_of_discriminant_neg hdisc_a
    have hrad_ne : rad ≠ 0 := hrad_pos.ne'
    have hinv_ne : rad⁻¹ ≠ 0 := inv_ne_zero hrad_ne
    let C := rad⁻¹ • A
    let g : Module.End ℝ (Fin 4 → ℝ) := C.mulVecLin
    let q₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos φ) * Polynomial.X + 1
    let b₂_coeff : ℝ := rad⁻¹ * qb.coeff 1
    let d₂_coeff : ℝ := rad⁻¹ ^ 2 * qb.coeff 0
    let q₂ : ℝ[X] :=
      Polynomial.X ^ 2 + Polynomial.C b₂_coeff * Polynomial.X + Polynomial.C d₂_coeff
    obtain ⟨hq₁_mon, hq₁_irr, hq₁_deg, hq₁_sq⟩ := unit_rot_poly_props hφ_mem (q₁ := q₁) rfl
    have hg_char : g.charpoly = q₁ * q₂ := by
      let ψ : ℝ[X] →ₐ[ℝ] ℝ[X] := Polynomial.aeval (Polynomial.C rad⁻¹⁻¹ * Polynomial.X : ℝ[X])
      let qa_raw : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
        Polynomial.C (rad ^ 2)
      let qb_raw : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (qb.coeff 1) * Polynomial.X +
        Polynomial.C (qb.coeff 0)
      rw [Matrix.charpoly_mulVecLin C, charpoly_smul_matrix A hinv_ne, hA_char, hqa_quad,
        hqb_quad, hb_eq, hc_eq]
      change Polynomial.C rad⁻¹ ^ 4 * ψ (qa_raw * qb_raw) = _; rw [map_mul]
      have hexp : Polynomial.C rad⁻¹ ^ 4 * (ψ qa_raw * ψ qb_raw) =
          (Polynomial.C rad⁻¹ ^ 2 * ψ qa_raw) * (Polynomial.C rad⁻¹ ^ 2 * ψ qb_raw) := by ring
      rw [hexp, scale_quadratic_factor hinv_ne, scale_quadratic_factor hinv_ne]
      have hcb : rad⁻¹ * (-2 * rad * Real.cos φ) = -(2 * Real.cos φ) := by field_simp [hrad_ne]
      have hcd : rad⁻¹ ^ 2 * rad ^ 2 = 1 := by field_simp [hrad_ne]
      rw [hcb, hcd, Polynomial.C_neg, Polynomial.C_1, neg_mul, ← sub_eq_add_neg]
    by_cases hq_eq : q₁ = q₂
    · -- Subcase 3b: q₁ = q₂ (repeated irreducible quadratic factor)
      rw [← hq_eq, ← sq] at hg_char
      have hQ_sq : ((g - Real.cos φ • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ 2 +
          (Real.sin φ ^ 2) • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ 2 = 0 := by
        have hchar_sq : g.charpoly = ((Polynomial.X - Polynomial.C (Real.cos φ)) ^ 2 +
            Polynomial.C (Real.sin φ ^ 2)) ^ 2 := by
          rw [hg_char, hq₁_sq]
        have hch := g.aeval_self_charpoly
        rw [hchar_sq] at hch
        simpa [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow] using hch
      rcases exists_basis_repeated_rot_four g hφ_mem hQ_sq with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hsimC := isSimilar_of_toMatrix_eq b hb
        refine ⟨mat54_14 (Real.cos φ) (Real.sin φ) φ, Or.inl ?_,
          isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
        rw [inPaperMD54MatrixList_def]
        right; right; right; right; right; right; right; right; right; right; right; right; right
        exact ⟨Real.cos φ, Real.sin φ, φ, Real.sin_pos_of_mem_Ioo hφ_mem, hφ_mem, rfl⟩
      · have hsimC := isSimilar_of_toMatrix_eq b hb
        refine ⟨mat54_omitted_5 φ, Or.inr ?_,
          isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
        rw [inOmittedMD54MatrixList_def]; right; right; right; right; exact ⟨φ, hφ_mem, rfl⟩
    · -- Subcase 3a: q₁ ≠ q₂ (coprime irreducible quadratic factors)
      have hdisc₂ : b₂_coeff ^ 2 - 4 * d₂_coeff < 0 := by
        have hscale : b₂_coeff ^ 2 - 4 * d₂_coeff =
            rad⁻¹ ^ 2 * (qb.coeff 1 ^ 2 - 4 * qb.coeff 0) := by
          dsimp only [b₂_coeff, d₂_coeff]; ring
        rw [hscale]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hinv_ne) hdisc_b
      have hq₂_mon : q₂.Monic := Polynomial.monic_quadratic_add b₂_coeff d₂_coeff
      have hq₂_deg : q₂.natDegree = 2 := Polynomial.natDegree_quadratic_add b₂_coeff d₂_coeff
      have hcop : IsCoprime q₁ q₂ := by
        refine (Irreducible.coprime_iff_not_dvd hq₁_irr).mpr fun hdvd ↦ hq_eq ?_
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq₁_mon hq₂_mon hdvd
          (by rw [hq₁_deg, hq₂_deg])).symm
      obtain ⟨hcompl, hg₁_char, hg₂_char, hdim₁, hdim₂⟩ :=
        isCompl_and_charpoly_restrict_of_mul g hq₁_mon hcop hg_char
      rw [hq₁_deg] at hdim₁; rw [hq₂_deg] at hdim₂
      let g₁ := g.restrict (invt_ker_aeval g q₁)
      let g₂ := g.restrict (invt_ker_aeval g q₂)
      have hg₁_quad : (g₁ - Real.cos φ • (1 : Module.End ℝ _)) ^ 2 +
          (Real.sin φ ^ 2) • (1 : Module.End ℝ _) = 0 := by
        have hchar₁ := hg₁_char.trans hq₁_sq
        have hch₁ := g₁.aeval_self_charpoly; rw [hchar₁] at hch₁
        simpa [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow] using hch₁
      obtain ⟨b₁, hb₁⟩ := exists_basis_plane_rotation hdim₁ g₁ hφ_mem hg₁_quad
      let lam : ℝ := -b₂_coeff / 2
      have hμ_sq_pos : 0 < d₂_coeff - lam ^ 2 := by dsimp only [lam]; linarith
      let μ : ℝ := Real.sqrt (d₂_coeff - lam ^ 2)
      have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ_sq_pos
      have hμ_sq : μ ^ 2 = d₂_coeff - lam ^ 2 := Real.sq_sqrt hμ_sq_pos.le
      have hq₂_sq : q₂ = (Polynomial.X - Polynomial.C lam) ^ 2 + Polynomial.C (μ ^ 2) := by
        have hb₂_lam : b₂_coeff = -2 * lam := by dsimp only [lam]; ring
        have hd₂_lam : d₂_coeff = lam ^ 2 + μ ^ 2 := by linarith
        simp only [q₂, hb₂_lam, hd₂_lam, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_mul,
          Polynomial.C_neg, Polynomial.C_ofNat]
        ring
      have hg₂_quad : (g₂ - lam • (1 : Module.End ℝ _)) ^ 2 +
          (μ ^ 2) • (1 : Module.End ℝ _) = 0 := by
        have hchar₂ := hg₂_char.trans hq₂_sq
        have hch₂ := g₂.aeval_self_charpoly; rw [hchar₂] at hch₂
        simpa [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow] using hch₂
      obtain ⟨b₂, hb₂⟩ := exists_basis_sim_rotation hdim₂ g₂ lam hμ_pos hg₂_quad
      have hsimC : Matrix.IsSimilar C (mat54_14 lam μ φ) :=
        isSimilar_fromBlocks_of_isCompl hcompl _ _ b₁ b₂ hb₁ hb₂
          (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      refine ⟨mat54_14 lam μ φ, Or.inl ?_,
        isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hinv_ne, hsimC⟩⟩
      rw [inPaperMD54MatrixList_def]
      right; right; right; right; right; right; right; right; right; right; right; right; right
      exact ⟨lam, μ, φ, hμ_pos, hφ_mem, rfl⟩

end Papers.arxiv_1504_04431
