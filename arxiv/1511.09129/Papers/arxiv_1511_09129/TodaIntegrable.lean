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

public import Papers.arxiv_1511_09129.Geronimus
public import Papers.arxiv_1511_09129.TodaBaker
public import Papers.arxiv_1511_09129.TodaBilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cauchy-Kernel Baker Representations

This module formalizes the Cauchy-kernel Gram series and compactly supported Borel measure integral
representations of the second Baker and first adjoint Baker functions (Theorem 4.1(3)–(4), Eqs.
`\eqref{eq:Baker2}` and `\eqref{eq:Baker1*}`) from Subsection 4.2 of Gerardo Ariznabarreta and
Manuel Mañas, *Linear spectral transformations for multivariate orthogonal polynomials and
multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `baker₁Series`, `adjBaker₂Series`: formal multivariate power series of `Ψ₁(t, x)` and
  `Ψ₂*(t, x)`.
* `baker₂_eq_tsumVec_gram_of_bound`, `baker₂_eq_tsumVec_gram`, `baker₂_eq_gramVecSeries_of_bound`,
  `baker₂_eq_gramVecSeries`: Gram-sum and Cauchy-kernel Gram series representations of `Ψ₂(t, z)`.
* `adjBaker₁_eq_tsumVec_gram_of_bound`, `adjBaker₁_eq_tsumVec_gram`,
  `adjBaker₁_eq_gramSeriesVec_of_bound`, `adjBaker₁_eq_gramSeriesVec`: Gram-sum and Cauchy-kernel
  Gram series representations of `Ψ₁*(t, z)`.
* `isExpBoundedMat_momentMat_of_ae_abs_le`, `baker₂_eq_integral_cauchyKernel`,
  `adjBaker₁_eq_integral_cauchyKernel`: exponential moment-matrix bound and compactly supported
  Borel measure Cauchy-kernel integral representations of `Ψ₂(t, z)` and `Ψ₁*(t, z)`.

## Source correspondence

* `main.tex`, Subsection 4.2, Theorem 4.1 (`\label{eq:Baker2}`,
  `\label{eq:Baker1*}`, lines 2088–2134): Cauchy-kernel Gram series and Borel measure integral
  representations of `Ψ₂(t, z)` and `Ψ₁*(t, z)`.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Internal matrix, series, and calculus helpers -/

private theorem card_gradeIdx_le_two_pow (D m : ℕ) :
    Fintype.card (GradeIdx D m) ≤ (2 ^ D) ^ m := by
  let emb : GradeIdx D m ↪ (Fin D → Fin (m + 1)) :=
    ⟨fun α i ↦ ⟨α.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans α.sum_val.le)⟩,
     fun α β h ↦ GradeIdx.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))⟩
  calc Fintype.card (GradeIdx D m) ≤ Fintype.card (Fin D → Fin (m + 1)) :=
        Fintype.card_le_of_injective emb emb.injective
    _ = (m + 1) ^ D := by simp
    _ ≤ (2 ^ m) ^ D := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) D
    _ = (2 ^ D) ^ m := by rw [← pow_mul, mul_comm, pow_mul]

private theorem norm_monomialEvalVec_eq_prod {D : ℕ} (z : Fin D → ℂ) (k : ℕ) (α : GradeIdx D k) :
    ‖monomialEvalVec z k α‖ = ∏ i : Fin D, ‖z i‖ ^ α.val i := by
  rw [monomialEvalVec_eq_prod, norm_prod]; exact Finset.prod_congr rfl fun i _ ↦ norm_pow _ _

private theorem norm_monomialStarVec_eq_prod {D : ℕ} (z : Fin D → ℂ) (l : ℕ) (β : GradeIdx D l) :
    ‖monomialStarVec z l β‖ = ∏ i : Fin D, ‖z i‖ ^ (-(β.val i : ℤ) - 1) := by
  change ‖(∏ i : Fin D, (z i)⁻¹) * monomialEvalVec (fun i ↦ (z i)⁻¹) l β‖ = _
  rw [norm_mul, norm_prod, norm_monomialEvalVec_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [norm_inv]
  rw [hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, inv_pow]

private theorem matrix_tsum_apply {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem lower_mul_vacuumWave_row_summable {D : ℕ} {L : GradedBlockMat D ℂ}
    (hL : L.IsLowerTriangular) {s : TimeSeq D} (hs : IsEntireTime s)
    {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (α : GradeIdx D k) :
    Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖(L.mul (vacuumWave s)) k m α γ‖) * R ^ m := by
  have hR0 : 0 ≤ R := by linarith
  have hterm : ∀ r ∈ Finset.range (k + 1), ∀ δ : GradeIdx D r,
      Summable fun m : ℕ ↦
        ‖L k r α δ‖ * ((∑ γ : GradeIdx D m, ‖vacuumWave s r m δ γ‖) * R ^ m) :=
    fun r _ δ ↦ (vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl) (hs R hR0) r δ).1.mul_left _
  have hmaj : Summable fun m : ℕ ↦ ∑ r ∈ Finset.range (k + 1), ∑ δ : GradeIdx D r,
      ‖L k r α δ‖ * ((∑ γ : GradeIdx D m, ‖vacuumWave s r m δ γ‖) * R ^ m) :=
    summable_sum fun r hr ↦ summable_sum (s := Finset.univ) fun δ _ ↦ hterm r hr δ
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hR0 _))
    (fun m ↦ ?_) hmaj
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL]
  calc (∑ γ : GradeIdx D m, ‖(∑ r ∈ Finset.range (k + 1), L k r * vacuumWave s r m) α γ‖) * R ^ m
      ≤ (∑ γ : GradeIdx D m, ∑ r ∈ Finset.range (k + 1), ∑ δ : GradeIdx D r,
          ‖L k r α δ‖ * ‖vacuumWave s r m δ γ‖) * R ^ m := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun γ _ ↦ ?_) (pow_nonneg hR0 _)
        rw [Matrix.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ norm_mul_le _ _))
    _ = ∑ r ∈ Finset.range (k + 1), ∑ δ : GradeIdx D r,
          ‖L k r α δ‖ * ((∑ γ : GradeIdx D m, ‖vacuumWave s r m δ γ‖) * R ^ m) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [← Finset.mul_sum, mul_assoc]

private theorem norm_monomialStarVec_le_of_exterior {D : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, R₀ < ‖z i‖) (l : ℕ) (β : GradeIdx D l) :
    ‖monomialStarVec z l β‖ ≤ R₀⁻¹ ^ D * R₀⁻¹ ^ l := by
  have hp : (∏ i : Fin D, (R₀⁻¹ * R₀⁻¹ ^ β.val i)) = R₀⁻¹ ^ D * R₀⁻¹ ^ l := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_pow_eq_pow_sum, β.sum_val]
  rw [norm_monomialStarVec_eq_prod, ← hp]
  refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  have hinv_le : ‖z i‖⁻¹ ≤ R₀⁻¹ := inv_anti₀ hR₀ (hz i).le
  have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, ← inv_pow]
  exact mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hinv_le _)
    (by positivity) (by positivity)

private theorem expBounded_tsumVec_monomialStarVec_bound {D : ℕ} {M : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbM : ∀ m l γ β, ‖M m l γ β‖ ≤ C * R ^ (m + l))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) (m : ℕ)
    (γ : GradeIdx D m) :
    let R₀ := 2 * (2 : ℝ) ^ D * R
    (Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖) ∧
    ‖M.tsumVec (monomialStarVec z) m γ‖ ≤ (2 * C * R₀⁻¹ ^ D) * R ^ m := by
  intro R₀
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR0 : 0 ≤ R := by linarith
  have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
    have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
    dsimp only [R₀]; field_simp
  have hrow : ∀ l : ℕ, (∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖) ≤
      (C * R₀⁻¹ ^ D * R ^ m) * (2⁻¹ : ℝ) ^ l := fun l ↦ by
    have hcard : (Fintype.card (GradeIdx D l) : ℝ) ≤ ((2 : ℝ) ^ D) ^ l := by
      exact_mod_cast card_gradeIdx_le_two_pow D l
    calc ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖
        ≤ ∑ _ : GradeIdx D l, (C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l) :=
          Finset.sum_le_sum fun β _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hbM m l γ β) (norm_monomialStarVec_le_of_exterior hR₀ hz l β)
              (norm_nonneg _) (by positivity)
      _ ≤ ((2 : ℝ) ^ D) ^ l * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C * R₀⁻¹ ^ D * R ^ m) * (((2 : ℝ) ^ D * R * R₀⁻¹) ^ l) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ = (C * R₀⁻¹ ^ D * R ^ m) * (2⁻¹ : ℝ) ^ l := by rw [hhalf]
  have hsum_norm : Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hrow
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine ⟨hsum_norm, ?_⟩
  have hsum_c : Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β :=
    Summable.of_norm_bounded hsum_norm fun _ ↦ norm_sum_le _ _
  rw [GradedBlockMat.tsumVec_apply]
  calc ‖∑' l : ℕ, ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β‖
      ≤ ∑' l : ℕ, ‖∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β‖ :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' l : ℕ, ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖ :=
        hsum_c.norm.tsum_le_tsum (fun _ ↦ norm_sum_le _ _) hsum_norm
    _ ≤ ∑' l : ℕ, (C * R₀⁻¹ ^ D * R ^ m) * (2⁻¹ : ℝ) ^ l :=
        hsum_norm.tsum_le_tsum hrow
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    _ = (C * R₀⁻¹ ^ D * R ^ m) * (1 - (2⁻¹ : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (2 * C * R₀⁻¹ ^ D) * R ^ m := by norm_num; ring

private theorem tsumVec_mul_monomialStarVec {D : ℕ} {A M : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbM : ∀ m l γ β, ‖M m l γ β‖ ≤ C * R ^ (m + l))
    {k : ℕ} {α : GradeIdx D k}
    (hA : ∀ α' : GradeIdx D k, Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖A k m α' γ‖) * R ^ m)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    (A.mul M).tsumVec (monomialStarVec z) k α =
      A.tsumVec (M.tsumVec (monomialStarVec z)) k α ∧
    (A.mul M).tsumVec (monomialStarVec z) k α =
      ∑' m : ℕ, ∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        A k m α γ * M m l γ β * monomialStarVec z l β ∧
    (A.mul M).tsumVec (monomialStarVec z) k α =
      ∑' l : ℕ, ∑' m : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        A k m α γ * M m l γ β * monomialStarVec z l β := by
  let R₀ := 2 * (2 : ℝ) ^ D * R
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR0 : 0 ≤ R := by linarith
  have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
    have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
    dsimp only [R₀]; field_simp
  let f : ℕ → ℕ → ℂ := fun m l ↦ ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
    A k m α γ * M m l γ β * monomialStarVec z l β
  let g : ℕ → ℕ → ℝ := fun m l ↦
    (C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) * (2⁻¹ : ℝ) ^ l
  have hgnn : ∀ m l, 0 ≤ g m l := fun _ _ ↦ by dsimp only [g]; positivity
  have hfg : ∀ m l, ‖f m l‖ ≤ g m l := fun m l ↦ by
    have hcard : (Fintype.card (GradeIdx D l) : ℝ) ≤ ((2 : ℝ) ^ D) ^ l := by
      exact_mod_cast card_gradeIdx_le_two_pow D l
    dsimp only [f, g]
    calc ‖∑ γ : GradeIdx D m, ∑ β : GradeIdx D l, A k m α γ * M m l γ β * monomialStarVec z l β‖
        ≤ ∑ γ : GradeIdx D m, ∑ _ : GradeIdx D l,
            ‖A k m α γ‖ * (C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun β _ ↦ by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hbM m l γ β) (norm_nonneg _))
                (norm_monomialStarVec_le_of_exterior hR₀ hz l β) (norm_nonneg _) (by positivity)))
      _ = (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
            ((Fintype.card (GradeIdx D l) : ℝ) * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ by ring
      _ ≤ (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
            (((2 : ℝ) ^ D) ^ l * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) *
            (((2 : ℝ) ^ D * R * R₀⁻¹) ^ l) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ = _ := by rw [hhalf]
  have hg_row : ∀ m, Summable (g m) := fun _ ↦
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg_outer : Summable fun m ↦ ∑' l, g m l := by
    have heq : (fun m ↦ ∑' l, g m l) = fun m ↦
        (2 * C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) := by
      ext m; dsimp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    rw [heq]; exact (hA α).mul_left _
  obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg hg_row hg_outer
  have hAM_mat : ∀ l : ℕ, Summable fun m : ℕ ↦ A k m * M m l := fun l ↦
    Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦
      Summable.of_norm_bounded ((hA α').mul_left (C * R ^ l)) fun m ↦ by
        rw [Matrix.mul_apply]
        calc ‖∑ γ : GradeIdx D m, A k m α' γ * M m l γ β'‖
            ≤ ∑ γ : GradeIdx D m, ‖A k m α' γ‖ * (C * R ^ (m + l)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbM m l γ β') (norm_nonneg _))
          _ = (C * R ^ l) * ((∑ γ : GradeIdx D m, ‖A k m α' γ‖) * R ^ m) := by
              rw [← Finset.sum_mul, pow_add]; ring
  have hL_eq : (A.mul M).tsumVec (monomialStarVec z) k α = ∑' l, ∑' m, f m l := by
    rw [GradedBlockMat.tsumVec_apply]
    refine tsum_congr fun l ↦ ?_
    have h1 : ∀ β : GradeIdx D l, (A.mul M) k l α β * monomialStarVec z l β =
        ∑' m : ℕ, ∑ γ : GradeIdx D m, A k m α γ * M m l γ β * monomialStarVec z l β := fun β ↦ by
      rw [GradedBlockMat.mul_def, matrix_tsum_apply (hAM_mat l) α β, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun β _ ↦
      ((Pi.summable.mp (Pi.summable.mp (hAM_mat l) α) β).mul_right
        (monomialStarVec z l β)).congr fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]]
    exact tsum_congr fun m ↦ Finset.sum_comm
  have hR_eq : A.tsumVec (M.tsumVec (monomialStarVec z)) k α = ∑' m, ∑' l, f m l := by
    rw [GradedBlockMat.tsumVec_apply]
    refine tsum_congr fun m ↦ ?_
    have hsum_l : ∀ γ : GradeIdx D m,
        Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β := fun γ ↦
      Summable.of_norm_bounded (expBounded_tsumVec_monomialStarVec_bound hC hR hbM hz m γ).1
        fun _ ↦ norm_sum_le _ _
    have h1 : (∑ γ : GradeIdx D m, A k m α γ * M.tsumVec (monomialStarVec z) m γ) =
        ∑ γ : GradeIdx D m, ∑' l : ℕ, ∑ β : GradeIdx D l,
          A k m α γ * M m l γ β * monomialStarVec z l β := Finset.sum_congr rfl fun γ _ ↦ by
      rw [GradedBlockMat.tsumVec_apply, ← tsum_mul_left]
      exact tsum_congr fun l ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ (mul_assoc _ _ _).symm
    rw [h1, ← Summable.tsum_finsetSum fun γ _ ↦
      ((hsum_l γ).mul_left (A k m α γ)).congr fun l ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ (mul_assoc _ _ _).symm]
  exact ⟨hL_eq.trans (hcomm.trans hR_eq.symm), hL_eq.trans hcomm, hL_eq⟩

/-! ### Section 1: Formal Baker power series and Cauchy-kernel representations -/

/-- Formal multivariate power series of the first Baker function `Ψ₁(t, x) = W₁(t) χ(x)`. -/
noncomputable def baker₁Series {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockVec D (MvPowerSeries (Fin D) ℂ) :=
  fun k α γ ↦ waveMat₁ G t₁ t₂ k γ.degree α ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩

theorem baker₁Series_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (α : GradeIdx D k) (γ : Fin D →₀ ℕ) :
    baker₁Series G t₁ t₂ k α γ =
      waveMat₁ G t₁ t₂ k γ.degree α ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩ := by
  rfl

@[simp, grind =] theorem coeff_baker₁Series {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (k m : ℕ) (α : GradeIdx D k) (β : GradeIdx D m) :
    MvPowerSeries.coeff β.val (baker₁Series G t₁ t₂ k α) = waveMat₁ G t₁ t₂ k m α β := by
  change waveMat₁ G t₁ t₂ k β.val.degree α ⟨β.val, (Finsupp.degree_eq_sum β.val).symm⟩ = _
  rcases β with ⟨v, hv⟩
  have hm : v.degree = m := (Finsupp.degree_eq_sum v).trans hv
  subst hm; rfl

/-- Formal multivariate power series of the second adjoint Baker function
`Ψ₂*(t, x) = (W₂(t))^{-⊤} χ(x)`. -/
noncomputable def adjBaker₂Series {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockVec D (MvPowerSeries (Fin D) ℂ) :=
  fun k α γ ↦ (waveMat₂Inv G t₁ t₂).transpose k γ.degree α ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩

theorem adjBaker₂Series_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (α : GradeIdx D k) (γ : Fin D →₀ ℕ) :
    adjBaker₂Series G t₁ t₂ k α γ =
      (waveMat₂Inv G t₁ t₂).transpose k γ.degree α ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩ := by
  rfl

@[simp, grind =] theorem coeff_adjBaker₂Series {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (k m : ℕ) (α : GradeIdx D k) (β : GradeIdx D m) :
    MvPowerSeries.coeff β.val (adjBaker₂Series G t₁ t₂ k α) =
      (waveMat₂Inv G t₁ t₂).transpose k m α β := by
  change (waveMat₂Inv G t₁ t₂).transpose k β.val.degree α
    ⟨β.val, (Finsupp.degree_eq_sum β.val).symm⟩ = _
  rcases β with ⟨v, hv⟩
  have hm : v.degree = m := (Finsupp.degree_eq_sum v).trans hv
  subst hm; rfl

/-- Gram-sum representation `Ψ₂(t, z) = W₁(t) (G χ*(z))` on an explicit exterior polydisk. -/
theorem baker₂_eq_tsumVec_gram_of_bound {D : ℕ} {G : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    baker₂ G t₁ t₂ z = (waveMat₁ G t₁ t₂).tsumVec (G.tsumVec (monomialStarVec z)) := by
  refine GradedBlockVec.ext fun k α ↦ ?_
  have hrow : ∀ α' : GradeIdx D k,
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₁ G t₁ t₂ k m α' γ‖) * R ^ m :=
    fun α' ↦ by
      rw [waveMat₁_def]
      exact lower_mul_vacuumWave_row_summable
        (isLowerUnitriangular_todaS₁ G t₁ t₂).1 ht₁ hR k α'
  rw [baker₂_def, ← waveMat₁_mul_gram ⟨C, R, hC, hR, hb⟩ ht₁ ht₂ hqd]
  exact (tsumVec_mul_monomialStarVec hC hR hb hrow hz).1

/-- Gram-sum representation `Ψ₂(t, z) = W₁(t) (G χ*(z))` in the exterior polydisk. -/
theorem baker₂_eq_tsumVec_gram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : Fin D → ℂ, (∀ i : Fin D, R₀ < ‖z i‖) →
      baker₂ G t₁ t₂ z = (waveMat₁ G t₁ t₂).tsumVec (G.tsumVec (monomialStarVec z)) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  exact ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun _ hz ↦
    baker₂_eq_tsumVec_gram_of_bound hC hR hb ht₁ ht₂ hqd hz⟩

/-- Cauchy-kernel Gram series identity `Ψ₂(t, z) = ⟨Ψ₁(t, x), C(z, x)⟩` on an explicit exterior
polydisk. -/
theorem baker₂_eq_gramVecSeries_of_bound {D : ℕ} {G : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖)
    (k : ℕ) (α : GradeIdx D k) :
    baker₂ G t₁ t₂ z k α = gramVecSeries G (baker₁Series G t₁ t₂) (cauchySeries z) k α := by
  have hrow : ∀ α' : GradeIdx D k,
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₁ G t₁ t₂ k m α' γ‖) * R ^ m :=
    fun α' ↦ by
      rw [waveMat₁_def]
      exact lower_mul_vacuumWave_row_summable
        (isLowerUnitriangular_todaS₁ G t₁ t₂).1 ht₁ hR k α'
  rw [baker₂_def, ← waveMat₁_mul_gram ⟨C, R, hC, hR, hb⟩ ht₁ ht₂ hqd,
    (tsumVec_mul_monomialStarVec hC hR hb hrow hz).2.1, gramVecSeries_apply, gramSeries_def]
  refine tsum_congr fun m ↦ tsum_congr fun l ↦
    Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [coeff_baker₁Series, coeff_cauchySeries]

/-- Cauchy-kernel Gram series identity `Ψ₂(t, z) = ⟨Ψ₁(t, x), C(z, x)⟩` in the exterior
polydisk. -/
theorem baker₂_eq_gramVecSeries {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (k : ℕ) (α : GradeIdx D k) (z : Fin D → ℂ),
      (∀ i : Fin D, R₀ < ‖z i‖) →
      baker₂ G t₁ t₂ z k α = gramVecSeries G (baker₁Series G t₁ t₂) (cauchySeries z) k α := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  exact ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun k α _ hz ↦
    baker₂_eq_gramVecSeries_of_bound hC hR hb ht₁ ht₂ hqd hz k α⟩

/-- Gram-sum representation `Ψ₁*(t, z) = (W₂(t))^{-⊤} (Gᵀ χ*(z))` on an explicit exterior
polydisk. -/
theorem adjBaker₁_eq_tsumVec_gram_of_bound {D : ℕ} {G : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    adjBaker₁ G t₁ t₂ z =
      (waveMat₂Inv G t₁ t₂).transpose.tsumVec (G.transpose.tsumVec (monomialStarVec z)) := by
  refine GradedBlockVec.ext fun k α ↦ ?_
  have htr_eq : (waveMat₂Inv G t₁ t₂).transpose =
      (tildeS₂Inv G t₁ t₂).transpose.mul (vacuumWave (-t₂)) := by
    rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hrow : ∀ α' : GradeIdx D k, Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖(waveMat₂Inv G t₁ t₂).transpose k m α' γ‖) * R ^ m := fun α' ↦ by
    rw [htr_eq]
    exact lower_mul_vacuumWave_row_summable
      (GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_tildeS₂Inv G t₁ t₂))
      ht₂.neg hR k α'
  have hfac : ((waveMat₂Inv G t₁ t₂).transpose).mul G.transpose =
      (waveMat₁Inv G t₁ t₂).transpose := by
    rw [← GradedBlockMat.transpose_mul, gram_mul_waveMat₂Inv ⟨C, R, hC, hR, hb⟩ ht₁ ht₂ hqd]
  rw [adjBaker₁_def, ← hfac]
  exact (tsumVec_mul_monomialStarVec hC hR
    (fun m l γ β ↦ by rw [add_comm m l]; exact hb l m β γ) hrow hz).1

/-- Gram-sum representation `Ψ₁*(t, z) = (W₂(t))^{-⊤} (Gᵀ χ*(z))` in the exterior polydisk. -/
theorem adjBaker₁_eq_tsumVec_gram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : Fin D → ℂ, (∀ i : Fin D, R₀ < ‖z i‖) →
      adjBaker₁ G t₁ t₂ z =
        (waveMat₂Inv G t₁ t₂).transpose.tsumVec (G.transpose.tsumVec (monomialStarVec z)) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  exact ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun _ hz ↦
    adjBaker₁_eq_tsumVec_gram_of_bound hC hR hb ht₁ ht₂ hqd hz⟩

/-- Cauchy-kernel Gram series identity `(Ψ₁*(t, z))ᵀ = ⟨C(z, x), (Ψ₂*(t, x))ᵀ⟩` on an explicit
exterior polydisk. -/
theorem adjBaker₁_eq_gramSeriesVec_of_bound {D : ℕ} {G : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖)
    (k : ℕ) (α : GradeIdx D k) :
    adjBaker₁ G t₁ t₂ z k α = gramSeriesVec G (cauchySeries z) (adjBaker₂Series G t₁ t₂) k α := by
  have htr_eq : (waveMat₂Inv G t₁ t₂).transpose =
      (tildeS₂Inv G t₁ t₂).transpose.mul (vacuumWave (-t₂)) := by
    rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hrow : ∀ α' : GradeIdx D k, Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖(waveMat₂Inv G t₁ t₂).transpose k m α' γ‖) * R ^ m := fun α' ↦ by
    rw [htr_eq]
    exact lower_mul_vacuumWave_row_summable
      (GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_tildeS₂Inv G t₁ t₂))
      ht₂.neg hR k α'
  have hfac : ((waveMat₂Inv G t₁ t₂).transpose).mul G.transpose =
      (waveMat₁Inv G t₁ t₂).transpose := by
    rw [← GradedBlockMat.transpose_mul, gram_mul_waveMat₂Inv ⟨C, R, hC, hR, hb⟩ ht₁ ht₂ hqd]
  rw [adjBaker₁_def, ← hfac,
    (tsumVec_mul_monomialStarVec hC hR
      (fun m l γ β ↦ by rw [add_comm m l]; exact hb l m β γ) hrow hz).2.2,
    gramSeriesVec_apply, gramSeries_def]
  refine tsum_congr fun l ↦ tsum_congr fun m ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [coeff_cauchySeries, coeff_adjBaker₂Series, GradedBlockMat.transpose_apply,
    Matrix.transpose_apply]
  ring

/-- Cauchy-kernel Gram series identity `(Ψ₁*(t, z))ᵀ = ⟨C(z, x), (Ψ₂*(t, x))ᵀ⟩` in the exterior
polydisk. -/
theorem adjBaker₁_eq_gramSeriesVec {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (k : ℕ) (α : GradeIdx D k) (z : Fin D → ℂ),
      (∀ i : Fin D, R₀ < ‖z i‖) →
      adjBaker₁ G t₁ t₂ z k α = gramSeriesVec G (cauchySeries z) (adjBaker₂Series G t₁ t₂) k α := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  exact ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun k α _ hz ↦
    adjBaker₁_eq_gramSeriesVec_of_bound hC hR hb ht₁ ht₂ hqd hz k α⟩

/-! ### Borel measure Cauchy-kernel integral representations -/

private theorem measurable_monomialEvalVec_real {D : ℕ} (m : ℕ) (γ : GradeIdx D m) :
    Measurable fun x : Fin D → ℝ ↦ monomialEvalVec (realToComplexVec x) m γ := by
  simp_rw [monomialEvalVec_eq_prod]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (Complex.continuous_ofReal.comp (continuous_apply i)).measurable.pow_const _

private theorem ae_norm_monomialEvalVec_le {D : ℕ} (μ : MeasureTheory.Measure (Fin D → ℝ))
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i) :
    ∀ᵐ x ∂μ, ∀ m : ℕ, ∀ γ : GradeIdx D m,
      ‖monomialEvalVec (realToComplexVec x) m γ‖ ≤ (1 + ∑ i : Fin D, r i) ^ m := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  have hrR : ∀ i : Fin D, r i ≤ R := fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)
  refine hsupp.mono fun x hx m γ ↦ ?_
  have hp : (∏ i : Fin D, R ^ γ.val i) = R ^ m := by
    rw [Finset.prod_pow_eq_pow_sum, γ.sum_val]
  rw [norm_monomialEvalVec_eq_prod, ← hp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
  rw [realToComplexVec_apply, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans (hrR i)) _

private theorem momentMat_eq_integral_monomialEval {D : ℕ} (μ : MeasureTheory.Measure (Fin D → ℝ))
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    (m l : ℕ) (γ : GradeIdx D m) (β : GradeIdx D l) :
    momentMat u m l γ β =
      ∫ x, monomialEvalVec (realToComplexVec x) m γ *
        monomialEvalVec (realToComplexVec x) l β ∂μ := by
  rw [momentMat_apply, hu]
  congr 1; ext x
  rw [monomialEvalVec_apply, monomialEvalVec_apply, ← map_mul,
    MvPolynomial.monomial_mul_monomial, one_mul]

private theorem momentMat_symm {D : ℕ} (u : MomentFunctional D) (m l : ℕ)
    (γ : GradeIdx D m) (β : GradeIdx D l) :
    momentMat u m l γ β = momentMat u l m β γ := by
  rw [momentMat_apply, momentMat_apply, add_comm]

private theorem norm_momentMat_le_of_ae_abs_le {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ‖momentMat u k l α β‖ ≤ μ.real Set.univ * (1 + ∑ i : Fin D, r i) ^ (k + l) := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  have hR0 : 0 ≤ R := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hr i)
  rw [momentMat_eq_integral_monomialEval μ hu]
  have hae : ∀ᵐ x ∂μ,
      ‖monomialEvalVec (realToComplexVec x) k α * monomialEvalVec (realToComplexVec x) l β‖ ≤
        R ^ (k + l) := (ae_norm_monomialEvalVec_le μ hr hsupp).mono fun x hx ↦ by
    rw [norm_mul, pow_add]
    exact mul_le_mul (hx k α) (hx l β) (norm_nonneg _) (pow_nonneg hR0 _)
  exact (MeasureTheory.norm_integral_le_of_norm_le_const hae).trans_eq (by ring)

/-- Exponential boundedness of the moment matrix of a finite Borel measure on `ℝ^D` supported in a
compact box `{x | ∀ i, |x i| ≤ r i}`. -/
theorem isExpBoundedMat_momentMat_of_ae_abs_le {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i) :
    IsExpBoundedMat (momentMat u) :=
  ⟨μ.real Set.univ, 1 + ∑ i : Fin D, r i, MeasureTheory.measureReal_nonneg,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i),
    norm_momentMat_le_of_ae_abs_le μ hu hr hsupp⟩

private theorem integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hs, (MeasureTheory.integral_add hfa hs).trans (by rw [heq])⟩

private theorem inner_tsum_momentMat_eq_integral {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i)
    {A : GradedBlockMat D ℂ} {k m : ℕ} {α : GradeIdx D k}
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * (1 + ∑ j : Fin D, r j) < ‖z i‖) :
    (∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
      A k m α γ * momentMat u m l γ β * monomialStarVec z l β) =
    ∫ x, (∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ) *
      cauchyKernel z (realToComplexVec x) ∂μ := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  let R₀ : ℝ := 2 * (2 : ℝ) ^ D * R
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i)
  have hR0 : 0 ≤ R := by linarith
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hrR : ∀ i : Fin D, r i ≤ R := fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)
  have hrz : ∀ i : Fin D, r i < ‖z i‖ := fun i ↦
    lt_of_le_of_lt ((hrR i).trans (by nlinarith)) (hz i)
  have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
    have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
    dsimp only [R₀]; field_simp
  have hmon_ae := ae_norm_monomialEvalVec_le μ hr hsupp
  let G_m : ℕ → (Fin D → ℝ) → ℂ := fun l x ↦
    ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
      A k m α γ * (monomialEvalVec (realToComplexVec x) m γ *
        monomialEvalVec (realToComplexVec x) l β) * monomialStarVec z l β
  let B_m : ℝ := (∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m * R₀⁻¹ ^ D
  have hB_m : 0 ≤ B_m := by
    dsimp only [B_m]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hR0 _))
      (by positivity)
  have hG_ae : ∀ l : ℕ, ∀ᵐ x ∂μ, ‖G_m l x‖ ≤ B_m * (2⁻¹ : ℝ) ^ l := fun l ↦
    hmon_ae.mono fun x hx ↦ by
      have hcard : (Fintype.card (GradeIdx D l) : ℝ) ≤ ((2 : ℝ) ^ D) ^ l := by
        exact_mod_cast card_gradeIdx_le_two_pow D l
      dsimp only [G_m]
      calc ‖∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
              A k m α γ * (monomialEvalVec (realToComplexVec x) m γ *
                monomialEvalVec (realToComplexVec x) l β) * monomialStarVec z l β‖
          ≤ ∑ γ : GradeIdx D m, ∑ _ : GradeIdx D l,
              ‖A k m α γ‖ * (R ^ m * R ^ l) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun β _ ↦ by
                rw [norm_mul, norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul (hx m γ) (hx l β) (norm_nonneg _) (pow_nonneg hR0 _))
                  (norm_nonneg _))
                  (norm_monomialStarVec_le_of_exterior hR₀_pos hz l β)
                  (norm_nonneg _) (by positivity)))
        _ = (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
              ((Fintype.card (GradeIdx D l) : ℝ) *
                ((R ^ m * R ^ l) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
              (((2 : ℝ) ^ D) ^ l * ((R ^ m * R ^ l) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        _ = B_m * ((2 : ℝ) ^ D * R * R₀⁻¹) ^ l := by
            dsimp only [B_m]; rw [mul_pow, mul_pow]; ring
        _ = B_m * (2⁻¹ : ℝ) ^ l := by rw [hhalf]
  have hcell_int : ∀ (l : ℕ) (γ : GradeIdx D m) (β : GradeIdx D l),
      MeasureTheory.Integrable (fun x : Fin D → ℝ ↦
        A k m α γ * (monomialEvalVec (realToComplexVec x) m γ *
          monomialEvalVec (realToComplexVec x) l β) * monomialStarVec z l β) μ := fun l γ β ↦ by
    refine (MeasureTheory.integrable_const
      (‖A k m α γ‖ * (R ^ m * R ^ l) * ‖monomialStarVec z l β‖)).mono' ?_
      (hmon_ae.mono fun x hx ↦ ?_)
    · exact (((measurable_monomialEvalVec_real m γ).mul
        (measurable_monomialEvalVec_real l β)).const_mul _).mul_const _ |>.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (hx m γ) (hx l β) (norm_nonneg _) (pow_nonneg hR0 _)) (norm_nonneg _))
        (norm_nonneg _)
  have hG_int : ∀ l : ℕ, MeasureTheory.Integrable (G_m l) μ := fun l ↦
    (MeasureTheory.integrable_const _).mono'
      ((Finset.measurable_sum Finset.univ fun γ _ ↦ Finset.measurable_sum Finset.univ fun β _ ↦
        (((measurable_monomialEvalVec_real m γ).mul
          (measurable_monomialEvalVec_real l β)).const_mul _).mul_const _).aestronglyMeasurable)
      (hG_ae l)
  have hG_sum : Summable fun l : ℕ ↦ ∫ x, ‖G_m l x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_)
      ((summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_left
        (B_m * μ.real Set.univ))
    have hae : ∀ᵐ x ∂μ, ‖‖G_m l x‖‖ ≤ B_m * (2⁻¹ : ℝ) ^ l :=
      (hG_ae l).mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
    rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)] at hle
    exact hle.trans_eq (by ring)
  have hG_term : ∀ l : ℕ,
      (∫ x, G_m l x ∂μ) = ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        A k m α γ * momentMat u m l γ β * monomialStarVec z l β := fun l ↦ by
    have hrow_int : ∀ γ ∈ (Finset.univ : Finset (GradeIdx D m)),
        MeasureTheory.Integrable (fun x ↦ ∑ β : GradeIdx D l,
          A k m α γ * (monomialEvalVec (realToComplexVec x) m γ *
            monomialEvalVec (realToComplexVec x) l β) * monomialStarVec z l β) μ := fun γ _ ↦ by
      refine (MeasureTheory.integrable_const
        (∑ β : GradeIdx D l, ‖A k m α γ‖ * (R ^ m * R ^ l) * ‖monomialStarVec z l β‖)).mono'
        ?_ (hmon_ae.mono fun x hx ↦ ?_)
      · exact (Finset.measurable_sum Finset.univ fun β _ ↦
          (((measurable_monomialEvalVec_real m γ).mul
            (measurable_monomialEvalVec_real l β)).const_mul _).mul_const _).aestronglyMeasurable
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul (hx m γ) (hx l β) (norm_nonneg _) (pow_nonneg hR0 _)) (norm_nonneg _))
            (norm_nonneg _))
    dsimp only [G_m]
    rw [integral_finset_sum_complex Finset.univ hrow_int]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_finset_sum_complex Finset.univ fun β _ ↦ hcell_int l γ β]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      momentMat_eq_integral_monomialEval μ hu]
  have hG_eq : (fun x ↦ ∑' l : ℕ, G_m l x) =ᵐ[μ]
      fun x ↦ (∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ) *
        cauchyKernel z (realToComplexVec x) := hsupp.mono fun x hx ↦ by
    have hxz : ∀ i : Fin D, ‖realToComplexVec x i‖ < ‖z i‖ := fun i ↦ by
      rw [realToComplexVec_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (hx i).trans_lt (hrz i)
    have hfac : ∀ l : ℕ, G_m l x =
        (∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ) *
          (∑ β : GradeIdx D l,
            monomialEvalVec (realToComplexVec x) l β * monomialStarVec z l β) := fun l ↦ by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hfac]
    rw [tsum_mul_left, (tsum_monomialEval_mul_star hxz).2]
  calc (∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
          A k m α γ * momentMat u m l γ β * monomialStarVec z l β)
      = ∑' l : ℕ, ∫ x, G_m l x ∂μ := tsum_congr fun l ↦ (hG_term l).symm
    _ = ∫ x, ∑' l : ℕ, G_m l x ∂μ :=
        MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    _ = _ := MeasureTheory.integral_congr_ae hG_eq

private theorem tsum_momentMat_mul_monomialStarVec_eq_integral_cauchyKernel {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i)
    {A : GradedBlockMat D ℂ} {k : ℕ} {α : GradeIdx D k}
    (hrow_A : Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖A k m α γ‖) * (1 + ∑ i : Fin D, r i) ^ m)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * (1 + ∑ j : Fin D, r j) < ‖z i‖) :
    (∑' m : ℕ, ∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
      A k m α γ * momentMat u m l γ β * monomialStarVec z l β) =
    ∫ x, A.tsumVec (monomialEvalVec (realToComplexVec x)) k α *
      cauchyKernel z (realToComplexVec x) ∂μ := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  let R₀ : ℝ := 2 * (2 : ℝ) ^ D * R
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i)
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hrR : ∀ i : Fin D, r i ≤ R := fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)
  have hrz : ∀ i : Fin D, r i < ‖z i‖ := fun i ↦
    lt_of_le_of_lt ((hrR i).trans (by nlinarith)) (hz i)
  let M_C : ℝ := ∏ i : Fin D, (‖z i‖ - r i)⁻¹
  have hM_C : 0 ≤ M_C := Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hrz i).le)
  have hCK_ae : ∀ᵐ x ∂μ, ‖cauchyKernel z (realToComplexVec x)‖ ≤ M_C := hsupp.mono fun x hx ↦ by
    rw [cauchyKernel_def, norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hsub_pos : 0 < ‖z i‖ - r i := sub_pos.mpr (hrz i)
    have htri : ‖z i‖ - r i ≤ ‖z i - (x i : ℂ)‖ := by
      have h1 : ‖z i‖ ≤ ‖z i - (x i : ℂ)‖ + ‖(x i : ℂ)‖ := norm_le_norm_sub_add _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hx i]
    exact inv_anti₀ hsub_pos htri
  have hCK_meas : Measurable fun x : Fin D → ℝ ↦ cauchyKernel z (realToComplexVec x) := by
    simp_rw [cauchyKernel_def]
    exact (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)).measurable)).inv
  have hmon_ae := ae_norm_monomialEvalVec_le μ hr hsupp
  let F : ℕ → (Fin D → ℝ) → ℂ := fun m x ↦
    (∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ) *
      cauchyKernel z (realToComplexVec x)
  have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m ↦
    (Finset.measurable_sum Finset.univ fun γ _ ↦
      (measurable_monomialEvalVec_real m γ).const_mul _).mul hCK_meas
  have hF_bound : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ‖F m x‖ ≤ M_C * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) :=
    fun m ↦ (hmon_ae.and hCK_ae).mono fun x ⟨hxW, hxC⟩ ↦ by
      dsimp only [F]; rw [norm_mul]
      have h1 : ‖∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ‖ ≤
          (∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m := by
        calc ‖∑ γ : GradeIdx D m, A k m α γ * monomialEvalVec (realToComplexVec x) m γ‖
            ≤ ∑ γ : GradeIdx D m, ‖A k m α γ‖ * R ^ m :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hxW m γ) (norm_nonneg _))
          _ = _ := (Finset.sum_mul _ _ _).symm
      exact (mul_le_mul h1 hxC (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := fun m ↦
    (MeasureTheory.integrable_const _).mono' (hF_meas m).aestronglyMeasurable (hF_bound m)
  have hF_sum : Summable fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hrow_A.mul_left (M_C * μ.real Set.univ))
    have hae : ∀ᵐ x ∂μ, ‖‖F m x‖‖ ≤ M_C * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) :=
      (hF_bound m).mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
    rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)] at hle
    exact hle.trans_eq (by ring)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hF_eq : (fun x ↦ ∑' m : ℕ, F m x) =
      fun x ↦ A.tsumVec (monomialEvalVec (realToComplexVec x)) k α *
        cauchyKernel z (realToComplexVec x) := by
    ext x; simp_rw [F, tsum_mul_right, GradedBlockMat.tsumVec_apply]
  rw [hF_eq] at htsum_int
  rw [← htsum_int]
  exact tsum_congr fun m ↦ inner_tsum_momentMat_eq_integral μ hu hr hsupp hz

/-- Compactly supported Borel measure integral representation
`Ψ₂(t, z)_{[k],α} = ∫_{ℝ^D} Ψ₁(t, x)_{[k],α} C(z, x) dμ(x)` when `G = momentMat u` comes from a
finite Borel measure `μ` supported in `{x | ∀ i, |x i| ≤ r i}` and `z` lies in the exterior
polydisk. -/
theorem baker₂_eq_integral_cauchyKernel {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) :
    ∃ R₀ : ℝ, (∀ i : Fin D, r i ≤ R₀) ∧ ∀ (k : ℕ) (α : GradeIdx D k) (z : Fin D → ℂ),
      (∀ i : Fin D, R₀ < ‖z i‖) →
      baker₂ (momentMat u) t₁ t₂ z k α =
        ∫ x, baker₁ (momentMat u) t₁ t₂ (realToComplexVec x) k α *
          cauchyKernel z (realToComplexVec x) ∂μ := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i)
  have hrR : ∀ i : Fin D, r i ≤ R := fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)
  have hbG := norm_momentMat_le_of_ae_abs_le μ hu hr hsupp
  let R₀ : ℝ := 2 * (2 : ℝ) ^ D * R
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  refine ⟨R₀, fun i ↦ (hrR i).trans (by dsimp only [R₀]; nlinarith), fun k α z hz ↦ ?_⟩
  have hrow_W₁ : Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖waveMat₁ (momentMat u) t₁ t₂ k m α γ‖) * R ^ m := by
    rw [waveMat₁_def]
    exact lower_mul_vacuumWave_row_summable
      (isLowerUnitriangular_todaS₁ (momentMat u) t₁ t₂).1 ht₁ hR k α
  rw [baker₂_eq_gramVecSeries_of_bound MeasureTheory.measureReal_nonneg hR hbG
    ht₁ ht₂ hqd hz k α, gramVecSeries_apply, gramSeries_def]
  have htsum_eq : (∑' m : ℕ, ∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        MvPowerSeries.coeff γ.val (baker₁Series (momentMat u) t₁ t₂ k α) *
          momentMat u m l γ β * MvPowerSeries.coeff β.val (cauchySeries z)) =
      ∑' m : ℕ, ∑' l : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        waveMat₁ (momentMat u) t₁ t₂ k m α γ * momentMat u m l γ β * monomialStarVec z l β :=
    tsum_congr fun m ↦ tsum_congr fun l ↦ Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun β _ ↦ by rw [coeff_baker₁Series, coeff_cauchySeries]
  simp_rw [baker₁_def]
  rw [htsum_eq,
    tsum_momentMat_mul_monomialStarVec_eq_integral_cauchyKernel μ hu hr hsupp hrow_W₁ hz]

/-- Compactly supported Borel measure integral representation
`Ψ₁*(t, z)_{[k],α} = ∫_{ℝ^D} C(z, x) Ψ₂*(t, x)_{[k],α} dμ(x)` when `G = momentMat u` comes from
a finite Borel measure `μ` supported in `{x | ∀ i, |x i| ≤ r i}` and `z` lies in the exterior
polydisk. -/
theorem adjBaker₁_eq_integral_cauchyKernel {D : ℕ}
    (μ : MeasureTheory.Measure (Fin D → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    {u : MomentFunctional D}
    (hu : ∀ P : MvPolynomial (Fin D) ℂ, u P = ∫ x, MvPolynomial.eval (realToComplexVec x) P ∂μ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 ≤ r i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i : Fin D, |x i| ≤ r i)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram (momentMat u) t₁ t₂)) :
    ∃ R₀ : ℝ, (∀ i : Fin D, r i ≤ R₀) ∧ ∀ (k : ℕ) (α : GradeIdx D k) (z : Fin D → ℂ),
      (∀ i : Fin D, R₀ < ‖z i‖) →
      adjBaker₁ (momentMat u) t₁ t₂ z k α =
        ∫ x, cauchyKernel z (realToComplexVec x) *
          adjBaker₂ (momentMat u) t₁ t₂ (realToComplexVec x) k α ∂μ := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i)
  have hrR : ∀ i : Fin D, r i ≤ R := fun i ↦
    le_trans (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)
  have hbG := norm_momentMat_le_of_ae_abs_le μ hu hr hsupp
  let R₀ : ℝ := 2 * (2 : ℝ) ^ D * R
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  refine ⟨R₀, fun i ↦ (hrR i).trans (by dsimp only [R₀]; nlinarith), fun k α z hz ↦ ?_⟩
  have htr_eq : (waveMat₂Inv (momentMat u) t₁ t₂).transpose =
      (tildeS₂Inv (momentMat u) t₁ t₂).transpose.mul (vacuumWave (-t₂)) := by
    rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hrow : ∀ α' : GradeIdx D k, Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖(waveMat₂Inv (momentMat u) t₁ t₂).transpose k m α' γ‖) * R ^ m :=
    fun α' ↦ by
      rw [htr_eq]
      exact lower_mul_vacuumWave_row_summable
        (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
          (isUpperTriangular_tildeS₂Inv (momentMat u) t₁ t₂))
        ht₂.neg hR k α'
  have hswap := (tsumVec_mul_monomialStarVec (M := momentMat u) (α := α)
    MeasureTheory.measureReal_nonneg hR hbG hrow hz).2
  rw [adjBaker₁_eq_gramSeriesVec_of_bound MeasureTheory.measureReal_nonneg hR hbG
    ht₁ ht₂ hqd hz k α, gramSeriesVec_apply, gramSeries_def]
  have hreord : (∑' l : ℕ, ∑' m : ℕ, ∑ β : GradeIdx D l, ∑ γ : GradeIdx D m,
        MvPowerSeries.coeff β.val (cauchySeries z) * momentMat u l m β γ *
          MvPowerSeries.coeff γ.val (adjBaker₂Series (momentMat u) t₁ t₂ k α)) =
      ∑' l : ℕ, ∑' m : ℕ, ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
        (waveMat₂Inv (momentMat u) t₁ t₂).transpose k m α γ * momentMat u m l γ β *
          monomialStarVec z l β := by
    refine tsum_congr fun l ↦ tsum_congr fun m ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coeff_cauchySeries, coeff_adjBaker₂Series, momentMat_symm u l m β γ]
    ring
  simp_rw [adjBaker₂_def, mul_comm (cauchyKernel z _)]
  rw [hreord, ← hswap.2, hswap.1,
    tsum_momentMat_mul_monomialStarVec_eq_integral_cauchyKernel μ hu hr hsupp (hrow α) hz]

end Papers.arxiv_1511_09129
