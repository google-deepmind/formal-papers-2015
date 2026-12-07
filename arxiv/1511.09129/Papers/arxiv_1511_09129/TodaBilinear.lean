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

public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Papers.arxiv_1511_09129.TodaWave
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Bilinear Equations and Torus Contour Integrals

This module formalizes the bilinear wave matrix identity, distinguished `D`-torus contour
integral orthogonality and semi-infinite matrix product representations, Reinhardt Laurent
convergence domains, and the generalized Baker bilinear equations under linear spectral
transformations from Subsection 4.6 of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral
transformations for multivariate orthogonal polynomials and multispectral Toda hierarchies*
(`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `gram_mul_waveMat₂Inv`, `waveMat₁Inv_col_expBounded`, `waveMat₂_row_expBounded`,
  `waveMat₂Inv_col_expBounded`, `bilinear_wave`, `bilinear_wave_assoc`: cleared right-inverse
  central wave relation `G W₂(t)⁻¹ = W₁(t)⁻¹`, exponential column/row bounds, and the bilinear
  wave matrix identity `Ŵ₁(t') Q₁(Λ) W₁(t)⁻¹ = Ŵ₂(t') Q₂(Λᵀ) W₂(t)⁻¹`.
* `torusIntegral_monomialEvalVec_mul_monomialStarVec`,
  `torusIntegral_monomialStarVec_mul_monomialEvalVec`, `u_v_torus_integrals₁`,
  `u_v_torus_integrals₂`, `u_v_torus_integrals`: Laurent monomial orthogonality on the
  distinguished `D`-torus `T(0, r)` and contour-integral representations of semi-infinite matrix
  products `U V`.
* `IsReinhardtDomain`, `baker₂Domain`, `adjBaker₁Domain`, `isReinhardtDomain_baker₂Domain`,
  `isReinhardtDomain_adjBaker₁Domain`, `exists_exteriorPolydisk_subset_bakerDomains`: Reinhardt
  convergence domains of `Ψ₂` and `Ψ₁*`, distinguished torus inclusion, and exterior polydisk
  non-emptiness.
* `baker_generalized_bilinear`, `baker_generalized_bilinear_of_pos_radii`: generalized bilinear
  integral equations for Baker and adjoint Baker functions and their linear spectral transforms.

## Source correspondence

* `main.tex`, Subsection 4.6 (lines 2614–2689):
  Proposition 4.16 (`\label{proposition:bilinear_wave}`, lines 2619–2635),
  Lemma 4.1 (`\label{lemma:U_V_integrals}`, lines 2637–2665),
  Reinhardt convergence domains (`\mathscr{D}_{2,\alpha}(t)` and `\mathscr{D}^*_{1,\alpha}(t)`,
  lines 2666–2668), and Theorem 4.3 (`\label{proposition:Baker_bilinear_equation}`,
  lines 2669–2688).

## Formalization Notes

* In Theorem 4.3 (`main.tex`, line 2671), the hypothesis writes
  `\boldsymbol{r}_2 \in \hat{\mathscr{D}}_{2,\alpha}(t')` with subscript `\alpha`, whereas the
  right-hand contour integral (`main.tex`, line 2675) integrates `\hat{\Psi}_{2,\alpha'}(t', z)`
  at multi-index `\alpha'` (`\hat{\Psi}_2(t')` is indexed by `(k, \alpha')` in line 2685).
  `baker_generalized_bilinear` states and proves the sharp identity for
  `c₂ ∈ baker₂Domain GHat t₁' t₂' k α'`; see `Papers/arxiv-1511.09129/README.md` and
  `Papers/arxiv-1511.09129/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Internal matrix-series and associativity helpers -/

private theorem matrix_tsum_apply {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem matrix_mul_tsum_of_summable {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (f : ℕ → Matrix J K ℂ) (hf : ∀ j k, Summable fun m : ℕ ↦ f m j k) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m := by
  ext i k
  have hts : ∀ j, (∑' m : ℕ, f m) j k = ∑' m : ℕ, f m j k := fun j ↦
    matrix_tsum_apply (Pi.summable.mpr fun j' ↦ Pi.summable.mpr fun k' ↦ hf j' k') j k
  have hts2 : (∑' m : ℕ, A * f m) i k = ∑' m : ℕ, (A * f m) i k :=
    matrix_tsum_apply (Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun k' ↦ by
      simp_rw [Matrix.mul_apply]; exact summable_sum fun j _ ↦ (hf j k').mul_left _) i k
  rw [Matrix.mul_apply, hts2]; simp_rw [hts, ← tsum_mul_left, Matrix.mul_apply]
  exact (Summable.tsum_finsetSum fun j _ ↦ (hf j k).mul_left _).symm

private theorem mul_assoc_of_isRowFinite_summable {D : ℕ} {A B C : GradedBlockMat D ℂ}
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
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_of_summable (A k r) _ (hBC r l)]
    exact tsum_congr fun m ↦ Matrix.mul_assoc _ _ _

private theorem mul_assoc_of_summable_isColFinite {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hAB : ∀ k r, ∀ α β, Summable fun m : ℕ ↦ (A k m * B m r) α β)
    (hC : C.IsColFinite) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  have htr : ((A.mul B).mul C).transpose = (A.mul (B.mul C)).transpose := by
    simp only [GradedBlockMat.transpose_mul]
    exact (mul_assoc_of_isRowFinite_summable (GradedBlockMat.isRowFinite_transpose_iff.mpr hC)
      fun r k β α ↦ (hAB k r α β).congr fun m ↦ by
        have h := congrFun (congrFun (Matrix.transpose_mul (A k m) (B m r)) β) α
        simpa [GradedBlockMat.transpose_apply] using h).symm
  rw [← GradedBlockMat.transpose_transpose ((A.mul B).mul C), htr,
    GradedBlockMat.transpose_transpose]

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

private theorem sum_prod_norm_bound {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (C R : ℝ) (m n : ℕ) :
    (∑ i : I, ∑ j : J, a i * (C * R ^ (m + n)) * b j) =
      C * ((∑ i : I, a i) * R ^ m) * ((∑ j : J, b j) * R ^ n) := by
  rw [mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring

private theorem sum_mul_tsum_finset {I : Type*} {J : ℕ → Type*} [Fintype I] [∀ n, Fintype (J n)]
    (a : I → ℂ) (b : ∀ n : ℕ, I → J n → ℂ)
    (hsum : ∀ i : I, Summable fun n : ℕ ↦ ∑ j : J n, b n i j) :
    (∑ i : I, a i * ∑' n : ℕ, ∑ j : J n, b n i j) =
      ∑' n : ℕ, ∑ i : I, ∑ j : J n, a i * b n i j := by
  have h1 : ∀ i : I, a i * (∑' n : ℕ, ∑ j : J n, b n i j) =
      ∑' n : ℕ, ∑ j : J n, a i * b n i j := fun i ↦ by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ Finset.mul_sum Finset.univ (b n i) (a i)
  simp_rw [h1]
  exact (Summable.tsum_finsetSum fun i _ ↦
    ((hsum i).mul_left (a i)).congr fun n ↦ Finset.mul_sum Finset.univ (b n i) (a i)).symm

private theorem vacuumWave_mul_col_expBounded {D : ℕ} {B : GradedBlockMat D ℂ}
    {s : TimeSeq D} (hs : IsEntireTime s) (l : ℕ)
    (hb : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖B k l α β‖ ≤ C * R ^ k) :
    ∃ C' R : ℝ, 0 ≤ C' ∧ 1 ≤ R ∧ ∀ k α β, ‖((vacuumWave s).mul B) k l α β‖ ≤ C' * R ^ k := by
  obtain ⟨C, R, hC, hR, hB⟩ := hb
  let Col : GradedBlockMat D ℂ := fun m r ↦ if h : r = l then h ▸ B m l else 0
  have hCol_eq : ∀ p : ℕ, Col p l = B p l := fun _ ↦ dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hCol_b : ∀ m q α β, ‖Col m q α β‖ ≤ C * R ^ (m + q) := fun m q α β ↦ by
    dsimp only [Col]; split_ifs with hql
    · subst hql
      exact (hB m α β).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m q)) hC)
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hCol_b hs
  refine ⟨C₁ * R ^ l, R, by positivity, hR, fun k α β ↦ ?_⟩
  have heq : ((vacuumWave s).mul B) k l = ((vacuumWave s).mul Col) k l := by
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def]
    exact tsum_congr fun m ↦ by rw [hCol_eq]
  rw [heq]
  exact (hb₁ k l α β).trans_eq (by rw [pow_add]; ring)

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

private theorem evalSpectral_row_sum_le {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (r m : ℕ) (δ : GradeIdx D r) :
    (∑ β : GradeIdx D m, ‖evalSpectral Q r m δ β‖) ≤
      if m ≤ r + Q.totalDegree then ∑ η ∈ Q.support, ‖Q.coeff η‖ else 0 := by
  split_ifs with hmr
  · calc ∑ β : GradeIdx D m, ‖evalSpectral Q r m δ β‖
        ≤ ∑ β : GradeIdx D m, ∑ η ∈ Q.support,
            if δ.val + η = β.val then ‖Q.coeff η‖ else 0 :=
          Finset.sum_le_sum fun β _ ↦ by
            rw [evalSpectral_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ by split_ifs <;> simp)
      _ = ∑ η ∈ Q.support, ∑ β : GradeIdx D m,
            if δ.val + η = β.val then ‖Q.coeff η‖ else 0 := Finset.sum_comm
      _ ≤ ∑ η ∈ Q.support, ‖Q.coeff η‖ := Finset.sum_le_sum fun η _ ↦ by
          by_cases hex : ∃ β : GradeIdx D m, δ.val + η = β.val
          · obtain ⟨β₀, hβ₀⟩ := hex
            rw [Fintype.sum_eq_single β₀ fun β hβ ↦ ite_eq_right_iff.mpr fun h ↦
              False.elim (hβ (GradeIdx.ext (h.symm.trans hβ₀)))]
            simp [hβ₀]
          · push Not at hex
            simp [hex]
  · rw [(isBanded_evalSpectral (le_refl Q.totalDegree)).1 r m (by omega)]
    simp

private noncomputable def evalSpecMaj {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (A : GradedBlockMat D ℂ) (k : ℕ) (α : GradeIdx D k) (C₀ R : ℝ) (r m : ℕ) : ℝ :=
  if m ≤ r + Q.totalDegree then
    (C₀ * (∑ η ∈ Q.support, ‖Q.coeff η‖) * R ^ Q.totalDegree) *
      ((∑ δ : GradeIdx D r, ‖A k r α δ‖) * R ^ r)
  else 0

private theorem evalSpecMaj_props {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (A : GradedBlockMat D ℂ) (k : ℕ) (α : GradeIdx D k) {C₀ R : ℝ}
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R)
    (hA2 : Summable fun r : ℕ ↦ (∑ δ : GradeIdx D r, ‖A k r α δ‖) * (2 * R) ^ r) :
    (∀ r m, 0 ≤ evalSpecMaj Q A k α C₀ R r m) ∧
    (∀ r, Summable (evalSpecMaj Q A k α C₀ R r)) ∧
    (Summable fun r ↦ ∑' m, evalSpecMaj Q A k α C₀ R r m) ∧
    (∀ (w : ∀ m, GradeIdx D m → ℂ), (∀ m δ, ‖w m δ‖ ≤ C₀ * R ^ m) →
      ∀ r m, ‖∑ γ : GradeIdx D r, ∑ δ : GradeIdx D m,
        A k r α γ * evalSpectral Q r m γ δ * w m δ‖ ≤ evalSpecMaj Q A k α C₀ R r m) := by
  have hR0 : 0 ≤ R := by linarith
  have hCQ : 0 ≤ ∑ η ∈ Q.support, ‖Q.coeff η‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgnn : ∀ r m, 0 ≤ evalSpecMaj Q A k α C₀ R r m := fun _ _ ↦ by
    dsimp only [evalSpecMaj]; split_ifs <;> positivity
  have hg_row : ∀ r, Summable (evalSpecMaj Q A k α C₀ R r) := fun r ↦
    summable_of_ne_finset_zero (s := Finset.range (r + Q.totalDegree + 1)) fun m hm ↦ by
      dsimp only [evalSpecMaj]; exact ite_eq_right_iff.mpr fun h ↦
        False.elim (hm (Finset.mem_range.mpr (by omega)))
  have hg_outer : Summable fun r ↦ ∑' m, evalSpecMaj Q A k α C₀ R r m := by
    refine Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg fun m ↦ hgnn r m) (fun r ↦ ?_)
      (hA2.mul_left ((2 : ℝ) ^ Q.totalDegree *
        (C₀ * (∑ η ∈ Q.support, ‖Q.coeff η‖) * R ^ Q.totalDegree)))
    rw [tsum_eq_sum (s := Finset.range (r + Q.totalDegree + 1)) fun m hm ↦ by
      dsimp only [evalSpecMaj]; exact ite_eq_right_iff.mpr fun h ↦
        False.elim (hm (Finset.mem_range.mpr (by omega)))]
    have heq : ∀ m ∈ Finset.range (r + Q.totalDegree + 1), evalSpecMaj Q A k α C₀ R r m =
        (C₀ * (∑ η ∈ Q.support, ‖Q.coeff η‖) * R ^ Q.totalDegree) *
          ((∑ δ : GradeIdx D r, ‖A k r α δ‖) * R ^ r) := fun m hm ↦ by
      dsimp only [evalSpecMaj]; exact ite_eq_left_iff.mpr fun h ↦
        absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk : ((r + Q.totalDegree + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q.totalDegree * (2 : ℝ) ^ r := by
      rw [← pow_add, add_comm Q.totalDegree r]
      exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by rw [mul_pow]; ring)
  refine ⟨hgnn, hg_row, hg_outer, fun w hw r m ↦ ?_⟩
  dsimp only [evalSpecMaj]; split_ifs with hmr
  · have hp : R ^ m ≤ R ^ Q.totalDegree * R ^ r := by
      rw [← pow_add, add_comm Q.totalDegree r]; exact pow_le_pow_right₀ hR hmr
    calc ‖∑ γ : GradeIdx D r, ∑ δ : GradeIdx D m, A k r α γ * evalSpectral Q r m γ δ * w m δ‖
        ≤ ∑ γ : GradeIdx D r, ‖A k r α γ‖ *
            ((∑ δ : GradeIdx D m, ‖evalSpectral Q r m γ δ‖) * (C₀ * R ^ m)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦
            (norm_sum_le _ _).trans ((Finset.sum_le_sum
              (g := fun δ ↦ ‖A k r α γ‖ * ‖evalSpectral Q r m γ δ‖ * (C₀ * R ^ m))
              fun δ _ ↦ by
                rw [norm_mul, norm_mul]
                exact mul_le_mul_of_nonneg_left (hw m δ) (by positivity)).trans_eq
              (by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc])))
      _ ≤ ∑ γ : GradeIdx D r, ‖A k r α γ‖ *
            ((∑ η ∈ Q.support, ‖Q.coeff η‖) * (C₀ * (R ^ Q.totalDegree * R ^ r))) :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul ((evalSpectral_row_sum_le Q r m γ).trans_eq
              (ite_eq_left_iff.mpr fun h ↦ absurd hmr h))
              (mul_le_mul_of_nonneg_left hp hC₀) (by positivity) hCQ) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  · rw [(isBanded_evalSpectral (le_refl Q.totalDegree)).1 r m (by omega)]; simp

private theorem mul_evalSpectral_row_summable {D : ℕ} {A : GradedBlockMat D ℂ}
    (Q : MvPolynomial (Fin D) ℂ) {k : ℕ} {α : GradeIdx D k}
    (hA : ∀ R : ℝ, 1 ≤ R →
      Summable fun r : ℕ ↦ (∑ δ : GradeIdx D r, ‖A k r α δ‖) * R ^ r)
    {R : ℝ} (hR : 1 ≤ R) :
    Summable fun m : ℕ ↦ (∑ β : GradeIdx D m, ‖(A.mul (evalSpectral Q)) k m α β‖) * R ^ m := by
  have hR0 : 0 ≤ R := by linarith
  have hCQ : 0 ≤ ∑ η ∈ Q.support, ‖Q.coeff η‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨hgnn, hg_row, hg_outer, _⟩ :=
    evalSpecMaj_props Q A k α zero_le_one hR (hA (2 * R) (by linarith))
  obtain ⟨hcol, hcol_sum, _⟩ := tsum_comm_nonneg hgnn hg_row hg_outer
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hR0 _))
    (fun m ↦ ?_) hcol_sum
  rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_evalSpectral Q)]
  refine (?_ : _ ≤ ∑ r ∈ Finset.range (m + 1), evalSpecMaj Q A k α 1 R r m).trans
    ((hcol m).sum_le_tsum _ fun r _ ↦ hgnn r m)
  calc (∑ β : GradeIdx D m,
          ‖(∑ r ∈ Finset.range (m + 1), A k r * evalSpectral Q r m) α β‖) * R ^ m
      ≤ (∑ r ∈ Finset.range (m + 1), ∑ δ : GradeIdx D r,
          ‖A k r α δ‖ * ∑ β : GradeIdx D m, ‖evalSpectral Q r m δ β‖) * R ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _)
        refine (Finset.sum_le_sum
          (g := fun β ↦ ∑ r ∈ Finset.range (m + 1), ∑ δ : GradeIdx D r,
            ‖A k r α δ‖ * ‖evalSpectral Q r m δ β‖)
          fun β _ ↦ ?_).trans_eq ?_
        · rw [Matrix.sum_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
            rw [Matrix.mul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ norm_mul_le _ _))
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun δ _ ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ r ∈ Finset.range (m + 1), evalSpecMaj Q A k α 1 R r m := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        dsimp only [evalSpecMaj]; split_ifs with hmr
        · have hp : R ^ m ≤ R ^ Q.totalDegree * R ^ r := by
            rw [← pow_add, add_comm Q.totalDegree r]; exact pow_le_pow_right₀ hR hmr
          exact (mul_le_mul (Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left
            ((evalSpectral_row_sum_le Q r m δ).trans_eq (ite_eq_left_iff.mpr fun h ↦ absurd hmr h))
            (norm_nonneg _)) hp (pow_nonneg hR0 _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hCQ)).trans_eq
            (by rw [← Finset.sum_mul]; ring)
        · rw [(isBanded_evalSpectral (le_refl Q.totalDegree)).1 r m (by omega)]; simp

private theorem mul_assoc_of_row_decay_evalSpectral_col_exp {D : ℕ}
    {A C_mat : GradedBlockMat D ℂ} (Q : MvPolynomial (Fin D) ℂ)
    (hA : ∀ (k : ℕ) (α : GradeIdx D k) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m)
    (hC : ∀ l : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ n δ β, ‖C_mat n l δ β‖ ≤ C * R ^ n) :
    (A.mul (evalSpectral Q)).mul C_mat = A.mul ((evalSpectral Q).mul C_mat) := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  obtain ⟨CC, RC, hCC, hRC, hbC⟩ := hC l
  have hentry : ∀ (α : GradeIdx D k) (β : GradeIdx D l),
      (Summable fun n : ℕ ↦ ((A.mul (evalSpectral Q)) k n * C_mat n l) α β) ∧
      (Summable fun m : ℕ ↦ (A k m * ((evalSpectral Q).mul C_mat) m l) α β) ∧
      (∑' n : ℕ, ((A.mul (evalSpectral Q)) k n * C_mat n l) α β) =
        ∑' m : ℕ, (A k m * ((evalSpectral Q).mul C_mat) m l) α β := fun α β ↦ by
    let f : ℕ → ℕ → ℂ := fun m n ↦ ∑ γ : GradeIdx D m, ∑ δ : GradeIdx D n,
      A k m α γ * evalSpectral Q m n γ δ * C_mat n l δ β
    obtain ⟨hgnn, hg_row, hg_outer, hfg0⟩ :=
      evalSpecMaj_props Q A k α hCC hRC (hA k α (2 * RC) (by linarith))
    have hfg : ∀ m n, ‖f m n‖ ≤ evalSpecMaj Q A k α CC RC m n :=
      hfg0 (fun n δ ↦ C_mat n l δ β) (fun n δ ↦ hbC n δ β)
    obtain ⟨_, hcol_sum, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg hg_row hg_outer
    have hL_eq : ∀ n : ℕ, ((A.mul (evalSpectral Q)) k n * C_mat n l) α β = ∑' m, f m n :=
      fun n ↦ by
        rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _
            (isUpperTriangular_evalSpectral Q),
          Matrix.sum_mul, Matrix.sum_apply, tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
            dsimp only [f]
            rw [isUpperTriangular_evalSpectral Q m n (Nat.lt_of_not_ge (by simpa using hm))]
            simp]
        exact Finset.sum_congr rfl fun m _ ↦ Matrix.mul_apply.trans
          ((Finset.sum_congr rfl fun δ _ ↦ by
            rw [Matrix.mul_apply, Finset.sum_mul]).trans Finset.sum_comm)
    have hR_eq : ∀ m : ℕ, (A k m * ((evalSpectral Q).mul C_mat) m l) α β = ∑' n, f m n :=
      fun m ↦ by
        have hvan : ∀ n : ℕ, m + Q.totalDegree + 1 ≤ n → evalSpectral Q m n = 0 := fun n hn ↦
          (isBanded_evalSpectral (le_refl Q.totalDegree)).1 m n (by omega)
        rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan, Matrix.mul_sum,
          Matrix.sum_apply, tsum_eq_sum (s := Finset.range (m + Q.totalDegree + 1)) fun n hn ↦ by
            dsimp only [f]; rw [hvan n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]; simp]
        exact Finset.sum_congr rfl fun n _ ↦ Matrix.mul_apply.trans
          (Finset.sum_congr rfl fun γ _ ↦ by
            rw [Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun δ _ ↦ (mul_assoc _ _ _).symm)
    refine ⟨hcol_sum.congr fun n ↦ (hL_eq n).symm,
      Summable.of_norm_bounded hg_outer fun m ↦ by
        have hf_norm : Summable fun n ↦ ‖f m n‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfg m) (hg_row m)
        rw [hR_eq m]
        exact (norm_tsum_le_tsum_norm hf_norm).trans (hf_norm.tsum_le_tsum (hfg m) (hg_row m)),
      by simp_rw [hL_eq, hR_eq]; exact hcomm⟩
  ext α β
  rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def,
    matrix_tsum_apply (Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦ (hentry α' β').1),
    matrix_tsum_apply (Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦ (hentry α' β').2.1)]
  exact (hentry α β).2.2

private theorem mul_assoc_of_row_decay_expBounded_col_decay {D : ℕ}
    {A M C_mat : GradedBlockMat D ℂ}
    (hA : ∀ (k : ℕ) (α : GradeIdx D k) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m)
    (hM : IsExpBoundedMat M)
    (hC : ∀ (l : ℕ) (β : GradeIdx D l) (R : ℝ), 1 ≤ R →
      Summable fun n : ℕ ↦ (∑ δ : GradeIdx D n, ‖C_mat n l δ β‖) * R ^ n) :
    (A.mul M).mul C_mat = A.mul (M.mul C_mat) := by
  obtain ⟨CM, RM, hCM, hRM, hbM⟩ := hM
  have hRM0 : 0 ≤ RM := by linarith
  have hAM_sum : ∀ k n, Summable fun m : ℕ ↦ A k m * M m n := fun k n ↦
    Pi.summable.mpr fun α ↦ Pi.summable.mpr fun δ ↦
      Summable.of_norm_bounded ((hA k α RM hRM).mul_left (CM * RM ^ n)) fun m ↦ by
        rw [Matrix.mul_apply]
        calc ‖∑ γ : GradeIdx D m, A k m α γ * M m n γ δ‖
            ≤ ∑ γ : GradeIdx D m, ‖A k m α γ‖ * (CM * RM ^ (m + n)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbM m n γ δ) (norm_nonneg _))
          _ = (CM * RM ^ n) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * RM ^ m) := by
              rw [← Finset.sum_mul, pow_add]; ring
  have hMC_sum : ∀ m l, Summable fun n : ℕ ↦ M m n * C_mat n l := fun m l ↦
    Pi.summable.mpr fun γ ↦ Pi.summable.mpr fun β ↦
      Summable.of_norm_bounded ((hC l β RM hRM).mul_left (CM * RM ^ m)) fun n ↦ by
        rw [Matrix.mul_apply]
        calc ‖∑ δ : GradeIdx D n, M m n γ δ * C_mat n l δ β‖
            ≤ ∑ δ : GradeIdx D n, (CM * RM ^ (m + n)) * ‖C_mat n l δ β‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbM m n γ δ) (norm_nonneg _))
          _ = (CM * RM ^ m) * ((∑ δ : GradeIdx D n, ‖C_mat n l δ β‖) * RM ^ n) := by
              rw [← Finset.mul_sum, pow_add]; ring
  refine GradedBlockMat.ext fun k l ↦ ?_
  have hentry : ∀ (α : GradeIdx D k) (β : GradeIdx D l),
      (Summable fun n : ℕ ↦ ((A.mul M) k n * C_mat n l) α β) ∧
      (Summable fun m : ℕ ↦ (A k m * (M.mul C_mat) m l) α β) ∧
      (∑' n : ℕ, ((A.mul M) k n * C_mat n l) α β) =
        ∑' m : ℕ, (A k m * (M.mul C_mat) m l) α β := fun α β ↦ by
    let f : ℕ → ℕ → ℂ := fun m n ↦ ∑ γ : GradeIdx D m, ∑ δ : GradeIdx D n,
      A k m α γ * M m n γ δ * C_mat n l δ β
    let g : ℕ → ℕ → ℝ := fun m n ↦
      CM * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * RM ^ m) *
        ((∑ δ : GradeIdx D n, ‖C_mat n l δ β‖) * RM ^ n)
    have hgnn : ∀ m n, 0 ≤ g m n := fun _ _ ↦ by dsimp only [g]; positivity
    have hfg : ∀ m n, ‖f m n‖ ≤ g m n := fun m n ↦ by
      dsimp only [f, g]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbM m n γ δ) (norm_nonneg _)) (norm_nonneg _))).trans_eq
        (sum_prod_norm_bound _ _ CM RM m n))
    have hg_row : ∀ m, Summable (g m) := fun _ ↦ (hC l β RM hRM).mul_left _
    have hg_outer : Summable fun m ↦ ∑' n, g m n := by
      have heq : (fun m ↦ ∑' n, g m n) = fun m ↦
          (CM * ∑' n, (∑ δ : GradeIdx D n, ‖C_mat n l δ β‖) * RM ^ n) *
            ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * RM ^ m) := by
        ext m; dsimp only [g]; rw [tsum_mul_left]; ring
      rw [heq]; exact (hA k α RM hRM).mul_left _
    obtain ⟨_, hcol_sum, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg hg_row hg_outer
    have hL_eq : ∀ n : ℕ, ((A.mul M) k n * C_mat n l) α β = ∑' m, f m n := fun n ↦ by
      rw [Matrix.mul_apply]
      have h1 : ∀ δ : GradeIdx D n, (A.mul M) k n α δ * C_mat n l δ β =
          ∑' m : ℕ, ∑ γ : GradeIdx D m, A k m α γ * M m n γ δ * C_mat n l δ β := fun δ ↦ by
        rw [GradedBlockMat.mul_def, matrix_tsum_apply (hAM_sum k n) α δ, ← tsum_mul_right]
        exact tsum_congr fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum fun δ _ ↦
        ((Pi.summable.mp (Pi.summable.mp (hAM_sum k n) α) δ).mul_right (C_mat n l δ β)).congr
          fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]]
      exact tsum_congr fun _ ↦ Finset.sum_comm
    have hR_eq : ∀ m : ℕ, (A k m * (M.mul C_mat) m l) α β = ∑' n, f m n := fun m ↦ by
      rw [Matrix.mul_apply]
      have h1 : (∑ γ : GradeIdx D m, A k m α γ * (M.mul C_mat) m l γ β) =
          ∑ γ : GradeIdx D m, A k m α γ * ∑' n : ℕ, ∑ δ : GradeIdx D n,
            M m n γ δ * C_mat n l δ β := Finset.sum_congr rfl fun γ _ ↦ by
        rw [GradedBlockMat.mul_def, matrix_tsum_apply (hMC_sum m l) γ β]
        exact congrArg _ (tsum_congr fun _ ↦ Matrix.mul_apply)
      rw [h1, sum_mul_tsum_finset (b := fun n γ δ ↦ M m n γ δ * C_mat n l δ β) _ fun γ ↦
        (Pi.summable.mp (Pi.summable.mp (hMC_sum m l) γ) β).congr fun _ ↦ Matrix.mul_apply]
      exact tsum_congr fun n ↦ Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    refine ⟨hcol_sum.congr fun n ↦ (hL_eq n).symm,
      Summable.of_norm_bounded hg_outer fun m ↦ by
        have hf_norm : Summable fun n ↦ ‖f m n‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfg m) (hg_row m)
        rw [hR_eq m]
        exact (norm_tsum_le_tsum_norm hf_norm).trans (hf_norm.tsum_le_tsum (hfg m) (hg_row m)),
      by simp_rw [hL_eq, hR_eq]; exact hcomm⟩
  ext α β
  rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def,
    matrix_tsum_apply (Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦ (hentry α' β').1),
    matrix_tsum_apply (Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦ (hentry α' β').2.1)]
  exact (hentry α β).2.2

/-! ### Bilinear wave matrix identity -/

/-- Cleared right-inverse central wave relation `G (W₂(t))⁻¹ = (W₁(t))⁻¹` for an exponentially
bounded Gram matrix `G`, entire time sequences `t₁, t₂`, and quasidefinite `G(t)`. -/
theorem gram_mul_waveMat₂Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    G.mul (waveMat₂Inv G t₁ t₂) = waveMat₁Inv G t₁ t₂ := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hS₁i := (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)).1
  have hS₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hGt_S₂i : (todaGram G t₁ t₂).mul (tildeS₂Inv G t₁ t₂) =
      (todaS₁ G t₁ t₂).unitriInv := by
    have hfac : todaGram G t₁ t₂ = (todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂) := by
      rw [tildeS₂_def, todaS₁_def, todaH_def, todaS₂_def]; exact hf.eq_factor
    rw [hfac, GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁i.isRowFinite, hS₂i.isColFinite⟩)),
      tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.mul_one]
  obtain ⟨Cg, Rg, hCg, hRg, hbg⟩ := isExpBoundedMat_todaGram hG ht₁ ht₂
  have hRg0 : 0 ≤ Rg := by linarith
  have hW_Gt : (vacuumWave (-t₁)).mul (todaGram G t₁ t₂) =
      G.mul (vacuumWave (-t₂)).transpose := by
    have hsem := todaGram_add hG ht₁ ht₂ ht₁.neg isEntireTime_zero
    rw [add_neg_cancel, add_zero, todaGram_def G 0 t₂, vacuumWave_zero,
      GradedBlockMat.one_mul] at hsem
    rw [todaGram_def (todaGram G t₁ t₂) (-t₁) 0, neg_zero, vacuumWave_zero,
      GradedBlockMat.transpose_one, GradedBlockMat.mul_one] at hsem
    exact hsem.symm
  obtain ⟨C, R, hC, hR, hb⟩ := hG.transpose
  have hR0 : 0 ≤ R := by linarith
  have hsum_GW : ∀ k r α β,
      Summable fun m : ℕ ↦ (G k m * (vacuumWave (-t₂)).transpose m r) α β :=
    fun k r α β ↦
      (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
        (ht₂.neg R hR0) r k).1 β) α).congr fun m ↦ by
        have h := congrFun (congrFun (Matrix.transpose_mul (G k m)
          ((vacuumWave (-t₂)).transpose m r)) β) α
        simpa [GradedBlockMat.transpose_apply] using h.symm
  rw [waveMat₁Inv_def, ← hGt_S₂i,
    ← mul_assoc_of_summable_isColFinite (fun k r α β ↦
      Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hCg hRg hbg (fun _ ↦ le_rfl)
        (ht₁.neg Rg hRg0) k r).1 α) β) hS₂i.isColFinite,
    hW_Gt, mul_assoc_of_summable_isColFinite hsum_GW hS₂i.isColFinite, ← waveMat₂Inv_def]

/-- Columnwise exponential bound on `waveMat₁Inv G t₁ t₂` for fixed right block `l`. -/
theorem waveMat₁Inv_col_expBounded {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (l : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖waveMat₁Inv G t₁ t₂ k l α β‖ ≤ C * R ^ k := by
  rw [waveMat₁Inv_def]
  exact vacuumWave_mul_col_expBounded ht₁.neg l (unitriInv_todaS₁_col_expBounded hG ht₁ ht₂ hqd l)

/-- Rowwise exponential bound on `waveMat₂ G t₁ t₂` for fixed left block `k`. -/
theorem waveMat₂_row_expBounded {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (k : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ m α β, ‖waveMat₂ G t₁ t₂ k m α β‖ ≤ C * R ^ m := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hb₀⟩ := tildeS₂_row_expBounded hG ht₁ ht₂ hqd k
  obtain ⟨C', R, hC', hR, hb'⟩ := vacuumWave_mul_col_expBounded
    (B := (tildeS₂ G t₁ t₂).transpose) ht₂ k ⟨C₀, R₀, hC₀, hR₀, fun r α β ↦ hb₀ r β α⟩
  refine ⟨C', R, hC', hR, fun m α β ↦ ?_⟩
  have htr : waveMat₂ G t₁ t₂ k m α β =
      ((vacuumWave t₂).mul (tildeS₂ G t₁ t₂).transpose) m k β α := by
    have h := congrArg (fun M : GradedBlockMat D ℂ ↦ M m k β α)
      (GradedBlockMat.transpose_mul (tildeS₂ G t₁ t₂) (vacuumWave t₂).transpose)
    simpa only [waveMat₂_def, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
      GradedBlockMat.transpose_transpose] using h
  rw [htr]; exact hb' m β α

private theorem waveMat₂Inv_transpose_eq {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (waveMat₂Inv G t₁ t₂).transpose =
      (tildeS₂Inv G t₁ t₂).transpose.mul (vacuumWave (-t₂)) := by
  rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]

private theorem waveMat₂Inv_transpose_row_summable {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ : TimeSeq D) {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂)
    {R : ℝ} (hR : 1 ≤ R) (l : ℕ) (β : GradeIdx D l) :
    Summable fun m : ℕ ↦
      (∑ γ : GradeIdx D m, ‖(waveMat₂Inv G t₁ t₂).transpose l m β γ‖) * R ^ m := by
  rw [waveMat₂Inv_transpose_eq]
  exact lower_mul_vacuumWave_row_summable
    (GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_tildeS₂Inv G t₁ t₂))
    ht₂.neg hR l β

private theorem waveMat₂Inv_col_summable {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ : TimeSeq D) {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂)
    {R : ℝ} (hR : 1 ≤ R) (l : ℕ) (β : GradeIdx D l) :
    Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₂Inv G t₁ t₂ m l γ β‖) * R ^ m :=
  waveMat₂Inv_transpose_row_summable G t₁ ht₂ hR l β

/-- Columnwise exponential bound on `waveMat₂Inv G t₁ t₂` for fixed right block `l` and entire
second time sequence `t₂`. -/
theorem waveMat₂Inv_col_expBounded {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ : TimeSeq D)
    {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂) (l : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖waveMat₂Inv G t₁ t₂ k l α β‖ ≤ C * R ^ k := by
  let colSum : GradeIdx D l → ℝ := fun β ↦
    ∑' k : ℕ, (∑ α : GradeIdx D k, ‖waveMat₂Inv G t₁ t₂ k l α β‖) * (1 : ℝ) ^ k
  have hcol_nn : ∀ β, 0 ≤ colSum β := fun β ↦
    tsum_nonneg fun k ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  refine ⟨∑ β : GradeIdx D l, colSum β, 1, Finset.sum_nonneg fun β _ ↦ hcol_nn β, le_rfl,
    fun k α β ↦ ?_⟩
  rw [one_pow, mul_one]
  have h1 : ‖waveMat₂Inv G t₁ t₂ k l α β‖ ≤
      (∑ α' : GradeIdx D k, ‖waveMat₂Inv G t₁ t₂ k l α' β‖) * (1 : ℝ) ^ k := by
    rw [one_pow, mul_one]
    exact Finset.single_le_sum (f := fun α' : GradeIdx D k ↦ ‖waveMat₂Inv G t₁ t₂ k l α' β‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α)
  exact (h1.trans ((waveMat₂Inv_col_summable G t₁ ht₂ le_rfl l β).le_tsum k
    fun _ _ ↦ by positivity)).trans
    (Finset.single_le_sum (f := colSum) (fun β' _ ↦ hcol_nn β') (Finset.mem_univ β))

/-- Right-associated bilinear wave matrix identity
`Ŵ₁(t') (Q₁(Λ) W₁(t)⁻¹) = Ŵ₂(t') (Q₂(Λ)ᵀ W₂(t)⁻¹)` under a Toda linear spectral transformation
`Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G`. -/
theorem bilinear_wave_assoc {D : ℕ} {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ t₁' t₂' : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (ht₁' : IsEntireTime t₁') (ht₂' : IsEntireTime t₂')
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqd' : IsQuasiDefiniteMat (todaGram GHat t₁' t₂'))
    (hspec : IsTodaLinearSpectral Q₁ Q₂ G GHat) :
    (waveMat₁ GHat t₁' t₂').mul ((evalSpectral Q₁).mul (waveMat₁Inv G t₁ t₂)) =
      (waveMat₂ GHat t₁' t₂').mul ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) := by
  obtain ⟨CG, RG, hCG, hRG, hbG⟩ := id hG
  obtain ⟨CGh, RGh, hCGh, hRGh, hbGh⟩ := id hGHat
  have hsum_GW₂ : ∀ r l α β,
      Summable fun m : ℕ ↦ (G r m * waveMat₂Inv G t₁ t₂ m l) α β := fun r l α β ↦
    Summable.of_norm_bounded
      ((waveMat₂Inv_col_summable G t₁ ht₂ hRG l β).mul_left (CG * RG ^ r)) fun m ↦ by
        rw [Matrix.mul_apply]
        calc ‖∑ γ : GradeIdx D m, G r m α γ * waveMat₂Inv G t₁ t₂ m l γ β‖
            ≤ ∑ γ : GradeIdx D m, (CG * RG ^ (r + m)) * ‖waveMat₂Inv G t₁ t₂ m l γ β‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbG r m α γ) (norm_nonneg _))
          _ = (CG * RG ^ r) *
                ((∑ γ : GradeIdx D m, ‖waveMat₂Inv G t₁ t₂ m l γ β‖) * RG ^ m) := by
              rw [← Finset.mul_sum, pow_add]; ring
  have hGh_Q₂_W₂ :
      (GHat.mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂) =
        GHat.mul ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) := by
    have htr : ((GHat.mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂)).transpose =
        (GHat.mul ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂))).transpose := by
      simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
      exact (mul_assoc_of_row_decay_evalSpectral_col_exp Q₂
        (fun l β R hR ↦ waveMat₂Inv_col_summable G t₁ ht₂ hR l β)
        (fun k ↦ ⟨CGh * RGh ^ k, RGh, by positivity, hRGh, fun n δ α ↦ by
          change ‖GHat k n α δ‖ ≤ _
          exact (hbGh k n α δ).trans_eq (by rw [pow_add]; ring)⟩)).symm
    rw [← GradedBlockMat.transpose_transpose
      ((GHat.mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂)), htr,
      GradedBlockMat.transpose_transpose]
  have hstep₁ : (evalSpectral Q₁).mul (waveMat₁Inv G t₁ t₂) =
      GHat.mul ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) := by
    rw [← gram_mul_waveMat₂Inv hG ht₁ ht₂ hqd,
      ← mul_assoc_of_isRowFinite_summable (isRowFinite_evalSpectral Q₁) hsum_GW₂,
      ← (isTodaLinearSpectral_iff Q₁ Q₂ G GHat).mp hspec, hGh_Q₂_W₂]
  have hW₁_row : ∀ (k : ℕ) (α : GradeIdx D k) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₁ GHat t₁' t₂' k m α γ‖) * R ^ m :=
    fun k α _ hR ↦ lower_mul_vacuumWave_row_summable
      (isLowerUnitriangular_todaS₁ GHat t₁' t₂').1 ht₁' hR k α
  have hQ₂W₂_col : ∀ (l : ℕ) (β : GradeIdx D l) (R : ℝ), 1 ≤ R →
      Summable fun n : ℕ ↦
        (∑ δ : GradeIdx D n,
          ‖((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) n l δ β‖) * R ^ n :=
    fun l β _ hR ↦ by
      have hs := mul_evalSpectral_row_summable Q₂
        (A := (waveMat₂Inv G t₁ t₂).transpose) (k := l) (α := β)
        (fun R' hR' ↦ waveMat₂Inv_col_summable G t₁ ht₂ hR' l β) hR
      exact hs.congr fun n ↦ by
        have htr : ((waveMat₂Inv G t₁ t₂).transpose.mul (evalSpectral Q₂)) l n =
            (((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) n l)ᵀ := by
          have h := congrArg (fun M : GradedBlockMat D ℂ ↦ M l n)
            (GradedBlockMat.transpose_mul (evalSpectral Q₂).transpose (waveMat₂Inv G t₁ t₂))
          simpa [GradedBlockMat.transpose_apply] using h.symm
        rw [htr]; rfl
  rw [hstep₁,
    ← mul_assoc_of_row_decay_expBounded_col_decay hW₁_row hGHat hQ₂W₂_col,
    waveMat₁_mul_gram hGHat ht₁' ht₂' hqd']

/-- Left-associated bilinear wave matrix identity
`(Ŵ₁(t') Q₁(Λ)) W₁(t)⁻¹ = (Ŵ₂(t') Q₂(Λ)ᵀ) W₂(t)⁻¹` under a Toda linear spectral transformation
`Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G`. -/
theorem bilinear_wave {D : ℕ} {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ t₁' t₂' : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (ht₁' : IsEntireTime t₁') (ht₂' : IsEntireTime t₂')
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqd' : IsQuasiDefiniteMat (todaGram GHat t₁' t₂'))
    (hspec : IsTodaLinearSpectral Q₁ Q₂ G GHat) :
    ((waveMat₁ GHat t₁' t₂').mul (evalSpectral Q₁)).mul (waveMat₁Inv G t₁ t₂) =
      ((waveMat₂ GHat t₁' t₂').mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂) := by
  have hLHS : ((waveMat₁ GHat t₁' t₂').mul (evalSpectral Q₁)).mul (waveMat₁Inv G t₁ t₂) =
      (waveMat₁ GHat t₁' t₂').mul ((evalSpectral Q₁).mul (waveMat₁Inv G t₁ t₂)) :=
    mul_assoc_of_row_decay_evalSpectral_col_exp Q₁
      (fun k α _ hR ↦ lower_mul_vacuumWave_row_summable
        (isLowerUnitriangular_todaS₁ GHat t₁' t₂').1 ht₁' hR k α)
      (waveMat₁Inv_col_expBounded hG ht₁ ht₂ hqd)
  have hRHS : ((waveMat₂ GHat t₁' t₂').mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂) =
      (waveMat₂ GHat t₁' t₂').mul ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂)) := by
    have htr : (((waveMat₂ GHat t₁' t₂').mul (evalSpectral Q₂).transpose).mul
          (waveMat₂Inv G t₁ t₂)).transpose =
        ((waveMat₂ GHat t₁' t₂').mul
          ((evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂))).transpose := by
      simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
      exact (mul_assoc_of_row_decay_evalSpectral_col_exp Q₂
        (fun l β _ hR ↦ waveMat₂Inv_col_summable G t₁ ht₂ hR l β)
        (fun k ↦ by
          obtain ⟨C, R, hC, hR, hb⟩ := waveMat₂_row_expBounded hGHat ht₁' ht₂' hqd' k
          exact ⟨C, R, hC, hR, fun n δ α ↦ hb n α δ⟩)).symm
    rw [← GradedBlockMat.transpose_transpose
      (((waveMat₂ GHat t₁' t₂').mul (evalSpectral Q₂).transpose).mul (waveMat₂Inv G t₁ t₂)),
      htr, GradedBlockMat.transpose_transpose]
  rw [hLHS, hRHS, bilinear_wave_assoc hG hGHat ht₁ ht₂ ht₁' ht₂' hqd hqd' hspec]

/-! ### Torus contour integral orthogonality and matrix product representations -/

private theorem monomialStarVec_eq_prod_zpow {D : ℕ} (z : Fin D → ℂ) (l : ℕ)
    (β : GradeIdx D l) :
    monomialStarVec z l β = ∏ i : Fin D, z i ^ (-(β.val i : ℤ) - 1) := by
  change (∏ i : Fin D, (z i)⁻¹) * monomialEvalVec (fun i ↦ (z i)⁻¹) l β = _
  rw [monomialEvalVec_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, inv_pow]

private theorem norm_torusMap_zero {D : ℕ} (r θ : Fin D → ℝ) (i : Fin D) :
    ‖torusMap 0 r θ i‖ = |r i| := by
  simp [torusMap, Complex.norm_exp_ofReal_mul_I]

private theorem torusMap_zero_ne_zero {D : ℕ} {r : Fin D → ℝ} (hr : ∀ i : Fin D, r i ≠ 0)
    (θ : Fin D → ℝ) (i : Fin D) : torusMap 0 r θ i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_torusMap_zero]
  exact abs_ne_zero.mpr (hr i)

private theorem torusIntegral_congr_torusMap {D : ℕ} {f g : (Fin D → ℂ) → ℂ}
    (c : Fin D → ℂ) (R : Fin D → ℝ)
    (h : ∀ θ : Fin D → ℝ, f (torusMap c R θ) = g (torusMap c R θ)) :
    torusIntegral f c R = torusIntegral g c R := by
  simp only [torusIntegral, h]

private theorem continuous_prod_torusMap_zpow {D : ℕ} {r : Fin D → ℝ}
    (hr : ∀ i : Fin D, r i ≠ 0) (n : Fin D → ℤ) :
    Continuous fun θ : Fin D → ℝ ↦ ∏ i : Fin D, (torusMap 0 r θ i) ^ n i := by
  have hi : ∀ i : Fin D, Continuous fun θ : Fin D → ℝ ↦ (torusMap 0 r θ i) ^ n i := fun i ↦ by
    have hc : Continuous fun θ : Fin D → ℝ ↦ torusMap 0 r θ i := by
      simp only [torusMap, Pi.zero_apply, zero_add]
      fun_prop
    exact continuous_iff_continuousAt.mpr fun θ ↦
      hc.continuousAt.zpow₀ (n i) (Or.inl (torusMap_zero_ne_zero hr θ i))
  suffices ∀ s : Finset (Fin D),
      Continuous fun θ : Fin D → ℝ ↦ ∏ i ∈ s, (torusMap 0 r θ i) ^ n i from this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h : (fun θ : Fin D → ℝ ↦ ∏ i ∈ s.cons a ha, (torusMap 0 r θ i) ^ n i) =
        ((fun θ ↦ (torusMap 0 r θ a) ^ n a) * fun θ ↦ ∏ i ∈ s, (torusMap 0 r θ i) ^ n i) :=
      funext fun _ ↦ Finset.prod_cons _
    rw [h]; exact (hi a).mul ih

private theorem torusIntegrable_prod_zpow {D : ℕ} {r : Fin D → ℝ}
    (hr : ∀ i : Fin D, r i ≠ 0) (n : Fin D → ℤ) :
    TorusIntegrable (fun z : Fin D → ℂ ↦ ∏ i : Fin D, z i ^ n i) 0 r :=
  (continuous_prod_torusMap_zpow hr n).integrableOn_Icc

private theorem circleIntegral_zpow_zero {r : ℝ} (hr : r ≠ 0) (m : ℤ) :
    (∮ z in C(0, r), z ^ m) = if m = -1 then 2 * Real.pi * Complex.I else 0 := by
  have heq : (fun z : ℂ ↦ z ^ m) = fun z : ℂ ↦ (z - 0) ^ m := funext fun z ↦ by rw [sub_zero]
  rw [heq]; split_ifs with hm
  · subst hm
    have hinv : (fun z : ℂ ↦ (z - (0 : ℂ)) ^ (-1 : ℤ)) = fun z ↦ (z - 0)⁻¹ :=
      funext fun z ↦ zpow_neg_one (z - 0)
    rw [hinv, circleIntegral.integral_sub_center_inv 0 hr]
  · exact circleIntegral.integral_sub_zpow_of_ne hm 0 0 r

private theorem torusIntegral_prod_zpow {D : ℕ} :
    ∀ {r : Fin D → ℝ}, (∀ i : Fin D, r i ≠ 0) → ∀ n : Fin D → ℤ,
      torusIntegral (fun z : Fin D → ℂ ↦ ∏ i : Fin D, z i ^ n i) 0 r =
        ∏ i : Fin D, ∮ z in C(0, r i), z ^ n i := by
  induction D with
  | zero => intro r _ n; simp [torusIntegral_dim0]
  | succ D ih =>
    intro r hr n
    rw [torusIntegral_succ (torusIntegrable_prod_zpow hr n)]
    have heq : ∀ x : ℂ,
        torusIntegral
          (fun y : Fin D → ℂ ↦ ∏ i : Fin (D + 1), (Fin.cons x y : Fin (D + 1) → ℂ) i ^ n i)
          0 (r ∘ Fin.succ) =
        x ^ n 0 * ∏ j : Fin D, ∮ z in C(0, r (Fin.succ j)), z ^ n (Fin.succ j) := fun x ↦ by
      have hprod :
          (fun y : Fin D → ℂ ↦ ∏ i : Fin (D + 1), (Fin.cons x y : Fin (D + 1) → ℂ) i ^ n i) =
          fun y : Fin D → ℂ ↦ x ^ n 0 * ∏ j : Fin D, y j ^ n (Fin.succ j) :=
        funext fun _ ↦ Fin.prod_univ_succ _
      rw [hprod, torusIntegral_const_mul,
        ih (r := r ∘ Fin.succ) (fun j ↦ hr (Fin.succ j)) (fun j ↦ n (Fin.succ j))]; rfl
    have hcongr :
        (fun x : ℂ ↦ torusIntegral
          (fun y : Fin D → ℂ ↦ ∏ i : Fin (D + 1), (Fin.cons x y : Fin (D + 1) → ℂ) i ^ n i)
          ((0 : Fin (D + 1) → ℂ) ∘ Fin.succ) (r ∘ Fin.succ)) =
        fun x : ℂ ↦
          (∏ j : Fin D, ∮ z in C(0, r (Fin.succ j)), z ^ n (Fin.succ j)) * x ^ n 0 :=
      funext fun x ↦ (heq x).trans (mul_comm _ _)
    change (∮ x in C(0, r 0),
        torusIntegral
          (fun y : Fin D → ℂ ↦ ∏ i : Fin (D + 1), (Fin.cons x y : Fin (D + 1) → ℂ) i ^ n i)
          ((0 : Fin (D + 1) → ℂ) ∘ Fin.succ) (r ∘ Fin.succ)) = _
    rw [hcongr, circleIntegral.integral_const_mul, mul_comm, Fin.prod_univ_succ]

/-- Laurent monomial orthogonality on the distinguished `D`-torus `T(0, r)` (`∀ i, r i ≠ 0`):
`∯_{T(0, r)} χ(z)_{k,α} χ*(z)_{l,β} dz = (2 π i)^D` when `α.val = β.val`, and `0` otherwise. -/
theorem torusIntegral_monomialEvalVec_mul_monomialStarVec {D : ℕ} {r : Fin D → ℝ}
    (hr : ∀ i : Fin D, r i ≠ 0) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    torusIntegral (fun z ↦ monomialEvalVec z k α * monomialStarVec z l β) 0 r =
      if α.val = β.val then (2 * Real.pi * Complex.I) ^ D else 0 := by
  let n : Fin D → ℤ := fun i ↦ (α.val i : ℤ) - (β.val i : ℤ) - 1
  have hcongr : torusIntegral (fun z ↦ monomialEvalVec z k α * monomialStarVec z l β) 0 r =
      torusIntegral (fun z : Fin D → ℂ ↦ ∏ i : Fin D, z i ^ n i) 0 r :=
    torusIntegral_congr_torusMap 0 r fun θ ↦ by
      rw [monomialEvalVec_eq_prod, monomialStarVec_eq_prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast, ← zpow_add₀ (torusMap_zero_ne_zero hr θ i)]
      dsimp only [n]; ring_nf
  rw [hcongr, torusIntegral_prod_zpow hr n]; simp_rw [circleIntegral_zpow_zero (hr _)]
  by_cases hab : α.val = β.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    have hall : ∀ i : Fin D, n i = -1 := fun i ↦ by dsimp only [n]; rw [hab]; ring
    simp [hall]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin D, α.val i ≠ β.val i := by
      by_contra hall; push Not at hall; exact hab (Finsupp.ext hall)
    have hne : n i₀ ≠ -1 := by dsimp only [n]; omega
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

/-- Dual Laurent monomial orthogonality on the distinguished `D`-torus `T(0, r)` (`∀ i, r i ≠ 0`):
`∯_{T(0, r)} χ*(z)_{k,α} χ(z)_{l,β} dz = (2 π i)^D` when `α.val = β.val`, and `0` otherwise. -/
theorem torusIntegral_monomialStarVec_mul_monomialEvalVec {D : ℕ} {r : Fin D → ℝ}
    (hr : ∀ i : Fin D, r i ≠ 0) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    torusIntegral (fun z ↦ monomialStarVec z k α * monomialEvalVec z l β) 0 r =
      if α.val = β.val then (2 * Real.pi * Complex.I) ^ D else 0 := by
  have hcomm : (fun z : Fin D → ℂ ↦ monomialStarVec z k α * monomialEvalVec z l β) =
      fun z ↦ monomialEvalVec z l β * monomialStarVec z k α := funext fun _ ↦ mul_comm _ _
  rw [hcomm, torusIntegral_monomialEvalVec_mul_monomialStarVec hr l k β α]
  by_cases h : α.val = β.val <;> simp [h, eq_comm]

private theorem torusIntegral_tsum {D : ℕ} {ι : Type*} [Countable ι]
    {f : ι → (Fin D → ℂ) → ℂ} {r : Fin D → ℝ} {b : ι → ℝ}
    (hf : ∀ i : ι, TorusIntegrable (f i) 0 r) (hb_sum : Summable b)
    (hb : ∀ (i : ι) (θ : Fin D → ℝ), ‖f i (torusMap 0 r θ)‖ ≤ b i) :
    torusIntegral (fun z ↦ ∑' i : ι, f i z) 0 r = ∑' i : ι, torusIntegral (f i) 0 r := by
  let S : Set (Fin D → ℝ) := Set.Icc (0 : Fin D → ℝ) fun _ ↦ 2 * Real.pi
  let μ := MeasureTheory.volume.restrict S
  let J : (Fin D → ℝ) → ℂ := fun θ ↦
    ∏ a : Fin D, (r a : ℂ) * Complex.exp (θ a * Complex.I) * Complex.I
  let F : ι → (Fin D → ℝ) → ℂ := fun i θ ↦ J θ • f i (torusMap 0 r θ)
  have hJ_norm : ∀ θ : Fin D → ℝ, ‖J θ‖ = ∏ a : Fin D, |r a| := fun θ ↦ by
    dsimp only [J]; rw [norm_prod]; exact Finset.prod_congr rfl fun a _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
  have hF_int : ∀ i : ι, MeasureTheory.Integrable (F i) μ := fun i ↦ (hf i).function_integrable
  have hF_bound : ∀ (i : ι) (θ : Fin D → ℝ), ‖F i θ‖ ≤ (∏ a : Fin D, |r a|) * b i := fun i θ ↦ by
    dsimp only [F]; rw [norm_smul, hJ_norm θ]
    exact mul_le_mul_of_nonneg_left (hb i θ) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hvol_lt : MeasureTheory.volume S < ⊤ := isCompact_Icc.measure_lt_top
  have hF_sum : Summable fun i : ι ↦ ∫ θ, ‖F i θ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((hb_sum.mul_left (∏ a : Fin D, |r a|)).mul_right (MeasureTheory.volume.real S))
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt
      (f := fun θ ↦ ‖F i θ‖) (C := (∏ a : Fin D, |r a|) * b i) fun θ _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF_bound i θ
    exact (le_abs_self _).trans (by simpa [μ, Real.norm_eq_abs] using hle)
  have hpt : ∀ θ : Fin D → ℝ, J θ • (∑' i : ι, f i (torusMap 0 r θ)) = ∑' i : ι, F i θ :=
    fun θ ↦ by dsimp only [F]; simp_rw [smul_eq_mul]; exact tsum_mul_left.symm
  change (∫ θ, J θ • (∑' i : ι, f i (torusMap 0 r θ)) ∂μ) = ∑' i : ι, ∫ θ, F i θ ∂μ
  simp_rw [hpt]; exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm

private theorem norm_monomialEvalVec_eq_prod {D : ℕ} (z : Fin D → ℂ) (k : ℕ) (α : GradeIdx D k) :
    ‖monomialEvalVec z k α‖ = ∏ i : Fin D, ‖z i‖ ^ α.val i := by
  rw [monomialEvalVec_eq_prod, norm_prod]; exact Finset.prod_congr rfl fun i _ ↦ norm_pow _ _

private theorem norm_monomialStarVec_eq_prod {D : ℕ} (z : Fin D → ℂ) (l : ℕ) (β : GradeIdx D l) :
    ‖monomialStarVec z l β‖ = ∏ i : Fin D, ‖z i‖ ^ (-(β.val i : ℤ) - 1) := by
  rw [monomialStarVec_eq_prod_zpow, norm_prod]; exact Finset.prod_congr rfl fun i _ ↦ norm_zpow _ _

private theorem tsumVec_apply_eq_tsum_sigma {D : ℕ} (A : GradedBlockMat D ℂ)
    (w : GradedBlockVec D ℂ) (k : ℕ) (α : GradeIdx D k)
    (hsig : Summable fun p : Σ m : ℕ, GradeIdx D m ↦ ‖A k p.1 α p.2 * w p.1 p.2‖) :
    A.tsumVec w k α = ∑' p : Σ m : ℕ, GradeIdx D m, A k p.1 α p.2 * w p.1 p.2 := by
  have hs := Summable.of_norm hsig
  have hrow : (fun m : ℕ ↦ ∑ β : GradeIdx D m, A k m α β * w m β) =
      fun m : ℕ ↦ ∑' β : GradeIdx D m, A k m α β * w m β := funext fun _ ↦ (tsum_fintype _).symm
  rw [GradedBlockMat.tsumVec_apply, hrow, ← hs.tsum_sigma' fun _ ↦ Summable.of_finite]

private theorem two_pi_I_pow_ne_zero (D : ℕ) : ((2 * Real.pi * Complex.I : ℂ) ^ D) ≠ 0 :=
  pow_ne_zero D (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

private theorem tsum_entry_eq_torusIntegral₁ {D : ℕ} (U V : GradedBlockMat D ℂ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 < r i)
    (hU : Summable fun p : Σ m : ℕ, GradeIdx D m ↦ ‖U k p.1 α p.2‖ * ∏ i : Fin D, r i ^ p.2.val i)
    (hV : Summable fun q : Σ m : ℕ, GradeIdx D m ↦
      ‖V q.1 l q.2 β‖ * ∏ i : Fin D, r i ^ (-(q.2.val i : ℤ) - 1)) :
    (Summable fun m : ℕ ↦ ‖(U k m * V m l) α β‖) ∧
      (∑' m : ℕ, (U k m * V m l) α β) = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
        torusIntegral (fun z ↦
          U.tsumVec (monomialEvalVec z) k α * V.transpose.tsumVec (monomialStarVec z) l β) 0 r := by
  let P := Σ m : ℕ, GradeIdx D m
  have hr_ne : ∀ i : Fin D, r i ≠ 0 := fun i ↦ (hr i).ne'
  let bu : P → ℝ := fun p ↦ ‖U k p.1 α p.2‖ * ∏ i : Fin D, r i ^ p.2.val i
  let bv : P → ℝ := fun q ↦ ‖V q.1 l q.2 β‖ * ∏ i : Fin D, r i ^ (-(q.2.val i : ℤ) - 1)
  have hbu_nn : ∀ p : P, 0 ≤ bu p := fun _ ↦
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i).le _)
  have hbv_nn : ∀ q : P, 0 ≤ bv q := fun _ ↦
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ zpow_nonneg (hr i).le _)
  have hprod_sum : Summable fun pq : P × P ↦ bu pq.1 * bv pq.2 :=
    ((hU.congr fun p ↦ (Real.norm_of_nonneg (hbu_nn p)).symm).mul_norm
      (hV.congr fun q ↦ (Real.norm_of_nonneg (hbv_nn q)).symm)).congr fun pq ↦
      Real.norm_of_nonneg (mul_nonneg (hbu_nn pq.1) (hbv_nn pq.2))
  have hdiag_inj : Function.Injective (fun p : P ↦ (p, p)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hdiag_sum : Summable fun p : P ↦ bu p * bv p := hprod_sum.comp_injective hdiag_inj
  have hrad_cancel : ∀ p : P,
      (∏ i : Fin D, r i) * (bu p * bv p) = ‖U k p.1 α p.2‖ * ‖V p.1 l p.2 β‖ := fun p ↦ by
    have hp : (∏ i : Fin D, r i) *
        ((∏ i : Fin D, r i ^ p.2.val i) * (∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1))) = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← zpow_natCast, ← zpow_add₀ (hr_ne i)]
      have hexp : (p.2.val i : ℤ) + (-(p.2.val i : ℤ) - 1) = -1 := by ring
      rw [hexp, zpow_neg_one, mul_inv_cancel₀ (hr_ne i)]
    dsimp only [bu, bv]
    calc (∏ i : Fin D, r i) *
            ((‖U k p.1 α p.2‖ * ∏ i : Fin D, r i ^ p.2.val i) *
              (‖V p.1 l p.2 β‖ * ∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1)))
        = (‖U k p.1 α p.2‖ * ‖V p.1 l p.2 β‖) *
            ((∏ i : Fin D, r i) * ((∏ i : Fin D, r i ^ p.2.val i) *
              (∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1)))) := by ring
      _ = ‖U k p.1 α p.2‖ * ‖V p.1 l p.2 β‖ := by rw [hp, mul_one]
  have huv_sig_norm : Summable fun p : P ↦ ‖U k p.1 α p.2 * V p.1 l p.2 β‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by rw [norm_mul, ← hrad_cancel p]) (hdiag_sum.mul_left (∏ i : Fin D, r i))
  have huv_mat_norm : Summable fun m : ℕ ↦ ‖(U k m * V m l) α β‖ := by
    have hpart := (summable_sigma_of_nonneg (f := fun p : P ↦ ‖U k p.1 α p.2 * V p.1 l p.2 β‖)
      (fun _ ↦ norm_nonneg _)).mp huv_sig_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hpart.2
    rw [tsum_fintype, Matrix.mul_apply]; exact norm_sum_le _ _
  have huv_eq : (∑' m : ℕ, (U k m * V m l) α β) = ∑' p : P, U k p.1 α p.2 * V p.1 l p.2 β := by
    have hs := Summable.of_norm huv_sig_norm
    rw [hs.tsum_sigma' fun _ ↦ Summable.of_finite]
    exact tsum_congr fun m ↦ by rw [tsum_fintype, Matrix.mul_apply]
  let term : P × P → (Fin D → ℂ) → ℂ := fun pq z ↦
    (U k pq.1.1 α pq.1.2 * V pq.2.1 l pq.2.2 β) *
      (monomialEvalVec z pq.1.1 pq.1.2 * monomialStarVec z pq.2.1 pq.2.2)
  have hnorm_eval : ∀ (p : P) (θ : Fin D → ℝ),
      ‖U k p.1 α p.2 * monomialEvalVec (torusMap 0 r θ) p.1 p.2‖ = bu p := fun p θ ↦ by
    rw [norm_mul, norm_monomialEvalVec_eq_prod]
    dsimp only [bu]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_torusMap_zero, abs_of_pos (hr i)]
  have hnorm_star : ∀ (q : P) (θ : Fin D → ℝ),
      ‖V.transpose l q.1 β q.2 * monomialStarVec (torusMap 0 r θ) q.1 q.2‖ = bv q := fun q θ ↦ by
    rw [norm_mul, norm_monomialStarVec_eq_prod, GradedBlockMat.transpose_apply,
      Matrix.transpose_apply]
    dsimp only [bv]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_torusMap_zero, abs_of_pos (hr i)]
  have hcongr : torusIntegral (fun z ↦
      U.tsumVec (monomialEvalVec z) k α * V.transpose.tsumVec (monomialStarVec z) l β) 0 r =
      torusIntegral (fun z ↦ ∑' pq : P × P, term pq z) 0 r :=
    torusIntegral_congr_torusMap 0 r fun θ ↦ by
      have h1 := tsumVec_apply_eq_tsum_sigma U (monomialEvalVec (torusMap 0 r θ)) k α
        (hU.congr fun p ↦ (hnorm_eval p θ).symm)
      have h2 := tsumVec_apply_eq_tsum_sigma V.transpose (monomialStarVec (torusMap 0 r θ)) l β
        (hV.congr fun q ↦ (hnorm_star q θ).symm)
      rw [h1, h2, tsum_mul_tsum_of_summable_norm
        (hU.congr fun p ↦ (hnorm_eval p θ).symm)
        (hV.congr fun q ↦ (hnorm_star q θ).symm)]
      exact tsum_congr fun pq ↦ by
        dsimp only [term]
        rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply]; ring
  have hterm_int : ∀ pq : P × P, TorusIntegrable (term pq) 0 r := fun pq ↦ by
    let n : Fin D → ℤ := fun i ↦ (pq.1.2.val i : ℤ) - (pq.2.2.val i : ℤ) - 1
    have hcont : Continuous fun θ : Fin D → ℝ ↦ term pq (torusMap 0 r θ) := by
      have heq : (fun θ : Fin D → ℝ ↦ term pq (torusMap 0 r θ)) =
          fun θ ↦ (U k pq.1.1 α pq.1.2 * V pq.2.1 l pq.2.2 β) *
            ∏ i : Fin D, (torusMap 0 r θ i) ^ n i := funext fun θ ↦ by
        dsimp only [term]
        rw [monomialEvalVec_eq_prod, monomialStarVec_eq_prod_zpow, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_natCast, ← zpow_add₀ (torusMap_zero_ne_zero hr_ne θ i)]
        dsimp only [n]; ring_nf
      rw [heq]; exact continuous_const.mul (continuous_prod_torusMap_zpow hr_ne n)
    exact hcont.integrableOn_Icc
  have hterm_bound : ∀ (pq : P × P) (θ : Fin D → ℝ),
      ‖term pq (torusMap 0 r θ)‖ ≤ bu pq.1 * bv pq.2 := fun pq θ ↦ by
    have heq : ‖term pq (torusMap 0 r θ)‖ =
        ‖U k pq.1.1 α pq.1.2 * monomialEvalVec (torusMap 0 r θ) pq.1.1 pq.1.2‖ *
          ‖V.transpose l pq.2.1 β pq.2.2 * monomialStarVec (torusMap 0 r θ) pq.2.1 pq.2.2‖ := by
      dsimp only [term]
      simp only [GradedBlockMat.transpose_apply, Matrix.transpose_apply, norm_mul]
      ring
    rw [heq, hnorm_eval pq.1 θ, hnorm_star pq.2 θ]
  refine ⟨huv_mat_norm, ?_⟩
  rw [hcongr, torusIntegral_tsum hterm_int hprod_sum hterm_bound]
  have hterm_eval : ∀ pq : P × P,
      torusIntegral (term pq) 0 r =
        if pq.1 = pq.2 then
          (2 * Real.pi * Complex.I) ^ D * (U k pq.1.1 α pq.1.2 * V pq.1.1 l pq.1.2 β)
        else 0 := fun ⟨⟨m₁, γ₁⟩, ⟨m₂, γ₂⟩⟩ ↦ by
    dsimp only [term]
    rw [torusIntegral_const_mul,
      torusIntegral_monomialEvalVec_mul_monomialStarVec hr_ne m₁ m₂ γ₁ γ₂]
    by_cases hpq : (⟨m₁, γ₁⟩ : P) = ⟨m₂, γ₂⟩
    · cases hpq; simp [mul_comm]
    · have hval : γ₁.val ≠ γ₂.val := fun hv ↦ hpq (by
        have hm : m₁ = m₂ := by rw [← γ₁.degree_val, ← γ₂.degree_val, hv]
        subst hm; exact Sigma.ext rfl (heq_of_eq (GradeIdx.ext hv)))
      simp [hpq, hval]
  simp_rw [hterm_eval]
  have hsupp : Function.support (fun pq : P × P ↦
      if pq.1 = pq.2 then
        (2 * Real.pi * Complex.I) ^ D * (U k pq.1.1 α pq.1.2 * V pq.1.1 l pq.1.2 β)
      else 0) ⊆ Set.range (fun p : P ↦ (p, p)) := by
    intro pq hpq
    rw [Function.mem_support] at hpq
    by_cases h : pq.1 = pq.2
    · exact ⟨pq.1, Prod.ext rfl h⟩
    · exact absurd (ite_eq_right_iff.mpr fun hc ↦ absurd hc h) hpq
  rw [← hdiag_inj.tsum_eq hsupp]
  simp only [ite_true, tsum_mul_left, ← huv_eq,
    inv_mul_cancel_left₀ (two_pi_I_pow_ne_zero D)]

private theorem tsum_entry_eq_torusIntegral₂ {D : ℕ} (U V : GradedBlockMat D ℂ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) {r : Fin D → ℝ}
    (hr : ∀ i : Fin D, 0 < r i)
    (hU : Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖U k p.1 α p.2‖ * ∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1))
    (hV : Summable fun q : Σ m : ℕ, GradeIdx D m ↦
      ‖V q.1 l q.2 β‖ * ∏ i : Fin D, r i ^ q.2.val i) :
    (Summable fun m : ℕ ↦ ‖(U k m * V m l) α β‖) ∧
      (∑' m : ℕ, (U k m * V m l) α β) = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
        torusIntegral (fun z ↦
          U.tsumVec (monomialStarVec z) k α * V.transpose.tsumVec (monomialEvalVec z) l β) 0 r := by
  have h1 := tsum_entry_eq_torusIntegral₁ V.transpose U.transpose l k β α hr
    (hV.congr fun q ↦ by rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply])
    (hU.congr fun p ↦ by rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply])
  have hentry : ∀ m : ℕ, (V.transpose l m * U.transpose m k) β α = (U k m * V m l) α β :=
    fun m ↦ by
      have h := congrFun (congrFun (Matrix.transpose_mul (U k m) (V m l)) β) α
      simpa [GradedBlockMat.transpose_apply] using h.symm
  refine ⟨h1.1.congr fun m ↦ by rw [hentry m], ?_⟩
  simp_rw [← hentry]
  rw [h1.2, GradedBlockMat.transpose_transpose]
  congr 1
  exact torusIntegral_congr_torusMap 0 r fun _ ↦ mul_comm _ _

/-- First contour-integral representation of a semi-infinite matrix product block `(U.mul V) k l`
on the distinguished `D`-torus `T(0, r)` (`∀ i, 0 < r i`):
`(U V)_{k,l,α,β} = (2 π i)^{-D} ∯_{T(0, r)} (U χ(z))_{k,α} (Vᵀ χ*(z))_{l,β} dz`. -/
theorem u_v_torus_integrals₁ {D : ℕ} (U V : GradedBlockMat D ℂ) (k l : ℕ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 < r i)
    (hU : ∀ α' : GradeIdx D k, Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖U k p.1 α' p.2‖ * ∏ i : Fin D, r i ^ p.2.val i)
    (hV : ∀ β' : GradeIdx D l, Summable fun q : Σ m : ℕ, GradeIdx D m ↦
      ‖V q.1 l q.2 β'‖ * ∏ i : Fin D, r i ^ (-(q.2.val i : ℤ) - 1))
    (α : GradeIdx D k) (β : GradeIdx D l) :
    (U.mul V) k l α β = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
      torusIntegral (fun z ↦
        U.tsumVec (monomialEvalVec z) k α * V.transpose.tsumVec (monomialStarVec z) l β) 0 r := by
  have hmat : Summable fun m : ℕ ↦ U k m * V m l :=
    Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦
      Summable.of_norm (tsum_entry_eq_torusIntegral₁ U V k l α' β' hr (hU α') (hV β')).1
  rw [GradedBlockMat.mul_def, matrix_tsum_apply hmat,
    (tsum_entry_eq_torusIntegral₁ U V k l α β hr (hU α) (hV β)).2]

/-- Second contour-integral representation of a semi-infinite matrix product block `(U.mul V) k l`
on the distinguished `D`-torus `T(0, r)` (`∀ i, 0 < r i`):
`(U V)_{k,l,α,β} = (2 π i)^{-D} ∯_{T(0, r)} (U χ*(z))_{k,α} (Vᵀ χ(z))_{l,β} dz`. -/
theorem u_v_torus_integrals₂ {D : ℕ} (U V : GradedBlockMat D ℂ) (k l : ℕ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 < r i)
    (hU : ∀ α' : GradeIdx D k, Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖U k p.1 α' p.2‖ * ∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1))
    (hV : ∀ β' : GradeIdx D l, Summable fun q : Σ m : ℕ, GradeIdx D m ↦
      ‖V q.1 l q.2 β'‖ * ∏ i : Fin D, r i ^ q.2.val i)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    (U.mul V) k l α β = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
      torusIntegral (fun z ↦
        U.tsumVec (monomialStarVec z) k α * V.transpose.tsumVec (monomialEvalVec z) l β) 0 r := by
  have hmat : Summable fun m : ℕ ↦ U k m * V m l :=
    Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦
      Summable.of_norm (tsum_entry_eq_torusIntegral₂ U V k l α' β' hr (hU α') (hV β')).1
  rw [GradedBlockMat.mul_def, matrix_tsum_apply hmat,
    (tsum_entry_eq_torusIntegral₂ U V k l α β hr (hU α) (hV β)).2]

/-- Combined distinguished-torus contour integral representations for semi-infinite matrix
products `U V` in both `(χ, χ*)` and `(χ*, χ)` orderings. -/
theorem u_v_torus_integrals {D : ℕ} (U V : GradedBlockMat D ℂ) (k l : ℕ)
    {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 < r i) :
    ((∀ α' : GradeIdx D k, Summable fun p : Σ m : ℕ, GradeIdx D m ↦
        ‖U k p.1 α' p.2‖ * ∏ i : Fin D, r i ^ p.2.val i) →
      (∀ β' : GradeIdx D l, Summable fun q : Σ m : ℕ, GradeIdx D m ↦
        ‖V q.1 l q.2 β'‖ * ∏ i : Fin D, r i ^ (-(q.2.val i : ℤ) - 1)) →
      ∀ α β, (U.mul V) k l α β = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
        torusIntegral (fun z ↦
          U.tsumVec (monomialEvalVec z) k α * V.transpose.tsumVec (monomialStarVec z) l β) 0 r) ∧
    ((∀ α' : GradeIdx D k, Summable fun p : Σ m : ℕ, GradeIdx D m ↦
        ‖U k p.1 α' p.2‖ * ∏ i : Fin D, r i ^ (-(p.2.val i : ℤ) - 1)) →
      (∀ β' : GradeIdx D l, Summable fun q : Σ m : ℕ, GradeIdx D m ↦
        ‖V q.1 l q.2 β'‖ * ∏ i : Fin D, r i ^ q.2.val i) →
      ∀ α β, (U.mul V) k l α β = ((2 * Real.pi * Complex.I) ^ D)⁻¹ *
        torusIntegral (fun z ↦
          U.tsumVec (monomialStarVec z) k α * V.transpose.tsumVec (monomialEvalVec z) l β) 0 r) :=
  ⟨fun hU hV α β ↦ u_v_torus_integrals₁ U V k l hr hU hV α β,
   fun hU hV α β ↦ u_v_torus_integrals₂ U V k l hr hU hV α β⟩

/-! ### Reinhardt Laurent convergence domains and generalized Baker bilinear equations -/

/-- A subset `S ⊆ ℂ^D` is a Reinhardt domain (polycircular set) if membership in `S` depends only
on the coordinatewise moduli `(‖z_1‖, …, ‖z_D‖)`. -/
def IsReinhardtDomain (D : ℕ) (S : Set (Fin D → ℂ)) : Prop :=
  ∀ c ∈ S, ∀ z : Fin D → ℂ, (∀ i : Fin D, ‖z i‖ = ‖c i‖) → z ∈ S

@[simp, grind =] theorem isReinhardtDomain_iff (D : ℕ) (S : Set (Fin D → ℂ)) :
    IsReinhardtDomain D S ↔
      ∀ c ∈ S, ∀ z : Fin D → ℂ, (∀ i : Fin D, ‖z i‖ = ‖c i‖) → z ∈ S := by rfl

/-- Every point `c` in a Reinhardt domain `S` has its associated distinguished `D`-torus
`T(0, (‖c_1‖, …, ‖c_D‖))` contained in `S`. -/
theorem IsReinhardtDomain.range_torusMap_subset {D : ℕ} {S : Set (Fin D → ℂ)}
    (hS : IsReinhardtDomain D S) {c : Fin D → ℂ} (hc : c ∈ S) :
    Set.range (torusMap 0 fun i ↦ ‖c i‖) ⊆ S := by
  rintro z ⟨θ, rfl⟩
  exact hS c hc _ fun i ↦ by rw [norm_torusMap_zero, abs_norm]

/-- Absolute Laurent convergence domain of `baker₂ G t₁ t₂ z k α` inside `(ℂ \ {0})^D`. -/
def baker₂Domain {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (α : GradeIdx D k) : Set (Fin D → ℂ) :=
  { z | (∀ i : Fin D, z i ≠ 0) ∧
    Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖waveMat₂ G t₁ t₂ k p.1 α p.2 * monomialStarVec z p.1 p.2‖ }

theorem baker₂Domain_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (α : GradeIdx D k) :
    baker₂Domain G t₁ t₂ k α =
      { z | (∀ i : Fin D, z i ≠ 0) ∧
        Summable fun p : Σ m : ℕ, GradeIdx D m ↦
          ‖waveMat₂ G t₁ t₂ k p.1 α p.2 * monomialStarVec z p.1 p.2‖ } := by rfl

@[simp, grind =] theorem mem_baker₂Domain_iff {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {k : ℕ} {α : GradeIdx D k} {z : Fin D → ℂ} :
    z ∈ baker₂Domain G t₁ t₂ k α ↔
      (∀ i : Fin D, z i ≠ 0) ∧
        Summable fun p : Σ m : ℕ, GradeIdx D m ↦
          ‖waveMat₂ G t₁ t₂ k p.1 α p.2 * monomialStarVec z p.1 p.2‖ := by rfl

/-- Absolute Laurent convergence domain of `adjBaker₁ G t₁ t₂ z l α` inside `(ℂ \ {0})^D`. -/
def adjBaker₁Domain {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (l : ℕ)
    (α : GradeIdx D l) : Set (Fin D → ℂ) :=
  { z | (∀ i : Fin D, z i ≠ 0) ∧
    Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖waveMat₁Inv G t₁ t₂ p.1 l p.2 α * monomialStarVec z p.1 p.2‖ }

theorem adjBaker₁Domain_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (l : ℕ)
    (α : GradeIdx D l) :
    adjBaker₁Domain G t₁ t₂ l α =
      { z | (∀ i : Fin D, z i ≠ 0) ∧
        Summable fun p : Σ m : ℕ, GradeIdx D m ↦
          ‖waveMat₁Inv G t₁ t₂ p.1 l p.2 α * monomialStarVec z p.1 p.2‖ } := by rfl

@[simp, grind =] theorem mem_adjBaker₁Domain_iff {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {l : ℕ} {α : GradeIdx D l} {z : Fin D → ℂ} :
    z ∈ adjBaker₁Domain G t₁ t₂ l α ↔
      (∀ i : Fin D, z i ≠ 0) ∧
        Summable fun p : Σ m : ℕ, GradeIdx D m ↦
          ‖waveMat₁Inv G t₁ t₂ p.1 l p.2 α * monomialStarVec z p.1 p.2‖ := by rfl

/-- The convergence domain `baker₂Domain G t₁ t₂ k α` is a Reinhardt domain. -/
theorem isReinhardtDomain_baker₂Domain {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (k : ℕ) (α : GradeIdx D k) :
    IsReinhardtDomain D (baker₂Domain G t₁ t₂ k α) := by
  rw [isReinhardtDomain_iff]
  rintro c hc z hzc
  rw [mem_baker₂Domain_iff] at hc ⊢
  refine ⟨fun i ↦ norm_ne_zero_iff.mp ((hzc i).trans_ne (norm_ne_zero_iff.mpr (hc.1 i))),
    hc.2.congr fun p ↦ ?_⟩
  rw [norm_mul, norm_mul, norm_monomialStarVec_eq_prod, norm_monomialStarVec_eq_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hzc i]

/-- The convergence domain `adjBaker₁Domain G t₁ t₂ l α` is a Reinhardt domain. -/
theorem isReinhardtDomain_adjBaker₁Domain {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (l : ℕ) (α : GradeIdx D l) :
    IsReinhardtDomain D (adjBaker₁Domain G t₁ t₂ l α) := by
  rw [isReinhardtDomain_iff]
  rintro c hc z hzc
  rw [mem_adjBaker₁Domain_iff] at hc ⊢
  refine ⟨fun i ↦ norm_ne_zero_iff.mp ((hzc i).trans_ne (norm_ne_zero_iff.mpr (hc.1 i))),
    hc.2.congr fun p ↦ ?_⟩
  rw [norm_mul, norm_mul, norm_monomialStarVec_eq_prod, norm_monomialStarVec_eq_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hzc i]

private theorem summable_laurent_of_expBounded {D : ℕ} {a : (Σ m : ℕ, GradeIdx D m) → ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (ha : ∀ p, ‖a p‖ ≤ C * R ^ p.1) :
    let R₀ := 2 * (2 : ℝ) ^ D * R
    0 < R₀ ∧ ∀ z : Fin D → ℂ, (∀ i : Fin D, R₀ < ‖z i‖) →
      (∀ i : Fin D, z i ≠ 0) ∧
        Summable fun p : Σ m : ℕ, GradeIdx D m ↦ ‖a p * monomialStarVec z p.1 p.2‖ := by
  intro R₀
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨hR₀_pos, fun z hz ↦ ⟨fun i ↦ norm_ne_zero_iff.mp (hR₀_pos.trans (hz i)).ne', ?_⟩⟩
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hrow : ∀ m : ℕ,
      (∑' β : GradeIdx D m, ‖a ⟨m, β⟩ * monomialStarVec z m β‖) ≤
        (C * R₀⁻¹ ^ D) * (2⁻¹ : ℝ) ^ m := fun m ↦ by
    rw [tsum_fintype]
    have hcard : (Fintype.card (GradeIdx D m) : ℝ) ≤ ((2 : ℝ) ^ D) ^ m := by
      exact_mod_cast card_gradeIdx_le_two_pow D m
    have hstar : ∀ β : GradeIdx D m, ‖monomialStarVec z m β‖ ≤ R₀⁻¹ ^ D * R₀⁻¹ ^ m := fun β ↦ by
      have hp : (∏ i : Fin D, (R₀⁻¹ * R₀⁻¹ ^ β.val i)) = R₀⁻¹ ^ D * R₀⁻¹ ^ m := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          Finset.prod_pow_eq_pow_sum, β.sum_val]
      rw [monomialStarVec_eq_prod_zpow, norm_prod, ← hp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hinv_le : ‖z i‖⁻¹ ≤ R₀⁻¹ := inv_anti₀ hR₀_pos (hz i).le
      have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [norm_zpow, hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, ← inv_pow]
      exact mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hinv_le _)
        (by positivity) (by positivity)
    have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
      have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
      dsimp only [R₀]; field_simp
    calc ∑ β : GradeIdx D m, ‖a ⟨m, β⟩ * monomialStarVec z m β‖
        ≤ ∑ _ : GradeIdx D m, (C * R ^ m) * (R₀⁻¹ ^ D * R₀⁻¹ ^ m) :=
          Finset.sum_le_sum fun β _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (ha ⟨m, β⟩) (hstar β) (norm_nonneg _) (by positivity)
      _ ≤ ((2 : ℝ) ^ D) ^ m * ((C * R ^ m) * (R₀⁻¹ ^ D * R₀⁻¹ ^ m)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C * R₀⁻¹ ^ D) * (((2 : ℝ) ^ D * R * R₀⁻¹) ^ m) := by
          rw [mul_pow, mul_pow]; ring
      _ = (C * R₀⁻¹ ^ D) * (2⁻¹ : ℝ) ^ m := by rw [hhalf]
  exact Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- Exterior polydisk non-emptiness: for exponentially bounded `G`, entire `t₁, t₂`, and
quasidefinite `G(t)`, there exists `R₀ > 0` such that `{z | ∀ i, R₀ < ‖z i‖}` is contained in both
`baker₂Domain G t₁ t₂ k α` and `adjBaker₁Domain G t₁ t₂ l β`. -/
theorem exists_exteriorPolydisk_subset_bakerDomains {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      { z : Fin D → ℂ | ∀ i : Fin D, R₀ < ‖z i‖ } ⊆ baker₂Domain G t₁ t₂ k α ∧
      { z : Fin D → ℂ | ∀ i : Fin D, R₀ < ‖z i‖ } ⊆ adjBaker₁Domain G t₁ t₂ l β := by
  obtain ⟨C₂, R₂, hC₂, hR₂, hb₂⟩ := waveMat₂_row_expBounded hG ht₁ ht₂ hqd k
  obtain ⟨C₁, R₁, hC₁, hR₁, hb₁⟩ := waveMat₁Inv_col_expBounded hG ht₁ ht₂ hqd l
  obtain ⟨hR₀₂, hs₂⟩ := summable_laurent_of_expBounded (D := D)
    (a := fun p ↦ waveMat₂ G t₁ t₂ k p.1 α p.2) hC₂ hR₂ (fun p ↦ hb₂ p.1 α p.2)
  obtain ⟨hR₀₁, hs₁⟩ := summable_laurent_of_expBounded (D := D)
    (a := fun p ↦ waveMat₁Inv G t₁ t₂ p.1 l p.2 β) hC₁ hR₁ (fun p ↦ hb₁ p.1 p.2 β)
  let R₀ := max (2 * (2 : ℝ) ^ D * R₂) (2 * (2 : ℝ) ^ D * R₁)
  refine ⟨R₀, lt_of_lt_of_le hR₀₂ (le_max_left _ _),
    fun z hz ↦ mem_baker₂Domain_iff.mpr
      (hs₂ z fun i ↦ lt_of_le_of_lt (le_max_left _ _) (hz i)),
    fun z hz ↦ mem_adjBaker₁Domain_iff.mpr
      (hs₁ z fun i ↦ lt_of_le_of_lt (le_max_right _ _) (hz i))⟩

private theorem evalSpectral_tsumVec_monomialEvalVec {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (z : Fin D → ℂ) :
    (evalSpectral Q).tsumVec (monomialEvalVec z) =
      MvPolynomial.eval z Q • monomialEvalVec z := by
  rw [GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite (isRowFinite_evalSpectral Q),
    ← evalPolyVec_monomialPolyVec, ← evalPolyVec_mulVec_of_isRowFinite (isRowFinite_evalSpectral Q),
    evalSpectral_mulVec_monomialPolyVec, evalPolyVec_polyVecMul, evalPolyVec_monomialPolyVec]

private theorem mul_evalSpectral_tsumVec_monomialEvalVec {D : ℕ} {A : GradedBlockMat D ℂ}
    (Q : MvPolynomial (Fin D) ℂ) (z : Fin D → ℂ) {k : ℕ} {α : GradeIdx D k}
    (hA : ∀ R : ℝ, 1 ≤ R →
      Summable fun r : ℕ ↦ (∑ γ : GradeIdx D r, ‖A k r α γ‖) * R ^ r) :
    (A.mul (evalSpectral Q)).tsumVec (monomialEvalVec z) k α =
      MvPolynomial.eval z Q * A.tsumVec (monomialEvalVec z) k α := by
  let Rz : ℝ := 1 + ∑ i : Fin D, ‖z i‖
  have hRz : 1 ≤ Rz := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hz_mon : ∀ (m : ℕ) (δ : GradeIdx D m), ‖monomialEvalVec z m δ‖ ≤ 1 * Rz ^ m :=
    fun m δ ↦ by
      rw [one_mul]
      have hp : (∏ i : Fin D, Rz ^ δ.val i) = Rz ^ m := by
        rw [Finset.prod_pow_eq_pow_sum, δ.sum_val]
      rw [norm_monomialEvalVec_eq_prod, ← hp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (Finset.single_le_sum (f := fun j ↦ ‖z j‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)) (by dsimp only [Rz]; linarith)) _
  let f : ℕ → ℕ → ℂ := fun r m ↦ ∑ γ : GradeIdx D r, ∑ δ : GradeIdx D m,
    A k r α γ * evalSpectral Q r m γ δ * monomialEvalVec z m δ
  obtain ⟨hgnn, hg_row, hg_outer, hfg0⟩ :=
    evalSpecMaj_props Q A k α zero_le_one hRz (hA (2 * Rz) (by linarith))
  obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le hgnn (hfg0 (monomialEvalVec z) hz_mon)
    hg_row hg_outer
  have hLHS : (A.mul (evalSpectral Q)).tsumVec (monomialEvalVec z) k α = ∑' m, ∑' r, f r m := by
    rw [GradedBlockMat.tsumVec_apply]
    refine tsum_congr fun m ↦ ?_
    rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_evalSpectral Q),
      tsum_eq_sum (s := Finset.range (m + 1)) fun r hr ↦ by
        dsimp only [f]
        rw [isUpperTriangular_evalSpectral Q r m (Nat.lt_of_not_ge (by simpa using hr))]
        simp]
    simp_rw [Matrix.sum_apply, Finset.sum_mul, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hRHS : MvPolynomial.eval z Q * A.tsumVec (monomialEvalVec z) k α = ∑' r, ∑' m, f r m := by
    rw [GradedBlockMat.tsumVec_apply, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hvan : ∀ m : ℕ, r + Q.totalDegree + 1 ≤ m → evalSpectral Q r m = 0 := fun m hm ↦
      (isBanded_evalSpectral (le_refl Q.totalDegree)).1 r m (by omega)
    rw [tsum_eq_sum (s := Finset.range (r + Q.totalDegree + 1)) fun m hm ↦ by
      dsimp only [f]; rw [hvan m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]; simp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hev : (∑ x ∈ Finset.range (r + Q.totalDegree + 1), ∑ δ : GradeIdx D x,
          A k r α γ * evalSpectral Q r x γ δ * monomialEvalVec z x δ) =
        A k r α γ * (evalSpectral Q).tsumVec (monomialEvalVec z) r γ := by
      rw [GradedBlockMat.tsumVec_apply,
        tsum_eq_sum (s := Finset.range (r + Q.totalDegree + 1)) fun m hm ↦ by
          rw [hvan m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]; simp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hev, evalSpectral_tsumVec_monomialEvalVec, GradedBlockVec.smul_apply, smul_eq_mul]; ring
  rw [hLHS, hcomm, hRHS]

private theorem summable_sigma_prod_of_row_summable {D : ℕ} {A : GradedBlockMat D ℂ}
    {k : ℕ} {α : GradeIdx D k} {r : Fin D → ℝ} (hr : ∀ i : Fin D, 0 < r i)
    (hA : ∀ R : ℝ, 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) :
    Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      ‖A k p.1 α p.2‖ * ∏ i : Fin D, r i ^ p.2.val i := by
  let R : ℝ := 1 + ∑ i : Fin D, r i
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (hr i).le)
  have hsig : Summable fun p : Σ m : ℕ, GradeIdx D m ↦ ‖A k p.1 α p.2‖ * R ^ p.1 :=
    (summable_sigma_of_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, (hA R hR).congr fun m ↦ by rw [tsum_fintype, Finset.sum_mul]⟩
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i).le _))
    (fun p ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hsig
  have hp : (∏ i : Fin D, R ^ p.2.val i) = R ^ p.1 := by
    rw [Finset.prod_pow_eq_pow_sum, p.2.sum_val]
  rw [← hp]
  refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hr i).le _) fun i _ ↦ ?_
  exact pow_le_pow_left₀ (hr i).le
    (le_trans (Finset.single_le_sum (f := r) (fun j _ ↦ (hr j).le) (Finset.mem_univ i))
      (by dsimp only [R]; linarith)) _

/-- Generalized Baker bilinear equation under linear spectral transformations `Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G`:
for any entire times `(t₁, t₂)` and `(t₁', t₂')`, multi-indices `(l, α)` and `(k, α')`, and points
`c₁ ∈ adjBaker₁Domain G t₁ t₂ l α` and `c₂ ∈ baker₂Domain GHat t₁' t₂' k α'`, the contour integrals
of `Ψ̂_{1,α'}(t', z) Ψ*_{1,α}(t, z) Q₁(z)` on `T(0, ‖c₁‖)` and
`Ψ̂_{2,α'}(t', z) Ψ*_{2,α}(t, z) Q₂(z)` on `T(0, ‖c₂‖)` coincide. -/
theorem baker_generalized_bilinear {D : ℕ} {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ t₁' t₂' : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (ht₁' : IsEntireTime t₁') (ht₂' : IsEntireTime t₂')
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqd' : IsQuasiDefiniteMat (todaGram GHat t₁' t₂'))
    (hspec : IsTodaLinearSpectral Q₁ Q₂ G GHat)
    (k l : ℕ) (α' : GradeIdx D k) (α : GradeIdx D l)
    {c₁ c₂ : Fin D → ℂ} (hc₁ : c₁ ∈ adjBaker₁Domain G t₁ t₂ l α)
    (hc₂ : c₂ ∈ baker₂Domain GHat t₁' t₂' k α') :
    torusIntegral (fun z ↦ baker₁ GHat t₁' t₂' z k α' * adjBaker₁ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₁) 0 (fun i ↦ ‖c₁ i‖) =
      torusIntegral (fun z ↦ baker₂ GHat t₁' t₂' z k α' * adjBaker₂ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₂) 0 (fun i ↦ ‖c₂ i‖) := by
  let r₁ : Fin D → ℝ := fun i ↦ ‖c₁ i‖
  let r₂ : Fin D → ℝ := fun i ↦ ‖c₂ i‖
  obtain ⟨hc₁_ne, hc₁_sum⟩ := mem_adjBaker₁Domain_iff.mp hc₁
  obtain ⟨hc₂_ne, hc₂_sum⟩ := mem_baker₂Domain_iff.mp hc₂
  have hr₁ : ∀ i : Fin D, 0 < r₁ i := fun i ↦ norm_pos_iff.mpr (hc₁_ne i)
  have hr₂ : ∀ i : Fin D, 0 < r₂ i := fun i ↦ norm_pos_iff.mpr (hc₂_ne i)
  obtain ⟨U₁, hU₁⟩ : ∃ M, M = (waveMat₁ GHat t₁' t₂').mul (evalSpectral Q₁) := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ M, M = waveMat₁Inv G t₁ t₂ := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ M, M = waveMat₂ GHat t₁' t₂' := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ M, M = (evalSpectral Q₂).transpose.mul (waveMat₂Inv G t₁ t₂) := ⟨_, rfl⟩
  have hW₁_row : ∀ (α₁ : GradeIdx D k) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₁ GHat t₁' t₂' k m α₁ γ‖) * R ^ m :=
    fun α₁ R hR ↦ by
      rw [waveMat₁_def]
      exact lower_mul_vacuumWave_row_summable
        (isLowerUnitriangular_todaS₁ GHat t₁' t₂').1 ht₁' hR k α₁
  have hU₁_row : ∀ (α₁ : GradeIdx D k) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖U₁ k m α₁ γ‖) * R ^ m := fun α₁ R hR ↦ by
    rw [hU₁]
    exact mul_evalSpectral_row_summable (A := waveMat₁ GHat t₁' t₂') Q₁ (hW₁_row α₁) hR
  have hV₂T_row : ∀ (β₁ : GradeIdx D l) (R : ℝ), 1 ≤ R →
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖V₂.transpose l m β₁ γ‖) * R ^ m :=
    fun β₁ R hR ↦ by
      have htr : V₂.transpose = (waveMat₂Inv G t₁ t₂).transpose.mul (evalSpectral Q₂) := by
        rw [hV₂, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
      rw [htr]
      exact mul_evalSpectral_row_summable (A := (waveMat₂Inv G t₁ t₂).transpose) Q₂
        (fun _ hR' ↦ waveMat₂Inv_transpose_row_summable G t₁ ht₂ hR' l β₁) hR
  have hmat₁ : Summable fun m : ℕ ↦ U₁ k m * V₁ m l := by
    obtain ⟨C₁, R₁, _, hR₁, hb₁⟩ := waveMat₁Inv_col_expBounded hG ht₁ ht₂ hqd l
    refine Pi.summable.mpr fun α₁ ↦ Pi.summable.mpr fun β₁ ↦
      Summable.of_norm_bounded ((hU₁_row α₁ R₁ hR₁).mul_left C₁) fun m ↦ ?_
    rw [Matrix.mul_apply]
    calc ‖∑ γ : GradeIdx D m, U₁ k m α₁ γ * V₁ m l γ β₁‖
        ≤ ∑ γ : GradeIdx D m, ‖U₁ k m α₁ γ‖ * (C₁ * R₁ ^ m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [norm_mul, hV₁]; exact mul_le_mul_of_nonneg_left (hb₁ m γ β₁) (norm_nonneg _))
      _ = C₁ * ((∑ γ : GradeIdx D m, ‖U₁ k m α₁ γ‖) * R₁ ^ m) := by rw [← Finset.sum_mul]; ring
  have hmat₂ : Summable fun m : ℕ ↦ U₂ k m * V₂ m l := by
    obtain ⟨C₂, R₂, _, hR₂, hb₂⟩ := waveMat₂_row_expBounded hGHat ht₁' ht₂' hqd' k
    refine Pi.summable.mpr fun α₁ ↦ Pi.summable.mpr fun β₁ ↦
      Summable.of_norm_bounded ((hV₂T_row β₁ R₂ hR₂).mul_left C₂) fun m ↦ ?_
    rw [Matrix.mul_apply]
    calc ‖∑ γ : GradeIdx D m, U₂ k m α₁ γ * V₂ m l γ β₁‖
        ≤ ∑ γ : GradeIdx D m, (C₂ * R₂ ^ m) * ‖V₂.transpose l m β₁ γ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [norm_mul, hU₂, GradedBlockMat.transpose_apply, Matrix.transpose_apply]
            exact mul_le_mul_of_nonneg_right (hb₂ m α₁ γ) (norm_nonneg _))
      _ = C₂ * ((∑ γ : GradeIdx D m, ‖V₂.transpose l m β₁ γ‖) * R₂ ^ m) := by
          rw [← Finset.mul_sum]; ring
  have hL := (tsum_entry_eq_torusIntegral₁ U₁ V₁ k l α' α hr₁
    (summable_sigma_prod_of_row_summable hr₁ (hU₁_row α'))
    (hc₁_sum.congr fun q ↦ by rw [hV₁, norm_mul, norm_monomialStarVec_eq_prod])).2
  have hR := (tsum_entry_eq_torusIntegral₂ U₂ V₂ k l α' α hr₂
    (hc₂_sum.congr fun p ↦ by rw [hU₂, norm_mul, norm_monomialStarVec_eq_prod])
    ((summable_sigma_prod_of_row_summable hr₂ (hV₂T_row α)).congr fun q ↦ by
      rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply])).2
  have heq_mul : (U₁.mul V₁) k l α' α = (U₂.mul V₂) k l α' α := by
    have hbw_a := bilinear_wave_assoc hG hGHat ht₁ ht₂ ht₁' ht₂' hqd hqd' hspec
    have hLHS_a : U₁.mul V₁ =
        (waveMat₁ GHat t₁' t₂').mul ((evalSpectral Q₁).mul (waveMat₁Inv G t₁ t₂)) := by
      rw [hU₁, hV₁]
      exact mul_assoc_of_row_decay_evalSpectral_col_exp (A := waveMat₁ GHat t₁' t₂') Q₁
        (fun k₀ α₀ _ hR₀ ↦ by
          rw [waveMat₁_def]
          exact lower_mul_vacuumWave_row_summable
            (isLowerUnitriangular_todaS₁ GHat t₁' t₂').1 ht₁' hR₀ k₀ α₀)
        (waveMat₁Inv_col_expBounded hG ht₁ ht₂ hqd)
    rw [hLHS_a, hU₂, hV₂, hbw_a]
  rw [GradedBlockMat.mul_def, matrix_tsum_apply hmat₁,
    GradedBlockMat.mul_def, matrix_tsum_apply hmat₂, hL, hR] at heq_mul
  have hI₁ : torusIntegral (fun z ↦
      U₁.tsumVec (monomialEvalVec z) k α' * V₁.transpose.tsumVec (monomialStarVec z) l α) 0 r₁ =
      torusIntegral (fun z ↦ baker₁ GHat t₁' t₂' z k α' * adjBaker₁ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₁) 0 r₁ :=
    torusIntegral_congr_torusMap 0 r₁ fun θ ↦ by
      rw [hU₁, hV₁,
        mul_evalSpectral_tsumVec_monomialEvalVec (A := waveMat₁ GHat t₁' t₂') Q₁ _ (hW₁_row α'),
        ← baker₁_def, ← adjBaker₁_def]
      ring
  have hI₂ : torusIntegral (fun z ↦
      U₂.tsumVec (monomialStarVec z) k α' * V₂.transpose.tsumVec (monomialEvalVec z) l α) 0 r₂ =
      torusIntegral (fun z ↦ baker₂ GHat t₁' t₂' z k α' * adjBaker₂ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₂) 0 r₂ :=
    torusIntegral_congr_torusMap 0 r₂ fun θ ↦ by
      have htr : V₂.transpose = (waveMat₂Inv G t₁ t₂).transpose.mul (evalSpectral Q₂) := by
        rw [hV₂, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
      rw [hU₂, htr,
        mul_evalSpectral_tsumVec_monomialEvalVec (A := (waveMat₂Inv G t₁ t₂).transpose) Q₂ _
          (fun _ hR₀ ↦ waveMat₂Inv_transpose_row_summable G t₁ ht₂ hR₀ l α),
        ← baker₂_def, ← adjBaker₂_def]
      ring
  rw [hI₁, hI₂] at heq_mul
  exact mul_left_cancel₀ (inv_ne_zero (two_pi_I_pow_ne_zero D)) heq_mul

/-- Positive-radii specialization of `baker_generalized_bilinear` on `T(0, r₁)` and `T(0, r₂)` for
positive real radius tuples `r₁, r₂ : Fin D → ℝ` belonging (as real points in `ℂ^D`) to
`adjBaker₁Domain` and `baker₂Domain`. -/
theorem baker_generalized_bilinear_of_pos_radii {D : ℕ} {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ t₁' t₂' : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (ht₁' : IsEntireTime t₁') (ht₂' : IsEntireTime t₂')
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqd' : IsQuasiDefiniteMat (todaGram GHat t₁' t₂'))
    (hspec : IsTodaLinearSpectral Q₁ Q₂ G GHat)
    (k l : ℕ) (α' : GradeIdx D k) (α : GradeIdx D l)
    {r₁ r₂ : Fin D → ℝ} (hr₁ : ∀ i : Fin D, 0 < r₁ i) (hr₂ : ∀ i : Fin D, 0 < r₂ i)
    (hc₁ : (fun i ↦ (r₁ i : ℂ)) ∈ adjBaker₁Domain G t₁ t₂ l α)
    (hc₂ : (fun i ↦ (r₂ i : ℂ)) ∈ baker₂Domain GHat t₁' t₂' k α') :
    torusIntegral (fun z ↦ baker₁ GHat t₁' t₂' z k α' * adjBaker₁ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₁) 0 r₁ =
      torusIntegral (fun z ↦ baker₂ GHat t₁' t₂' z k α' * adjBaker₂ G t₁ t₂ z l α *
        MvPolynomial.eval z Q₂) 0 r₂ := by
  have heq₁ : (fun i : Fin D ↦ ‖(r₁ i : ℂ)‖) = r₁ := funext fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr₁ i)]
  have heq₂ : (fun i : Fin D ↦ ‖(r₂ i : ℂ)‖) = r₂ := funext fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr₂ i)]
  rw [← heq₁, ← heq₂]
  exact baker_generalized_bilinear hG hGHat ht₁ ht₂ ht₁' ht₂' hqd hqd' hspec k l α' α hc₁ hc₂

end Papers.arxiv_1511_09129
