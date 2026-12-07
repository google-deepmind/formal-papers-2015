module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Taylor, "Alan M. Turing: The
   Applications of Probability to Cryptography", arXiv:1505.04714 (v2),
   https://arxiv.org/abs/1505.04714. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Markov Bigram Model and Spectral Convergence for Transposition Ciphers

Formalizes Chapter 2, Sections 2.4.1 and 2.4.2 of Alan M. Turing's *The Applications of
Probability to Cryptography* (`arXiv:1505.04714v2`), covering:

1. The first-order Markov bigram model of plain language (Section 2.4.1): transition matrix
   `Q α β = P2 α β / P α`, nonnegativity, row-stochasticity, stationarity of `P`, path
   probabilities `markovPathProb`, consecutive-letter bigram Bayes factors, and the `n`-step
   Chapman–Kolmogorov marginalization `(Q ^ (n + 1)) α β`.
2. Turing's spectral convergence theorem (Section 2.4.2): eigenvalue `1` with constant eigenvector
   `1`, weighted orthogonality `∑ α, P α * l α = 0` for eigenvalues `μ ≠ 1`, Turing's two-step
   perturbation proof that `‖μ‖ ≤ 1` when `Q` has strictly positive entries, convergence
   `(Q ^ r) α β → P β` as `r → ∞`, and characterization of the stationary rank-1 limit matrix `Y`.

## Main declarations

- `Papers.arxiv_1505_04714.bigramTransitionMatrix`: Markov transition matrix `P2 α β / P α`.
- `Papers.arxiv_1505_04714.bigramTransitionMatrix_row_sum`: row-stochasticity `∑ β, Q α β = 1`.
- `Papers.arxiv_1505_04714.bigramTransitionMatrix_stationary`: stationarity
  `∑ α, P α * Q α β = P β`.
- `Papers.arxiv_1505_04714.markovPathProb`: Markov chain probability of a letter sequence.
- `Papers.arxiv_1505_04714.bigramBayesFactor`: Bayes factor for consecutive bigram alignment.
- `Papers.arxiv_1505_04714.sum_stepChainProd_eq_pow`: `n`-step marginalization identity
  `∑ η, stepChainProd Q α β η = (Q ^ (n + 1)) α β`.
- `Papers.arxiv_1505_04714.eigenvec_sum_weighted_eq_zero`: `P`-orthogonality of eigenvectors
  with eigenvalue `μ ≠ 1`.
- `Papers.arxiv_1505_04714.spectral_radius_le_one`: Turing's bound `‖μ‖ ≤ 1` for positive
  stochastic transition matrices.
- `Papers.arxiv_1505_04714.tendsto_pow_entry_and_unique_limit`: convergence `(Q ^ r) α β → P β`
  and rank-1 idempotent characterization of the limit matrix `Y`.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 2, Sections 2.4.1 and 2.4.2 (lines 834–1051).

## Formalization notes

- In Section 2.4.2 (line 1050), `tendsto_pow_entry_and_unique_limit` uses the conjugation
  `U * Eσ * U⁻¹` (corresponding to `U⁻¹ * Q * U = diagonal d`, rather than `U⁻¹ * X_σ * U`) and
  includes the left-invariance hypothesis `Q * Z = Z` alongside `Z * Q = Z`, `Z * Z = Z`, and
  `Z ≠ 0` so that the rank-1 stationary limit matrix `Y` is uniquely determined.
-/

public section

open Filter Finset Matrix

namespace Papers.arxiv_1505_04714

/-! ### Section 2.4.1: Markov Bigram Model -/

/-- The Markov transition matrix `q_{α β} = P_{α β} / P_α` determined by unigram frequencies `P`
and bigram frequencies `P2` on a finite alphabet `ι`. -/
@[expose]
noncomputable def bigramTransitionMatrix {ι : Type*}
    (P : ι → ℝ) (P2 : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ P2 α β / P α

theorem bigramTransitionMatrix_def {ι : Type*}
    (P : ι → ℝ) (P2 : ι → ι → ℝ) :
    bigramTransitionMatrix P P2 = Matrix.of fun α β ↦ P2 α β / P α := rfl

@[simp]
theorem bigramTransitionMatrix_apply {ι : Type*}
    (P : ι → ℝ) (P2 : ι → ι → ℝ) (α β : ι) :
    bigramTransitionMatrix P P2 α β = P2 α β / P α := rfl

/-- Transition probabilities `q_{α β}` are nonnegative when `P α > 0` and `P2 α β ≥ 0`. -/
theorem bigramTransitionMatrix_nonneg {ι : Type*}
    {P : ι → ℝ} {P2 : ι → ι → ℝ} (hP : ∀ α, 0 < P α) (hP2 : ∀ α β, 0 ≤ P2 α β)
    (α β : ι) :
    0 ≤ bigramTransitionMatrix P P2 α β :=
  div_nonneg (hP2 α β) (hP α).le

/-- Each row of the bigram transition matrix sums to `1`. -/
theorem bigramTransitionMatrix_row_sum {ι : Type*} [Fintype ι]
    {P : ι → ℝ} {P2 : ι → ι → ℝ} (hP : ∀ α, 0 < P α) (hrow : ∀ α, ∑ β, P2 α β = P α)
    (α : ι) :
    ∑ β, bigramTransitionMatrix P P2 α β = 1 := by
  simp_rw [bigramTransitionMatrix_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, hrow α, mul_inv_cancel₀ (hP α).ne']

/-- The unigram distribution `P` is stationary for the bigram transition matrix `Q`. -/
theorem bigramTransitionMatrix_stationary {ι : Type*} [Fintype ι]
    {P : ι → ℝ} {P2 : ι → ι → ℝ} (hP : ∀ α, 0 < P α) (hcol : ∀ β, ∑ α, P2 α β = P β)
    (β : ι) :
    ∑ α, P α * bigramTransitionMatrix P P2 α β = P β := by
  calc
    ∑ α, P α * bigramTransitionMatrix P P2 α β
        = ∑ α, P2 α β := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [bigramTransitionMatrix_apply, mul_div_cancel₀ _ (hP α).ne']
    _ = P β := hcol β

/-- Probability `P(w_0) q_{w_0 w_1} ⋯ q_{w_{L-1} w_L}` of a plain-language sequence of length
`L + 1` under initial distribution `P` and transition matrix `Q`. -/
@[expose]
def markovPathProb {ι : Type*} (P : ι → ℝ) (Q : Matrix ι ι ℝ) {L : ℕ}
    (w : Fin (L + 1) → ι) : ℝ :=
  P (w 0) * ∏ i : Fin L, Q (w i.castSucc) (w i.succ)

theorem markovPathProb_def {ι : Type*} (P : ι → ℝ) (Q : Matrix ι ι ℝ) {L : ℕ}
    (w : Fin (L + 1) → ι) :
    markovPathProb P Q w = P (w 0) * ∏ i : Fin L, Q (w i.castSucc) (w i.succ) := rfl

@[simp]
theorem markovPathProb_apply {ι : Type*} (P : ι → ℝ) (Q : Matrix ι ι ℝ) {L : ℕ}
    (w : Fin (L + 1) → ι) :
    markovPathProb P Q w = P (w 0) * ∏ i : Fin L, Q (w i.castSucc) (w i.succ) := rfl

/-- Bigram Bayes factor `∏_i P_{β_i β_{i+1}} / (P_{β_i} P_{β_{i+1}})` comparing adjacent
letters in a transposition alignment against independent unigram occurrences. -/
@[expose]
noncomputable def bigramBayesFactor {ι : Type*} (P : ι → ℝ) (P2 : ι → ι → ℝ) {m : ℕ}
    (β : Fin (m + 1) → ι) : ℝ :=
  ∏ i : Fin m, P2 (β i.castSucc) (β i.succ) / (P (β i.castSucc) * P (β i.succ))

theorem bigramBayesFactor_def {ι : Type*} (P : ι → ℝ) (P2 : ι → ι → ℝ) {m : ℕ}
    (β : Fin (m + 1) → ι) :
    bigramBayesFactor P P2 β =
      ∏ i : Fin m, P2 (β i.castSucc) (β i.succ) / (P (β i.castSucc) * P (β i.succ)) := rfl

@[simp]
theorem bigramBayesFactor_apply {ι : Type*} (P : ι → ℝ) (P2 : ι → ι → ℝ) {m : ℕ}
    (β : Fin (m + 1) → ι) :
    bigramBayesFactor P P2 β =
      ∏ i : Fin m, P2 (β i.castSucc) (β i.succ) / (P (β i.castSucc) * P (β i.succ)) := rfl

/-- Relation between the Markov path probability of adjacent letters `β` and the product of
marginal unigram probabilities weighted by `bigramBayesFactor`. -/
theorem markovPathProb_eq_prod_mul_bigramBayesFactor {ι : Type*}
    {P : ι → ℝ} (P2 : ι → ι → ℝ) (hP : ∀ α, 0 < P α) {m : ℕ} (β : Fin (m + 1) → ι) :
    markovPathProb P (bigramTransitionMatrix P P2) β =
      (∏ r : Fin (m + 1), P (β r)) * bigramBayesFactor P P2 β := by
  rw [markovPathProb_apply, bigramBayesFactor_apply, Fin.prod_univ_succ, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : P (β i.castSucc) ≠ 0 := (hP (β i.castSucc)).ne'
  have h2 : P (β i.succ) ≠ 0 := (hP (β i.succ)).ne'
  rw [bigramTransitionMatrix_apply]
  field_simp

/-- Product of transition weights along a chain `α → η_0 → ⋯ → η_{n-1} → β` with `n`
intermediate letters. -/
@[expose]
def stepChainProd {ι : Type*} (Q : Matrix ι ι ℝ) {n : ℕ} (α β : ι) (η : Fin n → ι) : ℝ :=
  ∏ i : Fin (n + 1),
    Q (Fin.cons (α := fun _ ↦ ι) α η i) (Fin.snoc (α := fun _ ↦ ι) η β i)

theorem stepChainProd_def {ι : Type*} (Q : Matrix ι ι ℝ) {n : ℕ} (α β : ι) (η : Fin n → ι) :
    stepChainProd Q α β η =
      ∏ i : Fin (n + 1),
        Q (Fin.cons (α := fun _ ↦ ι) α η i) (Fin.snoc (α := fun _ ↦ ι) η β i) := rfl

@[simp]
theorem stepChainProd_apply {ι : Type*} (Q : Matrix ι ι ℝ) {n : ℕ} (α β : ι) (η : Fin n → ι) :
    stepChainProd Q α β η =
      ∏ i : Fin (n + 1),
        Q (Fin.cons (α := fun _ ↦ ι) α η i) (Fin.snoc (α := fun _ ↦ ι) η β i) := rfl

private theorem stepChainProd_snoc {ι : Type*} (Q : Matrix ι ι ℝ) {n : ℕ} (α β γ : ι)
    (η : Fin n → ι) :
    stepChainProd Q α β (Fin.snoc (α := fun _ ↦ ι) η γ) = stepChainProd Q α γ η * Q γ β := by
  rw [stepChainProd_apply, Fin.prod_univ_castSucc, stepChainProd_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    · refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_castSucc]
  · have hleft :
        Fin.cons (α := fun _ ↦ ι) α (Fin.snoc (α := fun _ ↦ ι) η γ) (Fin.last (n + 1)) = γ := by
      have hidx : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [hidx, Fin.cons_succ, Fin.snoc_last]
    have hright :
        Fin.snoc (α := fun _ ↦ ι) (Fin.snoc (α := fun _ ↦ ι) η γ) β (Fin.last (n + 1)) = β :=
      Fin.snoc_last (α := fun _ ↦ ι) _ _
    rw [hleft, hright]

/-- Turing's `(n + 1)`-step transition formula: summing `stepChainProd Q α β η` over all
intermediate sequences `η : Fin n → ι` yields `(Q ^ (n + 1)) α β`. -/
theorem sum_stepChainProd_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) (α β : ι) :
    ∑ η : Fin n → ι, stepChainProd Q α β η = (Q ^ (n + 1)) α β := by
  induction n generalizing α β with
  | zero =>
    simp [stepChainProd_apply, pow_one, Fin.snoc]
  | succ n ih =>
    calc
      ∑ η : Fin (n + 1) → ι, stepChainProd Q α β η
          = ∑ p : ι × (Fin n → ι),
              stepChainProd Q α β (Fin.snoc (α := fun _ ↦ ι) p.2 p.1) :=
            (Equiv.sum_comp (Fin.snocEquiv fun _ ↦ ι) _).symm
      _ = ∑ γ : ι, ∑ η : Fin n → ι, stepChainProd Q α γ η * Q γ β := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
            exact stepChainProd_snoc Q α β γ η
      _ = ∑ γ : ι, (Q ^ (n + 1)) α γ * Q γ β := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [← Finset.sum_mul, ih α γ]
      _ = (Q ^ (n + 2)) α β := by
            rw [pow_succ Q (n + 1), Matrix.mul_apply]

/-- Stationarity of `P` under arbitrary powers `Q ^ n`. -/
theorem stationary_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → ℝ} {Q : Matrix ι ι ℝ} (hstat : ∀ β, ∑ α, P α * Q α β = P β)
    (n : ℕ) (β : ι) :
    ∑ α, P α * (Q ^ n) α β = P β := by
  induction n generalizing β with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih, hstat]

/-- Row sums of `Q ^ n` equal `1` whenever every row of `Q` sums to `1`. -/
theorem row_sum_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hrow : ∀ α, ∑ β, Q α β = 1) (n : ℕ) (α : ι) :
    ∑ β, (Q ^ n) α β = 1 := by
  induction n generalizing α with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    calc
      ∑ β, (Q ^ n * Q) α β
          = ∑ β, ∑ γ, (Q ^ n) α γ * Q γ β := by
            refine Finset.sum_congr rfl fun β _ ↦ Matrix.mul_apply (M := Q ^ n) (N := Q)
      _ = ∑ γ, (Q ^ n) α γ * ∑ β, Q γ β := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ γ, (Q ^ n) α γ := by
            refine Finset.sum_congr rfl fun γ _ ↦ by rw [hrow γ, mul_one]
      _ = 1 := ih α

/-! ### Section 2.4.2: Turing's Spectral Convergence Theorem -/

/-- Embedding a real transition matrix `Q` into `Matrix ι ι ℂ`. -/
@[expose]
noncomputable def complexTransitionMatrix {ι : Type*} (Q : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Q.map Complex.ofReal

theorem complexTransitionMatrix_def {ι : Type*} (Q : Matrix ι ι ℝ) :
    complexTransitionMatrix Q = Q.map Complex.ofReal := rfl

@[simp]
theorem complexTransitionMatrix_apply {ι : Type*} (Q : Matrix ι ι ℝ) (α β : ι) :
    complexTransitionMatrix Q α β = (Q α β : ℂ) := rfl

theorem complexTransitionMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (r : ℕ) :
    complexTransitionMatrix Q ^ r = complexTransitionMatrix (Q ^ r) := by
  induction r with
  | zero =>
    ext α β
    by_cases h : α = β <;> simp [h]
  | succ r ih =>
    rw [pow_succ, pow_succ, ih]
    ext α β
    simp [Matrix.mul_apply]

/-- The constant vector `1` is a right eigenvector of `QC` with eigenvalue `1`. -/
theorem complexTransitionMatrix_mulVec_one {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hrow : ∀ α, ∑ β, Q α β = 1) :
    complexTransitionMatrix Q *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  ext α
  simp only [Matrix.mulVec, dotProduct, complexTransitionMatrix_apply, mul_one,
    ← Complex.ofReal_sum, hrow, Complex.ofReal_one]

/-- Turing's orthogonality relation (lines 1022–1033): any right eigenvector `l` of `QC` with
eigenvalue `μ ≠ 1` is orthogonal to the stationary distribution `P`. -/
theorem eigenvec_sum_weighted_eq_zero {ι : Type*} [Fintype ι]
    {P : ι → ℝ} {Q : Matrix ι ι ℝ} (hstat : ∀ β, ∑ α, P α * Q α β = P β)
    {l : ι → ℂ} {μ : ℂ} (hl : complexTransitionMatrix Q *ᵥ l = μ • l) (hμ : μ ≠ 1) :
    ∑ α, (P α : ℂ) * l α = 0 := by
  have h1 : ∑ α, (P α : ℂ) * (complexTransitionMatrix Q *ᵥ l) α =
      μ * ∑ α, (P α : ℂ) * l α := by
    rw [hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∑ α, (P α : ℂ) * (complexTransitionMatrix Q *ᵥ l) α =
      ∑ α, (P α : ℂ) * l α := by
    simp only [Matrix.mulVec, dotProduct, complexTransitionMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hstatC : ∑ α, (P α : ℂ) * (Q α β : ℂ) = (P β : ℂ) := by
      exact_mod_cast hstat β
    calc
      ∑ α, (P α : ℂ) * ((Q α β : ℂ) * l β)
          = (∑ α, (P α : ℂ) * (Q α β : ℂ)) * l β := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ = (P β : ℂ) * l β := by rw [hstatC]
  have hdiff : (μ - 1) * ∑ α, (P α : ℂ) * l α = 0 := by
    calc
      (μ - 1) * ∑ α, (P α : ℂ) * l α
          = μ * (∑ α, (P α : ℂ) * l α) - ∑ α, (P α : ℂ) * l α := by ring
      _ = 0 := by rw [← h1, h2, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμ)

private theorem pow_pos_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : ∀ α β, 0 < Q α β) {r : ℕ} (hr : 1 ≤ r) (α β : ι) :
    0 < (Q ^ r) α β := by
  induction r, hr using Nat.le_induction generalizing α β with
  | base =>
    simpa using hQ α β
  | succ r _ ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos (fun γ _ ↦ mul_pos (ih α γ) (hQ γ β)) ⟨α, Finset.mem_univ α⟩

private theorem complexTransitionMatrix_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {l : ι → ℂ} {μ : ℂ} (hl : complexTransitionMatrix Q *ᵥ l = μ • l)
    (r : ℕ) :
    complexTransitionMatrix Q ^ r *ᵥ l = (μ ^ r) • l := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hl, smul_smul, mul_comm,
      ← pow_succ']

private theorem complexTransitionMatrix_star_eigenvec {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) {l : ι → ℂ} {μ : ℂ} (hl : complexTransitionMatrix Q *ᵥ l = μ • l) :
    complexTransitionMatrix Q *ᵥ (fun β ↦ star (l β)) =
      star μ • (fun β ↦ star (l β)) := by
  ext α
  have hα := congr_arg star (congr_fun hl α)
  simpa [Matrix.mulVec, dotProduct, complexTransitionMatrix_apply] using hα

private theorem unit_circle_pow_re_le {ζ : ℂ} (hζnorm : ‖ζ‖ = 1) (hζne : ζ ≠ 1) (R₀ : ℕ) :
    ∃ r ≥ R₀, (ζ ^ r).re ≤ -1 / 4 := by
  by_contra! hpos
  have hhalf : ∀ r ≥ R₀, 1 / 2 < (ζ ^ r).re := by
    intro r hr
    have h2r : -1 / 4 < (ζ ^ (2 * r)).re := hpos (2 * r) (by omega)
    have hnorm : (ζ ^ r).re ^ 2 + (ζ ^ r).im ^ 2 = 1 := by
      have hn : ‖ζ ^ r‖ = 1 := by simp [hζnorm]
      have hsq : Complex.normSq (ζ ^ r) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hn, one_pow]
      simpa [Complex.normSq_apply, sq] using hsq
    have hre2 : (ζ ^ (2 * r)).re = 2 * (ζ ^ r).re ^ 2 - 1 := by
      rw [mul_comm 2 r, pow_mul, sq, Complex.mul_re]
      linarith
    have hlow : -1 / 4 < (ζ ^ r).re := hpos r hr
    nlinarith
  have h1ζ_pos : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζne.symm)
  have hbound : ∀ N : ℕ, (N : ℝ) * (1 / 2) ≤ 2 / ‖1 - ζ‖ := by
    intro N
    have hsum_re : (N : ℝ) * (1 / 2) ≤ (∑ k ∈ Finset.range N, ζ ^ (R₀ + k)).re := by
      rw [Complex.re_sum]
      calc
        (N : ℝ) * (1 / 2) = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range N, (ζ ^ (R₀ + k)).re :=
          Finset.sum_le_sum fun k _ ↦ (hhalf (R₀ + k) (by omega)).le
    have hgeom : (∑ k ∈ Finset.range N, ζ ^ k) * (1 - ζ) = 1 - ζ ^ N :=
      geom_sum_mul_neg ζ N
    have hnorm_sum : ‖∑ k ∈ Finset.range N, ζ ^ (R₀ + k)‖ ≤ 2 / ‖1 - ζ‖ := by
      have hfac : ∑ k ∈ Finset.range N, ζ ^ (R₀ + k) =
          ζ ^ R₀ * ∑ k ∈ Finset.range N, ζ ^ k := by
        simp_rw [pow_add, ← Finset.mul_sum]
      rw [hfac, norm_mul, norm_pow, hζnorm, one_pow, one_mul, le_div_iff₀ h1ζ_pos,
        ← norm_mul, hgeom]
      calc
        ‖1 - ζ ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ N‖ := norm_sub_le _ _
        _ = 2 := by simp [hζnorm]; norm_num
    exact hsum_re.trans ((Complex.re_le_norm _).trans hnorm_sum)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖1 - ζ‖)
  have hN' := hbound N
  have hquarter : 4 / ‖1 - ζ‖ = 2 * (2 / ‖1 - ζ‖) := by ring
  linarith

private theorem turing_complex_perturbation_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ_row : ∀ α, ∑ β, Q α β = 1)
    {l : ι → ℂ} {μ : ℂ} (hl : complexTransitionMatrix Q *ᵥ l = μ • l)
    (r : ℕ) (ε : ℝ) (α : ι) :
    ∑ β, (Q ^ r) α β * (1 + ε * (l β + star (l β)).re) =
      1 + 2 * ε * (μ ^ r * l α).re := by
  have hrow1 : ∑ β, (Q ^ r) α β = 1 := row_sum_pow hQ_row r α
  have h2 : complexTransitionMatrix Q ^ r *ᵥ l = (μ ^ r) • l :=
    complexTransitionMatrix_pow_mulVec Q hl r
  have hrow2_re : ∑ β, (Q ^ r) α β * (l β).re = (μ ^ r * l α).re := by
    have h2α := congr_arg Complex.re (congr_fun h2 α)
    simpa [Matrix.mulVec, dotProduct, complexTransitionMatrix_pow] using h2α
  have hre_two : ∀ β, (l β + star (l β)).re = 2 * (l β).re := fun β ↦ by
    simp
    ring
  calc
    ∑ β, (Q ^ r) α β * (1 + ε * (l β + star (l β)).re)
        = (∑ β, (Q ^ r) α β) + 2 * ε * ∑ β, (Q ^ r) α β * (l β).re := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hre_two β]
          ring
    _ = 1 + 2 * ε * (μ ^ r * l α).re := by
          rw [hrow1, hrow2_re]

private theorem turing_real_perturbation_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ_row : ∀ α, ∑ β, Q α β = 1)
    {v : ι → ℝ} {ρ : ℝ} (hv : Q *ᵥ v = ρ • v) (r : ℕ) (ε : ℝ) (α : ι) :
    ∑ β, (Q ^ r) α β * (1 + ε * v β) = 1 + ε * ρ ^ r * v α := by
  have hpowv : Q ^ r *ᵥ v = (ρ ^ r) • v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
        ← pow_succ']
  have hrow1 : ∑ β, (Q ^ r) α β = 1 := row_sum_pow hQ_row r α
  have hrow2 : ∑ β, (Q ^ r) α β * v β = ρ ^ r * v α := by
    have := congr_fun hpowv α
    simpa [Matrix.mulVec, dotProduct] using this
  calc
    ∑ β, (Q ^ r) α β * (1 + ε * v β)
        = (∑ β, (Q ^ r) α β) + ε * ∑ β, (Q ^ r) α β * v β := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
    _ = 1 + ε * ρ ^ r * v α := by
          rw [hrow1, hrow2]
          ring

/-- Turing's spectral radius bound (lines 1035–1047): if `Q` has strictly positive entries and
row sums `1` with positive stationary distribution `P`, every eigenvalue `μ` of `Q` satisfies
`‖μ‖ ≤ 1`. -/
theorem spectral_radius_le_one {ι : Type*} [Fintype ι]
    {P : ι → ℝ} {Q : Matrix ι ι ℝ} (hQ_pos : ∀ α β, 0 < Q α β)
    (hQ_row : ∀ α, ∑ β, Q α β = 1) (hP_pos : ∀ α, 0 < P α)
    (hP_stat : ∀ β, ∑ α, P α * Q α β = P β)
    {l : ι → ℂ} {μ : ℂ} (hl : complexTransitionMatrix Q *ᵥ l = μ • l) (hl_ne : l ≠ 0) :
    ‖μ‖ ≤ 1 := by
  classical
  by_contra! hμ
  have hμ_pos : 0 < ‖μ‖ := zero_lt_one.trans hμ
  have hμ_ne_one : μ ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hμ
    exact lt_irrefl 1 hμ
  -- Step 1: prove `μ = (‖μ‖ : ℂ)` via Turing's complex conjugate perturbation `1 + ε (l + l̄)`.
  have hμ_real_pos : μ = (‖μ‖ : ℂ) := by
    by_contra hnot_pos
    obtain ⟨α₀, hα₀⟩ : ∃ α₀, l α₀ ≠ 0 := Function.ne_iff.mp hl_ne
    let l' : ι → ℂ := star (l α₀) • l
    have hl' : complexTransitionMatrix Q *ᵥ l' = μ • l' := by
      rw [Matrix.mulVec_smul, hl, smul_comm]
    have hl'α₀ : l' α₀ = ((‖l α₀‖ ^ 2 : ℝ) : ℂ) := by
      simp [l', Complex.conj_mul']
    have hnormα₀ : 0 < ‖l α₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα₀)
    let ζ : ℂ := μ / (‖μ‖ : ℂ)
    have hζnorm : ‖ζ‖ = 1 := by
      simp [ζ, div_self hμ_pos.ne']
    have hζne : ζ ≠ 1 := by
      intro h1
      apply hnot_pos
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hμ_pos.ne')).mp h1
    have hsum_norm_nonneg : 0 ≤ ∑ β, ‖l' β‖ := Finset.sum_nonneg fun β _ ↦ norm_nonneg _
    have hdenom_pos : 0 < 4 * (1 + ∑ β, ‖l' β‖) := by linarith
    let ε : ℝ := 1 / (4 * (1 + ∑ β, ‖l' β‖))
    have hε_pos : 0 < ε := one_div_pos.mpr hdenom_pos
    have hε_small : ∀ β, 0 < 1 + ε * (l' β + star (l' β)).re := by
      intro β
      have hre : (l' β + star (l' β)).re = 2 * (l' β).re := by
        simp
        ring
      have habs : |(l' β).re| ≤ ‖l' β‖ := Complex.abs_re_le_norm (l' β)
      have hle_sum : ‖l' β‖ ≤ ∑ γ, ‖l' γ‖ :=
        Finset.single_le_sum (f := fun γ ↦ ‖l' γ‖) (fun γ _ ↦ norm_nonneg _) (Finset.mem_univ β)
      have hprod : ε * ‖l' β‖ < 1 / 4 := by
        change 1 / (4 * (1 + ∑ γ, ‖l' γ‖)) * ‖l' β‖ < 1 / 4
        rw [one_div_mul_eq_div, div_lt_div_iff₀ hdenom_pos (by norm_num)]
        linarith
      have hre_ge : -‖l' β‖ ≤ (l' β).re := neg_le_of_abs_le habs
      rw [hre]
      nlinarith
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop (3 / (ε * ‖l α₀‖ ^ 2)))
    obtain ⟨r, hrR₀, hζr⟩ := unit_circle_pow_re_le hζnorm hζne (max R₀ 1)
    have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hrR₀
    have hr0 : R₀ ≤ r := (le_max_left R₀ 1).trans hrR₀
    have hbig : 3 / (ε * ‖l α₀‖ ^ 2) < ‖μ‖ ^ r := hR₀ r hr0
    have hlhs_pos : 0 < ∑ β, (Q ^ r) α₀ β * (1 + ε * (l' β + star (l' β)).re) :=
      Finset.sum_pos (fun β _ ↦ mul_pos (pow_pos_of_pos hQ_pos hr1 α₀ β) (hε_small β))
        ⟨α₀, Finset.mem_univ α₀⟩
    have hid := turing_complex_perturbation_id hQ_row hl' r ε α₀
    have hμr : μ ^ r = ((‖μ‖ ^ r : ℝ) : ℂ) * ζ ^ r := by
      have hμeq : μ = (‖μ‖ : ℂ) * ζ := by
        dsimp [ζ]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμ_pos.ne')]
      calc
        μ ^ r = ((‖μ‖ : ℂ) * ζ) ^ r := congr_arg (· ^ r) hμeq
        _ = (‖μ‖ : ℂ) ^ r * ζ ^ r := mul_pow _ _ _
        _ = ((‖μ‖ ^ r : ℝ) : ℂ) * ζ ^ r := by rw [Complex.ofReal_pow]
    have hre_prod : (μ ^ r * l' α₀).re = ‖μ‖ ^ r * ‖l α₀‖ ^ 2 * (ζ ^ r).re := by
      rw [hμr, hl'α₀]
      have hassoc : ((‖μ‖ ^ r : ℝ) : ℂ) * ζ ^ r * ((‖l α₀‖ ^ 2 : ℝ) : ℂ) =
          ((‖μ‖ ^ r * ‖l α₀‖ ^ 2 : ℝ) : ℂ) * ζ ^ r := by
        push_cast
        ring
      rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpos_prod : 0 < ε * ‖l α₀‖ ^ 2 := mul_pos hε_pos hnormα₀
    have h3_lt : 3 < ε * ‖l α₀‖ ^ 2 * ‖μ‖ ^ r := by
      calc
        3 = (ε * ‖l α₀‖ ^ 2) * (3 / (ε * ‖l α₀‖ ^ 2)) :=
          (mul_div_cancel₀ 3 hpos_prod.ne').symm
        _ < (ε * ‖l α₀‖ ^ 2) * ‖μ‖ ^ r := mul_lt_mul_of_pos_left hbig hpos_prod
    have hmu_pos_r : 0 < ‖μ‖ ^ r := pow_pos hμ_pos r
    have hrhs_neg : 1 + 2 * ε * (μ ^ r * l' α₀).re < 0 := by
      rw [hre_prod]
      have hle1 : 2 * ε * (‖μ‖ ^ r * ‖l α₀‖ ^ 2 * (ζ ^ r).re) ≤
          2 * ε * (‖μ‖ ^ r * ‖l α₀‖ ^ 2 * (-1 / 4)) := by
        have hfac_pos : 0 ≤ 2 * ε * (‖μ‖ ^ r * ‖l α₀‖ ^ 2) := by positivity
        nlinarith
      linarith
    linarith
  -- Step 2: since `μ = ‖μ‖ > 1` is real, take a nonzero real part of `l` and contradict
  -- `∑ P l = 0`.
  let ρ : ℝ := ‖μ‖
  have hρ1 : 1 < ρ := hμ
  have hμ_eq_ρ : μ = (ρ : ℂ) := hμ_real_pos
  have horth : ∑ α, (P α : ℂ) * l α = 0 :=
    eigenvec_sum_weighted_eq_zero hP_stat hl hμ_ne_one
  have hv_exists : ∃ v : ι → ℝ, Q *ᵥ v = ρ • v ∧ v ≠ 0 ∧ ∑ α, P α * v α = 0 := by
    by_cases hre : (fun β ↦ (l β).re) ≠ 0
    · refine ⟨fun β ↦ (l β).re, ?_, hre, ?_⟩
      · ext α
        have hα := congr_fun hl α
        rw [hμ_eq_ρ] at hα
        have hα_re := congr_arg Complex.re hα
        simpa [Matrix.mulVec, dotProduct, complexTransitionMatrix_apply] using hα_re
      · have horth_re := congr_arg Complex.re horth
        simpa using horth_re
    · push Not at hre
      have him : (fun β ↦ (l β).im) ≠ 0 := by
        intro him0
        apply hl_ne
        ext β
        exact Complex.ext (congr_fun hre β) (congr_fun him0 β)
      refine ⟨fun β ↦ (l β).im, ?_, him, ?_⟩
      · ext α
        have hα := congr_fun hl α
        rw [hμ_eq_ρ] at hα
        have hα_im := congr_arg Complex.im hα
        simpa [Matrix.mulVec, dotProduct, complexTransitionMatrix_apply] using hα_im
      · have horth_im := congr_arg Complex.im horth
        simpa using horth_im
  obtain ⟨v, hv_eig, hv_ne, hv_orth⟩ := hv_exists
  have hneg_exists : ∃ α₀, v α₀ < 0 := by
    by_contra! hnonneg
    have hzero_mem : ∀ α ∈ Finset.univ, P α * v α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ mul_nonneg (hP_pos α).le (hnonneg α)).mp hv_orth
    apply hv_ne
    ext α
    exact (mul_eq_zero.mp (hzero_mem α (Finset.mem_univ α))).resolve_left (hP_pos α).ne'
  obtain ⟨α₀, hvα₀⟩ := hneg_exists
  have hsum_abs_nonneg : 0 ≤ ∑ β, |v β| := Finset.sum_nonneg fun β _ ↦ abs_nonneg _
  have hdenom2_pos : 0 < 2 * (1 + ∑ β, |v β|) := by linarith
  let ε : ℝ := 1 / (2 * (1 + ∑ β, |v β|))
  have hε_pos : 0 < ε := one_div_pos.mpr hdenom2_pos
  have hε_small : ∀ β, 0 < 1 + ε * v β := by
    intro β
    have hle_sum : |v β| ≤ ∑ γ, |v γ| :=
      Finset.single_le_sum (f := fun γ ↦ |v γ|) (fun γ _ ↦ abs_nonneg _) (Finset.mem_univ β)
    have hprod : ε * |v β| < 1 / 2 := by
      change 1 / (2 * (1 + ∑ γ, |v γ|)) * |v β| < 1 / 2
      rw [one_div_mul_eq_div, div_lt_div_iff₀ hdenom2_pos (by norm_num)]
      linarith
    have hneg_le : -|v β| ≤ v β := neg_abs_le (v β)
    nlinarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_gt_atTop (2 / (ε * (-v α₀))))
  let r : ℕ := max R₀ 1
  have hr1 : 1 ≤ r := le_max_right R₀ 1
  have hr0 : R₀ ≤ r := le_max_left R₀ 1
  have hbig : 2 / (ε * (-v α₀)) < ρ ^ r := hR₀ r hr0
  have hlhs_pos : 0 < ∑ β, (Q ^ r) α₀ β * (1 + ε * v β) :=
    Finset.sum_pos (fun β _ ↦ mul_pos (pow_pos_of_pos hQ_pos hr1 α₀ β) (hε_small β))
      ⟨α₀, Finset.mem_univ α₀⟩
  have hid := turing_real_perturbation_id hQ_row hv_eig r ε α₀
  have hpos_ev : 0 < ε * (-v α₀) := mul_pos hε_pos (neg_pos.mpr hvα₀)
  have h2_lt : 2 < ε * (-v α₀) * ρ ^ r := by
    calc
      2 = (ε * (-v α₀)) * (2 / (ε * (-v α₀))) := (mul_div_cancel₀ 2 hpos_ev.ne').symm
      _ < (ε * (-v α₀)) * ρ ^ r := mul_lt_mul_of_pos_left hbig hpos_ev
  have hrhs_neg : 1 + ε * ρ ^ r * v α₀ < 0 := by linarith
  linarith

private theorem tendsto_sum_finset {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Turing's asymptotic convergence theorem and characterization of the stationary rank-1 limit
matrix (lines 1048–1051): when `U⁻¹ Q U = diagonal d` with `d σ = 1` and `‖d j‖ < 1` for all
`j ≠ σ`, `(Q ^ r) α β → P β` as `r → ∞`, and `Y = (P β)_{α,β}` is the unique nonzero matrix
satisfying `Y * Q = Y`, `Q * Y = Y`, and `Y * Y = Y`. -/
theorem tendsto_pow_entry_and_unique_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → ℝ} {Q : Matrix ι ι ℝ} (hQ_row : ∀ α, ∑ β, Q α β = 1)
    (hP_sum : ∑ α, P α = 1) (hP_stat : ∀ β, ∑ α, P α * Q α β = P β)
    {U : Matrix ι ι ℂ} (hU : IsUnit U.det) {d : ι → ℂ}
    (hdiag : U⁻¹ * complexTransitionMatrix Q * U = Matrix.diagonal d)
    {σ : ι} (hdσ : d σ = 1) (hd_lt : ∀ j ≠ σ, ‖d j‖ < 1) :
    (∀ α β, Tendsto (fun r ↦ (Q ^ r) α β) atTop (nhds (P β))) ∧
      (let Y : Matrix ι ι ℝ := Matrix.of fun _ β ↦ P β
       Y * Q = Y ∧ Q * Y = Y ∧ Y * Y = Y ∧ Y ≠ 0 ∧
         ∀ Z : Matrix ι ι ℝ, Z * Q = Z → Q * Z = Z → Z * Z = Z → Z ≠ 0 → Z = Y) := by
  let QC : Matrix ι ι ℂ := complexTransitionMatrix Q
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hUinvU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hQC_eq : QC = U * Matrix.diagonal d * U⁻¹ := by
    calc
      QC = 1 * QC * 1 := by simp
      _ = (U * U⁻¹) * QC * (U * U⁻¹) := by rw [hUU]
      _ = U * (U⁻¹ * QC * U) * U⁻¹ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * U⁻¹ := by rw [hdiag]
  have hQC_pow : ∀ r : ℕ, QC ^ r = U * Matrix.diagonal (fun j ↦ d j ^ r) * U⁻¹ := by
    intro r
    induction r with
    | zero =>
      simp [hUU]
    | succ r ih =>
      calc
        QC ^ (r + 1) = (U * Matrix.diagonal (fun j ↦ d j ^ r) * U⁻¹) *
            (U * Matrix.diagonal d * U⁻¹) := by rw [pow_succ, ih, hQC_eq]
        _ = U * (Matrix.diagonal (fun j ↦ d j ^ r) * (U⁻¹ * U) * Matrix.diagonal d) * U⁻¹ := by
            simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ d j ^ (r + 1)) * U⁻¹ := by
            rw [hUinvU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
  let Eσ : Matrix ι ι ℂ := Matrix.diagonal (fun j ↦ if j = σ then (1 : ℂ) else 0)
  let YC : Matrix ι ι ℂ := U * Eσ * U⁻¹
  have htend_diag : ∀ i j : ι,
      Tendsto (fun r ↦ Matrix.diagonal (fun k ↦ d k ^ r) i j) atTop (nhds (Eσ i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hiσ : i = σ
      · subst hiσ
        simp [Eσ, hdσ]
      · simp only [Matrix.diagonal_apply_eq, Eσ, ite_eq_right_iff.mpr fun h ↦ (hiσ h).elim]
        exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hd_lt i hiσ)
    · simp [Matrix.diagonal_apply_ne _ hij, Eσ]
  have hmul3_apply : ∀ (A B C : Matrix ι ι ℂ) (α β : ι),
      (A * B * C) α β = ∑ j, ∑ i, A α i * B i j * C j β := by
    intro A B C α β
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  have htend_YC : ∀ α β : ι, Tendsto (fun r ↦ (QC ^ r) α β) atTop (nhds (YC α β)) := by
    intro α β
    have hcoeff : ∀ r : ℕ, (QC ^ r) α β =
        ∑ j, ∑ i, U α i * Matrix.diagonal (fun k ↦ d k ^ r) i j * U⁻¹ j β := by
      intro r
      rw [hQC_pow r, hmul3_apply]
    have hlim : YC α β = ∑ j, ∑ i, U α i * Eσ i j * U⁻¹ j β := hmul3_apply U Eσ U⁻¹ α β
    simp_rw [hcoeff]
    rw [hlim]
    refine tendsto_sum_finset _ fun j _ ↦ tendsto_sum_finset _ fun i _ ↦ ?_
    exact (tendsto_const_nhds.mul (htend_diag i j)).mul tendsto_const_nhds
  let Y' : Matrix ι ι ℝ := Matrix.of fun α β ↦ (YC α β).re
  have htend_Y' : ∀ α β : ι, Tendsto (fun r ↦ (Q ^ r) α β) atTop (nhds (Y' α β)) := by
    intro α β
    have hre := Complex.reCLM.continuous.tendsto (YC α β) |>.comp (htend_YC α β)
    simpa [Function.comp_def, QC, complexTransitionMatrix_pow, Y'] using hre
  -- Show `Y' α β = P β`: the `σ`-th column `u_σ` of `U` is constant because `1` is a simple
  -- eigenvalue of `QC`.
  have hYC_entry : ∀ α β : ι, YC α β = U α σ * U⁻¹ σ β := by
    intro α β
    have hUE : (U * Eσ) α σ = U α σ ∧ ∀ j ≠ σ, (U * Eσ) α j = 0 := by
      constructor
      · simp [Eσ, Matrix.mul_diagonal]
      · intro j hj
        simp [Eσ, Matrix.mul_diagonal, hj]
    change ((U * Eσ) * U⁻¹) α β = U α σ * U⁻¹ σ β
    rw [Matrix.mul_apply, Finset.sum_eq_single σ]
    · rw [hUE.1]
    · intro j _ hj
      rw [hUE.2 j hj, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ σ))
  let uσ : ι → ℂ := fun α ↦ U α σ
  have h1_eig : QC *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := complexTransitionMatrix_mulVec_one hQ_row
  have huσ_const : ∃ c : ℂ, c ≠ 0 ∧ ∀ α, uσ α = c := by
    let w : ι → ℂ := U⁻¹ *ᵥ (fun _ ↦ 1)
    have hUw : U *ᵥ w = (fun _ ↦ 1) := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hdiagw : Matrix.diagonal d *ᵥ w = w := by
      calc
        Matrix.diagonal d *ᵥ w = (U⁻¹ * QC * U) *ᵥ w := by rw [hdiag]
        _ = (U⁻¹ * QC) *ᵥ (U *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = U⁻¹ *ᵥ (QC *ᵥ (U *ᵥ w)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = w := by rw [hUw, h1_eig]
    have hw_zero : ∀ j ≠ σ, w j = 0 := by
      intro j hj
      have hj_eq : d j * w j = w j := by
        have := congr_fun hdiagw j
        simpa [Matrix.mulVec_diagonal] using this
      have hdj_ne : d j ≠ 1 := by
        intro h1
        have := hd_lt j hj
        rw [h1, norm_one] at this
        exact lt_irrefl 1 this
      have hmul0 : (d j - 1) * w j = 0 := by linear_combination hj_eq
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hdj_ne)
    have h1_eq : ∀ α, (1 : ℂ) = uσ α * w σ := by
      intro α
      have hα := congr_fun hUw α
      simp only [Matrix.mulVec, dotProduct] at hα
      rw [Finset.sum_eq_single σ] at hα
      · simpa [uσ] using hα.symm
      · intro j _ hj
        simp [hw_zero j hj]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ σ))
    have hwσ_ne : w σ ≠ 0 := by
      intro hw0
      have := h1_eq σ
      rw [hw0, mul_zero] at this
      exact one_ne_zero this
    refine ⟨(w σ)⁻¹, inv_ne_zero hwσ_ne, fun α ↦ ?_⟩
    have := h1_eq α
    calc
      uσ α = (uσ α * w σ) * (w σ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwσ_ne, mul_one]
      _ = 1 * (w σ)⁻¹ := by rw [← this]
      _ = (w σ)⁻¹ := one_mul _
  obtain ⟨c, _, hc⟩ := huσ_const
  have hY'_row_indep : ∀ α₁ α₂ β : ι, Y' α₁ β = Y' α₂ β := by
    intro α₁ α₂ β
    simp only [Y', Matrix.of_apply, hYC_entry]
    change (uσ α₁ * U⁻¹ σ β).re = (uσ α₂ * U⁻¹ σ β).re
    rw [hc α₁, hc α₂]
  have hY'_eq_P : ∀ α β : ι, Y' α β = P β := by
    intro α β
    have hstat_lim : ∑ γ, P γ * Y' γ β = P β := by
      have ht1 : Tendsto (fun r ↦ ∑ γ, P γ * (Q ^ r) γ β) atTop (nhds (∑ γ, P γ * Y' γ β)) :=
        tendsto_sum_finset _ fun γ _ ↦ tendsto_const_nhds.mul (htend_Y' γ β)
      have ht2 : Tendsto (fun r : ℕ ↦ ∑ γ, P γ * (Q ^ r) γ β) atTop (nhds (P β)) := by
        simp_rw [stationary_pow hP_stat]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht2
    have hsum_const : ∑ γ, P γ * Y' γ β = Y' α β := by
      calc
        ∑ γ, P γ * Y' γ β = ∑ γ, P γ * Y' α β :=
          Finset.sum_congr rfl fun γ _ ↦ by rw [hY'_row_indep γ α β]
        _ = (∑ γ, P γ) * Y' α β := by rw [Finset.sum_mul]
        _ = Y' α β := by rw [hP_sum, one_mul]
    rw [← hsum_const, hstat_lim]
  have htend_P : ∀ α β : ι, Tendsto (fun r ↦ (Q ^ r) α β) atTop (nhds (P β)) := by
    intro α β
    rw [← hY'_eq_P α β]
    exact htend_Y' α β
  refine ⟨htend_P, ?_⟩
  dsimp only
  let Y : Matrix ι ι ℝ := Matrix.of fun _ β ↦ P β
  have hYQ : Y * Q = Y := by
    ext α β
    simp [Y, Matrix.mul_apply, hP_stat β]
  have hQY : Q * Y = Y := by
    ext α β
    simp [Y, Matrix.mul_apply, ← Finset.sum_mul, hQ_row α]
  have hYY : Y * Y = Y := by
    ext α β
    simp [Y, Matrix.mul_apply, ← Finset.sum_mul, hP_sum]
  have hY_ne : Y ≠ 0 := by
    intro h0
    have hP0 : ∀ β, P β = 0 := fun β ↦ by
      have := congr_fun (congr_fun h0 σ) β
      simpa [Y] using this
    simp [hP0] at hP_sum
  refine ⟨hYQ, hQY, hYY, hY_ne, fun Z hZQ hQZ hZZ hZ_ne ↦ ?_⟩
  -- Uniqueness: `Z * Q^r = Z` and `Q^r * Z = Z` pass to `Z * Y = Z` and `Y * Z = Z`.
  have hZQ_pow : ∀ r : ℕ, Z * (Q ^ r) = Z := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hZQ]
  have hQZ_pow : ∀ r : ℕ, (Q ^ r) * Z = Z := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Matrix.mul_assoc, ih, hQZ]
  have hZY : Z * Y = Z := by
    ext α β
    have ht : Tendsto (fun r ↦ (Z * (Q ^ r)) α β) atTop (nhds ((Z * Y) α β)) := by
      simp_rw [Matrix.mul_apply]
      exact tendsto_sum_finset _ fun γ _ ↦ tendsto_const_nhds.mul (htend_P γ β)
    have ht_const : Tendsto (fun r : ℕ ↦ (Z * (Q ^ r)) α β) atTop (nhds (Z α β)) := by
      simp_rw [hZQ_pow]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht_const
  have hYZ : Y * Z = Z := by
    ext α β
    have ht : Tendsto (fun r ↦ ((Q ^ r) * Z) α β) atTop (nhds ((Y * Z) α β)) := by
      simp_rw [Matrix.mul_apply]
      exact tendsto_sum_finset _ fun γ _ ↦ (htend_P α γ).mul tendsto_const_nhds
    have ht_const : Tendsto (fun r : ℕ ↦ ((Q ^ r) * Z) α β) atTop (nhds (Z α β)) := by
      simp_rw [hQZ_pow]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht_const
  -- Since `Y α β = P β`, `Z = Y * Z` has constant columns `z β = ∑ γ, P γ * Z γ β`, and
  -- `Z * Y = Z` gives `(∑ γ, z γ) * P β = z β`.
  have hZ_col_indep : ∀ α₁ α₂ β : ι, Z α₁ β = Z α₂ β := by
    intro α₁ α₂ β
    have h1 := congr_fun (congr_fun hYZ α₁) β
    have h2 := congr_fun (congr_fun hYZ α₂) β
    simpa [Y, Matrix.mul_apply] using h1.symm.trans h2
  let z : ι → ℝ := fun β ↦ Z σ β
  have hZ_eq_z : ∀ α β : ι, Z α β = z β := fun α β ↦ hZ_col_indep α σ β
  have hz_rel : ∀ β : ι, (∑ γ, z γ) * P β = z β := by
    intro β
    have h := congr_fun (congr_fun hZY σ) β
    simpa [Y, Matrix.mul_apply, hZ_eq_z, Finset.sum_mul] using h
  have hsum_z : ∑ γ, z γ = 1 := by
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀, z β₀ ≠ 0 := by
      by_contra! hall
      apply hZ_ne
      ext α β
      rw [hZ_eq_z, hall β, Matrix.zero_apply]
    have hmul : (∑ γ, z γ - 1) * z β₀ = 0 := by
      have hβ := congr_fun (congr_fun hZZ σ) β₀
      simp only [Matrix.mul_apply, hZ_eq_z, ← Finset.sum_mul] at hβ
      linear_combination hβ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hβ₀)
  ext α β
  rw [hZ_eq_z α β, ← hz_rel β, hsum_z, one_mul]
  rfl

end Papers.arxiv_1505_04714
