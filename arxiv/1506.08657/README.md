# Formalization of `arXiv:1506.08657v6`: A Concentration Bound for Stochastic Approximation via Alekseev's Formula

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gugan Thoppe and Vivek S. Borkar, *A Concentration Bound for Stochastic Approximation via Alekseev's Formula*, `arXiv:1506.08657v6` (2019-03-30, `TB_Concentration_Bound_SSY_Corrected_v1.tex`).

All 28 numbered theorems, lemmas, and corollaries of the paper are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_1506_08657`, with zero `sorry`s and zero custom axioms. See [Formalization Notes](#formalization-notes) for local ODE flow localization, `β_n` index-range, and constant-quantification conventions.

## Source & Attribution

- **Title**: *A Concentration Bound for Stochastic Approximation via Alekseev's Formula*
- **Author(s)**: Gugan Thoppe, Vivek S. Borkar
- **Copyright**: Copyright © 2015 Gugan Thoppe, Vivek S. Borkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1506.08657 (`arXiv:1506.08657v6`, updated 2019-03-30); arXiv math.OC (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_1506_08657/Defs.lean) | `IsSARecursion`, `betaSeq`, `saEventG`, standing assumptions `A₁`–`A₄`, `lambdaMin`, `decayRateLambda`, `cutoffDrift`, `localODEFlow`, `variationalMatrix`, `saApproxErr` (`ρ_{n+1}`), `saEqErr` (`ρ^*_{n+1}`) | Sections 1, 3, 4 |
| [MartingaleConc.lean](Papers/arxiv_1506_08657/MartingaleConc.lean) | `expBound`, `expSum_bound`, `concMartingales`, `concMartingalesMultivariate`, `concMartingalesMultivariate_unitThreshold`, `concMartingalesMultivariate_Ico_unitThreshold` | Appendix A (Theorems A.1–A.2, Lemmas A.1–A.2, Remark A.1) |
| [Alekseev.lean](Papers/arxiv_1506_08657/Alekseev.lean) | `alekseev_formula`, `alekseev_formula_of_lipschitz`, `saErrorWn`, `saTildeSn`, `saSn`, `alternativeExp_xnViaAlekseev`, `stronglyMeasurable_saCoeffAlpha` | Section 4 (Theorems 4.1–4.2) |
| [ErrorBoundsFlow.lean](Papers/arxiv_1506_08657/ErrorBoundsFlow.lean) | `exists_sublevel_close_solutions_exp_decay`, `exists_close_solutions_exp_decay`, `integral_norm_fderiv_sub_le`, `norm_variationalMatrix_le`, `norm_variationalMatrix_sub_le` | Section 5 (Lemmas 5.1–5.4) |
| [ErrorBoundsIterates.lean](Papers/arxiv_1506_08657/ErrorBoundsIterates.lean) | `saSupIco`, `integral_exp_neg_mul_norm_interpolatedPath_sub_le`, `norm_saErrorWn_le`, `norm_saTildeSn_sub_saSn_le`, `norm_iterate_sub_localODEFlow_le`, `norm_iterate_succ_sub_localODEFlow_le`, `saApproxErr_le_of_mem_saEventG`, `saEqErr_le_of_mem_saEventG`, `bound_saApproxErr_and_saEqErr` | Section 5 (Lemmas 5.5–5.11, Theorem 5.1) |
| [MainProof.lean](Papers/arxiv_1506_08657/MainProof.lean) | `exists_stepClock_sub_mem_Icc`, `intConcBound_ennreal`, `intConcBound`, `concBoundInSn_Mn_succ`, `bound_an_Mn_succ`, `bound_saSn`, `saTimeThreshold`, `saStepThreshold`, `mainResult_conc_bound_ennreal`, `mainResult_conc_bound`, `mainResult_corollary_ennreal`, `mainResult_corollary` | Sections 1, 3, 6 (Theorem 1.1, Corollary 1.1, Lemma 3.1, Theorems 6.1–6.3) |
| [OrderEstimates.lean](Papers/arxiv_1506_08657/OrderEstimates.lean) | `isStepAssump_polyStepSize`, `sum_exp_neg_div_sqrt_polyStepSize_isBigO`, `sum_exp_neg_div_betaSeq_one_isBigO`, `sum_exp_neg_div_betaSeq_one_isBigO_of_lt`, `sum_exp_neg_div_betaSeq_isBigO`, `orderEstimate_conc_bound` | Section 1 (Theorem 1.2), Appendix B (Lemmas B.1–B.3, Remark B.1) |
| [Errata.lean](Papers/arxiv_1506_08657/Errata.lean) | `erratum_local_lase_no_global_ode_flow` | Section 1 (Remark 1.2), Section 3 |

## Key Mathematical & Verification Notes

1. **Canonical shared carriers**: State vectors live in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), algorithmic time `stepClock` and linear interpolation `interpolatedPath` reuse `PaperLib.Probability.StochasticApproximation.{StepSize,Pseudotrajectory}`, martingale-difference sequences reuse `MeasureTheory.IsMartingaleDifference` (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`), Hurwitz stability reuses `ContinuousLinearMap.IsHurwitzStable` (`PaperLib.Analysis.ODE.HyperbolicLinear`), and ODE flows/Gronwall bounds reuse `TauCeti.Dynamics.Flow.{OfLipschitz,TimeDependent,Variational}` and `TauCeti.Analysis.ODE.Gronwall`.
2. **Smooth cutoff flow & Hurwitz drift**: `IsDriftAssump` in [Defs.lean](Papers/arxiv_1506_08657/Defs.lean) encodes `A₁` (`h` is `C²`), the equilibrium condition `h(x*) = 0`, and Hurwitz stability of `Dh(x*)` (Section 1, Eq. (1.9)–(1.11)). As motivated in [Errata.lean](Papers/arxiv_1506_08657/Errata.lean) and documented in [Formalization Notes](#formalization-notes), `localODEFlow` smoothly truncates `h` outside a ball containing `V^r` via `cutoffDrift`, agreeing identically with the unperturbed ODE `\dot{x} = h(x)` on every forward-invariant compact sublevel `V^c` (`c ≤ r`).
3. **Series convergence and lower-threshold guards**: [MainProof.lean](Papers/arxiv_1506_08657/MainProof.lean) proves unconditional `ENNReal` (`ℝ≥0∞`) tail-probability series bounds (`mainResult_conc_bound_ennreal`, `mainResult_corollary_ennreal`) valid for every `A₂` step-size sequence, alongside real-valued `tsum` bounds (`mainResult_conc_bound`, `mainResult_corollary`) under explicit `Summable` hypotheses ([OrderEstimates.lean](Papers/arxiv_1506_08657/OrderEstimates.lean) discharges both `Summable` hypotheses unconditionally for polynomial step sizes `a_n = 1 / (n + 1)^μ`, `μ ∈ (0, 1]`). Sums over `β_n` start at `n = n₀ + 1`, matching the non-empty index set `n₀ ≤ k ≤ n - 1` (`S_{n₀} = 0`), and the layer-cake truncation threshold handles arbitrary `uL : ℝ`.

## Formalization Notes

Source: Gugan Thoppe and Vivek S. Borkar, *A Concentration Bound for Stochastic Approximation via Alekseev's Formula*, `arXiv:1506.08657v6` (2019-03-30, `TB_Concentration_Bound_SSY_Corrected_v1.tex`).

Four localized formalization adjustments are made to keep every statement strictly valid without weakening any asymptotic rate or main conclusion:

### 1. Global ODE Flow Notation and Local `C²` Drift (Remark 1.2, Section 3, Theorem 4.2; `TB_Concentration_Bound_SSY_Corrected_v1.tex:226-229`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:413`)

- **Source text**: Section 3 (`TB_Concentration_Bound_SSY_Corrected_v1.tex:413`) introduces `x(t, s, u₀)` for `u₀ ∈ ℝ^d` and `t ≥ s` as the solution of Eq. (1.2) (`\dot{x}(t) = h(x(t))`) under `A₁` (`h` is `C²`), and Remark 1.2 (`TB_Concentration_Bound_SSY_Corrected_v1.tex:226-229`) notes that local `C²` regularity of `h` near `x*` suffices.
- **Mathematical note**: Without global growth control or localization, a globally `C²` drift with a Hurwitz locally asymptotically stable equilibrium can exhibit finite-time blowup outside the basin of attraction, so a global forward ODE solution `x(t, s, u₀)` need not exist for arbitrary `u₀ ∈ ℝ^d`.
- **Lean witness**: `Papers.arxiv_1506_08657.erratum_local_lase_no_global_ode_flow` in [Errata.lean](Papers/arxiv_1506_08657/Errata.lean) exhibits `h(x) = -x + x^3` on `EuclideanSpace ℝ (Fin 1)`, verifies `IsDriftAssump h 0` and local `IsLyapunovAssump` on `domV = Metric.ball 0 (1 / 2)` (`B = Metric.closedBall 0 (1 / 4)`, `r₀ = 1 / 16`, `r = 1 / 8`), and proves that no global forward ODE solution exists from `u₀ = 2`.
- **Formalization resolution**: `localODEFlow` in [Defs.lean](Papers/arxiv_1506_08657/Defs.lean) smoothly truncates `h` outside a ball containing the compact forward-invariant sublevel `V^r` via `cutoffDrift`, while `localODEFlow_mem_sublevel_and_hasDerivAt` proves that `localODEFlow` stays in `V^c` and solves the exact unperturbed ODE `\dot{x} = h(x)` for all `u₀ ∈ V^c` (`c ≤ r`) and `t ≥ s`. Accordingly, Theorem 4.2 (`alternativeExp_xnViaAlekseev_of_mem_sublevel`, `alternativeExp_xnViaAlekseev` in [Alekseev.lean](Papers/arxiv_1506_08657/Alekseev.lean)) is stated for `n ≥ n₀` on trajectories remaining inside `V^r` (or `Metric.ball 0 R`).

### 2. Index Range of `β_n` (Theorem 1.1, Corollary 1.1, Theorem 6.3, Lemmas B.2–B.3; `TB_Concentration_Bound_SSY_Corrected_v1.tex:253-268`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:314-322`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:1235-1242`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:1597-1711`)

- **Source text**: Theorem 1.1 defines `β_n := max_{n₀ ≤ k ≤ n - 1} [exp(-λ ∑_{i = k + 1}^{n - 1} a_i)] a_k` and writes series over `n ≥ n₀` in Theorem 1.1, Corollary 1.1 (`n₀ = 0`), Theorem 6.3, Lemma B.2, and Lemma B.3.
- **Formalization resolution**: At `n = n₀`, `S_{n₀} = 0` (`Finset.Ico n₀ n₀ = ∅`) and the index set `n₀ ≤ k ≤ n - 1` defining `β_n` is empty. The formalization defines `betaSeq a lam n₀ n = 0` for `n ≤ n₀` in [Defs.lean](Papers/arxiv_1506_08657/Defs.lean) and indexes all `β_n` series over `n ≥ n₀ + 1` (`m ↦ n₀ + 1 + m`, where `β_n > 0`) throughout [MainProof.lean](Papers/arxiv_1506_08657/MainProof.lean) and [OrderEstimates.lean](Papers/arxiv_1506_08657/OrderEstimates.lean).

### 3. Prefactor `K₁₂` for Arbitrary Lower Threshold `u_L` (Theorem 6.2; `TB_Concentration_Bound_SSY_Corrected_v1.tex:1212-1232`)

- **Source text**: Before Theorem 6.2 (`TB_Concentration_Bound_SSY_Corrected_v1.tex:1212`), the manuscript fixes `K₁₂ := sup_{x ∈ V^r} c₁(x)` and `K₁₃ := inf_{x ∈ V^r} c₂(x) / (2 √K)`, invoking Eq. (1.8) (`A₃`) at threshold `u = √ε / (2 √K √a_n)` under `a_n ≤ ε / (4 K)`.
- **Mathematical note**: The step-size condition `a_n ≤ ε / (4 K)` ensures `u ≥ 1`, which can still satisfy `u < u_L` when `u_L > 1`; in that regime Eq. (1.8) does not apply directly, and `K₁₂ = sup_{V^r} c₁` alone can be smaller than `exp(K₁₃ √ε / √a_n)`.
- **Formalization resolution**: `bound_an_Mn_succ` and its variants in [MainProof.lean](Papers/arxiv_1506_08657/MainProof.lean) existentially quantify `K₁₂ > 0` and `K₁₃ > 0`, taking `K₁₂ := max (sup_{V^r} c₁) (exp (C₂_inf * max 0 uL))` while keeping the exact exponent `K₁₃ = inf_{V^r} c₂ / (2 √K)`. This absorbs the `u < u_L` regime cleanly without restricting `u_L` or weakening the bound.

### 4. Nonnegativity Guard on `g₁(ε)` and Constant Dependence (Theorem 1.1, Corollary 1.1; `TB_Concentration_Bound_SSY_Corrected_v1.tex:253-268`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:314-322`, `TB_Concentration_Bound_SSY_Corrected_v1.tex:1361-1364`)

- **Nonnegativity of `T`**: In the proof of Theorem 1.1 (`TB_Concentration_Bound_SSY_Corrected_v1.tex:1362`), `g₁(ε) = log(4 K / ε) / λ` becomes negative whenever `ε > 4 K`, whereas selecting `n₁ ≥ n₀` in Eq. (3.1) (`exists_stepClock_sub_mem_Icc`) requires `T ≥ 0`. The formalization sets `saTimeThreshold K lam ε := max 0 (Real.log (4 * K / ε) / lam)` in [MainProof.lean](Papers/arxiv_1506_08657/MainProof.lean), which agrees with `log(4 K / ε) / λ` for all `0 < ε ≤ 4 K` and preserves `g₁(ε) = O(log(1 / ε))` as `ε → 0⁺` (`saTimeThreshold_isBigO`).
- **Dependence of constants**: Theorem 1.1 summarizes `C₁, C₂` and the hidden constants in `g₁, g₂` as depending on `(λ, d, r, u_L)` with the underlying SA system fixed. In Lean, `mainResult_conc_bound`, `mainResult_conc_bound_ennreal`, `mainResult_corollary`, and `mainResult_corollary_ennreal` explicitly allow `C₁, C₂, g₁, g₂` to depend on the fixed system data `(h, x*, V, domV, r, c₁, c₂, u_L, λ', κ, Ktilde)` while remaining uniform in `(ε, ε₀, r₀, B, a, x, M, n₀, N, T, P, ℱ)`.
