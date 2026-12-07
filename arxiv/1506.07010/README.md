# Approximation by Complex Baskakov–Szász–Durrmeyer Operators in Compact Disks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sorin G. Gal and Vijay Gupta, *"Approximation by Complex Baskakov–Szász–Durrmeyer Operators in Compact Disks"*, [`arXiv:1506.07010v1`](https://arxiv.org/abs/1506.07010) (submitted 2015-06-15; *Anal. Theory Appl.*, Vol. 31, No. 2 (2015), pp. 207–220).

## Formalization Notes

Reference source: Sorin G. Gal and Vijay Gupta, *"Approximation by Complex Baskakov–Szász–Durrmeyer Operators in Compact Disks"*, `arXiv:1506.07010v1` (`main.tex`; *Anal. Theory Appl.* 31(2), 2015, pp. 207–220).

### 1. Theorem 3(ii) at $p = 1$: Affine Reproduction (`main.tex`, lines 267–269, 329–331)

- **Source statement**: Theorem 3(ii) (`main.tex`, lines 267–269) states that for $f$ satisfying the hypotheses of Theorem 2 ($2 < R$, $f$ analytic on $\mathbb{D}_R$, $|c_k| \le M A^k / k!$, $M > 0$, $1/R < A < 1$) and $1 \le r < r_1 < r_1 + 1 < 1/A$, if $f$ is not a polynomial of degree $\le p - 1$ ($p \ge 1$), then
  $$\|[L_n^*(f)]^{(p)} - f^{(p)}\|_r \sim \frac{1}{n} \quad \text{for all } n > r + 2.$$
  In the proof (`main.tex`, lines 329–331), it is argued that $\|[e_1(e_1 + 2) f'']^{(p)}\|_r = 0$ implies $z(z + 2) f''(z)$ is a polynomial of degree $\le p - 1$, and hence that $f$ is a polynomial of degree $\le p - 1$.
- **Discrepancy at $p = 1$**: For $p = 1$, the condition $p - 1 = 0$ excludes only constant polynomials ($\deg f \le 0$). However:
  1. The operator $L_n^*$ reproduces all affine polynomials $a + b z$ (`starOperator_poly_deg_le_one` in `UpperBounds.lean`), because $T_{n,0}(z) = 1$ and $T_{n,1}(z) = z$. Hence for $f(z) = z$, $L_n^*(f)(z) = z$ and $[L_n^*(f)]'(z) - f'(z) = 0$ identically for every $n \ge 1$.
  2. Correspondingly, in the proof at $p = 1$, $\|[e_1(e_1 + 2) f'']'\|_r = 0$ means $z(z + 2) f''(z)$ is constant; since it vanishes at $z = 0$, it vanishes identically, giving $f'' = 0$ and thus $\deg f \le 1$ (not $\deg f \le 0$).
- **Compiling Lean counterexample**: `Papers.arxiv_1506_07010.theorem_3_ii_counterexample` in [`OperatorInjectivity.lean`](Papers/arxiv_1506_07010/OperatorInjectivity.lean) instantiates $f(z) = z$ with $R = 5$, $A = 1/3$, $M = 3$, $r = 1$, and $r_1 = 3/2$. It verifies under standard Lean axioms that all standing and local hypotheses of Theorem 3(ii) at $p = 1$ hold (including `¬ ∃ P : Polynomial ℂ, P.natDegree ≤ 0 ∧ ∀ z ∈ Metric.ball 0 R, f z = P.eval z`), yet `diskNorm r (fun z ↦ iteratedDeriv 1 (starOperator n f) z - iteratedDeriv 1 f z) = 0` for all `n ≥ 1`, giving a counterexample to any lower bound `c / n` with `0 < c`.
- **Amended Lean formalization**:
  - `Papers.arxiv_1506_07010.theorem_3_ii` in [`ExactOrder.lean`](Papers/arxiv_1506_07010/ExactOrder.lean) replaces the degree bound `p - 1` by `max 1 (p - 1)` for all `p : ℕ`.
  - `Papers.arxiv_1506_07010.theorem_3_ii_ge_two` in [`ExactOrder.lean`](Papers/arxiv_1506_07010/ExactOrder.lean) preserves the verbatim paper condition `P.natDegree ≤ p - 1` whenever `2 ≤ p`.

## Source & Attribution

- **Title**: *Approximation by Complex Baskakov-Szasz-Durrmeyer Operators in Compact Disks*
- **Author(s)**: Sorin G. Gal, Vijay Gupta
- **Copyright**: Copyright © 2015 Sorin G. Gal, Vijay Gupta (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.07010 (`arXiv:1506.07010v1`); DOI: https://doi.org/10.4208/ata.2015.v31.n2.9; Anal. Theory Appl., Vol. 31, No. 2 (2015), pp. 207-220
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Accounting

Every definition, Lemma 1, Theorem 1(i)–(ii), Theorem 2, and Theorem 3(i)–(ii) from `main.tex` (`arXiv:1506.07010v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Two points regarding scope and conventions:

1. **Theorem 3(ii) at `p = 1` (repaired)**: Because $L_n^*$ reproduces affine polynomials (`starOperator_poly_deg_le_one`), `f(z) = z` satisfies every hypothesis of Theorem 3(ii) at `p = 1` while `[L_n^*(f)]'(z) - f'(z) = 0` identically (`theorem_3_ii_counterexample`). The amended statement `theorem_3_ii` excludes polynomials of degree `≤ max 1 (p - 1)` for all `p : ℕ`, matching the verbatim paper condition `≤ p - 1` whenever `2 ≤ p` (`theorem_3_ii_ge_two`). See `## Formalization Notes`.
2. **Convergence domain and minor proof-only typos**:
   - The integral-series operator `rawOperator` ($L_n$) agrees with the moment polynomial `momentPoly n k` ($T_{n,k}$) on the half-plane of series convergence $\mathrm{Re}(z) > -1/2$ (`|z / (1 + z)| < 1`, proved in `rawOperator_monomial_eq_momentPoly`), while `momentPoly n k` extends $T_{n,k}$ analytically as a polynomial to all of $\mathbb{C}$ and `starOperator` ($L_n^*$) sums $\sum_{k=0}^\infty c_k T_{n,k}(z)$.
   - In the proof of Theorem 1(i) (`main.tex`, line 157), `\|T_{n,k} - e_k - e_k\|_r` is a typographical slip for `\|T_{n,k} - e_k\|_r` (`diskNorm_momentDiffPoly_le` in `UpperBounds.lean`).
   - In the proof of Theorem 3(ii) (`main.tex`, line 327), $C_{r,A,M}(f)$ is a typographical slip for $C_{r_1,A,M}(f)$, and the Voronovskaja estimate `diskNorm_voronovskaja_le` requires only $4 \le n$ (implied by $r + 2 < n$ with $1 \le r$) so it applies directly on $\overline{\mathbb{D}}_{r_1}$ without assuming $n > r_1 + 2$.

## Module & Source Mapping

| Source item (`main.tex`) | Module | Key Lean 4 declarations (`Papers.arxiv_1506_07010`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) (lines 55–66) | [`Moments.lean`](Papers/arxiv_1506_07010/Moments.lean) | `baskakovBasis`, `szaszBasis`, `rawOperator`, `momentPoly` |
| Section 2, Lemma 1 (lines 78–94) | [`Moments.lean`](Papers/arxiv_1506_07010/Moments.lean) | `momentPoly_eval_succ`, `natDegree_momentPoly`, `rawOperator_monomial_eq_momentPoly`, `rawOperator_monomial_recurrence`, `exists_poly_natDegree_eq_rawOperator_monomial`, `momentPoly_coeff` |
| Section 1 norm (line 74) & analytic lemmas | [`DiskNorm.lean`](Papers/arxiv_1506_07010/DiskNorm.lean) | `diskNorm`, `diskNorm_derivative_le_of_natDegree_le` (Bernstein), `diskNorm_iteratedDeriv_le` (Cauchy), `diskNorm_mul_second_deriv_pos`, `diskNorm_iteratedDeriv_mul_second_deriv_pos` |
| Section 3, Theorem 1(i)–(ii) (lines 99–176) | [`UpperBounds.lean`](Papers/arxiv_1506_07010/UpperBounds.lean) | `taylorCoeff`, `norm_le_exp_of_taylorCoeff_bound`, `starOperator`, `upperBoundConst`, `summable_starOperator`, `differentiableOn_starOperator`, `starOperator_poly_deg_le_one`, `theorem_1_i`, `diskNorm_starOperator_sub_le`, `theorem_1_ii` |
| Section 3, Theorem 2 (lines 178–257) | [`Voronovskaja.lean`](Papers/arxiv_1506_07010/Voronovskaja.lean) | `voronovskajaBConst`, `voronovskajaConst`, `diskNorm_voronovskajaErrorPoly_le`, `voronovskaja_bound_of_four_le`, `diskNorm_voronovskaja_le`, `theorem_2` |
| Section 3, injectivity & `p = 1` disproof | [`OperatorInjectivity.lean`](Papers/arxiv_1506_07010/OperatorInjectivity.lean) | `taylorCoeff_starOperator`, `exists_poly_deg_le_of_iteratedDeriv_starOperator_eq`, `diskNorm_iteratedDeriv_starOperator_sub_pos`, `theorem_3_ii_counterexample` |
| Section 3, Theorem 3(i)–(ii) (lines 260–334) | [`ExactOrder.lean`](Papers/arxiv_1506_07010/ExactOrder.lean) | `theorem_3_i`, `theorem_3_ii`, `theorem_3_ii_ge_two`, `theorem_3_nonvacuity_exp_half` |

## Non-Vacuity Verification

`theorem_3_nonvacuity_exp_half` in [`ExactOrder.lean`](Papers/arxiv_1506_07010/ExactOrder.lean) verifies that all standing hypotheses and conclusions of `theorem_1_i`, `theorem_1_ii`, `theorem_2`, `theorem_3_i`, `theorem_3_ii`, and `theorem_3_ii_ge_two` are simultaneously satisfied on the non-polynomial entire function $f(z) = \exp(z / 4)$ with $R = 6$, $A = 1/4$, $M = 1$, $r = 1$, and $r_1 = 3/2$.
