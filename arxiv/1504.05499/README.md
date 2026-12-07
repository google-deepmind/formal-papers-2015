# Formalization of `arXiv:1504.05499`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Some identities of symmetry for $q$-Bernoulli polynomials under symmetric group of degree $n$*
**Authors:** Dae San Kim and Taekyun Kim (2015)
**Source:** [arXiv:1504.05499](https://arxiv.org/abs/1504.05499) (`arXiv:1504.05499v1`)
**Module root:** `Papers.arxiv_1504_05499` (`Papers/arxiv_1504_05499/`)

## Formalization Notes

**Paper:** Dae San Kim and Taekyun Kim, *"Some identities of symmetry for $q$-Bernoulli polynomials
under symmetric group of degree $n$"*, `arXiv:1504.05499v1` (2015), `main.tex`.

All three main theorems of `arXiv:1504.05499v1` — Theorem 2.1, Theorem 2.2, and Theorem 2.3 — hold
as stated. Below we record three minor typographical slips in introductory or intermediate
derivation displays of `arXiv:1504.05499v1`, each accompanied by a compiling Lean 4 counterexample
on $\mathbb{C}_p$ (`ℂ_[p]`) satisfying the standing assumptions of the paper ($p$ prime and
$|1 - q|_p < p^{-1/(p - 1)}$) together with the intended amended identity.

---

### 1. Bound variable of integration in Equation (1.6)

- **Source location (`arXiv:1504.05499v1`)**: `main.tex`, Section 1, line 122 (Equation (1.6)).
- **Note**: Equation (1.6) writes
  $$\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x + y]_q^n \, d\mu_q(x)$$
  with differential $d\mu_q(x)$ instead of $d\mu_q(y)$. Integrating $[x + y]_q^n$ with respect to
  $x$ binds $x$ and evaluates to $\beta_{n, q}(y)$, which depends on the free variable $y$ rather
  than $x$ (compare Section 2, lines 228–229 and 281–289, where integration is carried out with
  respect to $d\mu_{q^{w_1 \cdots w_{n - 1}}}(y)$). Concretely, for every prime $p$ and every
  $q \in \mathbb{C}_p$ with $|1 - q|_p < p^{-1/(p - 1)}$, at $n = 1$, $x = 1$, and $y = 0$ one has
  $\beta_{1, q}(1) = \frac{1}{1 + q}$ whereas
  $\int_{\mathbb{Z}_p} [x + 0]_q^1 \, d\mu_q(x) = \beta_{1, q}(0) = -\frac{1}{1 + q} \neq \frac{1}{1 + q}$.
- **Counterexample in Lean**: `Papers.arxiv_1504_05499.qBernoulliPoly_ne_qVolkenbornIntegral_bound_x`
  and `Papers.arxiv_1504_05499.exists_eq6_bound_var_typo_counterexample`
  (`Papers/arxiv_1504_05499/IntegralSymmetry.lean`).
- **Amended statement in Lean**: `PadicInt.qVolkenbornIntegral_qBracket_add_pow`
  (`PaperLib/NumberTheory/Padics/QVolkenborn.lean`),
  `Papers.arxiv_1504_05499.qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex`, and
  `Papers.arxiv_1504_05499.qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex`
  (`Papers/arxiv_1504_05499/IntegralSymmetry.lean`), proving
  $\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x + y]_q^n \, d\mu_q(y)$.

---

### 2. Summation in place of product in the third line of Equation (2.3)

- **Source location (`arXiv:1504.05499v1`)**: `main.tex`, Section 2, line 217 (Equation (2.3)).
- **Note**: In Equation (2.3), line 216 factors out the product $q$-integer
  $\left[\prod_{j = 1}^{n - 1} w_j\right]_q$, whereas line 217 writes
  $\left[\sum_{j = 1}^{n - 1} w_j\right]_q$ while condensing the rational shift into summation
  notation, before Equation (2.4) (line 228) uses the intended factor
  $\left[\prod_{j = 1}^{n - 1} w_j\right]_q^m$. For any prime $p$, setting
  $q = 1 + p^2 \in \mathbb{C}_p$ (so $|1 - q|_p = p^{-2} < p^{-1/(p - 1)}$), $n = 3$,
  $w_1 = w_2 = w_3 = 1$, $y = 1 \in \mathbb{Z}_p$, $x = 0$, and $k_1 = k_2 = 0$, the left-hand side
  of Equation (2.3) and line 216 evaluate to $[1]_q = 1$, whereas line 217 evaluates to
  $[1 + 1]_q [1]_q = 1 + q = 2 + p^2 \neq 1$.
- **Counterexample in Lean**: `Papers.arxiv_1504_05499.qBracket_linear_ne_sum_prefix_typo` and
  `Papers.arxiv_1504_05499.exists_eq10_sum_prefix_typo_counterexample`
  (`Papers/arxiv_1504_05499/BracketExpansion.lean`).
- **Amended statement in Lean**: `Papers.arxiv_1504_05499.qBracket_linear_eq_qInt_mul_qBracket`
  (`Papers/arxiv_1504_05499/BracketExpansion.lean`), proving the factorization with
  $\left[\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right]_q$.

---

### 3. Product in place of summation inside the bracket at line 304 (derivation of Theorem 2.3)

- **Source location (`arXiv:1504.05499v1`)**: `main.tex`, Section 2,
  lines 300–307 (unnumbered display preceding Theorem 2.3).
- **Note**: In substituting Equations (2.7)–(2.8) (lines 273–290, specifically line 282) into the
  multi-sum, line 304 writes
  $$\left[\prod_{j = 1}^{n - 1} \left(\prod_{\substack{i = 1 \\ i \neq j}}^{n - 1} w_i\right) k_j\right]_{q^{w_n}}^{m - l}$$
  with $\prod_{j = 1}^{n - 1}$ in place of $\sum_{j = 1}^{n - 1}$, before line 308 and lines
  316–319 rewrite the expression using $T_{m, q^{w_n}}(w_1, \dots, w_{n - 1} \mid l)$ with the
  intended sum $\sum_{j = 1}^{n - 1}$. For any prime $p$, setting $q = 1 + p^2 \in \mathbb{C}_p$
  ($|1 - q|_p = p^{-2} < p^{-1/(p - 1)}$), $n = 3$, $(w_1, w_2, w_3) = (2, 1, 1)$, $m = 1$, and
  $x = 0$, every tuple $(k_1, k_2) \in \{0, 1\} \times \{0\}$ satisfies $k_2 = 0$, so the product
  over $j \in \{1, 2\}$ vanishes identically while at $(k_1, k_2) = (1, 0)$ the sum equals $1$,
  causing lines 300–307 to differ from lines 295–299 and line 308 by $[2]_q^{-1} q \neq 0$.
- **Counterexample in Lean**: `Papers.arxiv_1504_05499.permQBernoulliSum_ne_prod_bracket_typo` and
  `Papers.arxiv_1504_05499.exists_thm3_derivation_prod_typo_counterexample`
  (`Papers/arxiv_1504_05499/BracketExpansion.lean`).
- **Amended statement in Lean**: `Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum`
  (`Papers/arxiv_1504_05499/BracketExpansion.lean`).

## Source & Attribution

- **Title**: *Some identities of symmetry for $q$-Bernoulli polynomials under symmetric group of degree $n$*
- **Author(s)**: Dae San Kim, Taekyun Kim
- **Source**: [https://arxiv.org/abs/1504.05499](https://arxiv.org/abs/1504.05499) (`arXiv:1504.05499v1`, 2015-04-14)
- **Copyright**: Copyright © 2015 Dae San Kim, Taekyun Kim (retained by the original authors under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under CC BY 3.0 without warranties of any kind and subject to the disclaimer of warranties and limitation of liability in Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1504_05499/*.lean`) and accompanying `README.md` documentation are an AI-generated formalization adapted from the source preprint: informal definitions, equations, and theorems were translated into Lean 4 declarations with machine-checked proofs (with display typographical notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors.

## Mathematical Scope

This directory provides a `sorry`-free Lean 4 formalization of `arXiv:1504.05499v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external theorem axioms or
conditional conjecture assumptions.

Let $p$ be a prime number, $\mathbb{Z}_p$, $\mathbb{Q}_p$, and $\mathbb{C}_p$ (`ℤ_[p]`, `ℚ_[p]`,
`ℂ_[p]`) denote the ring of $p$-adic integers, the field of $p$-adic numbers, and the $p$-adic
complex numbers (the completion of an algebraic closure of $\mathbb{Q}_p$), and let
$q \in \mathbb{C}_p$ satisfy $|1 - q|_p < p^{-1/(p - 1)}$ (`‖1 - q‖ < Padic.expRadius p`). Every
definition, equation, and theorem in Sections 1 and 2 of `main.tex`
is formalized directly over $\mathbb{C}_p$ (and more generally over arbitrary complete ultrametric
normed field extensions $K / \mathbb{Q}_p$):

- All three main $S_n$-symmetry theorems — Theorem 2.1, Theorem 2.2, and Theorem 2.3 — are proved
  both across the maximal analytic convergence disk in $K$ / $\mathbb{C}_p$
  (`‖x‖ * ‖1 - q‖ < Padic.expRadius p`, plus `max 1 ‖x‖ * ‖t‖ < Padic.expRadius p` for the
  exponential generating integral of Theorem 2.1) and directly for integral arguments
  $x \in \mathbb{Z}_p$ and $x \in \mathcal{O}_{\mathbb{C}_p}$ under
  $|1 - q|_p < p^{-1/(p - 1)}$ alone (plus $|t|_p < p^{-1/(p - 1)}$ in Theorem 2.1), with no
  coprimality restriction $p \nmid w_i$ on the positive integer weights $w_1, \dots, w_n$.
- Reusable foundations for Kim's bosonic $p$-adic $q$-Volkenborn integral on uniformly
  differentiable functions (`PadicInt.ContDiffOne`) and Carlitz's $q$-Bernoulli numbers and
  polynomials live in `PaperLib/NumberTheory/Padics/QVolkenborn.lean`.
- Three minor typographical slips in introductory/intermediate displays of `arXiv:1504.05499v1` are
  documented in `## Formalization Notes` with compiling counterexamples on $\mathbb{C}_p$
  alongside the amended identities.

## Build

```bash
lake build Papers_arxiv_1504_05499
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `PaperLib/NumberTheory/Padics/QVolkenborn.lean` | $p$-adic $q$-logarithm `Padic.qLog`, analytic $q$-powers `Padic.qPow` and $q$-brackets `Padic.qBracket`, Kim's bosonic $q$-Volkenborn partial sums and integral `PadicInt.qVolkenbornIntegral`, block convergence, $q$-shift equation, exponential moment series, and Carlitz's $q$-Bernoulli numbers `Padic.qBernoulli` and polynomials `Padic.qBernoulliPoly`. |
| `Papers/arxiv_1504_05499/Defs.lean` | Symmetric-group index embeddings, permuted weight products $\prod_{j=1}^{n-1} w_{\sigma(j)}$ and co-products $\prod_{i \neq j} w_{\sigma(i)}$, rational-shift denominator clearing, Euclidean block-summation, $S_n$ tuple-box reindexing bijection, and $T_{m, q}(w_1, \dots, w_{n - 1} \mid l)$ (`Papers.arxiv_1504_05499.symmetricQPowerSum`, `Papers.arxiv_1504_05499.permSymmetricQPowerSum`). |
| `Papers/arxiv_1504_05499/IntegralSymmetry.lean` | Section 1 specializations on $\mathbb{C}_p$ (Equations (1.1)–(1.7) and unnumbered display at lines 138–141), bound-variable counterexample and repaired integral formula for Equation (1.6), Section 2 block-sum limits (Equations (2.1)–(2.2)), and Theorem 2.1. |
| `Papers/arxiv_1504_05499/BracketExpansion.lean` | Shifted rational arguments `Papers.arxiv_1504_05499.permShiftedArg` and denominator cancellation, $q$-bracket scale-base identity (Equation (2.3)), exponential series and moment formulas (Equations (2.4)–(2.5)), bounded power-series evaluation bridge, binomial decomposition (Equations (2.6)–(2.8)), $T_{m, q}$ bridge (lines 294–309), and display counterexamples. |
| `Papers/arxiv_1504_05499/PolynomialSymmetry.lean` | Proofs of Theorem 2.2 and Theorem 2.3 over $K$, $\mathbb{C}_p$, $\mathbb{Z}_p$, and $\mathcal{O}_{\mathbb{C}_p}$, classical $q = 1$ Bernoulli specializations, and joint non-degenerate $S_3$ witness on $\mathbb{C}_3$. |
| `## Formalization Notes` | Typographical notes and compiling $\mathbb{C}_p$ counterexamples for Equation (1.6) (line 122), Equation (2.3) (line 217), and line 304. |

## Paper-to-Lean Correspondence

| Source item (`arXiv:1504.05499v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| $[x]_q = \frac{1 - q^x}{1 - q}$ and $\lim_{q \to 1} [x]_q = x$ (lines 72–73) | `Padic.qBracket`, `Padic.qBracket_of_ne_one`, `Padic.tendsto_qBracket_one`, `Papers.arxiv_1504_05499.tendsto_qBracket_padicComplex_one` | `QVolkenborn`, `IntegralSymmetry` |
| Equation (1.1) (line 78) | `PadicInt.qVolkenbornSum`, `PadicInt.qVolkenbornIntegral`, `PadicInt.ContDiffOne.tendsto_qVolkenbornSum`, `Papers.arxiv_1504_05499.tendsto_qVolkenbornSum_one_padicComplex` | `QVolkenborn`, `IntegralSymmetry` |
| Equation (1.2) (line 84) | `PadicInt.ContDiffOne.qVolkenbornIntegral_shift`, `Papers.arxiv_1504_05499.qVolkenbornIntegral_shift_padicComplex` | `QVolkenborn`, `IntegralSymmetry` |
| Bernoulli numbers & Equation (1.3) (lines 89–100) | `_root_.bernoulli`, `Polynomial.bernoulli`, `Padic.qBernoulli_one_left`, `Padic.qBernoulliPoly_one_q` | `Mathlib`, `QVolkenborn` |
| Carlitz $q$-Bernoulli numbers, Equation (1.4) (lines 106–110) | `Padic.qBernoulli`, `Padic.qBernoulli_umbral`, `Padic.qBernoulli_unique`, `Papers.arxiv_1504_05499.qBernoulli_zero_padicComplex`, `Papers.arxiv_1504_05499.qBernoulli_umbral_padicComplex` | `QVolkenborn`, `IntegralSymmetry` |
| Carlitz $q$-Bernoulli polynomials, Equation (1.5) (line 115) | `Padic.qBernoulliPoly`, `Padic.qBernoulliPoly_eq_sum_qPow_mul`, `Papers.arxiv_1504_05499.qBernoulliPoly_eq_sum_padicComplex` | `QVolkenborn`, `IntegralSymmetry` |
| Integral representation, Equation (1.6) (line 122) | `PadicInt.qVolkenbornIntegral_qBracket_add_pow`, `Papers.arxiv_1504_05499.qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex`, `Papers.arxiv_1504_05499.qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex` (plus `Papers.arxiv_1504_05499.qBernoulliPoly_ne_qVolkenbornIntegral_bound_x` in `## Formalization Notes`) | `QVolkenborn`, `IntegralSymmetry` |
| Shift identities, Equation (1.7) (lines 128–132) & lines 138–141 | `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_add_one_pow_sub_padicComplex`, `Papers.arxiv_1504_05499.mul_qBernoulliPoly_one_sub_qBernoulli_padicComplex` | `IntegralSymmetry` |
| Equation (2.1) (lines 155–169) | `Papers.arxiv_1504_05499.tendsto_eq8_single_sum`, `Papers.arxiv_1504_05499.tendsto_eq8_double_block_sum` | `IntegralSymmetry` |
| Equation (2.2) (lines 173–190) | `Papers.arxiv_1504_05499.eq9_finite_sum_eq_fullTupleBox`, `Papers.arxiv_1504_05499.tendsto_eq9_permExpGenIntegral` | `IntegralSymmetry` |
| **Theorem 2.1** (lines 195–209) | `Papers.arxiv_1504_05499.permExpGenIntegral_symm`, `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_symm`, `Papers.arxiv_1504_05499.permExpGenIntegral_padicInt_symm`, `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_padicInt_symm`, `Papers.arxiv_1504_05499.permExpGenIntegral_padicComplexInt_symm` | `IntegralSymmetry` |
| Equation (2.3) (lines 212–217) | `Papers.arxiv_1504_05499.qBracket_linear_eq_qInt_mul_qBracket` (plus `Papers.arxiv_1504_05499.qBracket_linear_ne_sum_prefix_typo` in `## Formalization Notes`) | `BracketExpansion` |
| Equation (2.4) (lines 223–230) | `Papers.arxiv_1504_05499.qVolkenbornIntegral_exp_linear_eq_tsum`, `Papers.arxiv_1504_05499.permExpGenIntegral_rhs_eq_ultrametricEval` | `BracketExpansion` |
| Equation (2.5) (lines 235–240) | `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_linear_pow` | `BracketExpansion` |
| **Theorem 2.2** (lines 245–256) | `Papers.arxiv_1504_05499.permQBernoulliSum_symm`, `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_symm`, `Papers.arxiv_1504_05499.permQBernoulliSum_padicInt_symm`, `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_padicInt_symm`, `Papers.arxiv_1504_05499.permQBernoulliSum_padicComplexInt_symm` | `PolynomialSymmetry` |
| Equation (2.6) (lines 259–268) | `Papers.arxiv_1504_05499.qBracket_add_permShiftedArg_eq` | `BracketExpansion` |
| Equations (2.7)–(2.8) (lines 273–290) | `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_shifted_pow_eq_sum_integral`, `Papers.arxiv_1504_05499.qBernoulliPoly_permShiftedArg_eq_sum` | `BracketExpansion` |
| $T_{m, q}$ definition & derivation (lines 294–320) | `Papers.arxiv_1504_05499.symmetricQPowerSum`, `Papers.arxiv_1504_05499.permSymmetricQPowerSum`, `Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum` (plus `Papers.arxiv_1504_05499.permQBernoulliSum_ne_prod_bracket_typo` in `## Formalization Notes`) | `Defs`, `BracketExpansion` |
| **Theorem 2.3** (lines 323–332) | `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_symm`, `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_symm`, `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicInt_symm`, `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_padicInt_symm`, `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicComplexInt_symm` | `PolynomialSymmetry` |
