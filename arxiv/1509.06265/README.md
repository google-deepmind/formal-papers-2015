# Exact Real Arithmetic with Perturbation Analysis and Proof of Correctness (`arXiv:1509.06265v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact Real Arithmetic with Perturbation Analysis and Proof of Correctness*
- **Author(s)**: Sarmen Keshishzadeh, Jan Friso Groote
- **Copyright**: Copyright © 2015 Sarmen Keshishzadeh, Jan Friso Groote (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.06265 (`arXiv:1509.06265v1`, 2015-09-21); arXiv math.NA (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all mathematical definitions, appendix propositions and lemmas, algebraic and transcendental approximation theorems, perturbation condition-number evaluations, derived trigonometric identities, and algorithm branch-soundness properties in `arXiv:1509.06265v1`.

- **Axioms**: Every theorem and counterexample is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Namespace**: All declarations reside inside `namespace Papers.arxiv_1509_06265` across the nine modules under `Papers/arxiv_1509_06265/`.
- **Formalization Notes**: Four theorems in `arXiv:1509.06265v1` (Theorems 6.1, 6.2, 7.3, and 7.4) contain repairable discrepancies in their literal printed statements. For each discrepancy, this formalization proves both a concrete counterexample to the literal statement and the sharp repaired theorem; see [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1509_06265/Defs.lean` | Definition 1 (`Represents`, `RelApprox`), expression grammar `Expr` & `Expr.eval`, `addDiffPrecision`, unary/binary condition numbers, Newton-Raphson square root, Riemann sum (`ln`, `arctan`), and Taylor (`sin`, `cos`) operators |
| `Papers/arxiv_1509_06265/UsefulFacts.lean` | Appendix Propositions 1–8, perturbation condition-number evaluations, and Section 3 `arcsin`/`arccos` identities |
| `Papers/arxiv_1509_06265/Algebraic.lean` | Theorems 5.1–5.4 (unary negation, multiplication, inversion, same-sign and opposite-sign addition) and Appendix Lemma 1 |
| `Papers/arxiv_1509_06265/Sqrt.lean` | Rationalization perturbation analysis (`sqrt_sub_rationalize`, `unaryConditionNumber_sqrt_diff_lt`) and Theorem 5.5 (`thm_sqrt`, `thm_sqrt_binary`) |
| `Papers/arxiv_1509_06265/RiemannExp.lean` | Exact exponential Riemann bounds (Eqs. (28), (30), (31)), repaired Theorems 6.1 and 6.2, and three counterexamples (`counterexample_base_exp_odd_N`, `counterexample_extend_exp_pos`, `counterexample_extend_exp_neg`) |
| `Papers/arxiv_1509_06265/RiemannLogArctan.lean` | Exact Riemann bounds and error bounds for `ln` and `arctan`, plus Theorems 6.3 (parts i–ii) and 6.4 |
| `Papers/arxiv_1509_06265/TaylorBase.lean` | Taylor remainder bounds for `sin` and `cos`, and base-interval Theorems 7.1 and 7.2 |
| `Papers/arxiv_1509_06265/TaylorExtend.lean` | Repaired range-reduction Theorems 7.3 (parts i–iii) and 7.4 (parts i–iii), plus three counterexamples (`counterexample_extend_sin_missing_sign`, `counterexample_extend_sin_missing_abs`, `counterexample_extend_cos_missing_abs`) |
| `Papers/arxiv_1509_06265/Algorithms.lean` | Branch soundness and parameter existence for Algorithms 1–10, `π = 4 * arctan(1)` approximation (`alg_pi_approx`), Section 3 `arccot` identity, and joint-hypothesis non-vacuity witnesses |

## Source Correspondence

| Source Item (`arXiv:1509.06265v1`) | File & Lines | Lean Declaration(s) |
| --- | --- | --- |
| Definition 1 | `representation.tex:6-12` | `Represents`, `RelApprox` |
| Expression grammar (Eq. (1)) | `representation.tex:17-33` | `Expr`, `Expr.eval` |
| Derived trig identities (Section 3) | `representation.tex:36-42` | `arcsin_eq_arctan_div_sqrt`, `arccos_eq_arctan_sqrt_div`, `arccot_eq_arccos_div_sqrt` |
| Condition numbers (Section 4, Eqs. (2)–(4)) | `conditioning.tex:7-38` | `unaryConditionNumber`, `binaryConditionNumber`, `unaryConditionNumber_*`, `binaryConditionNumber_*` |
| Theorem 5.1 & Algorithm 1 | `algebraic_operations.tex:7-37` | `thm_unary_neg`, `alg_negation_correct` |
| Theorem 5.2 & Algorithm 2 | `algebraic_operations.tex:42-104` | `thm_mult`, `alg_mult_correct` |
| Theorem 5.3 & Algorithm 3 | `algebraic_operations.tex:117-168` | `thm_inverse`, `alg_inverse_correct` |
| Theorem 5.4 & Algorithm 4 | `algebraic_operations.tex:180-273` | `thm_add_same_sign`, `thm_add_diff_sign`, `alg_addition_branch_same_sign`, `alg_addition_branch_diff_sign` |
| Rationalization example | `algebraic_operations.tex:292-299` | `sqrt_sub_rationalize`, `unaryConditionNumber_sqrt_diff`, `unaryConditionNumber_sqrt_diff_lt` |
| Theorem 5.5 & Algorithm 5 | `algebraic_operations.tex:315-450` | `thm_sqrt`, `thm_sqrt_binary`, `exists_sqrt_input_precision`, `alg_square_root_correct` |
| Theorem 6.1 (repaired) | `transcendental_func_riemann.tex:108-116` | `thm_base_exp_pos`, `thm_base_exp_neg`, `counterexample_base_exp_odd_N` |
| Theorem 6.2 (repaired) & Algorithm 6 | `transcendental_func_riemann.tex:219-282` | `thm_extend_exp_pos`, `thm_extend_exp_neg`, `counterexample_extend_exp_pos`, `counterexample_extend_exp_neg`, `exists_exp_params`, `alg_exp_branch_*` |
| Theorem 6.3 & Algorithm 7 | `transcendental_func_riemann.tex:381-513` | `ln_riemann_bounds`, `ln_riemann_error`, `thm_ln_gt_one`, `thm_ln_lt_one`, `alg_log_branch_gt_one`, `alg_log_branch_lt_one` |
| Theorem 6.4 & Algorithm 8 | `transcendental_func_riemann.tex:617-730` | `arctan_riemann_bounds`, `arctan_riemann_error`, `thm_arctan`, `alg_arctan_correct`, `alg_pi_approx` |
| Theorem 7.1 | `transcendental_func_taylor.tex:35-140` | `abs_sin_sub_taylorSin_le`, `thm_base_sin`, `exists_sin_degree`, `alg_sin_branch_base` |
| Theorem 7.2 | `transcendental_func_taylor.tex:151-251` | `abs_cos_sub_taylorCos_le`, `thm_base_cos`, `exists_cos_degree`, `alg_cos_branch_base` |
| Theorem 7.3 (repaired) & Algorithm 9 | `transcendental_func_taylor.tex:271-416` | `thm_extend_sin_1`–`3`, `counterexample_extend_sin_missing_sign`, `counterexample_extend_sin_missing_abs`, `alg_sin_branch_extend_1`–`3` |
| Theorem 7.4 (repaired) & Algorithm 10 | `transcendental_func_taylor.tex:425-538` | `thm_extend_cos_1`–`3`, `counterexample_extend_cos_missing_abs`, `alg_cos_branch_extend_1`–`3` |
| Propositions 1–8 | `useful_facts.tex:2-154` | `prop_prec2_pos`, `prop_prec2_neg`, `prop_prec1_pos`, `prop_prec1_neg`, `prop_ln_bounds`, `prop_arctan_condition`, `prop_sin_sign_pos`, `prop_sin_sign_neg`, `prop_cos_sign`, `prop_sin_condition`, `prop_cos_condition` |
| Lemma 1 | `useful_facts.tex:157-168` | `relApprox_pow`, `lm_power` |

## Formalization Notes

This section records discrepancies found in the compiled LaTeX source of Sarmen Keshishzadeh and Jan Friso Groote, *Exact Real Arithmetic with Perturbation Analysis and Proof of Correctness*, `arXiv:1509.06265v1` (2015-09-21). All four discrepancies below are repairable; for each theorem-level discrepancy, this formalization proves both a concrete counterexample to the literal printed statement (under standard Lean axioms) and the sharp repaired theorem.

### 1. Theorem 6.1 (`transcendental_func_riemann.tex:108-116`)

- **Printed statement**: Requires only that $N \in \mathbb{N}$ satisfy $N > 2^{(p+11)/3}$ and claims that $e^x$ can be represented by $(m', n', p - 2\lceil\log_2(N/2)\rceil - 3)$ with $\frac{m'}{n'} = \bigl(\frac{N}{N - 2m/n}\bigr)^{N/2}$ (and similarly its reciprocal for $-1 < m/n < 0$).
- **Issue**: The statement omits the requirement that $N$ be even. When $N$ is odd, $\bigl(\frac{N}{N - 2m/n}\bigr)^{N/2}$ need not be rational, so no integers $m', n' \in \mathbb{Z}\setminus\{0\}$ can represent it.
- **Formalized counterexample**: `Papers.arxiv_1509_06265.counterexample_base_exp_odd_N` (`RiemannExp.lean`) proves that for $x = \frac{1}{2}$, $m = 1$, $n = 2$, $p = 30$, and odd $N = 13007$, every stated hypothesis holds (with output precision $1$), yet $\bigl(\frac{13007}{13006}\bigr)^{13007/2}$ is irrational because the $2$-adic valuation of its square is odd.
- **Sharp repair**: Requiring `Even N` yields a rational approximant and makes both branches hold: `Papers.arxiv_1509_06265.thm_base_exp_pos` and `Papers.arxiv_1509_06265.thm_base_exp_neg`. (Algorithm 6 at `transcendental_func_riemann.tex:255` likewise omits parity on $N$.)

### 2. Theorem 6.2 (`transcendental_func_riemann.tex:219-231`)

- **Printed statement**: For $|m/n| \ge 1$ and $|m / (2^k n)| < 1$, writes $\frac{m'}{n'} = \bigl(\frac{N}{N - 2m/n}\bigr)^{N \cdot 2^{k-1}}$ (part i, $m/n > 0$) and $\frac{m'}{n'} = \bigl(\frac{N}{N + 2m/n}\bigr)^{-N \cdot 2^{k-1}}$ (part ii, $m/n < 0$).
- **Issue**: Both denominators omit the scaling factor $2^k$ from the proof's range-reduced argument $x / 2^k \approx m / (2^k n)$ (`transcendental_func_riemann.tex:245`), so the printed formula approximates $e^{2^k x}$ rather than $e^x$. (Because $1 \le |m/n|$ and $|m / (2^k n)| < 1$ force $k \ge 1$, the exponent $N \cdot 2^{k-1}$ is already a positive integer for both even and odd $N$, so no parity hypothesis on $N$ is needed in Theorem 6.2.)
- **Formalized counterexamples**:
  - `Papers.arxiv_1509_06265.counterexample_extend_exp_pos` (`RiemannExp.lean`): for $x = 1$, $m = 1$, $n = 1$, $p = 36$, $k = 1$, even $N = 65536$, all hypotheses hold (with output precision $1$), yet $(65536/65534)^{65536} \ge e^2 > 2e$, contradicting relative error $< 1/2$.
  - `Papers.arxiv_1509_06265.counterexample_extend_exp_neg` (`RiemannExp.lean`): for $x = -1$, $m = -1$, $n = 1$, $p = 39$, $k = 1$, even $N = 131072$, all hypotheses hold (with output precision $1$), yet $(131072/131070)^{-131072} \le e^{-2} < \frac{2}{3} e^{-1}$, contradicting relative error $< 1/2$.
- **Sharp repair**: Replacing $N \mp 2m/n$ by $N \mp 2m/(2^k n)$ (for all $N > 2^{(p+11)/3}$, even or odd) makes both parts hold: `Papers.arxiv_1509_06265.thm_extend_exp_pos` and `Papers.arxiv_1509_06265.thm_extend_exp_neg`. (Algorithm 6 at `transcendental_func_riemann.tex:269, 273` repeats the same unscaled denominators.)

### 3. Theorem 7.3 (`transcendental_func_taylor.tex:271-308`)

- **Printed statement**: Uses $y = x + k\pi$ with $\frac{\overline{m}}{\overline{n}} = \frac{m}{n} + k\frac{m'}{n'} \in (0, m'/n')$ and asserts (in parts i–iii and proof line 313) that $\sin(x) = \sin(x + k\pi)$ without a $(-1)^k$ factor, writes $s_1 \ge \log_2\bigl(\frac{1 + \min(|m/n|,\, k m'/n') / \max(|m/n|,\, k m'/n')}{1 - \min(|m/n|,\, k m'/n') / \max(|m/n|,\, k m'/n')}\bigr)$ without absolute values around $k\frac{m'}{n'}$ (line 296), and omits the oddness hypothesis on $N_1, N_2, N_3, N_4$ needed by Theorems 7.1 and 7.2.
- **Issues**:
  1. Since $\sin(x) = (-1)^k \sin(x + k\pi)$, omitting $(-1)^k$ produces the wrong sign whenever $k$ is odd.
  2. When $k < 0$, $k\frac{m'}{n'} < 0$, so the literal $\min(|m/n|, k m'/n') / \max(|m/n|, k m'/n')$ is negative, making the printed $\log_2(\cdots)$ lower bound negative and allowing $s_1 = 0$ even when catastrophic cancellation occurs (including for even $k$).
  3. Theorems 7.1 and 7.2 require odd truncation indices $N_1, \dots, N_4$ (explicitly present in Algorithm 9).
- **Formalized counterexamples**:
  - `Papers.arxiv_1509_06265.counterexample_extend_sin_missing_sign` (`TaylorExtend.lean`): for $x = 7/2$, $m = 7$, $n = 2$, $p = 18$, $m'/n' = 3141593/1000000$, $k = -1$, minimal $s_1 = 5$, and minimal odd $N_1 = 3$, all hypotheses of Theorem 7.3 part i hold (including non-underflowing output precision $p - i_1 = 4$), yet $\sin(7/2) < 0 < \text{taylorSin}(0, 3, w)$, refuting representation at every precision $q \in \mathbb{N}$.
  - `Papers.arxiv_1509_06265.counterexample_extend_sin_missing_abs` (`TaylorExtend.lean`): for even $k = -2$, $m = 2 \cdot 3141593 \cdot 512 + 1000000$, $n = 512000000$, $x = m/n + 1/50000$, $p = 18$, $N_1 = 5$, the literal bound allows $s_1 = 0$, yet the claimed output precision $p - t_1 = 7$ fails.
- **Sharp repair**: Restoring the $(-1)^k$ factor in parts i–iii, using $|k\frac{m'}{n'}|$ inside `addDiffPrecision`, and requiring `Odd N₁`..`Odd N₄` makes all three parts hold: `Papers.arxiv_1509_06265.thm_extend_sin_1`, `Papers.arxiv_1509_06265.thm_extend_sin_2`, and `Papers.arxiv_1509_06265.thm_extend_sin_3`. (Algorithm 9 at `transcendental_func_taylor.tex:370, 376, 384, 405` inherits the missing $(-1)^k$ and missing absolute value.)

### 4. Theorem 7.4 (`transcendental_func_taylor.tex:425-461`)

- **Printed statement**: Writes $s_1 \ge \log_2\bigl(\frac{1 + \min(|m/n|,\, (2k+1)m'/(2n')) / \max(|m/n|,\, (2k+1)m'/(2n'))}{1 - \min(|m/n|,\, (2k+1)m'/(2n')) / \max(|m/n|,\, (2k+1)m'/(2n'))}\bigr)$ (line 450, proof line 470) without absolute values around $(2k+1)\frac{m'}{2n'}$, and omits the oddness hypothesis on $N_1, N_2, N_3, N_4$.
- **Issue**: Whenever $2k + 1 < 0$, $(2k+1)\frac{m'}{2n'} < 0$, making the literal $\log_2(\cdots)$ lower bound negative and allowing $s_1 = 0$ despite cancellation.
- **Formalized counterexample**: `Papers.arxiv_1509_06265.counterexample_extend_cos_missing_abs` (`TaylorExtend.lean`) proves that for $k = -1$, $m = 3141593 \cdot 1024 + 1000000$, $n = 2048000000$, $x = m/n + 1/200000$, $p = 18$, $N_1 = 5$, all literal hypotheses hold with $s_1 = 0$, yet the claimed output precision $p - t_1 = 7$ fails.
- **Sharp repair**: Taking `addDiffPrecision (m / n) ((2k + 1) * m' / (2n'))` (with absolute values on both arguments) and requiring `Odd N₁`..`Odd N₄` makes all three parts hold: `Papers.arxiv_1509_06265.thm_extend_cos_1`, `Papers.arxiv_1509_06265.thm_extend_cos_2`, and `Papers.arxiv_1509_06265.thm_extend_cos_3`. (Algorithm 10 at `transcendental_func_taylor.tex:480-481, 491, 511-512, 525` inherits the missing absolute value in $s_1$ and also contains minor pseudocode precision-index typos `+ 2` instead of `+ 3`, `p - s_1 - s_2` instead of `p_x - s_1 - s_2`, and missing `- 6` in the branch-iii guard relative to Theorems 7.2 and 7.4.)
