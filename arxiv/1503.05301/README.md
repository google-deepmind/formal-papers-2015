# On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1503.05301v1` by Jerico B. Bacani and Julius Fergy T. Rabago.

## Source & Attribution

- **Title**: *On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions*
- **Authors / Creators**: Jerico B. Bacani and Julius Fergy T. Rabago
- **Source**: https://arxiv.org/abs/1503.05301 (`arXiv:1503.05301v1`, submitted March 18, 2015)
- **Retained Copyright Notice**: *"Copyright © 2014 Jerico B. Bacani and Julius Fergy T. Rabago. This is an open access article distributed under the Creative Commons Attribution License, which permits unrestricted use, distribution, and reproduction in any medium, provided the original work is properly cited."*
- **Source License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — canonical license URL: https://creativecommons.org/licenses/by/3.0/ — legal code: https://creativecommons.org/licenses/by/3.0/legalcode
- **Disclaimer of Warranties**: The source work and this adaptation are provided "as-is" without warranties or representations of any kind; see Sections 5–6 (Disclaimer of Warranties and Limitation on Liability) of CC BY 3.0.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1503_05301/` together with `README.md` are an AI-generated formalization adapted and modified from the source preprint `arXiv:1503.05301v1`.
- **Non-Endorsement Notice**: Neither the original authors nor any licensor endorses this adaptation or its use; nothing herein implies any endorsement.

## Mathematical Scope

This formalization covers Sections 1–3 of `arXiv:1503.05301v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero open-conjecture assumptions:

- **Sections 1 and 2.1 (Progressions and Order-One Recurrences)**: $k$-th order inhomogeneous and homogeneous linear recurrences (connected to Mathlib's `LinearRecurrence`), arithmetic and geometric progressions, arithmetic-geometric progressions $(a + kd)r^k$ (closed finite sum, convergence on $(-1, 1)$, and divergence outside $(-1, 1)$ whenever $(a, d) \ne (0, 0)$), geometric-arithmetic progressions $ar^k + kd$, and first-order affine recurrences.
- **Section 2.2 (Main Convolution Recurrence and Four Solution Approaches)**:
  - Unconditional commutative-ring reduction (`Papers.arxiv_1503_05301.isArithGeomConvRec_iff_orderTwo`) proving that a sequence $\{x_n\}$ satisfies Eq. (12),
    $$x_{n+1} = \sum_{k=0}^{n} (a + kd) r^k x_{n-k} \quad (n \ge 0),$$
    if and only if $x_1 = a x_0$, $x_2 = (a^2 + (a + d)r) x_0$, and $x_{n+1} = (a + 2r) x_n - (r^2 + (a - d)r) x_{n-1}$ for all $n \ge 2$ (Eq. (16)), together with the initial-index defect $x_2 - (P x_1 + Q x_0) = r^2 x_0$.
  - Complete formalizations of **Approach 1** (characteristic polynomial and exponential basis), **Approach 2** (reduction to a geometric/affine first-order recurrence), **Approach 3** (formal `PowerSeries` rational identity and analytic `HasSum` partial-fraction expansion), and **Approach 4** (inductive Binet verification), characterizing solutions across positive real discriminant $a^2 + 4dr > 0$, general fields, nonzero complex discriminant $(a : \mathbb{C})^2 + 4dr \ne 0$, and repeated roots $a^2 + 4dr = 0$.
- **Corollaries, Classical Sequence Realizations, and Asymptotic Ratios**:
  - Cîrnu's arithmetic-progression specialization ($r = 1$, under $a^2 + 4d > 0$, Corollary 2.5) and geometric-progression specialization ($d = 0$, $x_n = a x_0 (a + r)^{n-1}$ unconditionally over any commutative ring, Corollary 2.6).
  - Impossibility of realizing the Fibonacci sequence at $r = 1$, and exact realizations of Fibonacci (`Nat.fib`) and Jacobsthal numbers at $r = 1/2$ (Remark 2.3), Pell numbers and Behera–Panda balancing numbers (proved equivalent to the Diophantine balancing equation $\sum_{k=1}^{m-1} k = \sum_{j=1}^{r} (m + j)$ via $c^2 - 8m^2 = 1$) at $r = 1$ (Example 2.4), and even-indexed Fibonacci numbers $F_{2n}$ at $a = d = r = 1$ (Remark 2.7).
  - Dominant-root ratio convergence $\lim_{n \to \infty} x_{n+\rho}/x_n = \lambda_1^\rho$ (Remark 2.8) under sharp trace and non-vanishing hypotheses, instantiated on the Fibonacci, Pell, and balancing convolution sequences.
- **Section 3 (Open Problem Formulations)**: Section 3 of `arXiv:1503.05301v1` poses open questions on parity-alternating and $m$-periodic arithmetic-geometric convolution recurrences without stating any theorems; we formalize both recurrence families (`Papers.arxiv_1503_05301.IsParityAltArithGeomConvRec`, `Papers.arxiv_1503_05301.IsPeriodicArithGeomConvRec`), their recursive sequence constructors and uniqueness theorems, and their reductions to `Papers.arxiv_1503_05301.IsArithGeomConvRec` and $m = 2$.

Statement discrepancies identified during formalization of `arXiv:1503.05301v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record statement discrepancies noted while formalizing the compiled LaTeX source of Jerico B. Bacani and Julius Fergy T. Rabago, *"On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions"* (`arXiv:1503.05301v1`, `main.tex`). Each item cites the exact compiled number and location in `arXiv:1503.05301v1`, provides a compiling Lean 4 counterexample on genuine sequences satisfying the paper's assumptions, and identifies the corresponding amended Lean theorem.

---

### 1. Characteristic Discriminant in Theorem 2.1 (`main.tex` line 226)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 221–227)**: Theorem 2.1 states that $\{x_n\}$ satisfies Eq. (12) if and only if $x_n$ is given for $n \ge 1$ by the Binet formula Eq. (13) with $B = a^2 + (a + d)r$ and
  $$\lambda_{1,2} = \frac{1}{2}\left(a + 2r \pm \sqrt{a^2 - 4r(r - d - 1)}\right).$$
- **Note**: In the proof of Theorem 2.1 (`main.tex` lines 241–252), Eq. (12) reduces for $n \ge 2$ to Eq. (16), $x_{n+1} = P x_n + Q x_{n-1}$ with $P = a + 2r$ and $Q = -(r^2 + (a - d)r)$, whose characteristic polynomial $\lambda^2 - P\lambda - Q = 0$ has discriminant
  $$P^2 + 4Q = (a + 2r)^2 - 4(r^2 + (a - d)r) = a^2 + 4dr$$
  (`Papers.arxiv_1503_05301.arithGeomP_sq_add_four_mul_arithGeomQ`). The printed expression $a^2 - 4r(r - d - 1)$ agrees with $a^2 + 4dr$ when $r \in \{0, 1\}$ (such as Corollary 2.5), whereas for $r \notin \{0, 1\}$ its root product differs from $-Q$ by $r(r - 1)$.
- **Compiling counterexample**: `Papers.arxiv_1503_05301.printed_cirnu_discriminant_counterexample` (`Papers/arxiv_1503_05301/MainTheorem.lean`). For $(a, d, r, x_0) = (3, 0, 1/2, 1)$, both discriminants are strictly positive ($a^2 + 4dr = 9 > 0$ and $a^2 - 4r(r - d - 1) = 10 > 0$), the unique sequence satisfying Eq. (12) has $x_3 = 147/4$, and evaluating Eq. (13) at $n = 3$ with the printed roots $\frac{1}{2}(4 \pm \sqrt{10})$ yields $75/2 \ne 147/4$.
- **Amended statements**: `Papers.arxiv_1503_05301.isArithGeomConvRec_real_iff_binet`, `Papers.arxiv_1503_05301.isArithGeomConvRec_field_iff_binet`, and `Papers.arxiv_1503_05301.isArithGeomConvRec_complex_iff_binet` (`Papers/arxiv_1503_05301/MainTheorem.lean`), together with the unconditional commutative-ring reduction `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_orderTwo` (`Papers/arxiv_1503_05301/Progressions.lean`).

---

### 2. Distinct-Root Condition $a^2 + 4dr > 0$ in Theorem 2.1 and Corollary 2.5 (`main.tex` lines 221–227, 434–444)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 221–227 and 434–444)**: Theorem 2.1 and Corollary 2.5 ($r = 1$) state the real Binet equivalence Eq. (13) without restricting the sign of the discriminant $a^2 + 4dr$ (resp. $a^2 + 4d$).
- **Note**: Over $\mathbb{R}$, distinct real roots $\lambda_1 \ne \lambda_2$ (required for the denominator $\lambda_1 - \lambda_2$ and real radical $\sqrt{a^2 + 4dr}$) exist if and only if $a^2 + 4dr > 0$. When $a^2 + 4dr = 0$, the characteristic polynomial has a repeated root $\mu = (a + 2r)/2$ so $\lambda_1 - \lambda_2 = 0$ and solutions acquire a linear factor in $n$; when $a^2 + 4dr < 0$, the roots are non-real complex conjugates and the Binet formula holds over $\mathbb{C}$.
- **Compiling counterexample**: `Papers.arxiv_1503_05301.repeated_root_degeneracy_counterexample` (`Papers/arxiv_1503_05301/MainTheorem.lean`). For $(a, d, r, x_0) = (2, -1, 1, 1)$, we have $a^2 + 4dr = a^2 + 4d = 0$ and $\lambda_1 = \lambda_2 = 2$, while the sequence generated by Eq. (12) has $x_1 = 2$, $x_2 = 5$, $x_3 = 12$, and $x_n = (n + 3) 2^{n-2}$ for $n \ge 2$, which is not of the pure exponential form $c \cdot 2^{n-1}$.
- **Amended statements**: `Papers.arxiv_1503_05301.isArithGeomConvRec_real_iff_binet` and `Papers.arxiv_1503_05301.isArithProgConvRec_real_iff_binet` (under $a^2 + 4dr > 0$ and $a^2 + 4d > 0$), `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_repeated_root` (for $a^2 + 4dr = 0$), and `Papers.arxiv_1503_05301.isArithGeomConvRec_complex_iff_binet` (for $(a : \mathbb{C})^2 + 4dr \ne 0$, covering $a^2 + 4dr < 0$) in `Papers/arxiv_1503_05301/MainTheorem.lean`.

---

### 3. Intermediate Partial-Fraction Denominator Order in Approach 3 (`main.tex` line 309 vs. line 314)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 307–315)**: In the generating-function derivation, line 309 simplifies the partial-fraction decomposition of $X(t) = \frac{(P x_1 - x_2)t - x_1}{(1 - \lambda_2 t)(1 - \lambda_1 t)}$ to
  $$\frac{1}{\lambda_1 - \lambda_2}\left(\frac{x_2 - \lambda_1 x_1}{1 - \lambda_2 t} - \frac{x_2 - \lambda_2 x_1}{1 - \lambda_1 t}\right),$$
  before line 314 expands $X(t)$ as $\frac{1}{\lambda_1 - \lambda_2}\left[(x_2 - \lambda_2 x_1)\sum_{n=1}^\infty \lambda_1^{n-1} t^{n-1} - (x_2 - \lambda_1 x_1)\sum_{n=1}^\infty \lambda_2^{n-1} t^{n-1}\right]$.
- **Note**: In line 309 the numerators were negated and swapped simultaneously, resulting in the negative $-X(t)$; pairing $x_2 - \lambda_2 x_1$ with $(1 - \lambda_1 t)^{-1}$ and $x_2 - \lambda_1 x_1$ with $(1 - \lambda_2 t)^{-1}$ matches line 314 and equals $X(t)$.
- **Compiling counterexample**: `Papers.arxiv_1503_05301.genSeries_line309_vs_line314_swap` (`Papers/arxiv_1503_05301/GeneratingFunction.lean`), evaluated on the Jacobsthal specialization $(a, d, r, x_0, \lambda_1, \lambda_2, t) = (0, 9/2, 1/2, 4/9, 2, -1, 1/4)$, where $X(1/4) = 2/5$ agrees with line 314 while line 309 evaluates to $-2/5 \ne 2/5$.
- **Amended statements**: `Papers.arxiv_1503_05301.arithGeomGenSeries_eq_partial_fraction`, `Papers.arxiv_1503_05301.genSeries_rat_eq_partial_fraction`, and `Papers.arxiv_1503_05301.hasSum_arithGeomGenSeries_real` (`Papers/arxiv_1503_05301/GeneratingFunction.lean`).

---

### 4. Omitted $(1/2)^n$ Factor on the Final Term in Remark 2.3 (`main.tex` lines 379 and 389)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 377–394)**: Specializing Eq. (12) to $r = 1/2, a = 0$ with $d = 5/2, x_0 = 4/5$ (Fibonacci) and $d = 9/2, x_0 = 4/9$ (Jacobsthal), lines 379 and 389 display the expanded recurrences with final terms $+\cdots + \frac{5n}{2} x_0$ and $+\cdots + \frac{9n}{2} x_0$.
- **Note**: In Eq. (12), the $k = n$ coefficient is $(a + nd)r^n$, which for $a = 0, r = 1/2$ equals $\frac{5n}{2^{n+1}}$ (resp. $\frac{9n}{2^{n+1}}$), including the geometric factor $(1/2)^n$ (already reflected in the preceding displayed coefficients $5/4, 5/4, 15/16$ and $9/4, 9/4, 27/16$ for $k = 1, 2, 3$).
- **Compiling counterexamples**: `Papers.arxiv_1503_05301.printed_fib_last_term_counterexample` and `Papers.arxiv_1503_05301.printed_jacobsthal_last_term_counterexample` (`Papers/arxiv_1503_05301/Examples.lean`), showing at $n = 2$ that $x_3 = F_2 = J_2 = 1$, whereas replacing the $k = 2$ term by $\frac{5 \cdot 2}{2} x_0$ or $\frac{9 \cdot 2}{2} x_0$ produces $4 \ne 1$.
- **Amended statements**: `Papers.arxiv_1503_05301.IsArithGeomConvRec.fib_sum_eq`, `Papers.arxiv_1503_05301.isArithGeomConvRec_fib_iff`, `Papers.arxiv_1503_05301.IsArithGeomConvRec.jacobsthal_sum_eq`, and `Papers.arxiv_1503_05301.isArithGeomConvRec_jacobsthal_iff` (`Papers/arxiv_1503_05301/Examples.lean`).

---

### 5. Pell Recurrence Sign and Silver-Ratio Binet Formula in Example 2.4(1) (`main.tex` lines 402, 408–410)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 402–410)**: Example 2.4(1) writes $x_{n+1} = 2x_n - x_{n-1}$ in prose (immediately followed by $d - a - 1 = 1$, corresponding to $+x_{n-1}$) and states the Binet formula for Pell numbers ($r = 1, a = 0, d = 2, x_0 = 1/2$) as
  $$x_n = \frac{\sigma^{n-1} - (1 - \sigma)^{n-1}}{\sqrt{2}} =: P_{n-1}, \qquad \sigma = \frac{1 + \sqrt{2}}{2}.$$
- **Note**: For $(a, d, r, x_0) = (0, 2, 1, 1/2)$, the reduced second-order recurrence is $x_{n+1} = 2x_n + x_{n-1}$ (`Q = d - a - 1 = 1`) with characteristic roots $\lambda_{1,2} = 1 \pm \sqrt{2}$ (where $\sigma = 1 + \sqrt{2}$ is the silver ratio, $2 - \sigma = 1 - \sqrt{2}$ is its conjugate, and $\lambda_1 - \lambda_2 = 2\sqrt{2}$), yielding
  $$x_n = P_{n-1} = \frac{(1 + \sqrt{2})^{n-1} - (1 - \sqrt{2})^{n-1}}{2\sqrt{2}} \quad (n \ge 1).$$
- **Compiling counterexamples**: `Papers.arxiv_1503_05301.pell_printed_formula_and_sign_counterexample` (`Papers/arxiv_1503_05301/Examples.lean`) and `Papers.arxiv_1503_05301.printed_pell_formula_counterexample` (`Papers/arxiv_1503_05301/SpecialSequences.lean`). On the Pell convolution sequence $x$, $x_3 = P_2 = 2$ and $x_4 = P_3 = 5 = 2x_3 + x_2 \ne 2x_3 - x_2 = 3$, while $\frac{\sigma^2 - (1 - \sigma)^2}{\sqrt{2}}$ with $\sigma = (1 + \sqrt{2})/2$ evaluates at $n = 3$ to $1 \ne 2$.
- **Amended statements**: `Papers.arxiv_1503_05301.cast_pellNum_real` (`Papers/arxiv_1503_05301/SpecialSequences.lean`), `Papers.arxiv_1503_05301.isArithGeomConvRec_pell_iff`, and `Papers.arxiv_1503_05301.arithGeomConvSeq_pell_eq` (`Papers/arxiv_1503_05301/Examples.lean`).

---

### 6. Balancing-Number Exponent/Index Shift and Characteristic Equation Sign in Example 2.4(2) (`main.tex` lines 425–427)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 419–428)**: For balancing numbers $B_1 = 1, B_2 = 6, B_{n+1} = 6 B_n - B_{n-1}$ realized by Eq. (12) at $r = 1, a = d = 4, x_0 = 1/4$, lines 425–427 write
  $$x_n = \frac{\lambda_1^{n-1} - \lambda_2^{n-1}}{\lambda_1 - \lambda_2} =: B_{n-1},$$
  where $\lambda_{1,2} = 3 \pm 2\sqrt{2}$ are described as roots of $x^2 - 6x - 1 = 0$.
- **Note**: Because $a = 4 \ne 0$, the initial term at $n = 1$ is $x_1 = a x_0 = 1 = B_1$ and $x_2 = 24 \cdot (1/4) = 6 = B_2$ (unshifted), with $B - a\lambda_2 = 24 - 4\lambda_2 = 4\lambda_1$ and $B - a\lambda_1 = 4\lambda_2$, so Corollary 2.5 yields $x_n = \frac{\lambda_1^n - \lambda_2^n}{\lambda_1 - \lambda_2} = B_n$ for all $n \ge 1$. Moreover, $\lambda_{1,2} = 3 \pm 2\sqrt{2}$ satisfy $x^2 - 6x + 1 = 0$ (matching $P = 6, Q = -1$).
- **Compiling counterexamples**: `Papers.arxiv_1503_05301.balancing_printed_shift_counterexample` (`Papers/arxiv_1503_05301/Examples.lean`) and `Papers.arxiv_1503_05301.balancingRootPos_printed_quad_ne_zero` (`Papers/arxiv_1503_05301/SpecialSequences.lean`), showing at $n = 1, 2$ that $\frac{\lambda_1^{n-1} - \lambda_2^{n-1}}{\lambda_1 - \lambda_2}$ evaluates to $0 \ne 1 = x_1$ and $1 \ne 6 = x_2$, and that $(3 + 2\sqrt{2})^2 - 6(3 + 2\sqrt{2}) - 1 = -2 \ne 0$.
- **Amended statements**: `Papers.arxiv_1503_05301.balancingRootPos_quad`, `Papers.arxiv_1503_05301.cast_balancingNum_real` (`Papers/arxiv_1503_05301/SpecialSequences.lean`), `Papers.arxiv_1503_05301.isArithGeomConvRec_balancing_iff`, and `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_eq` (`Papers/arxiv_1503_05301/Examples.lean`).

---

### 7. Initial-Data Scaling at $x_0 = 2$ in Remark 2.7 (`main.tex` line 467)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 459–468)**: After observing that Eq. (21) ($x_{n+1} = \sum_{k=0}^n (k + 1)x_{n-k}$, i.e., $a = d = r = 1$) with $x_0 = 1$ has solution Eq. (22) giving $x_n = F_{2n}$ for $n \ge 1$, line 467 states that replacing $x_0$ by $2$ yields $x_n = F_{2n+1}$ for $n \ge 2$ as solutions to Eq. (21).
- **Note**: Because Eq. (21) is homogeneous linear in $x_0$, scaling $x_0$ from $1$ to $2$ multiplies every term $x_n$ ($n \ge 1$) by $2$, giving $x_n = 2 F_{2n}$ (which agrees with $F_{2n+1}$ at $n = 1$ since $2 F_2 = 2 = F_3$, whereas at $n = 2$ we have $x_2 = 2 F_4 = 6 \ne 5 = F_5$). Furthermore, no choice of initial value $x_0 \in \mathbb{R}$ in Eq. (21) yields $x_n = F_{2n+1}$ for all $n \ge 2$.
- **Compiling counterexamples**: `Papers.arxiv_1503_05301.even_fib_init_two_not_odd_fib` and `Papers.arxiv_1503_05301.not_exists_isArithGeomConvRec_odd_fib` (`Papers/arxiv_1503_05301/Examples.lean`).
- **Amended statements**: `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_two_iff` and `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_two_eq` (`Papers/arxiv_1503_05301/Examples.lean`).

---

### 8. Shift Index and Dominant-Root Hypotheses in Remark 2.8 (`main.tex` lines 471–475)

- **Compiled source statement (`arXiv:1503.05301v1`, `main.tex` lines 470–476)**: Remark 2.8 introduces the limit of $\{x_{n+\rho}/x_n\}$ as $n \to \infty$ for positive integer $\rho$, and displays on line 473:
  $$\lim_{n \to \infty} \frac{x_{n+\rho-1}}{x_n} = \lim_{n \to \infty} \frac{\lambda_1^{n+\rho-1}\left[(B - a\lambda_2) - (B - a\lambda_1)\left(\frac{\lambda_2}{\lambda_1}\right)^{n+\rho-1}\right]}{\lambda_1^{n-1}\left[(B - a\lambda_2) - (B - a\lambda_1)\left(\frac{\lambda_2}{\lambda_1}\right)^{n-1}\right]} = \lambda_1^\rho.$$
- **Note**:
  1. In Eq. (13), $x_m$ carries the power $\lambda_1^{m-1}$, so the middle fraction of line 473 represents $x_{n+\rho}/x_n$ (matching the prose on line 471) and converges to $\lambda_1^\rho$, whereas the left-hand expression $x_{n+\rho-1}/x_n$ converges to $\lambda_1^{\rho-1}$.
  2. Convergence of $x_{n+\rho}/x_n$ to $\lambda_1^\rho$ requires $x_0 \ne 0$, $a^2 + 4dr > 0$, positive trace $a + 2r > 0$ (ensuring $|\lambda_2| < \lambda_1$; when $a + 2r < 0$, $\lambda_2$ is the dominant root in modulus so the ratio converges to $\lambda_2^\rho$), and $B \ne a\lambda_2$ (ensuring the coefficient of $\lambda_1^{n-1}$ in Eq. (13) is nonzero).
- **Compiling counterexamples**:
  - `Papers.arxiv_1503_05301.ratio_pred_shift_counterexample` (`Papers/arxiv_1503_05301/Asymptotics.lean`): for $(a, d, r, x_0) = (1, 1, 1, 1)$ and $\rho = 1$, $x_{n+\rho-1}/x_n = x_n/x_n \to 1 = \lambda_1^0 \ne \frac{3 + \sqrt{5}}{2} = \lambda_1^1$.
  - `Papers.arxiv_1503_05301.ratio_limit_neg_trace_counterexample` (`Papers/arxiv_1503_05301/Asymptotics.lean`): for $(a, d, r, x_0) = (-4, 1, 1, 1)$ and $\rho = 1$, $a^2 + 4dr = 20 > 0$ and $a + 2r = -2 < 0$, so $x_{n+1}/x_n \to \lambda_2 = -1 - \sqrt{5} \ne -1 + \sqrt{5} = \lambda_1$.
  - `Papers.arxiv_1503_05301.ratio_limit_vanishing_coeff_counterexample` (`Papers/arxiv_1503_05301/Asymptotics.lean`): for $(a, d, r, x_0) = (-1, 0, 2, 1)$ and $\rho = 1$, $a^2 + 4dr = 1 > 0$ and $a + 2r = 3 > 0$ with $\lambda_1 = 2, \lambda_2 = 1$, yet $B = a(a + r) = -1 = a\lambda_2$, so $x_n = -1$ for all $n \ge 1$ and $x_{n+1}/x_n \to 1 \ne 2 = \lambda_1$.
- **Amended statements**: `Papers.arxiv_1503_05301.tendsto_shift_div_of_isArithGeomConvRec`, `Papers.arxiv_1503_05301.tendsto_pred_shift_div_of_isArithGeomConvRec`, and `Papers.arxiv_1503_05301.tendsto_shift_div_of_arithGeomP_neg` (`Papers/arxiv_1503_05301/Asymptotics.lean`).

---

### Minor Notational Remarks

- In the introductory display Eq. (4) (`main.tex` line 166), the first summand is printed as $a_0 x_{n+1}$ rather than $a_0 x_n$ (clarified immediately in lines 171, 172, and Eq. (12) on line 214).
- In Corollary 2.6 (`main.tex` lines 449–453), the geometric progression ratio is written $r$ in the recurrence on line 449 and $q$ in the closed form $x_n = a x_0 (a + q)^{n-1}$ on line 453 (carrying over Cîrnu's notation $q$ from line 172); `Papers.arxiv_1503_05301.isGeomProgConvRec_iff_geom` uses $r$ consistently.

## Section-to-Module Mapping

| Source section (`arXiv:1503.05301v1`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 1 & Section 2.1–2.2 (`main.tex` lines 128–258) | `Papers/arxiv_1503_05301/Progressions.lean` | $k$-th order linear recurrences, AP/GP/AGP/GAP sums & limits, affine order-one recurrences, `IsArithGeomConvRec`, and unconditional `CommRing` reduction to order two |
| Section 2 Remarks & Example (`main.tex` lines 376–430, 464–467) | `Papers/arxiv_1503_05301/SpecialSequences.lean` | Jacobsthal numbers, Pell numbers & silver ratio, Behera–Panda Diophantine balancing numbers & balancers, and $F_{2n}$ Binet identity |
| Section 2.2 & Corollaries (`main.tex` lines 221–288, 318–374, 434–455) | `Papers/arxiv_1503_05301/MainTheorem.lean` | Approaches 1, 2, and 4, Binet and repeated-root characterizations over $\mathbb{R}$, $\mathbb{C}$, and fields, and Cîrnu's $r = 1$ and $d = 0$ corollaries |
| Section 2.2 Approach 3 (`main.tex` lines 290–317) | `Papers/arxiv_1503_05301/GeneratingFunction.lean` | Formal `PowerSeries` rational identity, partial-fraction decomposition, and analytic `HasSum` generating function |
| Section 2 Remarks & Example (`main.tex` lines 376–430, 458–468) | `Papers/arxiv_1503_05301/Examples.lean` | Fibonacci $r = 1$ impossibility, Fibonacci/Jacobsthal ($r = 1/2$), Pell/balancing ($r = 1$), and $F_{2n}$ / $x_0 = 2$ scaling |
| Section 2 Convergence Remark & Section 3 (`main.tex` lines 470–498) | `Papers/arxiv_1503_05301/Asymptotics.lean` | Asymptotic ratio convergence $x_{n+\rho}/x_n \to \lambda_1^\rho$, sharpness counterexamples, concrete sequence instantiations, and periodic convolution recurrences |
