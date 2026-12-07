# Formalization of *Bivariate Generalized Baskakov Kantorovich Operators* (`arXiv:1505.06071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source of
Meenu Goyal and P. N. Agrawal, *"Bivariate Generalized Baskakov Kantorovich Operators"*
(`arXiv:1505.06071v1`, `main.tex`), together with the corresponding
counterexamples and amended statements proved in `Papers/arxiv_1505_06071/`.

### 1. Lemma 2(vi)–(vii) (`main.tex` lines 165–170): Third-Order Monomial Moments

- **Compiled source statement**:
  In Lemma 2(vi) (lines 165–167), the third-order monomial moment
  $K_{n_1,n_2}^a(e_{3,0}; x, y) = K_{n_1}^a(u^3; x)$ is printed as
  $$\frac{1}{(n_1+1)^3}\left(n_1^3 x^3 + \frac{3n_1^2 x^2}{2}(3+2x) + \frac{3n_1 x^2}{2}
    + \frac{n_1 x}{2}(4x^2+6x+5) + \frac{3ax^3 n_1^2}{1+x}
    + \frac{3an_1 x^2}{1+x}\left\{(3+x) + \frac{ax}{1+x}\right\}
    + \frac{ax}{1+x}\left\{\frac{7}{2} + \frac{7}{2}\frac{ax}{1+x}
      + \frac{a^2 x^2}{(1+x)^2}\right\} + \frac{1}{4}\right),$$
  and symmetrically for $K_{n_1,n_2}^a(e_{0,3}; x, y)$ in Lemma 2(vii) (lines 168–170).
- **Discrepancy and counterexample**:
  On each cell $[\frac{k}{n_1+1}, \frac{k+1}{n_1+1}]$,
  $$(n_1+1)\int_{\frac{k}{n_1+1}}^{\frac{k+1}{n_1+1}} u^3\,du
    = \frac{k^3 + \frac{3}{2}k^2 + k + \frac{1}{4}}{(n_1+1)^3}
    = \frac{k(k-1)(k-2) + \frac{9}{2}k(k-1) + \frac{7}{2}k + \frac{1}{4}}{(n_1+1)^3}.$$
  Substituting the factorial moments of $W_{n_1,k}^a(x)$
  ($\sum_{k=0}^\infty W_{n_1,k}^a(x) (k)_m = \sum_{r=0}^m \binom{m}{r} (n_1)_r x^r \mu^{m-r}$
  with $\mu = \frac{ax}{1+x}$) yields $\frac{7}{2}n_1 x = \frac{n_1 x}{2}\cdot 7$ (rather than
  $\frac{5}{2}n_1 x$) and $\frac{9}{2}\mu^2$ (rather than $\frac{7}{2}\mu^2$), while the
  intermediate term $\frac{3an_1 x^2}{1+x}\left\{(3+x) + \frac{ax}{1+x}\right\}$ is already exact.
  In particular, at $n_1 = n_2 = 1$, $a = 0$, $x = y = 1$, the geometric series
  $W_{1,k}^0(1) = 2^{-(k+1)}$ gives $K_{1,1}^0(e_{3,0}; 1, 1) = \frac{75}{32}$, whereas the
  printed formula in Lemma 2(vi) evaluates to $\frac{71}{32} \neq \frac{75}{32}$ (formalized in
  `counterexample_lemma2_vi_printed` and `counterexample_lemma2_vii_printed` in
  `Papers/arxiv_1505_06071/Moments.lean`).
- **Formalized statement**:
  `baskakovKantorovich2D_testMonomial_3_0` and `baskakovKantorovich2D_testMonomial_0_3` in
  `Papers/arxiv_1505_06071/Moments.lean` prove the exact identity
  $$K_{n_1,n_2}^a(e_{3,0}; x, y) = \frac{1}{(n_1+1)^3}\left(n_1^3 x^3
    + \frac{3n_1^2 x^2}{2}(3+2x) + \frac{3n_1 x^2}{2} + \frac{n_1 x}{2}(4x^2+6x+7)
    + \frac{3ax^3 n_1^2}{1+x} + \frac{3an_1 x^2}{1+x}\left\{(3+x) + \frac{ax}{1+x}\right\}
    + \frac{ax}{1+x}\left\{\frac{7}{2} + \frac{9}{2}\frac{ax}{1+x}
      + \frac{a^2 x^2}{(1+x)^2}\right\} + \frac{1}{4}\right)$$
  and its $y$-counterpart for $e_{0,3}$.

### 2. Theorem 5 (`main.tex` lines 488–496): Voronovskaja-Type Second-Derivative Coefficients

- **Compiled source statement**:
  In Theorem 5 (lines 491–494), the Voronovskaja limit for
  $f \in C_{\gamma_1,\gamma_2}^2(I)$ is printed as
  $$\lim_{n\to\infty} n\{K_{n,n}^a(f; x, y) - f(x, y)\}
    = \left(-x + \frac{ax}{1+x} + \frac{1}{2}\right) f_x(x,y)
    + \left(-y + \frac{ay}{1+y} + \frac{1}{2}\right) f_y(x,y)
    + \frac{x}{2}(x+2) f_{xx}(x,y) + \frac{y}{2}(y+2) f_{yy}(x,y).$$
- **Discrepancy and counterexample**:
  By Lemma 3(iii)–(iv) (lines 179–182),
  $$K_{n,n}^a((u-x)^2; x, y)
    = \frac{(n+1)x^2 + (n-1)x + O(1)}{(n+1)^2}
    = \frac{x(x+1)}{n} + O\left(\frac{1}{n^2}\right),$$
  so in the Taylor expansion (line 507),
  $\lim_{n\to\infty} \frac{n}{2} K_{n,n}^a((u-x)^2; x, y) = \frac{x}{2}(x+1)$ and
  $\lim_{n\to\infty} \frac{n}{2} K_{n,n}^a((v-y)^2; x, y) = \frac{y}{2}(y+1)$ (matching the factors
  $\frac{x}{2}(1+x)$ and $\frac{y}{2}(1+y)$ appearing in Theorem 7 on lines 605–606 and 613–614).
  For the quadratic function $f(u,v) = u^2 \in C_{2,0}^2(I)$ at $x = 1, y = 0, a = 0$, we have
  $f_x(1,0) = 2$, $f_{xx}(1,0) = 2$, $f_y(1,0) = f_{yy}(1,0) = 0$, and
  $$\lim_{n\to\infty} n\{K_{n,n}^0(f; 1, 0) - f(1, 0)\} = (-1 + \tfrac{1}{2})\cdot 2 + 1\cdot 2 = 1,$$
  whereas the printed formula with $\frac{x}{2}(x+2)$ gives
  $(-1 + \tfrac{1}{2})\cdot 2 + \tfrac{1}{2}(1)(3)\cdot 2 = 2 \neq 1$ (formalized in
  `counterexample_theorem5_printed` in `Papers/arxiv_1505_06071/TaylorRemainder.lean` and the
  literal limit disproof `not_tendsto_voronovskaja_printed` in
  `Papers/arxiv_1505_06071/Voronovskaja.lean`).
- **Formalized statement**:
  `tendsto_voronovskaja_baskakovKantorovich2D` in `Papers/arxiv_1505_06071/Voronovskaja.lean` proves
  $$\lim_{n\to\infty} n\{K_{n,n}^a(f; x, y) - f(x, y)\}
    = \left(-x + \frac{ax}{1+x} + \frac{1}{2}\right) f_x(x,y)
    + \left(-y + \frac{ay}{1+y} + \frac{1}{2}\right) f_y(x,y)
    + \frac{x}{2}(x+1) f_{xx}(x,y) + \frac{y}{2}(y+1) f_{yy}(x,y).$$

### 3. Minor Typographical Notes

- **Generating polynomial $P_k(n,a)$ (`main.tex` lines 58 and 111)**:
  Line 58 writes $P_k(n,a) = \sum_{i=0}^k \binom{n}{k} (n)_i a^{k-i}$ instead of Mihesan's
  $P_k(n,a) = \sum_{i=0}^k \binom{k}{i} (n)_i a^{k-i}$, and line 111 writes $p_{k_1}(n,a)p_{k_2}(n,a)$
  instead of $P_{k_1}(n_1,a)P_{k_2}(n_2,a)$ inside $W_{n_1,n_2,k_1,k_2}^a(x,y) = W_{n_1,k_1}^a(x)W_{n_2,k_2}^a(y)$.
- **Theorem 1 (`main.tex` line 270) and Theorem 3 (`main.tex` line 426)**:
  In the second inequality of Theorem 1 (line 270), substituting equation (4.1)
  (line 249) for $f \in C_B(I)$ produces $\|f\|_{C_B(I)}$ (printed on line 270 as $\|f\|_{C_B^2(I)}$);
  `Approximation.lean` provides both the general $C_B(I)$ bound with `supNormI f` and the $C_B^2(I)$
  specialization with `normCB2 f`. In Theorem 3 (line 426), the left-hand side is printed with
  subscript $K_{n,n}^a$ while the right-hand side and proof (lines 455, 474) use $K_{n_1,n_2}^a$;
  `Approximation.lean` proves both the general $(n_1, n_2)$ theorem and the diagonal $n_1 = n_2 = n$
  corollary.

## Source & Attribution

- **Title**: *Bivaraiate Generalized Baskakov Kantorovich Operators* (*Bivariate Generalized Baskakov Kantorovich Operators*)
- **Author(s)**: Meenu Goyal, P. N. Agrawal
- **Copyright**: Copyright © 2015 Meenu Goyal, P. N. Agrawal (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1505.06071 (`arXiv:1505.06071v1`); arXiv math.CA (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of **Meenu Goyal and P. N. Agrawal**,
*"Bivariate Generalized Baskakov Kantorovich Operators"* (`arXiv:1505.06071v1`, 2015), inside
`namespace Papers.arxiv_1505_06071`.

All definitions, auxiliary lemmas, remarks, and main theorems from the compiled TeX source are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Construction of the Operators (Sections 1–2)**:
   - Univariate and bivariate generalized Baskakov basis weights $W_{n,k}^a(x)$ and
     $W_{n_1,n_2,k_1,k_2}^a(x,y)$ generated by
     $P_k(n,a) = \sum_{i=0}^k \binom{k}{i} (n)_i a^{k-i}$.
   - Univariate and bivariate generalized Baskakov-Kantorovich operators $K_n^a(f; x)$
     (equation (1.1)) and $K_{n_1,n_2}^a(f; x, y)$ (equation (2.1)),
     together with tensor product factorization (`baskakovKantorovich2D_mul_split`, equation (2.2)).
   - Polynomial weights $\omega_\gamma(x) = (1 + x^\gamma)^{-1}$ and
     $\omega_{\gamma_1,\gamma_2}(x,y) = \omega_{\gamma_1}(x)\omega_{\gamma_2}(y)$ on
     $I = [0,\infty) \times [0,\infty)$, the weighted spaces $C_{\gamma_1,\gamma_2}(I)$ and
     $C_{\gamma_1,\gamma_2}^m(I)$ ($m = 1, 2, 3$), the weighted supremum norm
     $\|\cdot\|_{\gamma_1,\gamma_2}$ (equation (2.3)), and the weighted modulus of
     continuity $\omega(f, C_{\gamma_1,\gamma_2}; t, s)$ (equation (2.4)).
2. **Auxiliary Results (Section 3)**:
   - **Lemma 1**: closed-form central moments $u_{n,0}^a(x)$, $u_{n,1}^a(x)$,
     $u_{n,2}^a(x)$ (`centralMoment1D_zero`, `centralMoment1D_one`, `centralMoment1D_two`),
     rationality of $u_{n,r}^a(x)$ (`exists_polynomial_centralMoment1D`), and the asymptotic order
     $u_{n,r}^a(x) = O(n^{-\lfloor(r+1)/2\rfloor})$ (`centralMoment1D_abs_le_order`).
   - **Lemma 2**: exact values of $K_{n_1,n_2}^a(e_{i,j}; x,y)$ for the test
     monomials $e_{0,0}, e_{1,0}, e_{0,1}, e_{2,0}, e_{0,2}, e_{3,0}, e_{0,3}$ (with the corrected
     third-order moment coefficients in parts (vi)–(vii) and counterexamples
     `counterexample_lemma2_vi_printed`, `counterexample_lemma2_vii_printed` documented in
     `## Formalization Notes`).
   - **Lemma 3** and **Remark 1**: bivariate central moments of
     orders 1 and 2 and the upper bound
     $K_{n_1,n_2}^a((u-x)^2; x,y) \le \{\delta_{n_1}^a(x)\}^2 / (n_1+1)$.
   - **Lemma 4** and **Lemma 5** (equation (3.1)): polynomial weight
     moment bounds (`weight1D_mul_baskakovKantorovich1D_inv_weight1D_le`,
     `weight1D_mul_baskakovKantorovich1D_sq_div_weight1D_le`) and uniform operator norm
     boundedness on $C_{\gamma_1,\gamma_2}(I)$ (`weightedNorm_baskakovKantorovich2D_le`).
3. **Main Results (Section 4)**:
   - **Local approximation (Section 4.1)**: Peetre's $K$-functional $\mathcal{K}(f; \delta)$ on $C_B(I)$, the
     Butzer–Berens inequality (`peetreKFunctional_le_secondModulus2D`, equation (4.1)),
     and **Theorem 1**
     (`abs_baskakovKantorovich2D_sub_le_peetreKFunctional`,
     `abs_baskakovKantorovich2D_sub_le_secondModulus2D`,
     `abs_baskakovKantorovich2D_sub_le_secondModulus2D_of_isCB2`).
   - **Rate of convergence & Voronovskaja theorem (Section 4.2)**: **Theorem 2**
     (`weight2D_mul_abs_baskakovKantorovich2D_sub_le_of_isWeightedC1`), Steklov averaging
     estimates (equations (4.12)–(4.15)) and **Theorem 3**
     (`weight2D_mul_abs_baskakovKantorovich2D_sub_le_weightedModulus`,
     `weight2D_mul_abs_baskakovKantorovich2D_diag_sub_le_weightedModulus`), **Theorem 4**
     (`tendsto_baskakovKantorovich2D`, `tendsto_baskakovKantorovich2D_diag`),
     and **Theorem 5** (`tendsto_voronovskaja_baskakovKantorovich2D`, with the
     corrected second-order coefficient $\frac{x}{2}(x+1)f_{xx}(x,y) + \frac{y}{2}(y+1)f_{yy}(x,y)$
     and disproof `not_tendsto_voronovskaja_printed` documented in `## Formalization Notes`).
   - **Simultaneous approximation (Section 4.3)**: **Theorem 6** (equations (4.19)–(4.20))
     (`tendsto_deriv_baskakovKantorovich2D_fst`,
     `tendsto_deriv_baskakovKantorovich2D_snd`) on convergence of first-order partial derivatives
     on $\mathbb{R}_+^2$, and **Theorem 7**
     (`tendsto_voronovskaja_deriv_baskakovKantorovich2D_fst`,
     `tendsto_voronovskaja_deriv_baskakovKantorovich2D_snd`) on the Voronovskaja-type asymptotic
     expansion of first-order partial derivatives for $f \in C_{\gamma_1,\gamma_2}^3(I)$.

## Module Structure

- `Papers/arxiv_1505_06071/Defs.lean`: definitions of the operators, polynomial weights, function
  spaces, norms, moduli of continuity, Peetre's $K$-functional, and Steklov averages, plus equation
  (2.2).
- `Papers/arxiv_1505_06071/Moments.lean`: generating functions, factorial moments, Lemma 1(i),
  Lemma 2 (including counterexamples to printed parts (vi)–(vii)), Lemma 3, and Remark 1.
- `Papers/arxiv_1505_06071/MomentBounds.lean`: Lemma 1(ii)–(iii), Lemma 4,
  weighted Cauchy–Schwarz bounds, and Lemma 5 (equation (3.1)).
- `Papers/arxiv_1505_06071/Modulus.lean`: weighted modulus of continuity properties and Steklov
  average inequalities (equations (4.12)–(4.15)).
- `Papers/arxiv_1505_06071/PeetreKFunctional.lean`: vanishing of the weighted modulus of continuity
  and the Butzer–Berens inequality (equation (4.1)).
- `Papers/arxiv_1505_06071/TaylorRemainder.lean`: first-, second-, and third-order bivariate Taylor
  remainder bounds on $I = [0,\infty)^2$, logarithmic derivatives of basis weights, counterexample
  evaluation for printed Theorem 5, and non-vacuity witnesses (`isCB2_exp_neg_add`,
  `isWeightedC2_sq_fst`, `isWeightedC3_testMonomial_two_one`).
- `Papers/arxiv_1505_06071/Approximation.lean`: auxiliary operator estimates and Theorems 1–4.
- `Papers/arxiv_1505_06071/Voronovskaja.lean`: higher weighted moment bounds, Theorem 5,
  literal disproof `not_tendsto_voronovskaja_printed` of the printed Theorem 5
  limit, termwise differentiation of $K_{n_1,n_2}^a$, and coordinate-swap symmetry.
- `Papers/arxiv_1505_06071/Simultaneous.lean`: discrete Baskakov variance, weighted derivative
  tail estimates, coordinate-swap symmetry for $C_{\gamma_1,\gamma_2}^1(I)$ and
  $C_{\gamma_1,\gamma_2}^3(I)$, and Theorems 6–7 (equations (4.19)–(4.20) and `main.tex` lines 599–616).
