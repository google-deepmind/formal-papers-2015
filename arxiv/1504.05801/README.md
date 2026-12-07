# `arXiv:1504.05801v1` — Symmetric Identities for $q$-Euler Polynomials under $S_n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmitry V. Dolgy, Dae San Kim, and Taekyun Kim, *Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$ arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$* (`arXiv:1504.05801v1`), organized under `namespace Papers.arxiv_1504_05801` across seven Lean 4 modules.

All results are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero additional axioms. Nine source display discrepancies in `main.tex` are amended in the main theorems and paired with compiling $3$-adic counterexamples on $\mathbb{C}_3$ ($q = 4$) across [`Counterexamples.lean`](Papers/arxiv_1504_05801/Counterexamples.lean), [`IntegralCounterexamples.lean`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean), and [`PolynomialCounterexamples.lean`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean); see `## Formalization Notes` for full details.

---

## Formalization Notes

The notes below record the display and statement discrepancies observed during the Lean 4 formalization of Dmitry V. Dolgy, Dae San Kim, and Taekyun Kim, *Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$ arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$* (`main.tex`, `arXiv:1504.05801v1`).

Every item below cites the compiled `.tex` location in `arXiv:1504.05801v1`, explains the mathematical discrepancy, provides a compiling counterexample across [`Counterexamples.lean`](Papers/arxiv_1504_05801/Counterexamples.lean), [`IntegralCounterexamples.lean`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean), and [`PolynomialCounterexamples.lean`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean) on genuine $3$-adic carriers ($\mathbb{C}_3$, $q = 4$, odd weights) satisfying all standing assumptions of the paper, and points to the amended statement in the main formalization.

---

### 1. Statement and Display Discrepancies (with Compiling Counterexamples)

#### 1.1 Section 1, Equation (1.4) (`main.tex` line 122): omitted factor $q^l$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 122)**:
  $$q^n I_{-q}(f_n) + (-1)^{n-1} I_{-q}(f) = [2]_q \sum_{l=0}^{n-1} (-1)^{n-1-l} f(l), \qquad (n \in \mathbb{N}).$$
- **Note**: The right-hand sum omits the factor $q^l$ inside each summand. Repeatedly applying the $1$-step fermionic difference identity $q I_{-q}(f_1) + I_{-q}(f) = [2]_q f(0)$ yields $\sum_{l=0}^{n-1} (-1)^{n-1-l} q^l f(l)$.
- **Counterexample**: [`Papers.arxiv_1504_05801.eq4_omitted_pow_counterexample`](Papers/arxiv_1504_05801/Counterexamples.lean) ($p = 3$, $n = 2$, $q = 4 \in \mathbb{C}_3$, constant function $f \equiv 1$: the left-hand side evaluates to $15$, whereas the literal right-hand side evaluates to $0$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast`](Papers/arxiv_1504_05801/Basic.lean).

#### 1.2 Section 1, Equation (1.6) (`main.tex` line 136): bosonic measure $\mathrm{d}\mu_q$ instead of $\mathrm{d}\mu_{-q}$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 136)**:
  $$\mathcal{E}_{n,q}(x) = \sum_{l=0}^{n} \binom{n}{l} q^{lx} \int_{\mathbb{Z}_p} [y]_q^l\,\mathrm{d}\mu_q(y)\,[x]_q^{n-l}.$$
- **Note**: The intermediate integral writes the bosonic $q$-Volkenborn measure $\mathrm{d}\mu_q(y)$ in place of the fermionic measure $\mathrm{d}\mu_{-q}(y)$. When $l \ge 1$, $\int_{\mathbb{Z}_p} [y]_q^l\,\mathrm{d}\mu_q(y) = \beta_{l,q}$ (Carlitz $q$-Bernoulli number) differs from $\mathcal{E}_{l,q} = \int_{\mathbb{Z}_p} [y]_q^l\,\mathrm{d}\mu_{-q}(y)$.
- **Counterexample**: [`Papers.arxiv_1504_05801.eq6_volkenborn_measure_counterexample`](Papers/arxiv_1504_05801/Counterexamples.lean) ($p = 3$, $n = 1$, $x = 0$, $q = 4 \in \mathbb{C}_3$: $\mathcal{E}_{1,4}(0) = -4/17$, whereas the literal intermediate expression with $\mathrm{d}\mu_4(y)$ evaluates to $\beta_{1,4} = -1/5$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral`](Papers/arxiv_1504_05801/Basic.lean).

#### 1.3 Section 2, Equation (2.1) (`main.tex` line 171): bosonic denominator $[p^N]_{q^{w_1\cdots w_{n-1}}}$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 171)**:
  $$\lim_{N \to \infty} \frac{1}{\left[p^N\right]_{q^{w_1 \cdots w_{n-1}}}} \sum_{y=0}^{p^N - 1} e^{[\cdots]_q t} \left(-q^{w_1 \cdots w_{n-1}}\right)^y.$$
- **Note**: The normalizing factor omits the minus sign on the base $-q^{w_1 \cdots w_{n-1}}$ in the denominator $\left[p^N\right]_{-q^{w_1 \cdots w_{n-1}}}$. Because $|1 - q^{W}|_p < 1$ while $|1 + q^{W}|_p = 1$ for $p \ne 2$, dividing the alternating fermionic sum by $[p^N]_{q^W}$ rather than $[p^N]_{-q^W}$ introduces a factor of $p^N$ in norm and causes the sequence to diverge.
- **Counterexample**: [`Papers.arxiv_1504_05801.eq8_bosonic_norm_counterexample`](Papers/arxiv_1504_05801/Counterexamples.lean) ($p = 3$, $n = 2$, $w = (3, 5)$, $\sigma = 1$, $k = (0)$, $x = 0$, $t = 0$, $q = 4 \in \mathbb{C}_3$: the fermionic integral equals $1$, whereas the $N$-th partial sum with denominator $[3^N]_{4^3}$ has $3$-adic norm $3^N$ and does not converge).
- **Formalized statement**: [`Papers.arxiv_1504_05801.tendsto_eq8_single_sum`](Papers/arxiv_1504_05801/IntegralSymmetry.lean).

#### 1.4 Section 2, Equation (2.1) (`main.tex` lines 177–180): upper summation limit $n$ instead of $n - 1$

- **Source text (`arXiv:1504.05801v1`, `main.tex` lines 177–180)**:
  $$\left[\left(\prod_{j=1}^{n-1} w_j\right)(m + w_n y) + \left(\prod_{j=1}^n w_j\right) x + w_n \sum_{j=1}^n \left(\prod_{\substack{i=1 \\ i \ne j}}^n w_i\right) k_j\right]_q t.$$
- **Note**: The inner sum and leave-one-out product run up to $n$ rather than $n - 1$. Besides indexing $k_n$ outside $(k_1, \dots, k_{n-1})$, each product $\prod_{i=1, i \ne j}^n w_i$ for $1 \le j \le n - 1$ acquires an extra factor $w_n$ (matching line 173 where the upper limit is $n - 1$, and line 202 in Equation (2.2) where the upper limit is again $n - 1$).
- **Counterexample**: [`Papers.arxiv_1504_05801.eq8_upper_limit_counterexample`](Papers/arxiv_1504_05801/Counterexamples.lean) ($p = 3$, $n = 2$, $w = (3, 5)$, $\sigma = 1$, extended index tuple $k = (1, 0)$ restricting to $k_{\mathrm{init}} = (1)$, $x = 0$, $t = 3$, $q = 4 \in \mathbb{C}_3$: the literal double sum converges to a limit differing from the left-hand fermionic integral by $3$-adic norm $3^{-1}$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.tendsto_eq8_double_sum`](Papers/arxiv_1504_05801/IntegralSymmetry.lean).

#### 1.5 Section 2, Theorem 2.1 (`main.tex` line 221): bosonic measure $\mathrm{d}\mu_{q^{w_{\sigma(1)}\cdots w_{\sigma(n-1)}}}$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 221)**:
  $$\int_{\mathbb{Z}_p} e^{[\cdots]_q t}\,\mathrm{d}\mu_{q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}}(y).$$
- **Note**: The integral uses the bosonic $q$-Volkenborn measure $\mathrm{d}\mu_{q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}}(y)$ in place of the fermionic measure $\mathrm{d}\mu_{-q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}}(y)$ from Equations (2.1) and (2.2). Under the bosonic measure, the resulting generating expression fails to be $S_n$-invariant.
- **Counterexample**: [`Papers.arxiv_1504_05801.thm1_bosonic_measure_counterexample`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean) ($p = 3$, $n = 2$, $w = (1, 3)$, $x = 0$, $q = 4 \in \mathbb{C}_3$: expanding in $t$ shows that the $t^1$ coefficients of the literal bosonic-measure expression at $\sigma_1 = 1$ and $\sigma_2 = \mathrm{swap}\,0\,1$ equal $-1/25$ and $-121/4225$, respectively, so equality cannot hold for all small $t$).
- **Amended statements**: [`Papers.arxiv_1504_05801.permExpGenIntegral`](Papers/arxiv_1504_05801/IntegralSymmetry.lean) and [`Papers.arxiv_1504_05801.permExpGenIntegral_symm`](Papers/arxiv_1504_05801/IntegralSymmetry.lean).

#### 1.6 Section 2, Equation (2.3) (`main.tex` lines 227–232): extraneous factor $t$ and product index $\prod_{i\ne j}^{n-1} w_j$

- **Source text (`arXiv:1504.05801v1`, `main.tex` lines 227–232)**:
  $$\left[\left(\prod_{j=1}^{n-1} w_j\right) y + \left(\prod_{j=1}^n w_j\right) x + w_n \sum_{j=1}^{n-1} \left(\prod_{\substack{i=1 \\ i \ne j}}^{n-1} w_j\right) k_j\right]_q t = \left[\prod_{j=1}^{n-1} w_j\right]_q \left[y + w_n x + w_n \sum_{j=1}^{n-1} \frac{k_j}{w_j}\right]_{q^{w_1 \cdots w_{n-1}}}.$$
- **Note**: Two display discrepancies occur in the left-hand expression:
  1. It multiplies the left-hand $q$-bracket by an extraneous factor $t$ absent from the right-hand side (`lines 227–231`).
  2. Inside the inner sum it prints $\prod_{i=1, i \ne j}^{n-1} w_j$ rather than $\prod_{i=1, i \ne j}^{n-1} w_i$ (`lines 229–230`).
- **Counterexamples**:
  - [`Papers.arxiv_1504_05801.eq10_rhs_ne_lhs_counterexample`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean) tests the literal identity ($n = 3$, $w = (3, 5, 7)$, $k = (1, 0)$, $x = 0$, $y = 0$, $t = 3$, $q = 4 \in \mathbb{C}_3$: $3$-adic norms $3^{-2} \ne 1$).
  - [`Papers.arxiv_1504_05801.eq10_prod_index_counterexample`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean) isolates the $\prod_{i \ne j}^{n-1} w_j$ indexing discrepancy without $t$ ($n = 3$, $w = (3, 5, 7)$, $k = (1, 0)$, $x = 0$, $y = 0$, $q = 4 \in \mathbb{C}_3$: $3$-adic norms $3^{-1} \ne 1$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.qBracket_permLinearArg`](Papers/arxiv_1504_05801/BracketExpansion.lean).

#### 1.7 Section 2, Theorem 2.2 (`main.tex` line 266): upper summation limit $m - 1$ instead of $n - 1$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 266)**:
  $$\mathcal{E}_{m, q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}}\left(w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j=1}^{m-1} \frac{k_j}{w_{\sigma(j)}}\right).$$
- **Note**: The upper summation limit in the argument of the Carlitz $q$-Euler polynomial prints $m - 1$ (the polynomial degree index) instead of $n - 1$ (the number of prefix weights), breaking $S_n$-invariance whenever $m \ne n$.
- **Counterexample**: [`Papers.arxiv_1504_05801.thm2_upper_limit_counterexample`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean) ($p = 3$, $n = 3$, $m = 1$, $w = (3, 5, 7)$, $x = 1$, $q = 4 \in \mathbb{C}_3$: the literal Theorem 2.2 expression at $\sigma_1 = 1$ has $3$-adic norm $3^{-1}$, whereas at $\sigma_2 = \mathrm{swap}\,0\,2$ it has $3$-adic norm $1$).
- **Amended statements**: [`Papers.arxiv_1504_05801.permQEulerSum`](Papers/arxiv_1504_05801/BracketExpansion.lean) and [`Papers.arxiv_1504_05801.permQEulerSum_symm`](Papers/arxiv_1504_05801/PolynomialSymmetry.lean).

#### 1.8 Section 2, Equation (2.7) (`main.tex` line 285): inverted bosonic measure $\mathrm{d}\mu_{q^{-w_1\cdots w_{n-1}}}$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 285)**:
  $$\int_{\mathbb{Z}_p} \left[y + w_n x + w_n \sum_{j=0}^{n-1} \frac{k_j}{w_j}\right]_{q^{w_1 \cdots w_{n-1}}}^m \mathrm{d}\mu_{q^{-w_1 \cdots w_{n-1}}}(y).$$
- **Note**: The left-hand integral writes the inverted bosonic measure $\mathrm{d}\mu_{q^{-w_1 \cdots w_{n-1}}}(y)$ instead of the fermionic measure $\mathrm{d}\mu_{-q^{w_1 \cdots w_{n-1}}}(y)$ used on line 293 of the same display. (On the lower index $j = 0$, see Section 2 below.)
- **Counterexample**: [`Papers.arxiv_1504_05801.eq14_inv_measure_counterexample`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean) ($p = 3$, $n = 2$, $m = 1$, $w = (1, 3)$, $\sigma = 1$, $k = (0)$, $x = 0$, $q = 4 \in \mathbb{C}_3$: the literal left-hand bosonic $q$-Volkenborn integral with parameter $4^{-1}$ has $3$-adic norm $< 1$, whereas the right-hand side equals $\mathcal{E}_{1,4}(0) = -4/17$ of $3$-adic norm $1$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`](Papers/arxiv_1504_05801/BracketExpansion.lean).

#### 1.9 Section 2, Equation (2.8) (`main.tex` line 311): integrand exponent $n$ instead of $m$

- **Source text (`arXiv:1504.05801v1`, `main.tex` line 311)**:
  $$\int_{\mathbb{Z}_p} \left[y + w_n x + w_n \sum_{j=1}^{n-1} \frac{k_j}{w_j}\right]_{q^{w_1 \cdots w_{n-1}}}^n \mathrm{d}\mu_{-q^{w_1 \cdots w_{n-1}}}(y).$$
- **Note**: Inside the left-hand fermionic integral, the $q$-bracket is raised to exponent $n$ (the rank of $S_n$) rather than $m$ (the polynomial degree matching the prefactor $[W]_q^m$ and the right-hand sum over $0 \le l \le m$).
- **Counterexample**: [`Papers.arxiv_1504_05801.eq15_exponent_counterexample`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean) ($p = 3$, $n = 2$, $m = 0$, $w = (1, 3)$, $\sigma = 1$, $k = (0)$, $x = 0$, $q = 4 \in \mathbb{C}_3$: the literal left-hand side evaluates to $12/1105$, whereas the right-hand side evaluates to $1/5$).
- **Formalized statement**: [`Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`](Papers/arxiv_1504_05801/BracketExpansion.lean).

---

### 2. Notational and Indexing Formalization Notes

- **Lower summation index $j = 0$ in Equations (2.6) (`main.tex` line 272) and (2.7) (`main.tex` line 285)**: Both displays write $\sum_{j=0}^{n-1} \frac{k_j}{w_j}$ inside the shifted $q$-bracket on the left-hand side, while $w_1, \dots, w_n$ and $k_1, \dots, k_{n-1}$ are $1$-based (so $w_0$ and $k_0$ are undefined in the paper's notation, and the right-hand side of Equation (2.6) at lines 276–279 sums over $1 \le j \le n - 1$). The formalization indexes the prefix sum over `Fin (n - 1)` ($1 \le j \le n - 1$) in `Papers.arxiv_1504_05801.permShiftedArg`, `Papers.arxiv_1504_05801.qBracket_add_permShiftedArg`, and `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`.
- **Duplicate LaTeX label `eq:8` on Equations (1.8) and (2.1) (`main.tex` lines 149 and 170)**: Section 1, Equation (1.8) (`main.tex` lines 148–150, $q\mathcal{E}_{n,q}(1) + \mathcal{E}_{n,q} = [2]_q\delta_{0,n}$, which also prints a period typo `\mathcal{E}_{n.q}` at `line 148`) and Section 2, Equation (2.1) (`main.tex` lines 166–182, inner generating integral transformation) share the same LaTeX label key `eq:8`. Both equations are formalized cleanly: `Padic.mul_qEulerPoly_one_add_qEuler` in `PaperLib.NumberTheory.Padics.QEuler` covers Equation (1.8), while [`Papers.arxiv_1504_05801.tendsto_eq8_single_sum`](Papers/arxiv_1504_05801/IntegralSymmetry.lean) and [`Papers.arxiv_1504_05801.tendsto_eq8_double_sum`](Papers/arxiv_1504_05801/IntegralSymmetry.lean) cover Equation (2.1).
- **Multi-sum product shorthand (`main.tex` lines 187, 195, 214, 262, 307, 313, 326)**: The paper writes $\prod_{l=1}^{n-1} \sum_{k_l=0}^{w_l-1} F(k_1, \dots, k_{n-1})$ for the $(n-1)$-fold nested sum $\sum_{k_1=0}^{w_1-1}\cdots\sum_{k_{n-1}=0}^{w_{n-1}-1} F(k_1, \dots, k_{n-1})$, formalized over `Papers.arxiv_1504_05801.prefixBox`.
- **Explicit rank and $p$-adic convergence hypotheses**: Theorems 2.1–2.3 implicitly require $n \ge 1$ (`hn : 1 ≤ n`) so that $n - 1$ and $w_{\sigma(n)}$ are defined. Convergence of the $p$-adic exponential series and brackets over an arbitrary complete ultrametric extension $K / \mathbb{Q}_p$ requires $\lVert 1 - q \rVert < r_p$, $\lVert x \rVert \lVert 1 - q \rVert < r_p$ (automatic on $\lVert x \rVert \le 1$, e.g. $x \in \mathbb{Z}_p$), and $\max(1, \lVert x \rVert)\lVert t \rVert < r_p$ for generating functions; the $q = 1$ classical specialization (`Polynomial.euler`) is proved directly without analytic disc assumptions on $x$.

## Source & Attribution

- **Title**: *Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$ arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$*
- **Authors**: Dmitry V. Dolgy, Dae San Kim, Taekyun Kim
- **Copyright**: Copyright © 2015 Dmitry V. Dolgy, Dae San Kim, and Taekyun Kim (retained by the authors under the license)
- **Source**: [https://arxiv.org/abs/1504.05801](https://arxiv.org/abs/1504.05801) (`arXiv:1504.05801v1`, 2015-04-22; compiled LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Sections 5 and 6 of CC BY 3.0 ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)), this work is provided as-is without warranties of any kind.
- **Modifications & Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint (mathematical definitions, statements, and proofs translated and formalized in Lean 4, with source display discrepancies repaired and documented in `## Formalization Notes`).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Assumptions

- **Generality**: Whereas `main.tex` states the identities over $\mathbb{C}_p$, the formalization proves all theorems over any complete ultrametric field extension $K / \mathbb{Q}_p$ for any odd prime $p \ne 2$, with specializations to the closed unit ball ($\lVert x \rVert \le 1$), $\mathbb{Z}_p$, $\mathbb{C}_p$, and the classical Euler limit $q = 1$ (`Polynomial.euler`).
- **No $p \nmid w_i$ coprimality restriction**: Using the odd-modulus fermionic $q$-distribution law (`PadicInt.mul_fermionicQIntegral_distribution_odd` in `PaperLib.NumberTheory.Padics.QEuler`), Theorems 2.1–2.3 hold for *all* odd weights $w_1, \dots, w_n \in \mathbb{N}$ including multiples of $p$. This is witnessed explicitly on $\mathbb{C}_3$ with weights $w = (3, 5, 7)$ (`3 ∣ w 0`) and $q = 4$ in `Papers.arxiv_1504_05801.s3_joint_witness_padicComplex_three_four` and `Papers.arxiv_1504_05801.s3_classical_witness_padicComplex_three`.
- **Axioms and completeness**: Every compiled theorem, equation, and proof step in Sections 1–2 of `main.tex` is formalized. All repaired display statements have matching counterexamples on genuine $\mathbb{C}_3$ carriers across [`Counterexamples.lean`](Papers/arxiv_1504_05801/Counterexamples.lean), [`IntegralCounterexamples.lean`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean), and [`PolynomialCounterexamples.lean`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean).

---

## Architecture & Module Map

Reusable $p$-adic $q$-Euler theory lives in `PaperLib.NumberTheory.Padics.QEuler`; paper-specific combinatorics, symmetry proofs, and counterexamples live strictly in `Papers.arxiv_1504_05801` across `Papers/arxiv_1504_05801/`:

- `PaperLib.NumberTheory.Padics.QEuler`: odd-modulus fermionic $q$-distribution (`PadicInt.mul_fermionicQIntegral_distribution_odd`) with even-modulus sharpness counterexamples, termwise $C(\mathbb{Z}_p, E)$ `tsum` integration and exponential moment series (`PadicInt.fermionicQIntegral_exp_mul_eq_tsum`), Carlitz $q$-Euler numbers `Padic.qEuler` and polynomials `Padic.qEulerPoly`, umbral uniqueness (`Padic.qEuler_unique`), closed-form fermionic $q$-integral representations (`PadicInt.fermionicQIntegral_qBracket_add_pow`), and the $q$-Euler shift equation (`Padic.mul_qEulerPoly_one_add_qEuler`).
- [`Basic.lean`](Papers/arxiv_1504_05801/Basic.lean): Section 1 umbral and `[p^N]_{-q}` limit variants (`Papers.arxiv_1504_05801.qEuler_umbral_of_norm_lt`, `Papers.arxiv_1504_05801.tendsto_fermionicQSum_qInt`), repaired $n$-step fermionic shift and polynomial expansion (`Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast`, `Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral`), $S_n$ prefix/last index splitting, weight/hat products, `Papers.arxiv_1504_05801.prefixBox` / `Papers.arxiv_1504_05801.fullBox`, alternating $q$-power sum `Papers.arxiv_1504_05801.symmetricAltQPowerSum`, and linear/shifted $p$-adic arguments (`Papers.arxiv_1504_05801.permLinearArg`, `Papers.arxiv_1504_05801.permShiftedArg`) with norm bounds.
- [`IntegralSymmetry.lean`](Papers/arxiv_1504_05801/IntegralSymmetry.lean): continuous $q$-bracket maps `Papers.arxiv_1504_05801.permBracketMap`, exponential generating integrands `Papers.arxiv_1504_05801.permExpGenIntegrand`, repaired single-sum and double-sum limit formulas (`Papers.arxiv_1504_05801.tendsto_eq8_single_sum`, `Papers.arxiv_1504_05801.tendsto_eq8_double_sum`), `Papers.arxiv_1504_05801.fullBox` triple-sum limit (`Papers.arxiv_1504_05801.tendsto_eq9_permExpGenIntegral`), and Theorem 2.1 $S_n$-symmetry (`Papers.arxiv_1504_05801.permExpGenIntegral_symm` and specializations).
- [`BracketExpansion.lean`](Papers/arxiv_1504_05801/BracketExpansion.lean): repaired $q$-bracket scaling (`Papers.arxiv_1504_05801.qBracket_permLinearArg`), fermionic generating series expansion in $\mathcal{E}_{m, q^W}$ (`Papers.arxiv_1504_05801.permExpGenIntegral_eq_tsum`) and $p$-adic boundedness (`Papers.arxiv_1504_05801.isBoundedPadic_permQEulerSum`), repaired shifted binomial decomposition and moment identity (`Papers.arxiv_1504_05801.qBracket_add_permShiftedArg`, `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`), and the equivalence between `Papers.arxiv_1504_05801.permQEulerSum` and `Papers.arxiv_1504_05801.permPowerSumEulerSum` (`Papers.arxiv_1504_05801.permQEulerSum_eq_permPowerSumEulerSum`, `Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`).
- [`PolynomialSymmetry.lean`](Papers/arxiv_1504_05801/PolynomialSymmetry.lean): Theorem 2.2 (`Papers.arxiv_1504_05801.permQEulerSum_symm`) and Theorem 2.3 (`Papers.arxiv_1504_05801.permPowerSumEulerSum_symm`) over $K$, the closed unit ball, $\mathbb{Z}_p$, $\mathbb{C}_p$, and $q = 1$, plus non-degenerate $S_3$ witnesses on $\mathbb{C}_3$ (`Papers.arxiv_1504_05801.s3_joint_witness_padicComplex_three_four`, `Papers.arxiv_1504_05801.s3_classical_witness_padicComplex_three`).
- [`Counterexamples.lean`](Papers/arxiv_1504_05801/Counterexamples.lean): compiling $3$-adic counterexamples on $\mathbb{C}_3$ ($q = 4$) for the Section 1 (Equations (1.4) and (1.6)) and Section 2 (Equation (2.1)) discrepancies in `## Formalization Notes`.
- [`IntegralCounterexamples.lean`](Papers/arxiv_1504_05801/IntegralCounterexamples.lean): compiling $3$-adic counterexamples on $\mathbb{C}_3$ ($q = 4$) for the integral-measure and moment-exponent discrepancies (Theorem 2.1, Equations (2.7) and (2.8)) in `## Formalization Notes`.
- [`PolynomialCounterexamples.lean`](Papers/arxiv_1504_05801/PolynomialCounterexamples.lean): compiling $3$-adic counterexamples on $\mathbb{C}_3$ ($q = 4$) for the bracket-index and polynomial-symmetry discrepancies (Equation (2.3) and Theorem 2.2) in `## Formalization Notes`.

---

## Paper-to-Lean Correspondence

| Source statement (`main.tex` lines) | Lean declaration(s) | Module | Status |
|:--- |:--- |:--- |:--- |
| Equation (1.1) (98–100) | `Padic.qEuler`, `Padic.qEuler_zero`, `Padic.qEuler_umbral`, `Padic.qEuler_unique`, `Papers.arxiv_1504_05801.qEuler_umbral_of_norm_lt`, `Papers.arxiv_1504_05801.qEuler_umbral_of_unitBall` | `QEuler`, `Basic` | Generalizes ($K / \mathbb{Q}_p$, odd $p$) |
| Equation (1.2) (105–107) | `Padic.qEulerPoly`, `Padic.qEulerPoly_def` | `QEuler` | Generalizes ($K / \mathbb{Q}_p$) |
| Equation (1.3) (113–117) | `PadicInt.fermionicQIntegral`, `Papers.arxiv_1504_05801.inv_qInt_neg_pow_prime`, `Papers.arxiv_1504_05801.tendsto_fermionicQSum_qInt` | `FermionicQDistribution`, `Basic` | Generalizes ($K / \mathbb{Q}_p$, $\lVert q - 1 \rVert < 1$) |
| Equation (1.4) (122) | `Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast`; counterexample `Papers.arxiv_1504_05801.eq4_omitted_pow_counterexample` | `Basic`, `Counterexamples` | Repaired (see `## Formalization Notes` §1.1) |
| Equation (1.5) (129) | `PadicInt.fermionicQIntegral_qBracket_add_pow`, `PadicInt.fermionicQIntegral_qBracket_coe_add_pow` | `QEuler` | Generalizes ($K / \mathbb{Q}_p$, odd $p$) |
| Equation (1.6) (134–138) | `Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral`; counterexample `Papers.arxiv_1504_05801.eq6_volkenborn_measure_counterexample` | `Basic`, `Counterexamples` | Repaired (see `## Formalization Notes` §1.2) |
| Equation (1.7) (143) | `PadicInt.fermionicQIntegral_qBracket_add_one_pow_add` | `QEuler` | Generalizes ($K / \mathbb{Q}_p$, odd $p$) |
| Equation (1.8) (148–150) | `Padic.mul_qEulerPoly_one_add_qEuler` | `QEuler` | Generalizes ($K / \mathbb{Q}_p$, odd $p$) |
| Equation (2.1) (166–182) | `Papers.arxiv_1504_05801.tendsto_eq8_single_sum`, `Papers.arxiv_1504_05801.tendsto_eq8_double_sum`; counterexamples `Papers.arxiv_1504_05801.eq8_bosonic_norm_counterexample`, `Papers.arxiv_1504_05801.eq8_upper_limit_counterexample` | `IntegralSymmetry`, `Counterexamples` | Repaired (see `## Formalization Notes` §§1.3–1.4) |
| Equation (2.2) (186–204) | `Papers.arxiv_1504_05801.tendsto_eq9_permExpGenIntegral`, `Papers.arxiv_1504_05801.eq9_sum_eq_fullBox` | `IntegralSymmetry` | Generalizes ($K / \mathbb{Q}_p$, $n \ge 1$) |
| Theorem 2.1 (209–224) | `Papers.arxiv_1504_05801.permExpGenIntegral`, `Papers.arxiv_1504_05801.permExpGenIntegral_symm` (+ `unitBall`, `padicInt`, `padicComplex`); counterexample `Papers.arxiv_1504_05801.thm1_bosonic_measure_counterexample` | `IntegralSymmetry`, `IntegralCounterexamples` | Repaired (see `## Formalization Notes` §1.5) |
| Equation (2.3) (226–232) | `Papers.arxiv_1504_05801.qBracket_permLinearArg`, `Papers.arxiv_1504_05801.qBracket_permLinearArg_eq_qBracket`; counterexamples `Papers.arxiv_1504_05801.eq10_rhs_ne_lhs_counterexample`, `Papers.arxiv_1504_05801.eq10_prod_index_counterexample` | `BracketExpansion`, `PolynomialCounterexamples` | Repaired (see `## Formalization Notes` §1.6) |
| Equation (2.4) (236–243) | `Papers.arxiv_1504_05801.fermionicQIntegral_permExpGenIntegrand_eq_tsum`, `Papers.arxiv_1504_05801.permExpGenIntegral_eq_tsum` | `BracketExpansion` | Generalizes ($K / \mathbb{Q}_p$, $n \ge 1$) |
| Equation (2.5) (247–253) | `Papers.arxiv_1504_05801.fermionicQIntegral_permBracket_pow`, `Papers.arxiv_1504_05801.fermionicQIntegral_permShiftedBracket_pow` | `BracketExpansion` | Generalizes ($K / \mathbb{Q}_p$, $n \ge 1$) |
| Theorem 2.2 (258–269) | `Papers.arxiv_1504_05801.permQEulerSum`, `Papers.arxiv_1504_05801.permQEulerSum_symm` (+ `unitBall`, `padicInt`, `padicComplex`, `one_q`); counterexample `Papers.arxiv_1504_05801.thm2_upper_limit_counterexample` | `BracketExpansion`, `PolynomialSymmetry`, `PolynomialCounterexamples` | Repaired (see `## Formalization Notes` §1.7) |
| Equation (2.6) (271–280) | `Papers.arxiv_1504_05801.qBracket_add_permShiftedArg` | `BracketExpansion` | Faithful (with `j = 0` typo noted in `## Formalization Notes` §2) |
| Equation (2.7) (284–302) | `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`; counterexample `Papers.arxiv_1504_05801.eq14_inv_measure_counterexample` | `BracketExpansion`, `IntegralCounterexamples` | Repaired (see `## Formalization Notes` §1.8 & §2) |
| Equation (2.8) (306–322) | `Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`, `Papers.arxiv_1504_05801.permQEulerSum_eq_permPowerSumEulerSum`; counterexample `Papers.arxiv_1504_05801.eq15_exponent_counterexample` | `BracketExpansion`, `IntegralCounterexamples` | Repaired (see `## Formalization Notes` §1.9) |
| Equation (2.9) (324–333) | `Papers.arxiv_1504_05801.symmetricAltQPowerSum`, `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum`, `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum_eq`, `Papers.arxiv_1504_05801.symmetricAltQPowerSum_one_left` | `Basic` | Generalizes (arbitrary `CommRing`) |
| Theorem 2.3 (338–347) | `Papers.arxiv_1504_05801.permPowerSumEulerSum`, `Papers.arxiv_1504_05801.permPowerSumEulerSum_symm` (+ `unitBall`, `padicInt`, `padicComplex`, `one_q`) | `BracketExpansion`, `PolynomialSymmetry` | Generalizes ($K / \mathbb{Q}_p$, $n \ge 1$) |
| Intended-domain $S_3$ witnesses | `Papers.arxiv_1504_05801.s3_joint_witness_padicComplex_three_four`, `Papers.arxiv_1504_05801.s3_classical_witness_padicComplex_three` | `PolynomialSymmetry` | Concrete non-degenerate $\mathbb{C}_3$ witnesses |

---

## Verification

Build the package from the package root:

```bash
lake build
```
