# On Generalized Multi Poly-Euler and Multi Poly-Bernoulli Polynomials (`arXiv:1512.05293v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to `main.tex` (`arXiv:1512.05293v1`). Every discrepancy has been repaired in the main formalization modules under standard Lean axioms, and compiling counterexamples on the paper's genuine carriers with valid parameters $a, b, c > 0$, $ab \ne 1$, and $r \ge 2$ are formalized in `Papers/arxiv_1512_05293/Errata.lean`.

### 1. Theorem 2.2 (Eq. (20), `main.tex:179–195`)

- **Source statement vs. proof**: The theorem statement (`main.tex:181`, Eq. (20)) is mathematically correct as written with evaluation point $-m \log c$: because $E_{n-l}^{(k_1,\dots,k_r)}(y; a, b)$ already carries $e^{ryt}$ in its generating function, setting $y = -m \log c$ produces $e^{-mrt \log c} = c^{-rmt}$. Only the proof (`main.tex:191`) contains a typo, misprinting the argument as $-mr \log c$.
- **Formalization & counterexample**: `multiPolyEulerVal_eq_sum_ascPochhammer` and `multiPolyEulerReal_eq_sum_ascPochhammer` (`Papers/arxiv_1512_05293/MultiPolyEuler.lean`) directly prove the true $-m \log c$ identity. `erratum_thm2_2_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) refutes the `-mr \log c` proof typo, showing that at $k = [1, 1]$ ($r = 2$), $n = 4$, $x = 1$, $a = e$, $b = 1$, $c = e$, the `-mr \log c` expression differs from $E_4^{[1,1]}(1; e, 1, e)$ by $24 \ne 0$.

### 2. Theorem 2.3 (Eq. (21), `main.tex:199–215`)

- **Note**: The theorem statement (`main.tex:201`, Eq. (21)) prints the rising factorial $(x)^{(m)}$ instead of the falling factorial $(x)_m$ derived in the proof (`main.tex:211`).
- **Formalization & counterexample**: `multiPolyEulerVal_eq_sum_descPochhammer` and `multiPolyEulerReal_eq_sum_descPochhammer` (`Papers/arxiv_1512_05293/MultiPolyEuler.lean`) prove the repaired identity with the falling factorial $(x)_m$. `erratum_thm2_3_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) shows that at $k = [1]$, $n = 3$, $x = 1$, $a = e$, $b = 1$, $c = e$, the literal rising-factorial expression differs from $E_3^{[1]}(1; e, 1, e)$ by $6 \ne 0$.

### 3. Theorem 2.5 (Eq. (23), `main.tex:234–249`)

- **Note**: In the generating-function factorization (`main.tex:240–243`), $\left(\frac{e^t - \lambda}{1 - \lambda}\right)^s$ expands in powers $e^{jt}$ ($0 \le j \le s$), whereas $E_n^{(k_1,\dots,k_r)}(y; a, b)$ carries $e^{ryt}$ in its exponent (Eq. (11)). Thus $e^{jt} = e^{r(j/r)t}$ corresponds to $E_{n-m}^{(k_1,\dots,k_r)}(j/r; a, b)$ rather than $E_{n-m}^{(k_1,\dots,k_r)}(j; a, b)$ (`main.tex:236`, Eq. (23)).
- **Formalization & counterexample**: `multiPolyEulerVal_eq_sum_frobeniusEuler` and `multiPolyEulerReal_eq_sum_frobeniusEuler` (`Papers/arxiv_1512_05293/MultiPolyEulerExpansions.lean`) prove the repaired identity with evaluation point $j/r$. `erratum_thm2_5_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) shows that at $k = [1, 1]$ ($r = 2$), $s = 1$, $\lambda = -1$, $n = 3$, $x = 0$, $a = e$, $b = 1$, $c = e$, evaluating at $j$ differs from $E_3^{[1,1]}(0; e, 1, e)$ by $3/4 \ne 0$.

### 4. Theorem 2.6 (`main.tex:262–338`)

- **Note**: The displayed coefficient formulas (`main.tex:265–274`) expand $(1 - (ab)^t)^{-1}$ and $(1 + (ab)^t)^{-1}$ as formal geometric series in $(ab)^{jt}$ and $(ab)^{-jt}$ respectively (omitting $(-1)^j$ on line 300, and misprinting the sign of $\frac{d}{dt}(1 - (ab)^{-t})$ on lines 283 and 324) and swap the $j$ and $\nu$ sums, producing inner series $\sum_{j=0}^\infty (\pm j\log(ab))^{n-\nu}$ that diverge whenever $n = \nu$ (where every term equals $1$). In the $k_r = 1$ case, line 326 also drops a factor $(ac^x)^t / (1 + (ab)^t)$ when canceling $(ab)^{-t}$.
- **Formalization & counterexample**: `multiPolyEulerSeries_deriv_recurrence` and `multiPolyEulerSeries_deriv_recurrence_concat_one` (`Papers/arxiv_1512_05293/MultiPolyEulerExpansions.lean`) formalize the cleared-denominator generating-series differential recurrences, and `multiPolyEulerVal_deriv_recurrence` and `multiPolyEulerVal_deriv_recurrence_concat_one` extract the exact finite binomial-convolution coefficient recurrences. `erratum_thm2_6_not_summable` (`Papers/arxiv_1512_05293/Errata.lean`) proves that for $a = e, b = 1$ ($a, b > 0, ab \ne 1$) and $n = \nu = 0$, neither $\sum_{j=0}^\infty (-j\log(ab))^{n-\nu}$ nor $\sum_{j=0}^\infty (j\log(ab))^{n-\nu}$ is `Summable`.

### 5. Theorem 3.2 (Eq. (28), `main.tex:365–407`)

- **Note**: The bivariate generating function (`main.tex:368`, Eq. (28)) writes $e^{(r-1)\left(\frac{(r-1)x\ln c + \ln a}{\ln a + \ln b}\right)t}$, containing an extraneous $(r - 1)$ factor inside $(r - 1)x \ln c$. In the proof (`main.tex:381–386`), applying Eq. (13) of order $r - 1$ to $E_n^{(-k_1,\dots,-k_{r-1})}(x; a, b, c)$ yields the argument $\frac{x\ln c + \ln a}{\ln a + \ln b}$, while the factor $(r - 1)$ outside arises from the exponent $(r - 1)yt$ of $E_n^{(-k_1,\dots,-k_{r-1})}(y; a, b, e)$ — so the overall $t$-coefficient is $(r - 1)\frac{x\ln c + \ln a}{\ln a + \ln b} + (r - 1)$ without squaring $(r - 1)$ on $x \ln c$.
- **Formalization & counterexample**: `symmMultiPolyEulerBivariateSeries_eq` and `symmMultiPolyEulerBivariateSeriesReal_eq` (`Papers/arxiv_1512_05293/Symmetrized.lean`) prove the repaired generating function. `erratum_thm3_2_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) shows that for $r = 3$ ($s = 2$), $x = 1$, $y = 0$, $a = e$, $b = 1$, $c = e$, specializing at $u = 0$ ($m = 0$) gives $t$-exponent $8$ instead of $6$ and differs at coefficient $n = 3$.

### 6. Theorem 3.3 (`main.tex:461–470`)

- **Note**: The explicit expansion (`main.tex:463–469`) inherits the extraneous $(r - 1)$ factor from Eq. (28) in $F_q^p$, drops factors $2$ and $e^{(r-1)t}$, uses a series expansion of $(1 + e^t)^{-(r-1)}$ around $e^t = 0$ (which produces a non-summable $q$-series around $t = 0$, where $1 + e^t = 2 + t + \dots$), and indexes the outer sum up to $j = \infty$ instead of truncating at $\min(n, m)$.
- **Formalization & counterexample**: `symmMultiPolyEulerVal_eq_explicit_stirling` and `symmMultiPolyEulerReal_eq_explicit_stirling` (`Papers/arxiv_1512_05293/SymmetrizedExplicit.lean`) formalize the exact finite Stirling-number and higher-order Frobenius–Euler ($H_q^{(s)}(s; -1)$) expansion around $t = 0$ over $0 \le k \le \min(n, m)$. `erratum_thm3_3_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) shows that for $r = 2$ ($s = 1$), $n = 1$, $m = 0$, $x = 0$, $y = 0$, $a = e$, $b = 1$, $c = e$, $\mathcal{D}_1^{(0)}(0, 0; e, 1, e) = 1$, whereas the $p = 0, j = 0$ series in the literal Theorem 3.3 formula is not `Summable`.

### 7. Theorem 4.2 (`main.tex:484–492`)

- **Note**: Equations 1 and 3 (`main.tex:486, 488`, with $-m \log c$ in Eq. 1) are mathematically correct as written. Equations 2 and 4 repeat the typographic discrepancies of Theorems 2.3 and 2.5: line 487 writes $(x)^{(m)}$ instead of $(x)_m$, and line 489 writes $B_{n-m}^{(k)}(j; a, b)$ instead of $B_{n-m}^{(k)}(j/r; a, b)$.
- **Formalization & counterexamples**: `multiPolyBernoulliVal_eq_sum_ascPochhammer`, `multiPolyBernoulliVal_eq_sum_descPochhammer`, `multiPolyBernoulliVal_eq_sum_higherOrderBernoulli`, and `multiPolyBernoulliVal_eq_sum_frobeniusEuler` (with real counterparts in `Papers/arxiv_1512_05293/MultiPolyBernoulli.lean`) prove all four identities. `erratum_thm4_2_eq2_counterexample` and `erratum_thm4_2_eq4_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) provide compiling counterexamples for the two misprinted equations (lines 487 and 489), while `erratum_thm4_2_eq1_counterexample` refutes the $-mr \log c$ variant analogous to the proof typo in Theorem 2.2.

### 8. Theorem 4.3 (Eq. (30), `main.tex:498–520`)

- **Note**: The theorem statement (`main.tex:500`, Eq. (30)) writes $(rx - j\ln a - (j + 1)\ln b)^n$ instead of $(rx\ln c - j\ln a - (j + r)\ln b)^n$: in Definition 4.1 (Eq. (29)), the denominator is $(b^t - a^{-t})^r = b^{rt}(1 - (ab)^{-t})^r$ (producing $(j + r)\ln b$ rather than $(j + 1)\ln b$) and the numerator factor is $c^{rxt} = e^{rxt\ln c}$ (producing $rx\ln c$ rather than $rx$).
- **Formalization & counterexample**: `multiPolyBernoulliVal_eq_sum_explicit` and `multiPolyBernoulliReal_eq_sum_explicit` (`Papers/arxiv_1512_05293/MultiPolyBernoulliIdentities.lean`) prove the repaired explicit finite sum over $r \le m_r \le n + r$. `erratum_thm4_3_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) shows that for $k = [1, 1]$ ($r = 2$), $n = 1$, $x = 1$, $a = 1$, $b = e$, $c = 1$, the literal series converges (`HasSum`) to $1$, whereas $B_1^{[1,1]}(1; 1, e, 1) = -1/2 \ne 1$.

### 9. Theorems 4.4 (Eq. (31), `main.tex:526–540`), 4.5 (Eq. (33), `main.tex:550–564`), & 4.6 (Eq. (34), `main.tex:567–585`)

- **Note**: Theorems 4.4 and 4.6 omit the order factor $r$ from $c^{rxt} = e^{rxt\ln c}$ in Definition 4.1 (Eq. (29)): line 529 (Eq. (31)) writes $(\ln c)^{n-i}$ instead of $(r\ln c)^{n-i}$, and line 571 (Eq. (34)) writes $(n + 1)(\ln c)$ instead of $(n + 1)(r\ln c)$ (matching Theorem 4.9 `main.tex:621`, which correctly includes $(r\ln c)^{n-i}$; when $c = e$, Corollary 4.7 Eq. (35) and Corollary 4.8 Eq. (36) correspondingly carry factors of $r$ and $r^{n-i}$ for order $r \ge 1$). Conversely, Theorem 4.5 (Eq. (33), line 553) places an extraneous factor of $r$ on $\ln b$ in $\frac{x\ln c - r\ln b}{\ln a + \ln b}$, whereas with $c^{rxt}$ from Definition 4.1 (Eq. (29)) and $e^{ryu}$ in Eq. (32), the true argument is $\frac{x\ln c - \ln b}{\ln a + \ln b}$ (and with $c^{xt}$ as written on line 558, the argument would be $\frac{(x/r)\ln c - \ln b}{\ln a + \ln b}$).
- **Formalization & counterexamples**: `multiPolyBernoulliVal_eq_sum_binomial`, `multiPolyBernoulliReal_eq_sum_binomial` (`Papers/arxiv_1512_05293/MultiPolyBernoulli.lean`), `multiPolyBernoulliVal_eq_rescale_shift`, `multiPolyBernoulliReal_eq_rescale_shift`, `derivative_multiPolyBernoulliPoly_succ`, and `derivative_multiPolyBernoulliPoly_real_succ` (`Papers/arxiv_1512_05293/MultiPolyBernoulliIdentities.lean`) prove all three amended identities. `erratum_thm4_4_counterexample`, `erratum_thm4_5_counterexample`, and `erratum_thm4_6_counterexample` (`Papers/arxiv_1512_05293/Errata.lean`) provide compiling counterexamples at $k = [1, 1]$ ($r = 2$).

## Source & Attribution

- **Title**: *On Generalized Multi Poly-Euler and Multi Poly-Bernoulli Polynomials*
- **Author(s)**: Roberto B. Corcino, Hassan Jolany, Cristina B. Corcino, Takao Komatsu
- **Copyright**: Copyright © 2015 Roberto B. Corcino, Hassan Jolany, Cristina B. Corcino, Takao Komatsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1512.05293v1 (`arXiv:1512.05293v1`); Fibonacci Quarterly. 55 (2017), no. 1, 41-53
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, and corollaries across Sections 1–5 of `main.tex` (`arXiv:1512.05293v1`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems:

- **Section 1 & preliminaries** (`Papers.arxiv_1512_05293.Basic`):
  - Multiple polylogarithm power series $\mathrm{Li}_{(k_1,\dots,k_r)}(X)$ (`multiPolylogTupleSeries`, Eq. (8)) and differential recurrences (`X_mul_derivative_multiPolylogTupleSeries_concat`, `one_sub_X_mul_derivative_multiPolylogTupleSeries_concat_one`, Eq. (24)).
  - Generalized multi poly-Euler generating series and polynomials $E_n^{(k_1,\dots,k_r)}(x; a, b, c)$ (`multiPolyEulerSeries`, `multiPolyEulerPoly`, `multiPolyEulerReal`, Eq. (11)), binomial expansion (Eq. (12)), rescaled translation (Eq. (13)), derivative relation, and addition formula.
  - Higher-order Frobenius–Euler generating series and polynomials $H_n^{(s)}(x; \lambda)$ (`frobeniusEulerSeries`, `frobeniusEulerVal`).
- **Section 2** (`Papers.arxiv_1512_05293.MultiPolyEuler` and `Papers.arxiv_1512_05293.MultiPolyEulerExpansions`):
  - Rising-factorial Stirling expansion (`Theorem 2.2`, Eq. (20)).
  - Falling-factorial Stirling expansion (`Theorem 2.3`, Eq. (21)).
  - Higher-order Bernoulli polynomial expansion (`Theorem 2.4`, Eq. (22)).
  - Higher-order Frobenius–Euler polynomial expansion (`Theorem 2.5`, Eq. (23)).
  - Single-index ($r = 1$, $c = e$) specializations (`Theorem 2.1`, Eqs. (16)–(19)).
  - Generating-series differential recurrences for $k_r \ne 1$ and $k_r = 1$ (`Theorem 2.6`).
- **Section 3** (`Papers.arxiv_1512_05293.BivariateSeries`, `Papers.arxiv_1512_05293.Symmetrized`, and `Papers.arxiv_1512_05293.SymmetrizedExplicit`):
  - Symmetrized multi poly-Euler polynomials $\mathcal{D}_n^{(m)}(x, y; a, b, c)$ (`Definition 3.1`, Eq. (27)).
  - Bivariate exponential generating function identity in $K\llbracket X_0, X_1 \rrbracket$ (`Theorem 3.2`, Eq. (28)).
  - Explicit finite Stirling-number and Frobenius–Euler expansion (`Theorem 3.3`).
- **Section 4** (`Papers.arxiv_1512_05293.MultiPolyBernoulli` and `Papers.arxiv_1512_05293.MultiPolyBernoulliIdentities`):
  - Generalized multi poly-Bernoulli generating series and polynomials $B_n^{(k_1,\dots,k_r)}(x; a, b, c)$ (`Definition 4.1`, Eq. (29)).
  - Rising-factorial, falling-factorial, higher-order Bernoulli, and higher-order Frobenius–Euler expansions (`Theorem 4.2`).
  - Explicit finite-sum expansion (`Theorem 4.3`, Eq. (30)).
  - Binomial expansion (`Theorem 4.4`, Eq. (31)), rescaled translation (`Theorem 4.5`, Eq. (33)), Appell derivative identities (`Theorem 4.6`, Eq. (34); `Corollary 4.7`, Eq. (35)), and addition formulas (`Corollary 4.8`, Eq. (36); `Theorem 4.9`).
- **Section 5** (`Papers.arxiv_1512_05293.HurwitzLerch`):
  - Hurwitz–Lerch multiple polylogarithm power series $\Phi_{(k_1,\dots,k_r)}(X, a)$ (`hurwitzLerchTupleSeries`, Eq. (38)), $(r, \beta)$-Stirling series (`rBetaStirlingSeries`, Eq. (42)), Hurwitz–Lerch type multi poly-Bernoulli polynomials and numbers (Eqs. (40)–(41)), explicit simplex-sum and $(r, \beta)$-Stirling expansions (`Theorem 5.1`, Eq. (43)), and number specialization (`Corollary 5.2`, Eq. (44), including $r = 1$).
- **Statement Discrepancies** (`Papers.arxiv_1512_05293.Errata` and `## Formalization Notes`):
  - Formalization notes and compiling counterexamples on genuine carriers for typographic discrepancies in the source preprint.

## File Inventory

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1512_05293/Basic.lean` | Section 1 definitions, differential recurrences (Eq. (24)), and Section 1 identities |
| `Papers/arxiv_1512_05293/MultiPolyEuler.lean` | Section 2, Theorems 2.2 and 2.3 (rising and falling Stirling–Pochhammer expansions) |
| `Papers/arxiv_1512_05293/MultiPolyEulerExpansions.lean` | Section 2, Theorems 2.1, 2.4, 2.5, and 2.6 |
| `Papers/arxiv_1512_05293/BivariateSeries.lean` | Bivariate exponential generating series in `MvPowerSeries (Fin 2) K` |
| `Papers/arxiv_1512_05293/Symmetrized.lean` | Section 3, Definition 3.1 and Theorem 3.2 (bivariate generating function) |
| `Papers/arxiv_1512_05293/SymmetrizedExplicit.lean` | Section 3, Theorem 3.3 (explicit finite Stirling-number expansion) |
| `Papers/arxiv_1512_05293/MultiPolyBernoulli.lean` | Section 4, Definition 4.1, Theorem 4.2, and Theorem 4.4 |
| `Papers/arxiv_1512_05293/MultiPolyBernoulliIdentities.lean` | Section 4, Theorems 4.3, 4.5, 4.6, 4.9 and Corollaries 4.7, 4.8 |
| `Papers/arxiv_1512_05293/HurwitzLerch.lean` | Section 5, Hurwitz–Lerch multiple polylogarithms, Theorem 5.1, and Corollary 5.2 |
| `Papers/arxiv_1512_05293/Errata.lean` | Compiling counterexamples for the typographic discrepancies in `## Formalization Notes` |
