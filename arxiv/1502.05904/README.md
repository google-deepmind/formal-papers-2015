# Zygmund's Type Inequality to the Polar Derivative of a Polynomial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in M. S. Pukhta, *"Zygmund's type inequality to the polar derivative of a polynomial"* (`arXiv:1502.05904v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing M. S. Pukhta, *"Zygmund's type inequality to the polar derivative of a polynomial"* (`arXiv:1502.05904`, `main.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_1502_05904`.

---

### 1. Section 2, Lemma 1 (`main.tex`, lines 150–157): Denominator $K^\mu$ vs. $K^\mu + 1$

- **Source statement (`arXiv:1502.05904`, lines 150–156)**: For $P(z) = a_n z^n + \sum_{j=\mu}^n a_{n-j} z^{n-j}$ ($1 \le \mu \le n$) of degree $n$ having all its zeros in $\lvert z\rvert \le K \le 1$, $\lvert\alpha\rvert \ge K$, and $\lvert z\rvert = 1$, Lemma 1 prints
  $$\lvert D_\alpha P(z)\rvert \ge n\left(\frac{\lvert\alpha\rvert - K^\mu}{K^\mu}\right)\lvert P(z)\rvert.$$
- **Note**: In the cited result of Singh, Shah, and Liman (*J. Inequal. Appl.* 2013:183) and in Eq. (2.1) (`main.tex`, line 173) where Lemma 1 is invoked, the denominator is $K^\mu + 1$ rather than $K^\mu$. With denominator $K^\mu$, the inequality fails on $P(z) = z + \tfrac{1}{2}$ ($n = 1$, $\mu = 1$, $K = \tfrac{1}{2}$, $\alpha = 2$, $z = 1$), where $\lvert D_2 P(1)\rvert = \tfrac{5}{2} < \tfrac{9}{2} = 1 \cdot \frac{2 - 1/2}{1/2}\cdot \tfrac{3}{2}$.
- **Lean counterexample**: `Papers.arxiv_1502_05904.counterexample_lemma1_literal_denom` (`LacunaryPolarDerivative.lean`).
- **Amended Lean theorem**: `Papers.arxiv_1502_05904.norm_eval_polarDeriv_ge_of_upperLacunary` (`LacunaryPolarDerivative.lean`).

---

### 2. Section 2, Lemma 2 (`main.tex`, lines 160–166): Unit-Circle Restriction and Upper-Lacunary Hypothesis

- **Source statement (`arXiv:1502.05904`, lines 160–165)**: Lemma 2 states that if $Q(z)$ has degree $n$ with all zeros in $\lvert z\rvert < K \le 1$, $\deg P \le \deg Q$, and $\lvert P(z)\rvert \le \lvert Q(z)\rvert$ for $\lvert z\rvert = K \le 1$, then for $\lvert\alpha\rvert \ge K$ and $\lvert\beta\rvert \le 1$,
  $$\left\lvert z D_\alpha P(z) + n\frac{\lvert\alpha\rvert - K^\mu}{K^\mu + 1}\beta P(z)\right\rvert \le \left\lvert z D_\alpha Q(z) + n\frac{\lvert\alpha\rvert - K^\mu}{K^\mu + 1}\beta Q(z)\right\rvert.$$
- **Note**: Two hypotheses used explicitly in the proof (`main.tex`, lines 171–200, which applies Lemma 1 to $Q(z) - \lambda P(z)$ on $\lvert z\rvert = 1$) are omitted from the printed statement of Lemma 2:
  1. **Evaluation on the unit circle $\lvert z\rvert = 1$**: Off the unit circle, the inequality fails already for $\mu = 1$ on $Q(z) = z^2$, $P(z) = \tfrac{1}{4}$, $n = 2$, $K = \tfrac{1}{2}$, $\alpha = \tfrac{1}{2}$, $\beta = 0$, $z = \tfrac{1}{4}$, where $\lvert z D_\alpha P(z)\rvert = \tfrac{1}{8} > \tfrac{1}{16} = \lvert z D_\alpha Q(z)\rvert$.
  2. **Upper-lacunarity of $P$ and $Q$ of order $(n, \mu)$**: For $\mu \ge 2$, even on $\lvert z\rvert = 1$, applying Lemma 1 to $Q - \lambda P$ requires $Q - \lambda P$ to have vanishing coefficients at degrees $n - 1, \dots, n - \mu + 1$. Without upper-lacunarity, the inequality fails on $\lvert z\rvert = 1$ for $n = 2$, $\mu = 2$, $K = \tfrac{3}{4}$, $Q(z) = (z + \tfrac{1}{2})^2$, $P(z) = (\tfrac{3}{4} + \tfrac{2}{3} z)^2$ (which satisfy $\lvert P(w)\rvert = \lvert Q(w)\rvert$ for every $\lvert w\rvert = \tfrac{3}{4}$), $\alpha = -2$, $\beta = 1$, and $z = 1$, where the left-hand side equals $\tfrac{51}{25} = \tfrac{3672}{1800}$ while the right-hand side equals $\tfrac{9}{25} = \tfrac{648}{1800}$.
- **Lean counterexamples**: `Papers.arxiv_1502_05904.counterexample_lemma2_off_unit_circle` and `Papers.arxiv_1502_05904.counterexample_lemma2_non_lacunary` (`LacunaryPolarDerivative.lean`).
- **Amended Lean theorem**: `Papers.arxiv_1502_05904.norm_add_polarDeriv_le_of_upperLacunary` (`LacunaryPolarDerivative.lean`).

---

### 3. Section 2, Lemma 3 (`main.tex`, lines 220–225): Phase Variable $e^{i\phi}$ and Factor $2\pi$

- **Source statement (`arXiv:1502.05904`, lines 220–225)**: For $P(z)$ of degree $n$ with $P(0) \ne 0$, $Q(z) = z^n \overline{P(1/\bar{z})}$, and $p \ge 0$, Lemma 3 prints
  $$\int_0^{2\pi}\int_0^{2\pi} \lvert Q'(e^{i\theta}) + e^{i\theta} P'(e^{i\theta})\rvert^p\,d\theta\,d\phi \le n^p \int_0^{2\pi} \lvert P(e^{i\theta})\rvert^p\,d\theta.$$
- **Note**: Inside the double integral the second term prints $e^{i\theta} P'(e^{i\theta})$ instead of $e^{i\phi} P'(e^{i\theta})$, and the right-hand side omits the outer integration factor $2\pi$ (both of which are written in their intended form when Lemma 3 is applied in Section 3, `main.tex`, lines 298 and 304). For $P(z) = z + 1$, $n = 1$, $p = 2$ (where $P(0) = 1 \ne 0$ and $Q(z) = 1 + z$), the right-hand side without $2\pi$ equals $4\pi$, whereas the printed double integral equals $8\pi^2$ and the double integral with $e^{i\phi} P'(e^{i\theta})$ also equals $8\pi^2$.
- **Lean counterexample**: `Papers.arxiv_1502_05904.counterexample_lemma3_literal` (`ZygmundIntegral.lean`).
- **Amended Lean theorems**: `Papers.arxiv_1502_05904.double_integral_conjReverse_deriv_add_le` and `Papers.arxiv_1502_05904.double_integral_conjReverse_deriv_add_rpow_le` (`ZygmundIntegral.lean`).

---

### 4. Section 1, Theorem C (`main.tex`, lines 113–121) and Theorem 1 (`main.tex`, lines 128–140): Exterior Zero-Free Radius $K \ge 1$, Pole Bound $\lvert\alpha\rvert \ge K^\mu$, and Norm-Ratio Numerator

- **Source statements (`arXiv:1502.05904`, lines 113–140)**:
  - Theorem C (lines 114–119) and Theorem 1 (lines 129–134) assume that $P(z)$ does not vanish in $\lvert z\rvert < K \le 1$ and $\lvert\alpha\rvert \ge K$, and conclude Eq. (1.9) and Eq. (1.10) with shift coefficient $\frac{\lvert\alpha\rvert - K^\mu}{K^\mu + 1}$ ($\mu = 1$ in Theorem C).
  - Eq. (1.11) (lines 137–139) writes the normalized $L^p$ reformulation with $\lvert\alpha - K^\mu\rvert$ in the numerator on the left-hand side (and line 318 prints $\lVert 1 + P(e^{i\phi})\rVert_p$ in the denominator in place of $\lVert 1 + e^{i\phi}\rVert_p$).
- **Discrepancies**:
  1. **Zero-free disk radius $K \ge 1$ vs. $K \le 1$**: In the cited theorem of Irshad, Liman, and Shah (*Thai J. Math.*, 2014), the polynomial has no zeros in $\lvert z\rvert < K$ with $K \ge 1$ (so its reciprocal $Q(z) = z^n \overline{P(1/\bar{z})}$ has all zeros in $\lvert z\rvert \le 1/K \le 1$). Allowing $0 < K < 1$ makes both Theorem C and Theorem 1 false: for $n = 1$, $\mu = 1$, $K = \tfrac{1}{2}$, $P(z) = z - \tfrac{1}{2}$ (whose sole zero is at $z = \tfrac{1}{2}$, so $P(z) \ne 0$ on $\lvert z\rvert < \tfrac{1}{2}$), $\alpha = -2$, $\beta = 0$, and $p = 2$, the left-hand side of Eq. (1.9)/(1.10) equals $\frac{5}{2}\sqrt{2\pi}$ while the right-hand side equals $3 \cdot \frac{1}{\sqrt{2}} \cdot \frac{\sqrt{5}}{2}\sqrt{2\pi} = \frac{3\sqrt{10}}{4}\sqrt{2\pi} < \frac{5}{2}\sqrt{2\pi}$ (since $\frac{90}{16} < \frac{100}{16}$).
  2. **Pole modulus condition $\lvert\alpha\rvert \ge K^\mu$ for $\mu \ge 2$**: When $K > 1$ and $\mu \ge 2$, assuming only $\lvert\alpha\rvert \ge K$ permits $\lvert\alpha\rvert - K^\mu < 0$, which reduces the right-hand side factor $1 + \lvert\alpha\rvert + 2\frac{\lvert\alpha\rvert - K^\mu}{K^\mu + 1}\lvert\beta\rvert$ below the true $L^p$ norm. Specifically, for $n = 3$, $\mu = 3$, $K = 2$, $P(z) = z^3 - 8$ (both upper- and lower-lacunary of order $(3, 3)$, with all zeros on $\lvert z\rvert = 2$), $\alpha = 2$, $\beta = 1$, and $p = 2$, the left-hand side of Eq. (1.10) equals $\sqrt{848}\,\sqrt{2\pi}$ whereas the right-hand side equals $5 \cdot \frac{1}{\sqrt{2}} \cdot \sqrt{65}\,\sqrt{2\pi} = \sqrt{812.5}\,\sqrt{2\pi} < \sqrt{848}\,\sqrt{2\pi}$. Requiring $\lvert\alpha\rvert \ge K^\mu$ (which coincides with $\lvert\alpha\rvert \ge K$ when $\mu = 1$ or $K = 1$) ensures $0 \le \frac{\lvert\alpha\rvert - K^\mu}{K^\mu + 1} \le \frac{\lvert\alpha\rvert - 1}{2}$.
  3. **Numerator $\lvert\alpha - K^\mu\rvert$ vs. $\lvert\alpha\rvert - K^\mu$ in Eq. (1.11)**: Even at $K = 1$ and $\mu = 1$, replacing $\lvert\alpha\rvert - K^\mu$ by $\lvert\alpha - K^\mu\rvert$ on the left-hand side of Eq. (1.11) fails for $P(z) = z - 1$, $n = 1$, $\alpha = -1$, $\beta = -1$, $p = 2$, where the printed left-hand side equals $\sqrt{10}$ while the right-hand side equals $2$.
- **Lean counterexamples**:
  - `Papers.arxiv_1502_05904.counterexample_theorem1_literal_K_lt_one` (`MainTheorem.lean`)
  - `Papers.arxiv_1502_05904.counterexample_theorem1_alpha_lt_pow` (`MainTheorem.lean`)
  - `Papers.arxiv_1502_05904.counterexample_eq111_literal_sub_norm` (`MainTheorem.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1502_05904.irshad_liman_shah_polarDeriv_lp_le` (`MainTheorem.lean`)
  - `Papers.arxiv_1502_05904.polarDeriv_zygmund_lacunary_integral_le` and `Papers.arxiv_1502_05904.polarDeriv_zygmund_upperLacunary_integral_le` (`MainTheorem.lean`)
  - `Papers.arxiv_1502_05904.polarDeriv_zygmund_lacunary_norm_ratio_le` and `Papers.arxiv_1502_05904.polarDeriv_zygmund_upperLacunary_norm_ratio_le` (`MainTheorem.lean`)

## Source & Attribution

- **Title**: *Zygmund's type inequality to the polar derivative of a polynomial*
- **Author(s)**: M. S. Pukhta
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1502.05904 (`arXiv:1502.05904v1`); arXiv math.CV (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, remark specialization, and background inequality in `arXiv:1502.05904` is formalized under standard Lean axioms on complex polynomials `ℂ[X]`, using `Polynomial.polarDeriv`, `Polynomial.conjReverse`, `Polynomial.mahlerMeasure`, `Polynomial.circleSupNorm`, `Polynomial.circleLpNorm`, and Lebesgue interval integrals over `[0, 2π]`. No external `megatheorem` axioms or unproven conjecture hypotheses are used.

For a complex polynomial $P \in \mathbb{C}[X]$ of degree $n$ and $\alpha \in \mathbb{C}$, the polar derivative of $P$ with respect to $\alpha$ is

$$D_\alpha P(z) = n P(z) + (\alpha - z) P'(z).$$

Let $C_p = \bigl(\frac{1}{2\pi}\int_0^{2\pi} \lvert 1 + e^{i\theta}\rvert^p\,d\theta\bigr)^{-1/p}$ denote De Bruijn's constant (`deBruijnConst`). The formalization covers:

1. **Classical supremum and $L^p$ polynomial inequalities (Section 1)**:
   - Bernstein's unit-circle inequality $\max_{\lvert z\rvert = 1} \lvert P'(z)\rvert \le n \max_{\lvert z\rvert = 1} \lvert P(z)\rvert$ and the exact characterization that equality holds for $\deg P = n$ if and only if all complex zeros of $P$ lie at the origin (`bernstein_circleSupNorm_derivative_le`, `bernstein_circleSupNorm_derivative_eq_iff_roots_zero`).
   - Zygmund's $L^p$ derivative inequality ($p \ge 1$), equality on monomials $\alpha z^n$, and the $p \to \infty$ limit recovering Bernstein's supremum bound (`zygmund_circleLpNorm_derivative_le`, `zygmund_circleLpNorm_derivative_monomial_eq`, `tendsto_circleLpNorm_atTop`, `bernstein_circleSupNorm_of_zygmund`).
   - Polar-derivative limit $\lim_{\alpha \to \infty} D_\alpha P(z)/\alpha = P'(z)$ (`tendsto_polarDeriv_div_atTop`) and the Aziz–Shah supremum bound (`aziz_shah_norm_polarDeriv_le`, generalized to $\lvert \alpha\rvert \ge 1$).
   - Aziz–Rather's unrestricted $L^p$ polar-derivative bound (`aziz_rather_polarDeriv_lp_le`, generalized to all $\alpha \in \mathbb{C}$), De Bruijn's disk-free $L^p$ derivative bound (`de_bruijn_derivative_lp_le`), and Aziz–Rather's disk-free $L^p$ polar-derivative bound (`aziz_rather_polarDeriv_diskFree_lp_le`; note that Eq. (1.8) in `arXiv:1502.05904` prints $D_\alpha P$ on the right-hand side as a typographical slip for $P$, whereas Remark 1 and the cited theorem of Aziz and Rather bound $\lVert D_\alpha P\rVert_p$ in terms of $\lVert P\rVert_p$).
2. **Lacunary pointwise bounds, Arestov's $p \ge 0$ inequality, and double-integral quadrature (Section 2)**:
   - Upper- and lower-lacunary polynomial predicates `IsUpperLacunary` and `IsLowerLacunary`, conjugate-reciprocal duality, the Singh–Shah–Liman polar-derivative lower bound (`norm_eval_polarDeriv_ge_of_upperLacunary`, with denominator $K^\mu + 1$ as in Eq. (2.1)), and the Rouché-type unit-circle comparison (`norm_add_polarDeriv_le_of_upperLacunary`).
   - Arestov's Mahler-measure and $L^p$ ($p \ge 0$) polar-derivative operator inequality (`mahlerMeasure_polarDerivOp_le`, `arestov_integral_polarDerivOp_le`), shifted-root-of-unity derivative interpolation, and the Aziz–Rather double-integral bound for every $p \ge 0$ (`integral_polar_deriv_op_le`, `double_integral_conjReverse_deriv_add_le`) and $(1/p)$-th power form for $p > 0$ (`double_integral_conjReverse_deriv_add_rpow_le`).
3. **Zygmund-type $L^p$ inequalities for polar derivatives (Section 1, Theorems C & 1; Section 3)**:
   - The double-integral Minkowski reduction (`polarDeriv_zygmund_of_pointwise_le`) and exterior-disk polar-derivative Zygmund bound (`polarDeriv_zygmund_of_eval_ne_zero_ball`).
   - Both lower-lacunary and upper-lacunary forms of the main polar-derivative Zygmund inequality in unnormalized integral form (`polarDeriv_zygmund_lacunary_integral_le`, `polarDeriv_zygmund_upperLacunary_integral_le`) and normalized norm-ratio form (`polarDeriv_zygmund_lacunary_norm_ratio_le`, `polarDeriv_zygmund_upperLacunary_norm_ratio_le`) for $K \ge 1$ and $\lvert\alpha\rvert \ge K^\mu$, together with the $\mu = 1$ Irshad–Liman–Shah specialization (`irshad_liman_shah_polarDeriv_lp_le`) and concrete non-monomial cubic lower- and upper-lacunary witnesses (`witness_polarDeriv_zygmund_lacunary`, `witness_polarDeriv_zygmund_upperLacunary`).

Several statement discrepancies in `arXiv:1502.05904` (such as $K^\mu$ vs. $K^\mu + 1$ in Lemma 1, omitted $\lvert z\rvert = 1$ and lacunarity assumptions in Lemma 2, $e^{i\theta}$ and a missing $2\pi$ factor in Lemma 3, $K \le 1$ vs. $K \ge 1$ and $\lvert\alpha\rvert \ge K^\mu$ in Theorems C and 1, and $\lvert\alpha - K^\mu\rvert$ vs. $\lvert\alpha\rvert - K^\mu$ in Eq. (1.11)) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-1502.05904.lean` | Top-level umbrella re-exporting all submodules |
| `Papers/arxiv_1502_05904/ArestovInequality.lean` | `polarDerivOp` and Arestov's Mahler-measure and $L^p$ ($p \ge 0$) polar-derivative operator inequalities (`mahlerMeasure_polarDerivOp_le`, `arestov_integral_polarDerivOp_le`) |
| `Papers/arxiv_1502_05904/LacunaryPolarDerivative.lean` | `IsUpperLacunary`, `IsLowerLacunary`, Section 1 Eqs. (1.1), (1.3), (1.4), Section 2 Lemmas 1 and 2, and counterexamples to unmodified Lemma 1 and Lemma 2 statements |
| `Papers/arxiv_1502_05904/ZygmundIntegral.lean` | `circleLpIntegral`, `deBruijnConst` (Eq. (1.7)), shifted-root quadrature, Section 2 Lemma 3 for $p \ge 0$ (with counterexample to the literal print), Section 1 Eq. (1.2) with monomial sharpness and $p \to \infty$ limit, and Section 3 integral estimates |
| `Papers/arxiv_1502_05904/MainTheorem.lean` | `circleLpAvg`, Section 3 double-integral proof engine, Theorem 1 (Eqs. (1.10)–(1.11)), Theorem C (Eq. (1.9)), Theorem B (Eq. (1.8)), Theorem A (Eqs. (1.5)–(1.6)), counterexamples for $K < 1$, $\lvert\alpha\rvert < K^\mu$, and $\lvert\alpha - K^\mu\rvert$, and non-monomial cubic lower- and upper-lacunary witnesses |
