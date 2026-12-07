# On Generalized Fibonacci Numbers (`arXiv:1503.05305v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Generalized Fibonacci Numbers* by Jerico B. Bacani and Julius Fergy T.
Rabago (`arXiv:1503.05305v1`).

## Source & Attribution

- **Title**: *On Generalized Fibonacci Numbers*
- **Author(s)**: Jerico B. Bacani, Julius Fergy T. Rabago (Department of Mathematics and Computer Science, College of Science, University of the Philippines Baguio)
- **Copyright**: Copyright © 2015 Jerico B. Bacani and Julius Fergy T. Rabago. This is an open access article distributed under the Creative Commons Attribution License, which permits unrestricted use, distribution, and reproduction in any medium, provided the original work is properly cited.
- **Source**: https://arxiv.org/abs/1503.05305 (`arXiv:1503.05305v1`); DOI: https://doi.org/10.12988/ams.2015.5163; *Applied Mathematical Sciences*, Vol. 9, 2015, no. 52, 2595–2607
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, and mathematical remarks in `arXiv:1503.05305v1`—including the cited characteristic-polynomial root bounds and exponential asymptotics of Wu and Zhang and the simplified Binet and nearest-integer rounding formulas of Dresden—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external theorem axioms or unproved assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_1503_05305`.

Three minor statement discrepancies in `arXiv:1503.05305v1` (in Remark 2.3, Lemma 2.8, and the two-periodic parity-ratio derivation on lines 466–474) are documented in `## Formalization Notes`, accompanied by Lean counterexamples under the paper's standing assumptions alongside the repaired general theorems.

## Section-to-Module Mapping

| Paper section & items (`arXiv:1503.05305v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| **Section 1 (Introduction)**: Eqs. (1)–(2), Lucas specialization `L_n = 2 F_{n-1} + F_n` | `Papers/arxiv_1503_05305/HigherOrderRecurrence.lean` | `fib_succ_eq_add_pred`, `fib_basis_expansion`, `horadam_lucas_eq_two_mul_fib_add_fib`, `lucasV_one_neg_one_eq_two_mul_fib_add_fib` |
| **Section 2 (Higher-order recurrences)**: Definition 2.1 (Eqs. (3)–(4)), `k = 2..5` table, Theorem 2.2 (Eq. (5)), Definition 2.4 (Eq. (6)), Theorem 2.5 (Eq. (7)) | `Papers/arxiv_1503_05305/HigherOrderRecurrence.lean` | `kGenFib`, `kGenFibLike`, `IsKGenFibLike`, `IsKGenFibLike.eq_sum_kGenFib`, `kHoradam`, `kHoradamLike`, `IsKHoradamLike`, `IsKHoradamLike.eq_sum_kHoradam`, `kHoradamRecurrence` |
| **Section 2 (Remark 2.3 & Remark 2.13 unit-weight bridge)**: Dresden simplified Binet root-sum formula and nearest-integer `Round` formula for `F_n^{(k)}` and `G_n^{(k)}` | `Papers/arxiv_1503_05305/DresdenBinet.lean` | `dresdenCoeff`, `dresdenRealCoeff`, `dresdenRound`, `kGenFib_eq_sum_dresdenCoeff`, `IsKGenFibLike.eq_sum_dresdenCoeff`, `dresdenRound_kFibConst_eq_kGenFib`, `IsKGenFibLike.eq_sum_dresdenRound`, `periodicKFib_ones_eq_kGenFib` |
| **Section 2 (*Convergence properties*)**: `x + x^{-k} = 2`, Theorem 2.6 (Eq. (8)), Lemma 2.7 (Eq. (9)), Lemma 2.8 (Eqs. (10)–(11)), Theorem 2.9 (Eqs. (12)–(13)), Corollary 2.10 (Eq. (14)), Remark 2.11 | `Papers/arxiv_1503_05305/Convergence.lean` | `kHoradamCharPoly`, `kFibCharPoly`, `IsAntitonePosWeights`, `kHoradamConst`, `kFibConst`, `kFibConst_add_zpow_neg_eq_two`, `existsUnique_pos_isRoot_kHoradamCharPoly`, `card_roots_lt_one_kHoradamCharPoly`, `exists_pos_asymptotic_of_kHoradam_rec`, `tendsto_kHoradam_ratio`, `IsKHoradamLike.tendsto_ratio`, `IsKGenFibLike.tendsto_ratio`, `tendsto_kFibConst_atTop` |
| **Section 2 (*$k$-Periodic Fibonacci Sequences*)**: Eqs. (15)–(16), Theorem 2.12 (Eq. (17)), Eq. (18), Eq. (19), parity ratio limits, Eq. (20), Eq. (21), Remark 2.13 (Eqs. (22)–(23)) | `Papers/arxiv_1503_05305/PeriodicFibonacci.lean` | `periodicFib2`, `periodicFibLike2`, `periodicFibLike2_eq_add_mul_periodicFib2`, `periodicFibLike2_eq_add_pow_div_mul`, `periodicFibConst`, `tendsto_periodicFibLike2_self_succ_div`, `tendsto_periodicFibLike2_even_div_odd`, `tendsto_periodicFibLike2_odd_div_even`, `tendsto_periodicFibLike2_add_two_div`, `periodicFibLike2Floor`, `periodicTrib3`, `periodicTribLike3_eq_add_mul_periodicTrib3`, `periodicKFib`, `periodicKFibLike_eq_sum_periodicKFib` |

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `Bacani_Rabago_k-Fibonacci.tex` of
Jerico B. Bacani and Julius Fergy T. Rabago, *On Generalized Fibonacci Numbers*, `arXiv:1503.05305v1`.

### 1. Remark 2.3 (`Bacani_Rabago_k-Fibonacci.tex`, lines 213–229): Indexing shift and outer root sum in Dresden's formulas

- **Source location**: Section 2, Remark 2.3, displayed equations on lines 216–218 and 222–226 (`arXiv:1503.05305v1`).
- **Mathematical note**:
  1. In G. P. B. Dresden and Z. Du, *"A Simplified Binet Formula for $k$-Generalized Fibonacci Numbers"*, *J. Integer Seq.* **17** (2014), Article 14.4.7, Theorems 1 and 2, the $k$-generalized Fibonacci sequence is indexed with $F_{-(k-2)}^{(k)} = \cdots = F_0^{(k)} = 0$ and $F_1^{(k)} = 1$, whereas Definition 2.1 of `arXiv:1503.05305v1` (lines 155–166) places the leading zeros at $F_0^{(k)} = \cdots = F_{k-2}^{(k)} = 0$ and $F_{k-1}^{(k)} = 1$, so $F_n^{(k)} = F_{n - k + 2}^{\mathrm{Dresden}}$. Substituting Dresden's Theorem 1 exponent $m - 1$ directly as $n - 1$ (giving exponents $n - 2$, $n - 2 - j$, and $n - 1$ on lines 216–218) agrees at $k = 2$ ($k - 2 = 0$), but for $k \geq 3$ evaluates to $G_{n + k - 2}^{(k)}$ instead of $G_n^{(k)}$. For example, at $k = 3$ with $G_n^{(3)} = F_n^{(3)}$ and $n = 3$, $G_3^{(3)} = 1$ whereas the unshifted right-hand side evaluates to $F_4^{(3)} = 2$.
  2. In the second displayed equation of Remark 2.3 (lines 222–226), in addition to the same $k - 2$ exponent offset, the outer summation $\sum_{i=1}^k \mathrm{Round}[A(k)\alpha_i^{\cdots}]$ over all $k$ roots $\alpha_i$ is retained around the rounding operator, whereas Dresden's Theorem 2 rounds the single positive-root term $\mathrm{Round}[A(k)\alpha^{m-1}]$ without summing over $i$. Even at $k = 2$ (where $k - 2 = 0$ and both roots $\alpha_1, \alpha_2$ of $x^2 - x - 1 = 0$ are real), taking $G_0^{(2)} = 1, G_1^{(2)} = 0$ at $n = 2$ gives $G_2^{(2)} = 1$, while $\sum_{i=1}^2 \mathrm{Round}[A(2)\alpha_i^0] = 1 + 1 = 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_1503_05305.remark_2_3_first_formula_counterexample` (`Papers/arxiv_1503_05305/DresdenBinet.lean`)
  - `Papers.arxiv_1503_05305.remark_2_3_second_formula_counterexample` (`Papers/arxiv_1503_05305/DresdenBinet.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1503_05305.kGenFib_eq_sum_dresdenCoeff`, `Papers.arxiv_1503_05305.eq_sum_dresdenCoeff_of_rec`, and `Papers.arxiv_1503_05305.IsKGenFibLike.eq_sum_dresdenCoeff` (with exponents $n - k$, $n - k - j$, and $n - k + 1$).
  - `Papers.arxiv_1503_05305.dresdenRound_kFibConst_eq_kGenFib`, `Papers.arxiv_1503_05305.eq_sum_dresdenRound_of_rec`, and `Papers.arxiv_1503_05305.IsKGenFibLike.eq_sum_dresdenRound` (evaluating `dresdenRound` at the single positive root `kFibConst k` with exponents $n - k$, $n - k - j$, and $n - k + 1$).

### 2. Lemma 2.8 (`Bacani_Rabago_k-Fibonacci.tex`, lines 318–328): Recurrence index threshold `n > k` vs `n ≥ k`

- **Source location**: Section 2, subsection *Convergence properties*, Lemma 2.8, Eq. (10) (line 321, `arXiv:1503.05305v1`).
- **Mathematical note**: Lemma 2.8 prescribes nonnegative initial values $u_i \in \mathbb{N} \cup \{0\}$ (not all zero) for $0 \leq i < k$, while writing the recurrence relation $u_n = q_1 u_{n-1} + \cdots + q_k u_{n-k}$ for $n > k$ rather than $n \geq k$ (compare Definition 2.4, line 248, and Z. Wu and H. Zhang, *Adv. Difference Equ.* **2013**, 2013:189, Lemma 2). When the recurrence is imposed only for $n > k$, the term $u_k$ is unconstrained: at $k = 2$ and $q_1 = q_2 = 1$, the nonnegative integer sequence $u_0 = 1$ and $u_n = 0$ for all $n \geq 1$ satisfies $u_n = q_1 u_{n-1} + q_2 u_{n-2}$ for every $n > 2$ and has $u_0 \neq 0$, yet $u_n = 0$ for $n \geq 1$ admits no asymptotic representation $c\alpha^n + \mathcal{O}(d^{-n})$ with $c > 0$ and $d > 1$. Imposing the recurrence for $n \geq k$ (under the subsection's standing assumption $q_1 \geq q_2 \geq \cdots \geq q_k \geq 1$ from line 305) yields the stated asymptotic expansion with $c > 0$ and $d > 1$.
- **Lean counterexample**:
  - `Papers.arxiv_1503_05305.lemma_2_8_gt_counterexample` (`Papers/arxiv_1503_05305/Convergence.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1503_05305.exists_pos_exp_bound_of_kHoradam_rec` and `Papers.arxiv_1503_05305.exists_pos_asymptotic_of_kHoradam_rec` (`Papers/arxiv_1503_05305/Convergence.lean`)

### 3. Subsection *$k$-Periodic Fibonacci Sequences* (`Bacani_Rabago_k-Fibonacci.tex`, lines 466–474 and 486–490): Interchanged denominators in parity-subsequence limits

- **Source location**: Section 2, subsection *$k$-Periodic Fibonacci Sequences*, displayed derivation on lines 466–473, inline statement on line 474, and numerical illustration on lines 486–490 (`arXiv:1503.05305v1`).
- **Mathematical note**: In lines 468–469, when dividing the numerator and denominator of
  $$\frac{G_1^{(a,b)} F_{2n}^{(a,b)} + G_0^{(a,b)} F_{2n-1}^{(b,a)}}{G_1^{(a,b)} F_{2n-1}^{(a,b)} + G_0^{(a,b)} F_{2n-2}^{(b,a)}}$$
  by $F_{2n-1}^{(a,b)} = F_{2n-1}^{(b,a)}$, the even-indexed terms $F_{2n}^{(a,b)}$ and $F_{2n-2}^{(b,a)}$ are rewritten as $F_{2n}^{(b,a)}$ and $F_{2n-2}^{(a,b)}$. Because $a F_{2m}^{(b,a)} = b F_{2m}^{(a,b)}$ for even indices (cf. line 436), whenever $a \neq b$ ($a, b > 0$) this interchanges the two parity limits: for $a > 0$, $b > 0$, and nonnegative $(G_0^{(a,b)}, G_1^{(a,b)}) \neq (0, 0)$, one has
  $$\lim_{n\to\infty} \frac{G_{2n}^{(a,b)}}{G_{2n-1}^{(a,b)}} = \frac{\alpha}{b} \quad\text{and}\quad \lim_{n\to\infty} \frac{G_{2n+1}^{(a,b)}}{G_{2n}^{(a,b)}} = \frac{\alpha}{a}$$
  (with $\alpha = \frac{ab + \sqrt{a^2 b^2 + 4ab}}{2}$, consistent with the special case $G_0^{(a,b)} = 0, G_1^{(a,b)} = 1$ stated on line 452), rather than $\alpha / a$ and $\alpha / b$ respectively; the two-step limit $\lim_{n\to\infty} G_{n+2}^{(a,b)} / G_n^{(a,b)} = \alpha + 1$ holds as stated. Correspondingly, for the example $G_0 = 2, G_1 = 3, a = 0.2, b = 0.3$ on lines 486–490, the exact limits as $x \to \infty$ are $\alpha / b \approx 0.922598$, $\alpha / a \approx 1.383896$, and $\alpha + 1 \approx 1.276779$.
- **Lean counterexamples**:
  - `Papers.arxiv_1503_05305.not_tendsto_periodicFibLike2_example_even_div_odd_swapped` (`Papers/arxiv_1503_05305/PeriodicFibonacci.lean`)
  - `Papers.arxiv_1503_05305.not_tendsto_periodicFibLike2_example_odd_div_even_swapped` (`Papers/arxiv_1503_05305/PeriodicFibonacci.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_even_div_odd`, `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_odd_div_even`, and `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_add_two_div` (`Papers/arxiv_1503_05305/PeriodicFibonacci.lean`)
  - `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_two_mul_floor_div`, `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_two_mul_floor_add_one_div`, and `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_floor_add_two_div` (`Papers/arxiv_1503_05305/PeriodicFibonacci.lean`)
