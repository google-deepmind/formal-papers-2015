# Formalization of *On the classification of irrational numbers* (`arXiv:1506.00144v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the classification of irrational numbers* by José de Jesús Hernández Serda (`arXiv:1506.00144v2`, submitted May 30, 2015; revised November 24, 2017).

All sound definitions, propositions, the ergodic-decomposition corollary, worked examples, amended statements, and refutation counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_1506_00144`. As documented below, the first claim of `Theorem` (`\label{Lyapunov_Diophantine}`, `main.tex:154-158`, `arXiv:1506.00144v2`) does not hold as stated and is formally refuted in [`ErrataCounterexamples.lean`](Papers/arxiv_1506_00144/ErrataCounterexamples.lean).

## Formalization Notes

The following mathematical discrepancies were identified in `main.tex` (`arXiv:1506.00144v2`, *On the classification of irrational numbers* by José de Jesús Hernández Serda, revised November 24, 2017). Every counterexample below is formalized and machine-checked under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_1506_00144/ErrataCounterexamples.lean), and the corresponding sharp amended statements are proved in [`DiophantineSpeed.lean`](Papers/arxiv_1506_00144/DiophantineSpeed.lean), [`LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean), and [`EulerExample.lean`](Papers/arxiv_1506_00144/EulerExample.lean). (Note: In `v2`, the author removed Proposition 3, $\lambda^-(\alpha)$, and its proof from `main.tex`; the valid Lean theorems `isBrjuno_of_upperLyapunovExp_lt_top`, `exists_isBrjuno_upperLyapunovExp_eq_top`, and `two_mul_log_goldenRatio_le_lowerLyapunovExp` are retained in [`LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean) as supplementary results.)

---

### 1. `Theorem` (`\label{Lyapunov_Diophantine}`, `main.tex:154-158`; formerly `Proposition 4` in `v1`) and its proof (`main.tex:160-169, 173`)

- **Compiled claim**: "If an irrational number is of finite upper Lyapunov exponent then it is of class $D(+)$" (`main.tex:154-156`; see also `main.tex:29, 173`). In the proof (`main.tex:161-169`), assuming $\alpha \notin D(+)$ yields $a_{n+1} \ge K q_n^\gamma \ge K ((\sqrt{5}+1)/2)^{n\gamma}$ for infinitely many $n$, from which the paper deduces $\lambda^+(\alpha) \ge \kappa^+(\alpha) = \limsup_{n \to \infty} \frac{1}{n} \sum_{j=0}^{n-1} \log a_{j+1} = \infty$. The second claim ("Furthermore, if an irrational number is of bounded type then it is of finite upper Lyapunov exponent") holds and is formalized in `Papers.arxiv_1506_00144.upperLyapunovExp_lt_top_of_isBoundedType` ([`LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean)).
- **Details**: The lower bound on $a_{n+1}$ holds only along an infinite subsequence, not for every $j < n$. A single spike of size $2^{2 \cdot 4^m}$ at index $j = 4^m + 1$ contributes only $O(1)$ to $\frac{1}{n}\sum_{j=0}^{n-1} \log a_{j+1}$ while causing $q_{4^m+1} \ge q_{4^m}^2$, which violates $\alpha \in D(1)$ and hence $\alpha \in D(+)$.
- **Counterexample**: Under all standing and local hypotheses, `Papers.arxiv_1506_00144.exists_finite_upperLyapunovExp_not_mem_diophantineAll` and `Papers.arxiv_1506_00144.not_diophantineAll_of_upperLyapunovExp_lt_top` in [`ErrataCounterexamples.lean`](Papers/arxiv_1506_00144/ErrataCounterexamples.lean) construct an explicit irrational $\alpha \in (0, 1)$ (partial quotients $a_{4^m + 1} = 2^{2 \cdot 4^m}$ for $m \ge 1$ and $a_j = 1$ otherwise) satisfying $\lambda^+(\alpha) \le \frac{22}{3}\log 2 < \infty$ and $\kappa^+(\alpha) < \infty$, yet $\alpha \notin D(1)$ and $\alpha \notin D(+)$.
- **Adjusted formulations**:
  1. If the *usual* Lyapunov exponent $\lambda(\alpha) = \lim_{n\to\infty} \frac{1}{n}\sum_{j=0}^{n-1} \log |G'(G^j(\alpha))|$ exists and is finite (equivalently $\lambda^-(\alpha) = \lambda^+(\alpha) < \infty$), then $\alpha \in D(+)$ (`Papers.arxiv_1506_00144.mem_diophantineAll_of_hasLyapunovExp` and `mem_diophantineAll_of_lower_eq_upper` in [`LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean)).
  2. Under the weaker hypothesis $\lambda^+(\alpha) < \infty$ alone, $\alpha$ belongs to $D(\infty)$ (`Papers.arxiv_1506_00144.mem_diophantineUnion_of_upperLyapunovExp_lt_top` in [`LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean)).
- **Downstream results**: No downstream results are omitted or depend on the refuted first claim of `Theorem`; the ergodic-decomposition corollary (`\label{Lyapunov_measure}`, `main.tex:194-197`, `arXiv:1506.00144v2`) relies only on the usual Lyapunov exponent $\lambda(\alpha)$ produced almost everywhere by Birkhoff's Ergodic Theorem and Ergodic Decomposition, and is independently valid and formalized without any refuted assumption in `Papers.arxiv_1506_00144.ae_irrational_mem_diophantineAll_of_isGaussInvariantProb` ([`GaussMeasure.lean`](Papers/arxiv_1506_00144/GaussMeasure.lean)).

---

### 2. Sign / `limsup` vs. `liminf` in the equivalent formula for $\lambda^+(\alpha)$ (`main.tex:143`)

- **Compiled claim**: $\lambda^+(\alpha) = -\limsup_{n \to \infty} \frac{1}{n} \log \left|\alpha - \frac{p_n}{q_n}\right|$.
- **Details**: Since $-\limsup (-x_n) = \liminf x_n$, the right-hand side equals the *lower* Lyapunov exponent $\lambda^-(\alpha)$ rather than $\lambda^+(\alpha)$ (`lowerLyapunovExp_eq_neg_limsup_log_dist` in `LyapunovBrjuno.lean`). Whenever $\lambda^-(\alpha) < \lambda^+(\alpha)$, the claimed equality fails.
- **Counterexample**: `exists_neg_limsup_log_dist_ne_upperLyapunovExp` in `ErrataCounterexamples.lean` shows on the sparse-spike irrational $\alpha \in (0, 1)$ that $-\limsup_{n\to\infty} \frac{1}{n}\log |\alpha - p_n/q_n| = \lambda^-(\alpha) \le \frac{10}{3}\log 2 < \frac{11}{3}\log 2 \le \lambda^+(\alpha)$.
- **Formalization**: $\lambda^+(\alpha) = \limsup_{n \to \infty} \left(-\frac{1}{n} \log \left|\alpha - \frac{p_n}{q_n}\right|\right) = -\liminf_{n \to \infty} \frac{1}{n} \log \left|\alpha - \frac{p_n}{q_n}\right|$ (`upperLyapunovExp_eq_limsup_neg_log_dist` in `LyapunovBrjuno.lean`).

---

### 3. Fibonacci denominator lower bound and explicit series upper bounds (`main.tex:128-131`)

- **Compiled claims**:
  1. For $\varphi = (\sqrt{5}+1)/2 = [1; 1, 1, 1, \dots]$, $q_n \ge \varphi^n$ (`main.tex:128`).
  2. For all irrational numbers, $\sum_{n=0}^\infty \frac{1}{q_n} < \frac{3+\sqrt{5}}{2}$ (`main.tex:130`).
  3. For all irrational numbers, $\sum_{n=3}^\infty \frac{\log q_n}{q_n} < \frac{3\sqrt{5}-1}{2}\log\left(\frac{\sqrt{5}+1}{2}\right)$ (`main.tex:131`).
- **Why they are false**: For $\varphi = [1; 1, 1, 1, \dots]$, the convergent denominators are $q_n = F_{n+1}$, which satisfy $F_{n+1} < \varphi^n$ for every $n \ge 1$ (since $F_{n+1} \sim \frac{\varphi}{\sqrt{5}}\varphi^n \approx 0.7236\,\varphi^n$). Consequently, $\sum_{n=0}^\infty 1/q_n \ge 1 + 1 + \frac{1}{2} + \frac{1}{3} = \frac{17}{6} > \frac{3+\sqrt{5}}{2}$, and because $x \mapsto \frac{\log x}{x}$ is strictly decreasing on $[e, \infty)$ and $e < 3 \le F_{n+1} < \varphi^n$ for all $n \ge 3$, every term of $\sum_{n=3}^\infty \frac{\log q_n}{q_n}$ strictly exceeds $n \varphi^{-n}\log\varphi$, reversing the third inequality as well. (Additionally, `main.tex:129` has a typographical index $q_{n+1} = a_n q_n + q_{n-1}$ in place of $a_{n+1} q_n + q_{n-1}$.)
- **Counterexamples**: `goldenRatio_den_lt_pow`, `tsum_inv_den_goldenRatio_gt`, and `tsum_log_div_den_goldenRatio_gt` in `ErrataCounterexamples.lean`.
- **Formalization**: Using the true lower bound $q_n \ge F_{n+1} \ge \varphi^{n-1}$ (`goldenRatio_pow_pred_le_den_convergent` in `DiophantineSpeed.lean`), both series $\sum_{n=0}^\infty 1/q_n$ and $\sum_{n=0}^\infty (\log q_n)/q_n$ still converge for every irrational $\alpha$ (`summable_inv_den_convergent` and `summable_log_div_den_convergent` in `DiophantineSpeed.lean`).

---

### 4. Explicit threshold $n \ge 2/\gamma$ in the $e \in D(+)$ inequality (`main.tex:177`)

- **Compiled claim**: For any $\gamma > 0$ and all $n \ge 2/\gamma$, $(2 q_n^{2+\gamma})^{-1} < (3 a_{n+1} q_n^2)^{-1} < |e - p_n/q_n|$.
- **Details**: For $e = [2; 1, 2, 1, 1, 4, \dots]$, we have $q_1 = 1$ and $a_2 = 2$. At $\gamma = 2$ and $n = 1 \ge 2/\gamma = 1$, $(2 q_1^{2+\gamma})^{-1} = 1/2$, whereas $(3 a_2 q_1^2)^{-1} = 1/6 < 1/2$.
- **Counterexample**: `exp_one_explicit_threshold_counterexample` in `ErrataCounterexamples.lean`.
- **Formalization**: Because $a_{n+1} \le n + 1$ grows linearly while $q_n \ge F_{n+1}$ grows exponentially, the inequality holds for all sufficiently large $n \ge N(\gamma)$, and $e \in D(+)$ holds without extra hypotheses (`exp_one_mem_diophantineAll` in `EulerExample.lean`).

---

### 5. Missing factor of $2$ in the bounded-type upper bound on $\lambda^+(\alpha)$ (`main.tex:170`)

- **Compiled claim**: In the proof of `Theorem`, if $\alpha$ is of bounded type with $a_n \le M$, then $\lambda^+(\alpha) \le \limsup_{n\to\infty}\frac{1}{n}\sum_{j=0}^{n-1}\log(a_{j+1}+1) \le \log(M+1)$.
- **Details**: At `main.tex:149`, the paper gives the correct estimate $\log |G'(x)| \le 2\log(a_1(x)+1)$, but drops the factor of $2$ at `main.tex:170`. For $\alpha = \varphi - 1$ (bounded type with $M = 1$), $\lambda^+(\varphi - 1) = 2\log\varphi = \log((3+\sqrt{5})/2) > \log 2 = \log(M+1)$.
- **Counterexample**: `boundedType_upperLyapunovExp_gt_log_bound` in `ErrataCounterexamples.lean`.
- **Formalization**: $\lambda^+(\alpha) \le 2\log(M+1) < \infty$ (`upperLyapunovExp_le_two_mul_log_of_partialQuotient_le` and `upperLyapunovExp_lt_top_of_isBoundedType` in `LyapunovBrjuno.lean`).

---

### 6. Mutual-exclusion claim at fixed $\gamma > 0$ in the proof of Proposition 1 (`main.tex:77`)

- **Compiled claim**: In the proof of Proposition 1, "Given $\gamma > 0$, either infinitely many rational numbers satisfy $|\alpha - p/q| \le q^{-(2+\gamma)}$ or there exists $\varepsilon > 0$ such that all rational numbers satisfy $\varepsilon q^{-(2+\gamma)} < |\alpha - p/q|$, but not both."
- **Details**: For a fixed $\gamma > 0$, both conditions can hold simultaneously when $0 < \varepsilon < 1$ and infinitely many rationals satisfy $\varepsilon q^{-(2+\gamma)} < |\alpha - p/q| \le q^{-(2+\gamma)}$.
- **Counterexample**: `exists_mem_diophantineClassOf_and_approximatedAtSpeed` in `ErrataCounterexamples.lean` constructs an explicit irrational $\alpha \in (0, 1)$ (via the recursive partial quotients $a_{n+1} = 2 q_n$) satisfying both $\alpha \in D(1)$ and `ApproximatedAtSpeed (fun q ↦ q ^ (-(2 + 1))) α`.
- **Formalization**: The negative implication holds after any strict shift in exponent: if $\alpha \in D(\gamma_1)$ and $\gamma_1 < \gamma_2$, then $\alpha$ is not approximated at speed $q^{-(2+\gamma_2)}$ (`not_approximatedAtSpeed_of_mem_diophantineClassOf_lt` in `DiophantineSpeed.lean`). Because $D(+)$ quantifies over all $\gamma > 0$ and $D(\infty)$ allows increasing $\gamma$, Proposition 1 (`mem_diophantineAll_iff_not_isFast` and `mem_diophantineUnion_iff_not_isSuperFast` in `DiophantineSpeed.lean`) holds as stated.

## Source & Attribution

- **Title**: *On the classificaction of irrational numbers* (title in `main.tex`: *On the classification of irrational numbers*)
- **Author(s)**: José de Jesús Hernández Serda
- **Copyright**: Copyright © 2017 José de Jesús Hernández Serda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1506.00144 (`arXiv:1506.00144v2`); arXiv math.NT (2015, revised 2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_1506_00144.lean`](Papers/arxiv_1506_00144/) | Root export importing all seven modules below. |
| [`Papers/arxiv_1506_00144/Defs.lean`](Papers/arxiv_1506_00144/Defs.lean) | Core definitions (`ApproximatedAtSpeed`, `IsSlow`, `IsFast`, `IsSuperFast`, `minRatDist`, `AtDistance`, `IsBadlyApproximable`, `DiophantineClass`, `DiophantineClassOf`, `diophantineAll`, `diophantineUnion`, `IsBoundedType`, `IsBrjuno`, `gaussDeriv`, `upperLyapunovExp`, `lowerLyapunovExp`, `HasLyapunovExp`, `upperDigitLyapunovExp`, `IsGaussInvariantProb`, `measureLyapunovExp`, `measureLyapunovExpReal`, `measureDigitLyapunovExp`) and bridges to `TauCeti.BadlyApproximable`, `TauCeti.DiophantineType`, and `Real.HasBoundedPartialQuotients`. |
| [`Papers/arxiv_1506_00144/GaussErgodic.lean`](Papers/arxiv_1506_00144/GaussErgodic.lean) | Internal bridges on `GenContFract.gaussMap`, `GenContFract.gaussMeasure`, and `Dynamics.convDen`: absolute continuity with Lebesgue measure on `[0, 1]`, Khinchin–Lévy logarithmic moment `π² / (12 log 2)`, convergent product discrepancy bound, and ergodicity of `GenContFract.gaussMap`. |
| [`Papers/arxiv_1506_00144/DiophantineSpeed.lean`](Papers/arxiv_1506_00144/DiophantineSpeed.lean) | Proposition 1 (`mem_diophantineAll_iff_not_isFast`, `mem_diophantineUnion_iff_not_isSuperFast`), equivalence of super fast and Liouville numbers, Roth and Liouville examples (`isAlgebraic_mem_diophantineAll`, `isAlgebraic_mem_diophantineUnion`, `isAlgebraic_mem_diophantineClassOf`, `liouvilleNumber_ten_not_mem_diophantineUnion`), strictness of `D(0) ⊊ D(+) ⊊ D(γ₁) ⊊ D(γ₂) ⊊ D(∞)`, uncountability of irrationals at any positive approximation speed, Proposition 2 (`boundedType_slow_badlyApproximable_tfae`), Fibonacci denominator growth, denominator characterization of `D(γ)`, and `D(∞) ⊆ IsBrjuno` with the separating witness `[0; 10^{n!}]`. |
| [`Papers/arxiv_1506_00144/LyapunovBrjuno.lean`](Papers/arxiv_1506_00144/LyapunovBrjuno.lean) | Differentiability, explicit formula, nonnegativity, and measurability of `log \|G'\|`, chain rule for iterates `G^n`, shift invariance and equivalent denominator/rational-distance formulas for `λ⁺`, `λ⁻`, and `λ`, digit-exponent bounds `κ⁺(α) ≤ λ⁺(α)` and `κ_μ ≤ λ_μ` (for every `μ ∈ ℳ_G`, via `measureDigitLyapunovExp_le_measureLyapunovExp_of_isGaussInvariantProb`), `Theorem` (`\label{Lyapunov_Diophantine}`: `upperLyapunovExp_lt_top_of_isBoundedType`, `isQuadraticIrrational_upperLyapunovExp_lt_top`, plus amended conclusions `mem_diophantineAll_of_hasLyapunovExp` and `mem_diophantineUnion_of_upperLyapunovExp_lt_top`), and supplementary Brjuno / golden-ratio lower-bound theorems (`two_mul_log_goldenRatio_le_lowerLyapunovExp`, `isBrjuno_of_upperLyapunovExp_lt_top`, `exists_isBrjuno_upperLyapunovExp_eq_top`) retained from `v1`. |
| [`Papers/arxiv_1506_00144/EulerExample.lean`](Papers/arxiv_1506_00144/EulerExample.lean) | Elementary integration-by-parts proof (following Cohn 2006) of the simple continued fraction expansion `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]`, establishing `exp_one_mem_diophantineAll`, `exp_one_not_isBoundedType`, and `limsup_two_div_mul_log_den_exp_one`. |
| [`Papers/arxiv_1506_00144/GaussMeasure.lean`](Papers/arxiv_1506_00144/GaussMeasure.lean) | `upperLyapunovExp_exp_one_eq_top`, Birkhoff Ergodic Theorem for ergodic measures in `ℳ_G`, the Ergodic Decomposition Corollary (`ae_irrational_mem_diophantineAll_of_isGaussInvariantProb` and `ae_mem_diophantineAll_of_isGaussInvariantProb_of_zero`), uniqueness, ergodicity, integral density formula, and Lyapunov exponent `π² / (6 log 2)` of the Gauss measure, and full Lebesgue measure of typical `D(+)` irrationals (`ae_volume_Icc_typical_diophantineAll`, `volume_isBoundedType_eq_zero`). |
| [`Papers/arxiv_1506_00144/ErrataCounterexamples.lean`](Papers/arxiv_1506_00144/ErrataCounterexamples.lean) | Compiling counterexamples for the six mathematical discrepancies in `arXiv:1506.00144v2` recorded in [Formalization Notes](#formalization-notes) (including `exists_finite_upperLyapunovExp_not_mem_diophantineAll` and `not_diophantineAll_of_upperLyapunovExp_lt_top` refuting the first claim of `Theorem` `\label{Lyapunov_Diophantine}`), plus retained `v1` sharpness witnesses (`lowerLyapunovExp_goldenRatio_sub_one_eq`, `exists_upperLyapunovExp_finite_not_bdd_by_const_mul_exp`). |

## Formalization Context

Every sound definition, proposition, corollary, and worked example (`e`, golden ratio, `[0; 10^{n!}]`, Liouville constant, Gauss measure) in `arXiv:1506.00144v2` (`main.tex`), together with amended formulations and counterexamples for all six compiled mathematical discrepancies, is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:1506.00144v2`, the first claim of `Theorem` (`\label{Lyapunov_Diophantine}`, `main.tex:154-158`, `λ⁺(α) < ∞ → α ∈ D(+)`) does not hold as stated and is refuted by `Papers.arxiv_1506_00144.exists_finite_upperLyapunovExp_not_mem_diophantineAll` and `Papers.arxiv_1506_00144.not_diophantineAll_of_upperLyapunovExp_lt_top` via sparse large partial quotients, while its second claim (`upperLyapunovExp_lt_top_of_isBoundedType`) and adjusted formulations — `λ(α) < ∞ → α ∈ D(+)` (`mem_diophantineAll_of_hasLyapunovExp`, sufficient for the `Corollary` `\label{Lyapunov_measure}`) and `λ⁺(α) < ∞ → α ∈ D(∞)` (`mem_diophantineUnion_of_upperLyapunovExp_lt_top`) — hold and are proved. Full details, compiling counterexamples, and amended statements are documented in [Formalization Notes](#formalization-notes). Note also that background historical remarks citing Mahler's irrationality measure for `π` (`main.tex:87`) and Bugeaud's Cantor-set construction (`main.tex:67`) are not proved in the paper; strictness of the Diophantine hierarchy `D(0) ⊊ D(+) ⊊ D(γ₁) ⊊ D(γ₂) ⊊ D(∞)` (`main.tex:66`) is proved directly by explicit continued-fraction constructions in `DiophantineSpeed.lean`.
