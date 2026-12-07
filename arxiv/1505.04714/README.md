# Formalization of *Alan M. Turing: The Applications of Probability to Cryptography* (`arXiv:1505.04714v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Overlap deciban term in simple repeat theory (`ApplicationsOfProbability.tex`, Chapter 2, Section 2.3.1, lines 604–606)**:
   - **Compiled source claim**: Line 604 derives the simple repeat Bayes factor $(26\beta)^n \bigl(\frac{26}{25}(1 - \beta)\bigr)^{N - n}$, and the first sentence of line 606 notes that each `X` scores a factor of $26\beta$ while each `O` scores $(26/25)(1 - \beta)$. The following sentence on line 606 expresses this in decibans as $10 \log_{10}\bigl[(25\beta)/(1 - \beta)\bigr]$ per `X` and $10 \log_{10}\bigl[(26/25)/(1 - \beta)\bigr]$ per unit overlap.
   - **Note**: Expanding the base-10 logarithm of line 604 gives
     $$10 \log_{10}\!\left((26\beta)^n \left(\frac{26}{25}(1 - \beta)\right)^{N - n}\right) = n \cdot 10 \log_{10}\!\left(\frac{25\beta}{1 - \beta}\right) + N \cdot 10 \log_{10}\!\left(\frac{26}{25}(1 - \beta)\right),$$
     so the per-unit-overlap term multiplies by $(1 - \beta)$ rather than dividing by $(1 - \beta)$, matching line 604 and the preceding sentence on line 606.
   - **Lean 4 formalization**: `Papers.arxiv_1505_04714.simpleRepeatFactor_deciban` proves `10 * Real.logb 10 (simpleRepeatFactor β N n) = (n : ℝ) * (10 * Real.logb 10 (25 * β / (1 - β))) + (N : ℝ) * (10 * Real.logb 10 (26 * (1 - β) / 25))` for `0 < β < 1` and `n ≤ N`.

2. **Run-length indexing convention and convergence bound (`ApplicationsOfProbability.tex`, Chapter 2, Section 2.3.3, lines 769–774 and 811–822)**:
   - **Compiled source claim**: Line 771 defines $k_r = a_0 a_1 \cdots a_r (1 - a_{r+1})$ (with an editorial footnote on line 769 recording a pencilled manuscript note that $k_r$ is to be read as $k_{r+1}$), whereas lines 812, 816, and 822 use the 0-indexed identity $(1 - a_0) + a_0(1 - a_1) + a_0 a_1(1 - a_2) + \dots = 1$ with $k_0 = 1 - a_0$ and $\sum_{r=0}^{\infty} k_r = 1$.
   - **Note**: To align consistently with lines 812, 816, and 822 (and the manuscript footnote on line 769), the formalization adopts 0-indexed run-length probabilities $k_r = \bigl(\prod_{j < r} a_j\bigr)(1 - a_r)$ so that $k_0 = 1 - a_0$. Because the partial sums telescope identically as $\sum_{r=0}^{R-1} k_r = 1 - \prod_{j=0}^{R-1} a_j$, the infinite series sums to $1$ if and only if $\prod_{j=0}^{R-1} a_j \to 0$ (which is not guaranteed by $0 \le a_j < 1$ alone, e.g., when $a_j = 1 - 2^{-(j+2)}$). The infinite-sum theorem therefore adds a uniform continuation bound $0 \le a_j \le c < 1$, ensuring $0 \le \prod_{j=0}^{R-1} a_j \le c^R \to 0$.
   - **Lean 4 formalization**: `Papers.arxiv_1505_04714.runLengthProb` defines `k_r = (∏ j ∈ Finset.range r, a j) * (1 - a r)`, `Papers.arxiv_1505_04714.sum_range_runLengthProb` proves the unconditional finite telescoping identity, and `Papers.arxiv_1505_04714.hasSum_runLengthProb` proves `HasSum (runLengthProb a) 1` under `{c : ℝ} (hc : c < 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ c)`.

3. **Markov limit matrix conjugation order and uniqueness condition (`ApplicationsOfProbability.tex`, Chapter 2, Section 2.4.2, lines 973–985 and 1048–1051)**:
   - **Compiled source claim**: Diagonalizing $\mathcal{M} = \mathcal{U}^{-1}\mathcal{Q}\mathcal{U}$ (lines 973–985) and denoting $\mathcal{X}_\sigma = \lim_{r \to \infty} \mathcal{M}^r$, line 1050 writes that $\mathcal{Q}^r$ tends to $\mathcal{U}^{-1}\mathcal{X}_\sigma\mathcal{U}$ and states that this limit is the unique matrix $\mathcal{Y}$ satisfying $\mathcal{Y}\mathcal{Q} = \mathcal{Y}$, $\mathcal{Y}^2 = \mathcal{Y}$, and $\mathcal{Y} \neq 0$.
   - **Note**: Two clarifications are incorporated in the formalization:
     - Since $\mathcal{M} = \mathcal{U}^{-1}\mathcal{Q}\mathcal{U}$, we have $\mathcal{Q}^r = \mathcal{U}\mathcal{M}^r\mathcal{U}^{-1}$, so the limit matrix is $\mathcal{U}\mathcal{X}_\sigma\mathcal{U}^{-1}$ rather than $\mathcal{U}^{-1}\mathcal{X}_\sigma\mathcal{U}$.
     - The three conditions $\mathcal{Y}\mathcal{Q} = \mathcal{Y}$, $\mathcal{Y}^2 = \mathcal{Y}$, and $\mathcal{Y} \neq 0$ alone do not uniquely determine $\mathcal{Y}$: any rank-1 matrix $Z = v P^\top$ with $P^\top v = 1$ satisfies them (for instance, for $Q = \bigl(\begin{smallmatrix} 1/2 & 1/2 \\ 1/4 & 3/4 \end{smallmatrix}\bigr)$ with stationary distribution $P = (1/3, 2/3)$, the matrix $Z = \bigl(\begin{smallmatrix} 1 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$ satisfies $ZQ = Z$, $Z^2 = Z$, and $Z \neq 0$, yet $Z \neq \mathbf{1}P^\top$ because $QZ \neq Z$). Adding left-invariance $\mathcal{Q}\mathcal{Y} = \mathcal{Y}$ forces constant columns and yields uniqueness of $\mathcal{Y}_{\alpha\beta} = \mathcal{P}_\beta$.
   - **Lean 4 formalization**: `Papers.arxiv_1505_04714.tendsto_pow_entry_and_unique_limit` uses the conjugation `U * Eσ * U⁻¹` (generalizing `det U = 1` to `IsUnit U.det` and distinct moduli to `d σ = 1` with `‖d j‖ < 1` for `j ≠ σ`), proves `(Q ^ r) α β → P β`, and proves uniqueness of `Y = Matrix.of fun _ β ↦ P β` among nonzero matrices satisfying `Z * Q = Z`, `Q * Z = Z`, and `Z * Z = Z`.

4. **Column-bottom probability arithmetic at $K = 20$ (`ApplicationsOfProbability.tex`, Chapter 2, Section 2.4.3, line 1102)**:
   - **Compiled source claim**: For message length $L = 133$, letter position $m = 45$, and key length $K = 20$ (so $D = \lfloor 133/20 \rfloor = 6$, $E = 133 - 6 \cdot 20 = 13$, and the unique column index in $[45/7, 45/6]$ is $w = 7$, with $m - Dw = 45 - 42 = 3$), the general formula on line 1076 is
     $$\sum_{\frac{m}{D+1} \le w \le \frac{m}{D}} \binom{w}{m - Dw} \binom{K - w}{E - m + Dw} \Bigg/ \binom{K}{E}.$$
     On line 1102, the manuscript writes $\binom{7}{3} \binom{13}{4} \big/ \binom{20}{7} = \frac{35 \times 143}{15504} = 0.323$.
   - **Note**: Substituting $K = 20, w = 7, E = 13, m - Dw = 3$ into the second binomial coefficient gives $E - m + Dw = 13 - 3 = 10$ (equivalently $\binom{13}{10} = \binom{13}{3} = 286$), rather than $\binom{13}{4} = 715$. Evaluating the exact formula on line 1076 yields
     $$\frac{\binom{7}{3}\binom{13}{10}}{\binom{20}{13}} = \frac{35 \times 286}{77520} = \frac{10010}{77520} = \frac{1001}{7752} \approx 0.12913,$$
     whereas $\binom{7}{3}\binom{13}{4} \big/ \binom{20}{7} = \frac{5005}{15504} \approx 0.32282$.
   - **Lean 4 formalization**: `Papers.arxiv_1505_04714.columnBottomProb_133_20_45` proves the exact formula evaluation `columnBottomProb 133 20 45 = 1001 / 7752`, and `Papers.arxiv_1505_04714.columnBottomProb_133_20_45_ne_turing_line1102` formally witnesses `columnBottomProb 133 20 45 ≠ 5005 / 15504 ∧ ((Nat.choose 7 3 * Nat.choose 13 4 : ℕ) : ℝ) / (Nat.choose 20 7 : ℝ) = 5005 / 15504`.

## Source & Attribution

- **Title**: *Alan M. Turing: The Applications of Probability to Cryptography*
- **Author(s)**: Ian Taylor
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1505.04714 (`arXiv:1505.04714v2`); arXiv math.HO (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes all mathematical definitions, derivations, theorems, and worked numerical evaluations in the compiled LaTeX source (`ApplicationsOfProbability.tex`, `arXiv:1505.04714v2`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Historical provenance commentary (`ednotes.tex`), physical transparency apparatus illustrations (`Figure4PV.pdf`), unreferenced manuscript tables (`Fig_B_TablePV.pdf`), and manual cryptanalytic decryption walkthroughs (`Figure5PV.pdf`, `Figure7PV.pdf`) are non-theorem historical/expository material; every underlying probabilistic, algebraic, spectral, and combinatorial formula is formalized in full.

## Module Overview

| Module | Source Section (`ApplicationsOfProbability.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1505_04714/OddsAndFactorPrinciple.lean` | Ch. 1, §§1.2, 1.4–1.6 (lines 112–231) | Odds, inverse odds, Bayes factors, algebraic and measure-theoretic Factor Principle (`ProbabilityTheory.cond`), decibanage (`10 log₁₀`), conditional independence additivity, and worked examples |
| `Papers/arxiv_1505_04714/VigenereScoring.lean` | Ch. 2, §2.1 (lines 236–415) | `ZMod 26` Vigenère encryption/decryption, approximate single-key odds formula, exact 26-hypothesis posterior distribution, uniform-prior rescaled formula, pairwise posterior ratios, and Figure 2 frequencies |
| `Papers/arxiv_1505_04714/LetterSubtractor.lean` | Ch. 2, §2.2 (lines 418–533) | Overall period `lcm(91, 95, 99) = 91 * 95 * 99`, generating polynomial `(1 + X + ... + X^9)^3`, identity `(1 - X)^3 f(X) = (1 - X^10)^3`, triple-sum fiber counts, alternating binomial closed form, symmetry, modulo-`26` residue distribution, and crib Bayes factors |
| `Papers/arxiv_1505_04714/RepeatTheory.lean` | Ch. 2, §2.3 (lines 536–830) | Index of coincidence Cauchy–Schwarz bound `∑ P_α^2 ≥ 1 / |ι|`, simple repeat Bayes factor and deciban decomposition, `OXXXXO` expectation, general run-length hazard-rate representation `k_r` with `∑ k_r = 1`, exact factorization of Turing's 16-letter repetition figure, second-difference inversion `N_r = M_r - 2 M_{r+1} + M_{r+2}`, and circular self-comparison formulas |
| `Papers/arxiv_1505_04714/TranspositionMarkov.lean` | Ch. 2, §§2.4.1–2.4.2 (lines 834–1051) | First-order Markov bigram model, row-stochasticity and stationarity, `n`-step marginalization `(Q^{n+1})_{αβ}`, bigram Bayes factor, and Turing's spectral proof that `Q^r → 1 P^T` with unique rank-1 idempotent limit characterization |
| `Papers/arxiv_1505_04714/TranspositionColumns.lean` | Ch. 2, §2.4.3 (lines 1055–1104) | Incomplete columnar transposition parameters `D = L / K`, `E = L % K`, column-index bounds `m / (D + 1) ≤ w ≤ m / D`, hypergeometric fiber count, exact column-bottom probability formula, and verification of all 11 worked cases for `L = 133`, `m = 45`, `10 ≤ K ≤ 20` |
