# A Note on the Strong Consistency of M-Estimates in Linear Models (`arXiv:1505.07178v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1505.07178v1` in `namespace Papers.arxiv_1505_07178`, verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms or external megatheorems.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:1505.07178v1`, Xinghui Wang and
Shuhe Hu, *"A note on the strong consistency of M-estimates in linear models"*, 2015).

### Note

None. Theorem 1 (`main.tex:66–70`), Theorem A (`main.tex:55–63`, Zhao 2002), Lemma 1
(`main.tex:83–86`, Bennett 1962), and Lemma 2 (`main.tex:87–90`, Choi and Sung 1987) hold as stated
in `arXiv:1505.07178v1` without hypothesis repairs.

### Standing Conventions Made Explicit in Lean

- **0-based sequence indexing**: Design vectors $x_i$ and random errors $e_i$ are indexed over `ℕ`
  starting at $0$ ($i = 0, \dots, n - 1$), corresponding to $i = 1, \dots, n$ in
  `arXiv:1505.07178v1`.
- **Lemma 2 (`main.tex:87–90`, `choi_sung_weighted_slln`)**: Following Choi and Sung (1987), the
  finiteness of the first moment (`Integrable (X 0) P`, implicit in writing $\mathrm{E} X_1 = 0$)
  and the almost-sure mode of convergence (`∀ᵐ ω ∂P, Tendsto ...`) are stated explicitly in the
  Lean signature. In Theorem 1 (`strongConsistency_mEstimate`), `Integrable (fun ω ↦ ψ (e 0 ω)) P`
  is **not** added as an extra hypothesis: it is deduced automatically from monotonicity of $\psi$,
  the oscillation bound `(3)`, and the shifted-expectation condition `(4)` via
  `integrable_score_of_hasScoreRegularity` (`Papers/arxiv_1505_07178/Lemmas.lean`).
- **Eventual vs. global M-estimator sequences**: Since $S_n$ is assumed positive definite for
  $n \ge n_0$, both eventual minimizers (`∀ ω, ∀ᶠ n in atTop, IsMinOn ...`, matching $n \ge n_0$ in
  `main.tex:52`) and global minimizers (`IsMEstimate`, `∀ n ω, IsMinOn ...`) are formalized
  (`strongConsistency_mEstimate_eventually` / `strongConsistency_mEstimate` and
  `strongConsistency_mEstimate_zhao_eventually` / `strongConsistency_mEstimate_zhao`).

### Proof-Display Typographical Notes (`arXiv:1505.07178v1` Appendix)

The Appendix proof argument is mathematically sound; the following minor typographical slips in
intermediate proof displays are handled with exact constants in `Whitening.lean` and
`Consistency.lean`:

1. **`main.tex:154, 164`**: From $d_n \le C_2 n^{-1}$ (unnumbered display in Theorem 1,
   `main.tex:67–69`) and $\|x_{ni}\|^2 \le d_n$ (`(A.1)`, `main.tex:93`),
   Cauchy–Schwarz gives $|\langle w_{ni}, \gamma_{ij} \rangle| = \varepsilon n^{1/2} |\langle x_{ni},
   \gamma_{ij} \rangle| \le \sqrt{C_2}\,\varepsilon \|\gamma_{ij}\|$ rather than $C_2 \varepsilon
   \|\gamma_{ij}\|$ when $C_2 \in (0, 1)$. Using $\sqrt{C_2}$ throughout (`Consistency.lean`) leaves
   the subsequent concentration argument unchanged.
2. **`main.tex:181`**: The display writes $2 \sum_{j=1}^N 2 \exp\{\cdots\}$ (duplicating the factor
   $2$) before immediately reverting to $2(2n^2 + 1)^p \exp(-C_4 n)$ on `main.tex:182`.
3. **`main.tex:238, 242`**: Equation `(A.8)` (`main.tex:238`) and the display below
   (`main.tex:242`) write $C_2 \varepsilon^2 n / 16$ where $C_1 \varepsilon^2 n / 16$ is intended
   so that subtracting `(A.8)` from $\inf_{\gamma \in U} I_{1n}(\gamma) \ge C_1 \varepsilon^2 n / 8$
   (`(A.7)`, `main.tex:190`) yields
   $\inf_{\gamma \in U} D_n(\varepsilon n^{1/2} \gamma) \ge C_1 \varepsilon^2 n / 16 > 0$.
4. **`main.tex:262`**: The leftmost expression writes $\zeta(S_M)(\zeta(S_M))^{-1} \le
   \zeta(S_M)\,\mathrm{tr}(S_n^{-1})$, where specializing Chen and Zhao's trace inequality
   $\mathrm{tr}(AB) \ge \mu(A)\zeta(B)$ (`main.tex:258`) to $A = S_n^{-1}$ and $B = S_M$ gives
   $\mu(S_n^{-1})\zeta(S_M) = (\zeta(S_n))^{-1}\zeta(S_M) \le \mathrm{tr}(S_n^{-1} S_M) \le
   M C_2 n^{-1}$ (`eigenvalues₀_zero_inv_designGram_mul_le` in `Whitening.lean`), yielding the
   desired bound $1 \le C_5 n^{-1/2} \zeta(S_n^{1/2})$ on `main.tex:265`.

## Source & Attribution

- **Title**: *A note on the strong consistency of M-estimates in linear models*
- **Author(s)**: Xinghui Wang, Shuhe Hu
- **Copyright**: Copyright © 2015 Xinghui Wang, Shuhe Hu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1505.07178 (`arXiv:1505.07178v1`); arXiv math.ST (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

We consider the linear regression model

$$Y_i = \langle x_i, \beta_0 \rangle + e_i, \qquad i = 0, \dots, n - 1,$$

with deterministic design vectors $x_i \in \mathbb{R}^p$ (`EuclideanSpace ℝ (Fin p)`), unknown
parameter vector $\beta_0 \in \mathbb{R}^p$, and i.i.d. random errors $\{e_i\}_{i \ge 0}$ on a
probability space $(\Omega, \mathcal{F}, P)$. Given a convex loss $\rho : \mathbb{R} \to \mathbb{R}$
with subgradient selector $\psi_-(u) \le \psi(u) \le \psi_+(u)$, local score oscillation bound `(3)`
($\psi(u + h) - \psi(u) \le C_0$ for $h \in (0, \Delta)$), score regularity `(4)`
($\mathbb{E}\psi(e_0) = 0$ and $|\mathbb{E}\psi(e_0 + u)| \ge C_1 |u|$ for $|u| < \Delta$),
positive definite design Gram matrix $S_{n_0} = \sum_{i < n_0} x_i x_i^\top > 0$, and maximal
leverage $d_n = \max_{i < n} x_i^\top S_n^{-1} x_i$:

1. **Theorem 1** (`strongConsistency_mEstimate`, `strongConsistency_mEstimate_eventually`): under
   $d_n = O(n^{-1})$ (`HasLeverageDecay x 1`), every M-estimate sequence $\hat{\beta}_n$ minimizing
   $\sum_{i < n} \rho(Y_i - \langle x_i, \beta \rangle)$ satisfies $\hat{\beta}_n \to \beta_0$
   almost surely as $n \to \infty$, without requiring $\mathbb{E}|\psi(e_0)|^q < \infty$ for any
   $q > 1$. Notably, $\mathbb{E}|\psi(e_0)| < \infty$ itself is deduced automatically from
   monotonicity of $\psi$, the oscillation bound `(3)`, and finiteness of the shifted score means in
   `(4)` (`integrable_score_of_hasScoreRegularity`).
2. **Theorem A** (`strongConsistency_mEstimate_zhao`, `strongConsistency_mEstimate_zhao_eventually`,
   Zhao 2002): under $d_n = O(n^{-\delta})$ for $\delta \in (0, 1]$, assuming
   $\mathbb{E}|\psi(e_0)|^{1/\delta} < \infty$ when $0 < \delta < 1$ and
   $\exists q > 1,\; \mathbb{E}|\psi(e_0)|^q < \infty$ when $\delta = 1$, every M-estimate sequence
   satisfies $\hat{\beta}_n \to \beta_0$ almost surely as $n \to \infty$.
3. **Canonical Loss Examples & Concrete Witnesses**:
   - Convexity, left/right derivative subgradient bounds, and oscillation bounds `(3)` are proved
     for Huber's loss (`huberLoss`, `huberScore`), $\mathscr{L}^q$ regression loss (`lqLoss`,
     `lqScore`, $1 \le q \le 2$), and regression quantiles / LAD (`quantileLoss`, `quantileScore`,
     `ladLoss`).
   - `rademacherHuber_strongConsistency_witness` constructs a concrete $p = 2$ linear model with
     i.i.d. Rademacher errors on `Measure.infinitePi` and Huber's loss simultaneously satisfying all
     hypotheses of Theorem 1 and Theorem A.
   - `heavyTail_lq2_strict_improvement_witness` formalizes the **Remark** (`main.tex:72`) by
     constructing a $p = 2$ linear model with $\mathscr{L}^2$ loss and symmetric heavy-tailed i.i.d.
     errors $P(|e_i| = 2^k) \propto 2^{-k} (k + 1)^{-3}$ satisfying every hypothesis of Theorem 1
     while $\mathbb{E}|\psi(e_0)|^q = \infty$ for all $q > 1$.

Note on indexing: sequences in Lean are indexed over `ℕ` starting at `0` (`0, ..., n - 1`),
matching `1, ..., n` in `arXiv:1505.07178v1`.

## File Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_1505_07178/Defs.lean` | Model `(1)`, `designGram`, `leverageMax`, `mEstimateObjective`, `IsMEstimate`, regularity predicates `(3)`–`(4)`, leverage decay, and Huber / $\mathscr{L}^q$ / quantile / LAD loss examples |
| `Papers/arxiv_1505_07178/Lemmas.lean` | Appendix Lemma 1 (Bennett's inequality), Appendix Lemma 2 (Choi–Sung weighted SLLN), convex FTC decomposition, local score integral bounds, automatic $L^1$ score integrability, and Chen–Zhao eigenvalue–trace inequality |
| `Papers/arxiv_1505_07178/WeightedTail.lean` | $L^{1/\delta}$ moment embeddings, layer-cake tail summability, symmetric truncation, and Borel–Cantelli exceedance-count bounds |
| `Papers/arxiv_1505_07178/WeightedSLLN.lean` | Weighted strong law of large numbers (`weighted_slln_of_rpow_integrable`) for $0 < \delta < 1$ under $\mathbb{E}|X_0|^{1/\delta} < \infty$ |
| `Papers/arxiv_1505_07178/Whitening.lean` | Whitened design vectors $x_{ni} = S_n^{-1/2} x_i$, objective increment decomposition, convex sphere-to-ball confinement, and Chen–Zhao spectral rate |
| `Papers/arxiv_1505_07178/Consistency.lean` | Uniform sphere bounds for $I_{1n}$ and $I_{2n}$, **Theorem 1** (`strongConsistency_mEstimate`), and **Theorem A** (`strongConsistency_mEstimate_zhao`) |
| `Papers/arxiv_1505_07178/Witnesses.lean` | Concrete $p = 2$ Rademacher–Huber consistency witness and heavy-tailed $L^1 \setminus \bigcup_{q > 1} L^q$ separation witness for the Remark |
