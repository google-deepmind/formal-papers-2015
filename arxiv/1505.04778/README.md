# On the Tightness of an SDP Relaxation of $k$-Means (`arXiv:1505.04778v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`), built on Mathlib,
TauCeti, and PaperLib under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record statement adjustments in the compiled LaTeX source
`clustering_2015_05_16.tex` (`arXiv:1505.04778v1`), together with the verified
counterexamples and amended formulations proved in Lean 4.

### Note 1: Algebraic Lower Bound in Lemma 14

- **Source location**: `arXiv:1505.04778v1`, `clustering_2015_05_16.tex`, lines 847–859
  (Lemma 14) and proof ending lines 917–927.
- **Printed statement in paper**: For any distinct cluster centers $a \neq b$ and
  $\Delta_{ab} = \|\gamma_a - \gamma_b\|$, there exists $C = C(\gamma)$ such that under the
  $(\mathcal{D}, \gamma, n)$-stochastic ball model,
  $$\rho_{(a,b)} \ge 2 n^2 \Delta_{ab}^2 - C n^2 \varepsilon \qquad \text{w.p. } 1 - e^{-\Omega_{\mathcal{D},\gamma,\varepsilon}(n)}.$$
- **Mathematical diagnosis**: By Eq. (28), $\rho_{(a,b)} = 1^\top M^{(a,b)} 1 - n z$. The proof
  correctly shows $1^\top M^{(a,b)} 1 \ge n^2 \Delta_{ab}^2 - O(n^2 \varepsilon)$ and
  $z \le n(\Delta^2 - 2\Delta) + O(n\varepsilon)$ where $\Delta = \min_{c \ne d} \Delta_{cd}$.
  Substituting the upper bound on $z$ yields
  $$\rho_{(a,b)} \ge n^2 (\Delta_{ab}^2 - \Delta^2 + 2\Delta) - C n^2 \varepsilon \ge 2 n^2 \Delta - C n^2 \varepsilon,$$
  rather than $2 n^2 \Delta_{ab}^2 - C n^2 \varepsilon$. Even in the equilateral case
  $\Delta_{ab} = \Delta$, the $\Delta^2$ terms cancel ($\Delta^2 - \Delta^2 + 2\Delta = 2\Delta$),
  leaving a linear term $2 n^2 \Delta$ rather than the quadratic term $2 n^2 \Delta^2$. Moreover,
  when $\Delta = 7 > 2$ (satisfying Theorem 2's separation hypothesis
  $2 + (k^2 / m)\mathrm{Cond}(\gamma) = 6 < 7$), $2 n^2 \Delta^2 = 98 n^2$, whereas deterministic
  instances in the ball model satisfy $\rho_{(0,1)} \le 62 n^2$ with probability $1$ for every
  $n \ge 1$.
- **Formal counterexample (`RhoBound.lean`)**: `lemma_bound_on_rho_literal_false_counterexample`
  instantiates $k = 2$, $m = 1$, $\mathcal{D} = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{1}$
  (Rademacher distribution on the unit sphere in $\mathbb{R}^1$), and centers $\gamma_0 = 0$,
  $\gamma_1 = 7$ (so $\Delta = \Delta_{01} = 7 > 6 = 2 + (k^2/m)\mathrm{Cond}(\gamma)$).
  For every constant $C \in \mathbb{R}$, taking $\varepsilon = 1 / (|C| + 1) > 0$, for every
  $n \ge 1$ the event $\rho_{(0,1)} \ge 2 n^2 \Delta_{01}^2 - C n^2 \varepsilon$ has probability
  `0` (because $\rho_{(0,1)} \le 62 n^2 < 97 n^2 \le 98 n^2 - C n^2 \varepsilon$ almost surely).
- **Amended formalization (`RhoBound.lean`)**:
  - `bound_on_rho_repaired` proves the uniform high-probability lower bound
    $\rho_{(a,b)} \ge n^2 (\Delta_{ab}^2 - \Delta^2 + 2\Delta) - C n^2 \varepsilon$ with
    $C = C(\gamma_a, \gamma_b, \gamma)$ independent of $\varepsilon > 0$.
  - `bound_on_rho_two_mul_minDist` deduces $\rho_{(a,b)} \ge 2 n^2 \Delta - C n^2 \varepsilon$
    (since $\Delta \le \Delta_{ab}$), which matches the denominator $2 n^2 \Delta - C n^2 \varepsilon$
    used in the proof of Theorem 2 (`clustering_2015_05_16.tex:977` and `MainTheorem.lean`).

### Note 2: Center-Separation Threshold in Lemma 12

- **Source location**: `arXiv:1505.04778v1`, `clustering_2015_05_16.tex`, lines 709–721
  (Lemma 12) and proof lines 723–742.
- **Mathematical diagnosis**: The proof of Lemma 12 establishes
  $\min(M^{(a,b)} 1) \ge n \Delta_{ab}(\Delta_{ab} - 2) - (10 + \Delta_{ab}) n \varepsilon$ for
  each pair $a \ne b$ (`clustering_2015_05_16.tex:738`). Minimizing $t \mapsto t(t - 2)$ over
  pairwise center distances $t = \Delta_{ab} \ge \Delta$ at $t = \Delta$ requires the sharp
  monotonicity bound $1 \le \Delta$, which is automatically satisfied in the paper's intended
  disjoint-ball regime $\Delta > 2$.
- **Formal sharpness witness (`RhoBound.lean`)**:
  `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one` shows that without $1 \le \Delta$
  (even for distinct centers with $0 < \Delta < 1$), the uniform $\varepsilon$-independent lower
  bound fails with probability tending to $1$.
- **Amended formalization (`Concentration.lean`)**: `bound_on_rhs` proves the uniform lower bound
  with constant $C = C(\gamma)$ independent of $\varepsilon > 0$ under the explicit threshold
  $1 \le \Delta$.

## Source & Attribution

- **Title**: *On the tightness of an SDP relaxation of k-means*
- **Author(s)**: Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, Soledad Villar
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1505.04778 (`arXiv:1505.04778v1`); arXiv cs.IT (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Status

- **Scope**: Formalizes all 15 numbered definitions, lemmas, theorems, and corollaries of
  `clustering_2015_05_16.tex` (Definition 1, Theorems 2–4 and 6, Corollary 7, and Lemmas 5 and
  8–15), including Section 2 conic weak/strong duality and complementary slackness (Theorem 3), the
  Euclidean objective equivalence, Vershynin Theorem 5.41 specialized to isotropic bounded
  rotation-invariant ball distributions (proved directly via spherical $\varepsilon$-nets and
  Hoeffding bounds), unique primal optimality of the planted cluster matrix in Theorem 2
  (`main_theorem`), and a non-degenerate intended-domain witness in $\mathbb{R}^2$.
  The empirical simulation plot (`Figure 1`, `certificate_paper.png`, `old_certificate_paper.png`)
  is outside mathematical formalization scope.
- **Clarified intermediate steps**:
  - See `## Formalization Notes` above for the repaired bounds and formalized sharpness/counterexample
    witnesses for Lemma 14 (`bound_on_rho_repaired`, `bound_on_rho_two_mul_minDist`,
    `lemma_bound_on_rho_literal_false_counterexample`) and Lemma 12 (`bound_on_rhs`,
    `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one`).
  - In the displayed proof of Theorem 2 (`clustering_2015_05_16.tex:977`), the routine step
    $\sigma^2 = \mathbb{E}\|r\|^2 \le 1$ (immediate from $\|r\| \le 1$ almost surely) is formalized
    explicitly as `integral_norm_sq_le_one`.

## Module Inventory

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_1505_04778/Defs.lean) | Sec. 1–3, Def. 1, Eqs. (1)–(6), (10)–(15) | `kmeansObj`, `IsPrimalOptimal`, `IsDualOptimal`, `blockSlackMatrix`, `certificateZ`, `certificateRho`, `certificateOffDiag`, `centerCond`, `IsStochasticBallLaw`, `IsStochasticBallSample` |
| [`Duality.lean`](Papers/arxiv_1505_04778/Duality.lean) | Sec. 2, Thms. 3–4 | `kmeansPairwiseObj_eq_two_mul_kmeansObj`, `weak_duality`, `complementary_slackness_iff`, `strong_duality_exists_dualOptimal`, `integral_optimality_tfae` |
| [`Certificate.lean`](Papers/arxiv_1505_04778/Certificate.lean) | Sec. 3, Lem. 5, Thm. 6, Cor. 7 | `dualSlackMatrix_optimalAlpha_eq`, `eigen_blockRankTwoMatrix`, `dual_certificate_theorem`, `dual_certificate_corollary` |
| [`Concentration.lean`](Papers/arxiv_1505_04778/Concentration.lean) | Sec. 4, Lems. 8–12 | `integral_inner_eq_zero`, `integral_inner_sq_eq`, `concentration_empirical_center`, `concentration_empirical_radius_sq`, `concentration_empirical_midpoint_sq`, `difference_of_distances_eq`, `difference_of_distances_remainder_bound`, `within_cluster_distances_bound`, `difference_of_average_distances_bound`, `bound_on_rhs` |
| [`NumeratorBound.lean`](Papers/arxiv_1505_04778/NumeratorBound.lean) | Sec. 4, Lem. 13 | `integral_norm_sq_nonneg`, `integral_norm_sq_le_one`, `bound_on_numerator` |
| [`RhoBound.lean`](Papers/arxiv_1505_04778/RhoBound.lean) | Sec. 4, Lems. 12 & 14 | `bound_on_rho_repaired`, `bound_on_rho_two_mul_minDist`, `lemma_bound_on_rho_literal_false_counterexample`, `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one` |
| [`SpectralNorm.lean`](Papers/arxiv_1505_04778/SpectralNorm.lean) | Sec. 4, Vershynin Thm. 5.41 & Lem. 15 | `sampleRadiusMatrix`, `vershynin_thm_5_41_isotropic_ball`, `bound_on_spectral_norm_of_psi` |
| [`MainTheorem.lean`](Papers/arxiv_1505_04778/MainTheorem.lean) | Sec. 1 & 4, Thm. 2 | `main_theorem`, `exists_intended_domain_main_theorem_witness` |
