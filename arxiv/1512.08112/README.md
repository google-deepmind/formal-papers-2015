# Ramanujan Subspace Pursuit for Signal Periodic Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shi-Wen Deng and Ji-Qing Han, *"Ramanujan subspace pursuit for signal periodic decomposition"* (`arXiv:1512.08112v1`, 2015).

## Formalization Notes

The following statement discrepancies and tacit divisibility or normalization conditions appear in the compiled LaTeX source (`script_RSP.tex`, `arXiv:1512.08112v1`, submitted 2015-12-26). Each item is handled faithfully in `Papers/arxiv_1512_08112/` and verified on canonical Euclidean signal spaces.

---

### 1. Non-linearity of the set of all exactly $q$-periodic signals vs. $\mathcal{S}_q = \mathrm{Range}(\mathbf{B}_q)$

- **Source location**: Section 2.1, `script_RSP.tex:656` (`arXiv:1512.08112v1`).
- **Source statement**: Following Definition 2, the prose writes that $\mathcal{S}_q$ is "the set of all the *exactly $q$-periodic* signals", before Section 2.3 (`script_RSP.tex:755`) defines $\mathcal{S}_q = \mathrm{Range}(\mathbf{B}_q)$ of dimension $\varphi(q)$.
- **Note**: For $q > 1$, the set of all signals with minimal positive period $q$ is not a linear subspace: it omits $\mathbf{0}$ and is not closed under addition (adding $(1, 0, 1, 0)$ and $(0, 1, 0, 1)$ produces the $1$-periodic vector $(1, 1, 1, 1)$), whereas $\mathrm{Range}(\mathbf{B}_q)$ is a $\varphi(q)$-dimensional subspace whose nonzero vectors have zero mean over each period when $q > 1$.
- **Formalization & Counterexample**: `ramanujanSubspace` in `Papers/arxiv_1512_08112/Defs.lean` formalizes $\mathcal{S}_q$ via Section 2.3's definition $\mathrm{Range}(\mathbf{B}_q)$ (extended periodically to $\mathbb{R}^N$), while `isExactlyPeriodicSignal_of_mem_ramanujanSubspace` in `Papers/arxiv_1512_08112/Projection.lean` proves that every nonzero element of $\mathcal{S}_q$ is indeed an exactly $q$-periodic signal when $N \ge 2q - 1$. The theorem `isExactlyPeriodicSignal_not_add_closed_counterexample` in `Papers/arxiv_1512_08112/Defs.lean` proves that for $q = 2$ and $N = 4$, $u = (1, 0, 1, 0)$ and $v = (0, 1, 0, 1)$ are both `IsExactlyPeriodicSignal 2`, yet $u + v = (1, 1, 1, 1)$ is $1$-periodic and does not belong to `ramanujanSubspace 2 4`:

```lean
import Papers.arxiv_1512_08112.Defs

open Papers.arxiv_1512_08112

#check isExactlyPeriodicSignal_not_add_closed_counterexample
-- u = (1, 0, 1, 0) and v = (0, 1, 0, 1) satisfy IsExactlyPeriodicSignal 2, whereas
-- ¬ IsExactlyPeriodicSignal 2 (u + v) and (u + v) ∉ ramanujanSubspace 2 4.
```

---

### 2. Singular Gram matrix $\mathbf{C}_{qM}^T \mathbf{C}_{qM} = \mathbf{P}_q$ in Equation (11)

- **Source location**: Section 3.1, Equation (11), `script_RSP.tex:818` (`arXiv:1512.08112v1`).
- **Source statement**: $\widetilde{\mathbf{P}}_q = \mathbf{C}_{qM}(\mathbf{C}_{qM}^T \mathbf{C}_{qM})^{-1}\mathbf{C}_{qM}^T$.
- **Note**: By `transpose_ramanujanStackedMatrix_mul_self`, $\mathbf{C}_{qM}^T \mathbf{C}_{qM} = \mathbf{P}_q$, which has rank $\varphi(q) < q$ for all $q \ge 2$ (`rank_ramanujanProjMatrix`) and is therefore singular in $\mathbb{R}^{q \times q}$ ($\det(\mathbf{P}_2) = 0$). Interpreting $(\cdot)^{-1}$ as the Moore-Penrose pseudoinverse gives $\mathbf{P}_q^+ = \mathbf{P}_q$ (since $\mathbf{P}_q$ is symmetric and idempotent), yielding $\mathbf{C}_{qM} \mathbf{P}_q \mathbf{C}_{qM}^T = \mathbf{C}_{qM} \mathbf{C}_{qM}^T = \widetilde{\mathbf{P}}_q$.
- **Formalization**: `ramanujanMulProjMatrix_eq_stacked_mul_transpose` and `toEuclideanLin_ramanujanMulProjMatrix_eq_starProjection` in `Papers/arxiv_1512_08112/Projection.lean` formalize $\widetilde{\mathbf{P}}_q = \mathbf{C}_{qM} \mathbf{C}_{qM}^T$ and prove that it equals `(ramanujanSubspace q (q * M)).starProjection`.

---

### 3. Oblique vs. orthogonal projection in Section 3.2 when $q \nmid N$

- **Source location**: Section 3.2, Equations (17)–(18), `script_RSP.tex:911–926` (`arXiv:1512.08112v1`).
- **Source statement**: For $q \nmid N$, Section 3.2 pads $\mathbf{x} \in \mathbb{R}^N$ with $\tilde{N} = qM - N$ zeros ($M = \lceil N / q \rceil$), forms the weighted block mean $\mathbf{s} = \sum_{m=1}^M \mathbf{W}\mathbf{x}^{(m)}$ with $\mathbf{W} = \mathrm{diag}(\tfrac{1}{M}, \dots, \tfrac{1}{M}, \tfrac{1}{M-1}, \dots, \tfrac{1}{M-1})$, projects $\bar{\mathbf{x}}_q = \mathbf{P}_q \mathbf{s}$, repeats $M$ times, and truncates to length $N$, calling the result "the orthogonal projection $\mathbf{x}_q$ of $\mathbf{x}$ into $\mathcal{S}_q$".
- **Note**: First, $\frac{1}{M-1}$ requires $M \ge 2$ (i.e. $N > q$). Second, when $q \nmid N$, because the first $q - \tilde{N}$ residue classes modulo $q$ occur $M$ times in $\{0, \dots, N-1\}$ while the remaining $\tilde{N}$ residue classes occur $M - 1$ times, the truncation of an $M$-fold repetition after applying $\mathbf{P}_q \mathbf{W}$ is an idempotent *oblique* projection onto $\mathcal{S}_q \subseteq \mathbb{R}^N$ rather than the Euclidean orthogonal projection: the residual $\mathbf{x} - \mathbf{x}_q$ is not orthogonal to $\mathbf{x}_q$, and $\lVert\mathbf{x}\rVert^2 \neq \lVert\mathbf{x}_q\rVert^2 + \lVert\mathbf{x} - \mathbf{x}_q\rVert^2$.
- **Formalization & Counterexample**: `Papers/arxiv_1512_08112/Projection.lean` uses the true Euclidean orthogonal projection `(ramanujanSubspace q N).starProjection` for orthogonal subspace geometry and RSP convergence, while also formalizing Section 3.2's operator `weightedBlockMeanProj` (proving its range, idempotence, and agreement with `starProjection` when $q \mid N$) together with `weightedBlockMeanProj_not_orthogonal_counterexample` at $N = 4, q = 3, \mathbf{x} = \mathbf{e}_0$:

```lean
import Papers.arxiv_1512_08112.Projection

open Papers.arxiv_1512_08112
open scoped InnerProductSpace

#check weightedBlockMeanProj_not_orthogonal_counterexample
-- At N = 4, q = 3, x = (1, 0, 0, 0), y = weightedBlockMeanProj 3 4 _ x:
-- ⟪x - y, y⟫_ℝ = 1 / 18 ≠ 0 and ‖y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ ‖x‖ ^ 2.
```

---

### 4. Divisibility condition $q \mid N$ in Theorem 2 (Equation (22))

- **Source location**: Section 4.1, Theorem 2 (Equation (22)), `script_RSP.tex:978–1033` (`arXiv:1512.08112v1`).
- **Source statement**: For $\mathbf{x}_q \in \mathcal{S}_q$ of length $N$, $P(\mathbf{x}_q, q) = \sum_{l=0}^{M-1} \varphi_{\mathbf{x}_q}(lq) = \frac{N+q}{2q} \lVert\mathbf{x}_q\rVert^2$, where $M = \lceil N / q \rceil$.
- **Note**: The proof partitions $\mathbf{x}_q$ into $M$ full blocks of length $q$ (index $Mq$ at `script_RSP.tex:1017`) and substitutes $M = N / q$ at `script_RSP.tex:1031`, which holds identically when $q \mid N$. When $q \nmid N$, the final block has length $N - (M-1)q < q$, so $P(\mathbf{x}_q, q)$ differs from $\frac{N+q}{2q}\lVert\mathbf{x}_q\rVert^2$ (while still satisfying the sharp two-sided bounds $\lVert\mathbf{x}_q\rVert^2 \le P(\mathbf{x}_q, q) \le \frac{M+1}{2}\lVert\mathbf{x}_q\rVert^2$ needed for RSP exponential convergence).
- **Formalization & Counterexample**: `periodicityMetric_eq_of_dvd` in `Papers/arxiv_1512_08112/Pursuit.lean` proves $P(\mathbf{x}_q, q) = \frac{N+q}{2q}\lVert\mathbf{x}_q\rVert^2$ under $q \mid N$, `periodicityMetric_periodicExtend` gives the exact formula for all $N \ge 1$, `norm_sq_le_periodicityMetric` and `periodicityMetric_le_of_mem_periodicSubspace` establish the general-length bounds, and `periodicityMetric_ne_formula_when_not_dvd` refutes the unguarded equality at $N = 4, q = 3$ on $\mathbf{x}_3 = (1, -1, 0, 1) \in \mathcal{S}_3$:

```lean
import Papers.arxiv_1512_08112.Pursuit

open Papers.arxiv_1512_08112

#check periodicityMetric_ne_formula_when_not_dvd
-- x = (1, -1, 0, 1) ∈ ramanujanSubspace 3 4 satisfies
-- periodicityMetric 3 x = 4 ≠ ((4 + 3) / (2 * 3)) * ‖x‖ ^ 2 = 7 / 2.
```

---

### 5. Divisibility condition $q \mid N$ in Theorem 4 and Corollary 1

- **Source location**: Section 5.1, Theorem 4 and Corollary 1, `script_RSP.tex:1253–1303` (`arXiv:1512.08112v1`).
- **Source statement**: For any two distinct divisors $q_i \neq q_j$ of $q$, the Ramanujan subspaces $\mathcal{S}_{q_i}$ and $\mathcal{S}_{q_j}$ in $\mathbb{R}^N$ satisfy $\mathcal{S}_{q_i} \perp \mathcal{S}_{q_j}$, and $\mathcal{P}_q = \bigoplus_{k=1}^K \mathcal{S}_{q_k}$.
- **Note**: As noted earlier in the paper's introduction (`script_RSP.tex:505–516`) and implicitly used in line 1266 of the proof of Theorem 4 (which invokes the $N = q_i M_i$ block projector $\widetilde{\mathbf{P}}_{q_i}$ from Equation (11)), pairwise orthogonality of $\mathcal{S}_{q_i}$ and $\mathcal{S}_{q_j}$ in $\mathbb{R}^N$ requires $q \mid N$ (whereas the internal direct-sum equality $\mathcal{P}_q = \sum_{d \mid q} \mathcal{S}_d$ as a subspace sum holds for all $N$, and is an *orthogonal* direct sum when $q \mid N$). When $q \nmid N$, truncated periodic Ramanujan vectors of distinct divisors of $q$ need not be orthogonal in $\mathbb{R}^N$.
- **Formalization & Counterexample**: `isOrtho_ramanujanSubspace_of_dvd_ne`, `periodicSubspace_eq_sum_starProjection`, and `periodicSubspace_norm_sq_eq_sum_starProjection` in `Papers/arxiv_1512_08112/OrthogonalDecomp.lean` include `hqN : q ∣ N` (while `iSup_ramanujanSubspace_divisors_eq_periodicSubspace` is proved unconditionally for all $N$), and `ramanujanSubspace_not_isOrtho_when_not_dvd` exhibits non-orthogonality at $N = 3, q = 2$ ($d_1 = 1, d_2 = 2$):

```lean
import Papers.arxiv_1512_08112.OrthogonalDecomp

open Papers.arxiv_1512_08112

#check ramanujanSubspace_not_isOrtho_when_not_dvd
-- ¬ Submodule.IsOrtho (ramanujanSubspace 1 3) (ramanujanSubspace 2 3),
-- witnessed by (1, 1, 1) ∈ S_1 and (1, -1, 1) ∈ S_2 with inner product 1 ≠ 0.
```

---

### 6. Divisibility condition $q \mid N$ in MLE / EPM (Equations (53)–(54))

- **Source location**: Section 5.2, Equations (53)–(54) and Algorithm 1, `script_RSP.tex:1338–1381` (`arXiv:1512.08112v1`).
- **Source statement**: $\lVert\check{\mathbf{x}}_q\rVert^2 = \frac{q}{N}\bigl(\varphi_{\mathbf{x}}(0) + 2\sum_{l=1}^{M-1} \varphi_{\mathbf{x}}(lq)\bigr)$ with $M = \lfloor N / q \rfloor$, and $\lVert\mathbf{x}_q\rVert^2 = \lVert\check{\mathbf{x}}_q\rVert^2 - \sum_{k=1}^{K-1} \lVert\mathbf{x}_{q_k}\rVert^2$.
- **Note**: As stated in the text ("it can be estimated by using the MLE"), for general $N$ when $q \nmid N$ this formula is an estimator rather than an exact identity for $\lVert\mathrm{Proj}_{\mathcal{P}_q}(\mathbf{x})\rVert^2$ and $\lVert\mathrm{Proj}_{\mathcal{S}_q}(\mathbf{x})\rVert^2$; indeed, when $q \nmid N$ the recursive subtraction in EPM can take strictly negative values. When $q \mid N$, both Equations (53) and (54) hold with exact equality.
- **Formalization & Counterexample**: `mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq` and `epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq` in `Papers/arxiv_1512_08112/FastPursuit.lean` prove exact equality under `q ∣ N` (yielding `frsp_eq_rsp_of_lcm_dvd`), while `epmExactEnergy_neg_when_not_dvd` proves that at $N = 5, q = 4$ ($4 \nmid 5$) and $\mathbf{x} = (1, -1, 1, -1, 1)$, `epmExactEnergy x 4 = -2 / 5 < 0`:

```lean
import Papers.arxiv_1512_08112.FastPursuit

open Papers.arxiv_1512_08112

#check epmExactEnergy_neg_when_not_dvd
-- At N = 5, q = 4, x = (1, -1, 1, -1, 1): epmExactEnergy x 4 = -2 / 5 < 0.
```

---

### 7. Equal-norm histogram condition for $D_{\cos}(\mathbf{x}, \mathbf{y}) \in [0, 1]$ and $S(\mathbf{x}, \mathbf{y}) \in [0, 1]$

- **Source location**: Section 5.3, Equations (61)–(62), `script_RSP.tex:1485–1495` (`arXiv:1512.08112v1`).
- **Source statement**: For non-negative periodic energy histograms $\mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}} \in \mathbb{R}_{\ge 0}^Q$, $D_{\cos}(\mathbf{x}, \mathbf{y}) = \frac{1}{2} \frac{\lVert \mathbf{h}_{\mathbf{x}} - \mathbf{h}_{\mathbf{y}} \rVert^2}{\lVert \mathbf{h}_{\mathbf{x}} \rVert \lVert \mathbf{h}_{\mathbf{y}} \rVert} \in [0, 1]$ and $S(\mathbf{x}, \mathbf{y}) = 1 - D_{\cos}(\mathbf{x}, \mathbf{y}) \in [0, 1]$.
- **Note**: Expanding $\lVert \mathbf{h}_{\mathbf{x}} - \mathbf{h}_{\mathbf{y}} \rVert^2 = \lVert \mathbf{h}_{\mathbf{x}} \rVert^2 + \lVert \mathbf{h}_{\mathbf{y}} \rVert^2 - 2\langle \mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}} \rangle$ gives $D_{\cos}(\mathbf{x}, \mathbf{y}) = \frac{\lVert \mathbf{h}_{\mathbf{x}} \rVert^2 + \lVert \mathbf{h}_{\mathbf{y}} \rVert^2}{2\lVert \mathbf{h}_{\mathbf{x}} \rVert \lVert \mathbf{h}_{\mathbf{y}} \rVert} - \frac{\langle \mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}} \rangle}{\lVert \mathbf{h}_{\mathbf{x}} \rVert \lVert \mathbf{h}_{\mathbf{y}} \rVert}$. When $\lVert \mathbf{h}_{\mathbf{x}} \rVert = \lVert \mathbf{h}_{\mathbf{y}} \rVert > 0$ (such as complete energy decompositions where $\lVert \mathbf{h}_{\mathbf{x}} \rVert = \lVert \mathbf{h}_{\mathbf{y}} \rVert = 1$), the first term equals $1$, so $D_{\cos} = 1 - \frac{\langle \mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}} \rangle}{\lVert \mathbf{h}_{\mathbf{x}} \rVert \lVert \mathbf{h}_{\mathbf{y}} \rVert} \in [0, 1]$. However, for finite-$K$ greedy truncations with residual energy where $\lVert \mathbf{h}_{\mathbf{x}} \rVert \neq \lVert \mathbf{h}_{\mathbf{y}} \rVert$, $\frac{\lVert \mathbf{h}_{\mathbf{x}} \rVert^2 + \lVert \mathbf{h}_{\mathbf{y}} \rVert^2}{2\lVert \mathbf{h}_{\mathbf{x}} \rVert \lVert \mathbf{h}_{\mathbf{y}} \rVert} > 1$, so $D_{\cos}$ can exceed $1$ and $S$ can be negative when $\langle \mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}} \rangle = 0$.
- **Formalization & Counterexample**: `periodicCosineHellingerDist_mem_Icc_of_norm_eq` and `periodicCosineHellingerDist_periodicEnergyHist_mem_Icc_of_norm_eq` in `Papers/arxiv_1512_08112/PeriodicSimilarity.lean` prove $D_{\cos} \in [0, 1]$ and $S \in [0, 1]$ under $\lVert \mathbf{h}_{\mathbf{x}} \rVert = \lVert \mathbf{h}_{\mathbf{y}} \rVert > 0$, while `periodicCosineHellingerDist_gt_one_of_unequal_norms` constructs genuine length-$4$ signals $\mathbf{x} = (1, 1, 1, 1)$ and $\mathbf{y} = (5, -1, -3, -1)$ whose $1$-step FRSP histograms at $Q = 2$ are $\mathbf{h}_{\mathbf{x}} = (1, 0)$ and $\mathbf{h}_{\mathbf{y}} = (0, \tfrac{1}{3})$, yielding $D_{\cos}(\mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}}) = \tfrac{5}{3} > 1$ and $S(\mathbf{h}_{\mathbf{x}}, \mathbf{h}_{\mathbf{y}}) = -\tfrac{2}{3} < 0$:

```lean
import Papers.arxiv_1512_08112.PeriodicSimilarity

open Papers.arxiv_1512_08112

#check periodicCosineHellingerDist_gt_one_of_unequal_norms
-- For x = (1, 1, 1, 1) and y = (5, -1, -3, -1), 1-step FRSP (Q = 2, K = 1) gives
-- hx = (1, 0) and hy = (0, 1 / 3), with periodicCosineHellingerDist hx hy = 5 / 3 > 1
-- and periodicSimilarity hx hy = -2 / 3 < 0.
```

## Source & Attribution

- **Title**: *Ramanujan subspace pursuit for signal periodic decomposition*
- **Author(s)**: Shi-Wen Deng, Ji-Qing Han
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1512.08112 (`arXiv:1512.08112v1`); arXiv cs.IT / math.IT (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, and algorithmic specifications in Sections 2–5 and the synthetic multi-period signal construction of Section 6.1 (Equation (63)) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Canonical carriers**: Finite-length real signals $\mathbf{x} \in \mathbb{R}^N$ are represented on the Euclidean inner product space `EuclideanSpace ℝ (Fin N)`, subspaces $\mathcal{P}_q, \mathcal{S}_q \subseteq \mathbb{R}^N$ as `Submodule ℝ (EuclideanSpace ℝ (Fin N))` with orthogonal projector `Submodule.starProjection`, circulant Ramanujan matrices via `Matrix.circulant` and `ZMod.intRamanujanSum` (`PaperLib.NumberTheory.DirichletCharacter.RamanujanSum`), and Euler's totient $\varphi(q)$ via `Nat.totient`.
- **Empirical benchmark plots**: The Monte Carlo simulation averages and NOISEX-92 signal-to-noise ratio benchmark curves in Section 6 are empirical evaluations rather than mathematical theorems; the analytical three-period cosine test signal (Equation (63)) and its Ramanujan subspace membership and projection recovery are formalized in `Papers.arxiv_1512_08112.PeriodicSimilarity`.
- **Formalization notes & statement discrepancies**: Seven boundary, rank, and divisibility refinements in `arXiv:1512.08112v1` (where compiled statements omit $q \mid N$ divisibility hypotheses or equal-norm histogram conditions, or involve a singular Gram matrix, together with finite-length signal guards $2q - 1 \le N$ for finite-length exact $q$-periodicity, $q \le N$ for strict inclusion in Lemma 1, $1 \le N$ in Corollary 1's dimension identity and MLE/EPM/FRSP exactness, and the benign weaker condition $\Phi(Q) \ge N$ vs. $\Phi(Q) > N$ in Theorem 3) are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Definitions 1–2, Equation (1)) | $q$-periodic and exactly $q$-periodic signals, multiple-period ambiguity, periodic extension, and the $q$-periodic subspace $\mathcal{P}_q \subseteq \mathbb{R}^N$ of dimension $q$ | `Papers.arxiv_1512_08112.Defs` (`IsPeriodicSignal`, `IsPeriodicSignal.mul_right`, `IsExactlyPeriodicSignal`, `IsExactlyPeriodicSeq`, `periodicExtend`, `periodicSubspace`, `mem_periodicSubspace_iff`, `finrank_periodicSubspace_of_le`) |
| Section 2.2 (Equation (6)) | Prime, prime-power, and prime-factorization product formulas for Ramanujan sums $c_q(n)$ and the $q = 12$ example | `Papers.arxiv_1512_08112.Defs` (`intRamanujanSum_prime`, `intRamanujanSum_prime_pow`, `intRamanujanSum_eq_prod_primeFactors`, `intRamanujanSum_twelve_values`) |
| Section 2.3 (Equation (8)) | Integer circulant Ramanujan matrix $\mathbf{B}_q$, orthogonal projector $\mathbf{P}_q = \mathbf{B}_q / q$, $\mathrm{rank}(\mathbf{B}_q) = \dim(\mathcal{S}_q) = \varphi(q)$, and exact $q$-periodicity of nonzero signals in $\mathcal{S}_q$ | `Papers.arxiv_1512_08112.Defs` (`ramanujanMatrix`, `ramanujanProjMatrix`, `ramanujanSubspaceBase`, `ramanujanSubspace`), `Papers.arxiv_1512_08112.Projection` (`ramanujanProjMatrix_isSymm`, `ramanujanProjMatrix_isIdempotentElem`, `toEuclideanLin_ramanujanProjMatrix_eq_starProjection`, `rank_ramanujanMatrix`, `finrank_ramanujanSubspaceBase`, `isExactlyPeriodicSignal_of_mem_ramanujanSubspace`) |
| Section 3 (Theorem 1, Equations (11)–(16)) | Stacked matrix $\mathbf{C}_{qM}$, block projector $\widetilde{\mathbf{P}}_q$ for $N = qM$, Theorem 1 (block-mean projection onto $\mathcal{S}_q$), and the zero-padded weighted block-mean operator for general $N$ | `Papers.arxiv_1512_08112.Projection` (`ramanujanStackedMatrix`, `ramanujanMulProjMatrix`, `toEuclideanLin_ramanujanMulProjMatrix_eq_starProjection`, `signalBlock`, `blockMean`, `starProjection_ramanujanSubspace_mul_eq_periodicExtend_blockMean`, `weightedBlockMeanProj`, `weightedBlockMeanProj_eq_starProjection_of_dvd`) |
| Section 4.1 (Definition 3, Theorem 2, Equations (20)–(22)) | Autocorrelation function $\varphi_{\mathbf{x}}(k)$, periodicity metric $P(\mathbf{x}_q, q)$, Theorem 2 ($P(\mathbf{x}_q, q) = \frac{N+q}{2q}\lVert\mathbf{x}_q\rVert^2$ for $q \mid N$), and general-length formula and two-sided bounds | `Papers.arxiv_1512_08112.Pursuit` (`acf`, `periodicityMetric`, `periodicityMetric_periodicExtend`, `periodicityMetric_eq_of_dvd`, `norm_sq_le_periodicityMetric`, `periodicityMetric_le_of_mem_periodicSubspace`) |
| Section 4.2 (Theorem 3, Equations (24)–(31)) | Completeness $\sum_{q=1}^Q \mathcal{S}_q = \mathbb{R}^N$ for $\Phi(Q) \ge N$, greedy RSP iteration, Pythagorean energy conservation, and Theorem 3 (exponential residual decay and $\ell^2$ vector/energy series decompositions) | `Papers.arxiv_1512_08112.OrthogonalDecomp` (`totientSum`, `iSup_ramanujanSubspace_Icc_eq_top_of_totient_sum_ge`, `exists_max_starProjection_norm_sq_pos_of_totient_sum_ge`), `Papers.arxiv_1512_08112.Pursuit` (`rspResidual`, `rspPeriod`, `rspComponent`, `rsp_partial_sum`, `rsp_energy_partial_sum`, `rsp_exponential_convergence`, `rsp_hasSum`, `rsp_energy_hasSum`) |
| Section 5.1 (Lemma 1, Theorem 4, Corollary 1, Equations (47)–(52)) | Lemma 1 ($\mathcal{S}_d \subseteq \mathcal{P}_q$ for $d \mid q$, equality iff $q = 1$), Theorem 4 ($\mathcal{S}_{d_1} \perp \mathcal{S}_{d_2}$ for distinct divisors when $q \mid N$), and Corollary 1 ($\mathcal{P}_q = \bigoplus_{d \mid q} \mathcal{S}_d$ and $\sum_{d \mid q} \varphi(d) = q$) | `Papers.arxiv_1512_08112.OrthogonalDecomp` (`ramanujanSubspace_le_periodicSubspace_of_dvd`, `ramanujanSubspace_eq_periodicSubspace_one`, `ramanujanSubspace_lt_periodicSubspace_of_dvd_of_one_lt`, `isOrtho_ramanujanSubspace_of_dvd_ne`, `iSup_ramanujanSubspace_divisors_eq_periodicSubspace`, `directSum_isInternal_ramanujanSubspace_divisors`, `periodicSubspace_eq_sum_starProjection`, `periodicSubspace_norm_sq_eq_sum_starProjection`) |
| Section 5.2 (Algorithms 1–2, Equations (53)–(54)) | MLE periodic energy, EPM exactness for $q \mid N$, FRSP equivalence with RSP and finite-step projection convergence in the divisor regime | `Papers.arxiv_1512_08112.FastPursuit` (`mlePeriodicEnergy`, `mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq`, `epmExactEnergy`, `epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq`, `frsp_eq_rsp_of_lcm_dvd`, `frsp_hasSum_starProjection_iSup_of_lcm_dvd`, `frsp_hasSum_of_mem_iSup_of_lcm_dvd`, `frspPeriodComponent_mem_ramanujanSubspace`, `sum_frspPeriodComponent_add_frspResidual`) |
| Section 5.3–6.1 (Equations (55), (59), (62), (63)) | Periodic energy spectrum, Hellinger and cosine Hellinger distances, periodic similarity, multi-period RSP/FRSP witnesses, and three-period synthetic signal | `Papers.arxiv_1512_08112.PeriodicSimilarity` (`periodicEnergySpectrum`, `periodicEnergyHist`, `hellingerHistogramDist`, `periodicHellingerDist`, `periodicCosineHellingerDist`, `periodicSimilarity`, `periodicCosineHellingerDist_mem_Icc_of_norm_eq`, `intendedDomain_rsp_witness`, `intendedDomain_frsp_lcm_witness`, `threePeriodSignal`) |
