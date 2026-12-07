# Formalization of `arXiv:1505.04050v1` — *$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Yaé Ulrich Gaba's paper *$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces*, built over `Mathlib` and the reusable quasi-pseudometric type library `PaperLib.Topology.MetricSpace.QuasiPseudometricType`.

## Formalization Notes

Source audited: `main.tex` (*$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces*, by Yaé Ulrich Gaba, `arXiv:1505.04050v1`, 2015-05-15; *Sohag J. Math.* **2**, No. 2, 51–55 (2015)).

**Compiled numbering note**: In `main.tex`, the `Proof.` environment shares the theorem counter (`dfn`), so each Section 2 proof increments the numbering after Theorem 2.6 (giving Proof 2.7, Corollary 2.8, Corollary 2.9, Proof 2.10, Remark 2.11, Theorem 2.12, Proof 2.13, Corollary 2.14, Corollary 2.15, Corollary 2.16, Theorem 2.17, and Proof 2.18). All citations and declaration names below use these exact compiled numbers.

During formalization of Sections 1–2, five statement discrepancies were identified in Section 2 (alongside the literal right-completeness convention in Definition 1.8 and the final sentence of Remark 2.11). Each is documented below with a compiling Lean counterexample on genuine carriers satisfying every standing and local hypothesis of the stated result, together with the amended statement proved in `Papers/arxiv_1505_04050/FixedPoint.lean`.

---

### 1. Corollary 2.8 — Left vs. Conjugate Right $K$-Completeness and $\tau_{D^{-1}}$-Hausdorffness

1. **Source location**:
   `main.tex`, Section 2, Corollary 2.8, lines 256–270 (with Definition 1.8, lines 140–142):
   > Let $(X, D, K)$ be a Hausdorff left $K$-complete $T_0$-quasi-pseudometric type space. ... (i) $f$ is $D^{-1}$-sequentially continuous; (ii) there exists $x_0 \in X$ such that $\alpha(fx_0, x_0) \ge C_\alpha$ and $\beta(fx_0, x_0) \le C_\beta$. Then $f$ has a fixed point.

2. **Mathematical explanation**:
   Because condition (ii) initiates admissibility at $(f x_0, x_0)$ rather than $(x_0, f x_0)$, the Picard orbit $x_n = f^n x_0$ satisfies $D(x_{n+1}, x_n) \le (C_\beta / C_\alpha) D(x_n, x_{n-1})$ and is **right** $K$-Cauchy, not necessarily left $K$-Cauchy. Left $K$-completeness does not ensure convergence of right $K$-Cauchy sequences; moreover, combining the $D^{-1}$-convergence of $x_n \to x^*$ with $D^{-1}$-sequential continuity ($f x_n \xrightarrow{D^{-1}} f x^*$) requires uniqueness of $D^{-1}$-limits, i.e., Hausdorffness of $\tau_{D^{-1}}$ rather than $\tau_D$.
   - On $X = \mathbb{N}$ with $K = 1$ and $D(m, n) = 0$ ($m = n$), $1$ ($m < n$), $2^{-n} - 2^{-m}$ ($m > n$), the forward topology $\tau_D$ is discrete (hence both $\tau_D$-Hausdorff and left $1$-complete, and in fact $\tau_{D^{-1}}$ is Hausdorff and $D$ is bicomplete), while $f(n) = n + 1$ with $\alpha(m, n) = \mathbf{1}_{n < m}$, $\beta \equiv 1/2$, $C_\alpha = 1$, $C_\beta = 1/2$ satisfies every hypothesis of Corollary 2.8 (including $D^{-1}$-sequential continuity and seed $x_0 = 0$) yet has no fixed point.
   - Separately, on $X = \mathbb{N} \oplus \mathrm{Bool}$ with $D(\mathrm{inl}\,m, \mathrm{inl}\,n) = |2^{-m} - 2^{-n}|$, $D(\mathrm{inl}\,m, \mathrm{inr}\,b) = 2^{-m}$, $D(\mathrm{inr}\,b, \mathrm{inl}\,n) = 1$, and discrete $1$ between $\mathrm{inr}$ points, $(X, D, 1)$ satisfies both $\tau_D$-Hausdorffness and conjugate right $K$-completeness (`IsRightKCompleteInv`), yet $\tau_{D^{-1}}$ fails to be Hausdorff ($n \mapsto \mathrm{inl}\,n$ $D^{-1}$-converges to both $\mathrm{inr}\,\mathrm{true}$ and $\mathrm{inr}\,\mathrm{false}$), and $f(\mathrm{inl}\,m) = \mathrm{inl}(m+1)$, $f(\mathrm{inr}\,b) = \mathrm{inr}(\neg b)$ satisfies all literal assumptions while admitting no fixed point.

3. **Compiling Lean counterexamples** (`Papers/arxiv_1505_04050/Errata.lean`):
   - `Papers.arxiv_1505_04050.erratum_cor2_8_leftComplete_counterexample` (left $K$-complete $\mathbb{N}$ example).
   - `Papers.arxiv_1505_04050.erratum_cor2_8_not_dualT2_counterexample` (conjugate right $K$-complete + $\tau_D$-Hausdorff $\mathbb{N} \oplus \mathrm{Bool}$ example).

4. **Amended statement** (`Papers/arxiv_1505_04050/FixedPoint.lean`):
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_isDInvSequentiallyContinuous` replaces left $K$-completeness and $\tau_D$-Hausdorffness with conjugate right $K$-completeness (`Papers.arxiv_1505_04050.IsRightKCompleteInv D`) and $\tau_{D^{-1}}$-Hausdorffness (`@T2Space X (Metric.weakMetricTopology (QuasiUniformity.dualPremetric D))`).

---

### 2. Corollary 2.14 — Literal Right-Completeness (Definition 1.8) and $\tau_{D^{-1}}$-Hausdorffness

1. **Source location**:
   `main.tex`, Section 1, Definition 1.8 (lines 140–142), and Section 2, Corollary 2.14 (lines 342–356):
   - Definition 1.8 defines $(X, D, K)$ to be *right-complete* when every right $K$-Cauchy sequence is **$D$-convergent** (`IsRightKCompleteLit`).
   - Corollary 2.14 assumes $(X, D, K)$ is a "Hausdorff right $K$-complete $T_0$-quasi-pseudometric type space" and assumes subsequence admissibility along **$D^{-1}$-convergent** sequences $x_n \xrightarrow{D^{-1}} x$.

2. **Mathematical explanation**:
   Under the literal Definition 1.8 convention, a right $K$-Cauchy Picard sequence $(x_n)$ only yields a $D$-limit $x^*$ ($D(x^*, x_n) \to 0$), which need not satisfy $x_n \xrightarrow{D^{-1}} x^*$ ($D(x_n, x^*) \to 0$) required by condition (ii) of Corollary 2.14. Moreover, as in Corollary 2.8, the Hausdorff assumption must apply to $\tau_{D^{-1}}$.
   - On $X = \mathrm{Option}\,\mathbb{N}$ extending `erratumNatDist` with $D(\mathrm{none}, \mathrm{some}\,n) = 2^{-n}$ and $D(\mathrm{some}\,m, \mathrm{none}) = 1$, every right $1$-Cauchy sequence is $D$-convergent (`IsRightKCompleteLit`) and both $\tau_D$ and $\tau_{D^{-1}}$ are Hausdorff; taking $f(\mathrm{none}) = \mathrm{some}\,0$, $f(\mathrm{some}\,n) = \mathrm{some}(n+1)$, $\alpha(\mathrm{none}, \mathrm{none}) = 1$, $\alpha(\mathrm{some}\,m, \mathrm{some}\,n) = \mathbf{1}_{n \le m}$, and $\beta \equiv 1/2$ satisfies every hypothesis of Corollary 2.14 under literal Definition 1.8 while $f$ has no fixed point.
   - Under conjugate right $K$-completeness (`IsRightKCompleteInv`), `erratumSumDist` on $\mathbb{N} \oplus \mathrm{Bool}$ also shows that $\tau_D$-Hausdorffness without $\tau_{D^{-1}}$-Hausdorffness fails Corollary 2.14.

3. **Compiling Lean counterexamples** (`Papers/arxiv_1505_04050/Errata.lean`):
   - `Papers.arxiv_1505_04050.erratum_cor2_14_rightCompleteLit_counterexample` (`Option ℕ` counterexample to literal `IsRightKCompleteLit`).
   - `Papers.arxiv_1505_04050.erratum_cor2_14_not_dualT2_counterexample` (`ℕ ⊕ Bool` counterexample without $\tau_{D^{-1}}$-Hausdorffness).

4. **Amended statement** (`Papers/arxiv_1505_04050/FixedPoint.lean`):
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible_dual` uses `Papers.arxiv_1505_04050.IsRightKCompleteInv D` ($D^{-1}$-convergence of right $K$-Cauchy sequences) and `@T2Space X (Metric.weakMetricTopology (QuasiUniformity.dualPremetric D))`.

---

### 3. Corollary 2.15 — All-Pairs vs. Consecutive-Pair Subsequence Antecedent

1. **Source location**:
   `main.tex`, Section 2, Corollary 2.15, condition (ii), lines 359–373:
   > (ii) if $(x_n)$ is a sequence in $X$ such that $\alpha(x_m, x_n) \ge C_\alpha$ and $\beta(x_m, x_n) \le C_\beta$ for all $n, m \in \mathbb{N}$ and $x_n \xrightarrow{D^s} x$, then there exists a subsequence $(x_{n(k)})$ of $(x_n)$ such that $\alpha(x, x_{n(k)}) \ge C_\alpha$ and $\beta(x, x_{n(k)}) \le C_\beta$ for all $k$.

2. **Mathematical explanation**:
   $(C_\alpha, C_\beta)$-admissibility propagates along the Picard orbit $x_n = f^n x_0$ only for **consecutive** pairs $(x_n, x_{n+1})$ (and by symmetry $(x_{n+1}, x_n)$), not for arbitrary non-consecutive pairs $(x_m, x_n)$ ($m, n \in \mathbb{N}$). Requiring $\alpha(u_m, u_n) \ge C_\alpha$ for all $m, n \in \mathbb{N}$ in the antecedent of (ii) restricts the sequences to which (ii) applies and therefore makes (ii) too weak to detect the Picard orbit.
   - On $(\mathbb{R}, \mathrm{dist}, 1)$ (bicomplete), take $f(x) = x/2$ for $x > 0$ and $f(x) = 1$ for $x \le 0$, $\alpha(x, y) = 1$ if $x, y > 0$ and $x \in \{y, 2y, y/2\}$ (else $0$), $\beta \equiv 1/2$, $C_\alpha = 1$, $C_\beta = 1/2$. Both $\alpha$ and $\beta$ are symmetric, $x_0 = 1$ gives the seed, any convergent sequence satisfying $\alpha(u_m, u_n) \ge 1$ for all $m, n$ takes values in a two-point set $\{a, 2a\}$ and is eventually constant (hence trivially satisfies the conclusion of (ii)), yet $f$ has no fixed point.

3. **Compiling Lean counterexample** (`Papers/arxiv_1505_04050/Errata.lean`):
   - `Papers.arxiv_1505_04050.erratum_cor2_15_allPairs_counterexample`.

4. **Amended statement** (`Papers/arxiv_1505_04050/FixedPoint.lean`):
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_symm` restricts the antecedent of (ii) to consecutive pairs `(u n, u (n + 1))`.

---

### 4. Corollary 2.16 (and Remark 2.11) — $\min$ vs. $\max$ on $\beta$ and All-Pairs Antecedent

1. **Source location**:
   `main.tex`, Section 2, Corollary 2.16, lines 377–390, and Remark 2.11, final sentence, line 298:
   - Corollary 2.16(i)–(ii) writes $\min\{\beta(f x_0, x_0), \beta(x_0, f x_0)\} \le C_\beta$, $\min\{\beta(x_m, x_n), \beta(x_n, x_m)\} \le C_\beta$ for all $n, m \in \mathbb{N}$, and $\min\{\beta(x, x_{n(k)}), \beta(x_{n(k)}, x)\} \le C_\beta$.
   - Remark 2.11, final sentence writes $\min\{\beta(x_0, f x_0), \beta(f x_0, x_0)\} \le C_\beta$ as a restatement of $\beta(x_0, f x_0) \le C_\beta$ and $\beta(f x_0, x_0) \le C_\beta$.

2. **Mathematical explanation**:
   Bounding $\min(a, b) \le C_\beta$ ensures the upper bound in only one direction, whereas bicomplete propagation requires **both** directions ($\max(a, b) \le C_\beta$). In addition, Corollary 2.16(ii) inherits the non-consecutive all-pairs (`∀ m n`) antecedent of Corollary 2.15.
   - On $(\mathbb{R}, \mathrm{dist}, 1)$ with symmetric $\alpha, \beta$ above, the all-pairs antecedent fails even though $\min = \max$.
   - On $(\mathbb{N}, \text{erratumNatDist}, 1)$ (whose symmetrization `symmetrizeDist erratumNatDist` is discrete off the diagonal, hence bicomplete and $D^s$-sequentially continuous for $f(n) = n + 1$), taking $\alpha \equiv 1$, $\beta(m, n) = \mathbf{1}_{n \le m} \cdot \tfrac{1}{2} + \mathbf{1}_{m < n} \cdot 1$, $C_\alpha = 1$, $C_\beta = 1/2$ satisfies $\min\{\beta(1, 0), \beta(0, 1)\} = 1/2 \le C_\beta$, $D^s$-sequential continuity (counterexample to the final sentence of Remark 2.11), and both consecutive-pair and all-pair $\min$-on-$\beta$ subsequence admissibility, yet $f(n) = n + 1$ has no fixed point.

3. **Compiling Lean counterexamples** (`Papers/arxiv_1505_04050/Errata.lean`):
   - `Papers.arxiv_1505_04050.erratum_cor2_16_allPairs_counterexample` (all-pairs discrepancy on `ℝ`).
   - `Papers.arxiv_1505_04050.erratum_cor2_16_minBeta_counterexample` ($\min$-on-$\beta$ discrepancy on `ℕ`, covering both Corollary 2.16 and Remark 2.11 line 298).

4. **Amended statement** (`Papers/arxiv_1505_04050/FixedPoint.lean`):
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_both_dirs` uses `max` on $\beta$ in (i) and (ii) and restricts the antecedent of (ii) to consecutive pairs `(u (n + 1), u n)` and `(u n, u (n + 1))` (and `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_both_dirs` formalizes the first two sentences of Remark 2.11).

---

### 5. Theorem 2.17 — Reversed Consecutive-Pair Order in (i) vs. (ii)

1. **Source location**:
   `main.tex`, Section 2, Theorem 2.17, lines 403–417:
   - Condition (i) assumes $\alpha(x_0, f x_0) \ge C_\alpha$ and $\beta(x_0, f x_0) \le C_\beta$, while condition (ii) assumes $\alpha(x_{n+1}, x_n) \ge C_\alpha$ and $\beta(x_{n+1}, x_n) \le C_\beta$ for all $n \ge 0$ in its antecedent.
   - (Note also the minor wording slip "quasi-pseudometric space" for "quasi-pseudometric type space" on line 404 when writing $(X, D, K)$ and admissibility w.r.t. $K$.)

2. **Mathematical explanation**:
   When $\alpha$ or $\beta$ is not symmetric, seeding $(x_0, f x_0)$ propagates admissibility to $(x_n, x_{n+1})$, not $(x_{n+1}, x_n)$, so condition (ii) need not apply to the Picard orbit $(x_n)$.
   - On $(\mathbb{R}, \mathrm{dist}, 1)$ (bicomplete), take $f(x) = x/2$ for $x > 0$ and $f(x) = 1$ for $x \le 0$, $\alpha(x, y) = \mathbf{1}_{0 < x \land y = x / 2}$, $\beta \equiv 1/2$, $C_\alpha = 1$, $C_\beta = 1/2$. Then $x_0 = 1$ satisfies $\alpha(x_0, f x_0) = 1$; any sequence satisfying $\alpha(u_{n+1}, u_n) \ge 1$ for all $n \in \mathbb{N}$ obeys $u_{n+1} = 2 u_n$ with $u_0 > 0$ and cannot converge in $\mathbb{R}$, so condition (ii) holds vacuously while $f$ has no fixed point.

3. **Compiling Lean counterexample** (`Papers/arxiv_1505_04050/Errata.lean`):
   - `Papers.arxiv_1505_04050.erratum_thm2_17_reversedOrder_counterexample`.

4. **Amended statements** (`Papers/arxiv_1505_04050/FixedPoint.lean`):
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_left` aligns condition (ii) to `(u n, u (n + 1))` matching condition (i) `(x₀, f x₀)`.
   - `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_right` aligns condition (i) to `(f x₀, x₀)` matching condition (ii) `(u (n + 1), u n)`.

## Source & Attribution

- **Title**: *$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces*
- **Author**: Yaé Ulrich Gaba
- **Copyright**: Copyright © 2015 Yaé Ulrich Gaba (retained under the license below)
- **Source**: [https://arxiv.org/abs/1505.04050](https://arxiv.org/abs/1505.04050) (`arXiv:1505.04050v1`, dated `2015-05-15`; published in *Sohag J. Math.* **2**, No. 2, 51–55 (2015); source file `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source paper is provided without warranties under Sections 5–6 of the Creative Commons Attribution 3.0 Unported license ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications & Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1505_04050/*.lean` and `README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, examples, lemmas, theorems, and corollaries into Lean 4 and supplying compiling counterexamples and repaired formulations for five Section 2 statement discrepancies. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Verification Status

- **Scope**: Formalizes all mathematical definitions, remarks, examples, lemmas, theorems, and corollaries in Sections 1–2 of `main.tex` (with amended statements for five Section 2 statement discrepancies documented in `## Formalization Notes`), together with concrete intended-domain non-vacuity witnesses on an infinite strictly asymmetric $K = 2$ space and on the paper's three-point $K = 2$ example.
- **Verification**: Every declaration is proved under standard Lean axioms with zero `sorry` and zero custom axioms.

## Mathematical Overview & Module Breakdown

1. **Reusable Foundations (`PaperLib.Topology.MetricSpace.QuasiPseudometricType`)**:
   - Finite chain sums `QuasiUniformity.chainSum`, quasi-pseudometric type spaces `QuasiUniformity.IsQuasiPseudometricType`, $T_0$-quasi-pseudometric type spaces `QuasiUniformity.IsT0QuasiPseudometricType`, symmetric metric type spaces `Metric.IsMetricType`, conjugates `QuasiUniformity.dualPremetric`, symmetrizations `Metric.symmetrizeDist`, directional convergence `QuasiUniformity.DConverges`, sequential continuity `QuasiUniformity.IsDSequentiallyContinuous`, bicompleteness `QuasiUniformity.IsBicomplete`, weighted chain bounds, and induced forward-ball topologies `Metric.weakMetricTopology`.
2. **Preliminaries (`Papers/arxiv_1505_04050/Preliminaries.lean`)**:
   - Three-point asymmetric $K = 2$ $T_0$-quasi-pseudometric type `Papers.arxiv_1505_04050.GabaThreePoint` (`Papers.arxiv_1505_04050.gabaExDist`), failing $K = 1$ and symmetry (Example 1.3).
   - Bidirectional $D^s$-Cauchy sequences `Papers.arxiv_1505_04050.IsDsCauchy` and equivalence with simultaneous left and right $K$-Cauchyness (Definition 1.5, Remark 1.6).
   - Literal vs. conjugate right $K$-completeness (`Papers.arxiv_1505_04050.IsRightKCompleteLit`, `Papers.arxiv_1505_04050.IsRightKCompleteInv`, Definition 1.8).
3. **Fixed Point Theorems (`Papers/arxiv_1505_04050/FixedPoint.lean`)**:
   - $(C_\alpha, C_\beta)$-admissibility w.r.t. $K > 0$ (`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`, Definition 2.2), duality, and orbit invariance.
   - Left and right $K$-Cauchy criteria for ratio contractions $\lambda \in [0, 1/K)$ (`Papers.arxiv_1505_04050.isLeftKCauchy_of_ratio_contraction`, `Papers.arxiv_1505_04050.isRightKCauchy_of_ratio_contraction`, Lemmas 2.4–2.5).
   - Fixed point theorems via directional sequential continuity (Theorem 2.6, amended Corollary 2.8, Corollary 2.9, Remark 2.11), subsequence admissibility along convergent sequences (Theorem 2.12, amended Corollaries 2.14–2.16), and symmetrized $D^s$-contractions (amended Theorem 2.17, both order alignments).
4. **Statement Discrepancy Counterexamples (`Papers/arxiv_1505_04050/Errata.lean`)**:
   - Genuine-carrier counterexamples (`ℕ`, `ℕ ⊕ Bool`, `Option ℕ`, and `ℝ`) demonstrating necessity of each repair in Corollaries 2.8, 2.14, 2.15, 2.16, Remark 2.11 (final sentence), and Theorem 2.17.
5. **Intended-Domain Witnesses (`Papers/arxiv_1505_04050/Witnesses.lean`)**:
   - Axiom `(D3)` derivation `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_of_d3` (Remark 1.2, item 3).
   - Infinite, strictly asymmetric $K = 2$ (failing $K = 1$) carrier `Papers.arxiv_1505_04050.asymTwoScaleDist` on $\mathbb{R}$, jointly inhabiting and invoking every Section 2 fixed point theorem with non-constant asymmetric/symmetric weights and non-contractive continuous (`witnessContMap`) and discontinuous (`witnessDiscontMap`) self-maps, alongside a Theorem 2.6 witness on `GabaThreePoint` (`witness_gabaThreePoint_thm2_6`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. 1.1 (lines 51–59) | `QuasiPseudometricType` | `IsQuasiPseudometricType`, `IsT0QuasiPseudometricType`, `chainSum` |
| Sec. 1, Rem. 1.2 (lines 62–75) | `QuasiPseudometricType`, `Witnesses` | `dualPremetric`, `isMetricType_symmetrizeDist`, `isT0QuasiPseudometricType_of_d3`, `isQuasiPseudometricType_one_iff`, `mono_const` |
| Sec. 1, Ex. 1.3 (lines 77–84) | `Preliminaries` | `GabaThreePoint`, `gabaExDist`, `isT0QuasiPseudometricType_two_gabaExDist`, `not_isQuasiPseudometricType_one_gabaExDist`, `not_symm_gabaExDist` |
| Sec. 1, Def. 1.4 (lines 91–111) | `QuasiPseudometricType` | `DConverges`, `dConverges_dualPremetric_iff`, `dConverges_symmetrizeDist_iff` |
| Sec. 1, Def. 1.5–Rem. 1.6 (lines 115–134) | `Preliminaries` | `Metric.IsWeakCauchy`, `IsDsCauchy`, `isDsCauchy_iff_left_and_right` |
| Sec. 1, Def. 1.7–1.9 (lines 136–148) | `QuasiPseudometricType`, `Preliminaries` | `Metric.IsWeakComplete`, `IsRightKCompleteLit`, `IsRightKCompleteInv`, `IsBicomplete` |
| Sec. 2, Def. 2.1–2.2 (lines 166–179) | `QuasiPseudometricType`, `FixedPoint` | `IsDSequentiallyContinuous`, `IsCAlphaBetaAdmissible`, `IsCAlphaBetaAdmissible.dual`, `alpha_iterate`, `beta_iterate` |
| Sec. 2, Lem. 2.3 (lines 183–188) | `QuasiPseudometricType` | `IsQuasiPseudometricType.dist_le_weighted_chain_sum`, `dist_le_sum_pow_succ_mul` |
| Sec. 2, Lem. 2.4–2.5 (lines 191–209) | `FixedPoint` | `isLeftKCauchy_of_ratio_contraction`, `isRightKCauchy_of_ratio_contraction` |
| Sec. 2, Thm. 2.6 (lines 217–231) | `FixedPoint`, `Witnesses` | `exists_fixedPt_of_isDSequentiallyContinuous`, `witness_thm2_6_asymTwoScaleDist`, `witness_gabaThreePoint_thm2_6` |
| Sec. 2, Cor. 2.8 (lines 256–270, repaired) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_isDInvSequentiallyContinuous`, `erratum_cor2_8_leftComplete_counterexample`, `erratum_cor2_8_not_dualT2_counterexample`, `witness_cor2_8_asymTwoScaleDist` |
| Sec. 2, Cor. 2.9 & Rem. 2.11 (lines 276–299) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_bicomplete_symm`, `exists_fixedPt_of_bicomplete_both_dirs`, `erratum_cor2_16_minBeta_counterexample`, `witness_cor2_9_asymTwoScaleDist`, `witness_rem2_11_asymTwoScaleDist` |
| Sec. 2, Thm. 2.12 (lines 310–324) | `FixedPoint`, `Witnesses` | `exists_fixedPt_of_subseq_admissible`, `witness_thm2_12_asymTwoScaleDist` |
| Sec. 2, Cor. 2.14 (lines 342–356, repaired) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_subseq_admissible_dual`, `erratum_cor2_14_rightCompleteLit_counterexample`, `erratum_cor2_14_not_dualT2_counterexample`, `witness_cor2_14_asymTwoScaleDist` |
| Sec. 2, Cor. 2.15 (lines 359–373, repaired) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_bicomplete_subseq_symm`, `erratum_cor2_15_allPairs_counterexample`, `witness_cor2_15_asymTwoScaleDist` |
| Sec. 2, Cor. 2.16 (lines 377–390, repaired) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_bicomplete_subseq_both_dirs`, `erratum_cor2_16_allPairs_counterexample`, `erratum_cor2_16_minBeta_counterexample`, `witness_cor2_16_asymTwoScaleDist` |
| Sec. 2, Thm. 2.17 (lines 403–417, repaired) | `FixedPoint`, `Errata`, `Witnesses` | `exists_fixedPt_of_bicomplete_symmetrize_contraction_left`, `exists_fixedPt_of_bicomplete_symmetrize_contraction_right`, `erratum_thm2_17_reversedOrder_counterexample`, `witness_thm2_17_left_asymTwoScaleDist`, `witness_thm2_17_right_asymTwoScaleDist` |
