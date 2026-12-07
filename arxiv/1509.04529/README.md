# Lacunary Statistical Convergence of Order $\beta$ in Difference Sequences of Fuzzy Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source citations below refer to the compiled LaTeX preprint `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`, dated `2015-09-15`).

### 1. Omitted Modulus Function $f$ in the Displayed Definition of $w_p^\beta(\theta, f, F, \Delta^m)$ (`Section 3, Definition 3.1`, lines 866–877)

- **Source statement**: `Definition 3.1` introduces a modulus function $f : [0, \infty) \to [0, \infty)$ and denotes the resulting sequence space by $w_p^\beta(\theta, f, F, \Delta^m)$, but the displayed equation on lines 873–877 omits $f$ and prints
  $$w_p^\beta(\theta, f, F, \Delta^m) = \left\{ x = (x_k) : \lim_{r \to \infty} \frac{1}{h_r^\beta} \sum_{k \in I_r} [d(\Delta^m X_k, X_0)]^{p_k} = 0, \text{ for some } X_0 \right\}.$$
  In the proof of `Theorem 3.2` immediately below (lines 907–914), the paper uses the modulus-composed sum $\frac{1}{h_r^\beta} \sum_{k \in I_r} [f(d(\Delta^m X_k, X_0))]^{p_k}$.
- **Counterexample under the literal display**: If $f$ is omitted as in the displayed formula (`IsLiteralVarExpLacunaryDiffSummableTo` and `literalVarExpLacunaryDiffSpace` in [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean)), then `Theorem 3.3` ($S_\theta^\beta(F, \Delta^m) \subseteq w_p^\beta(\theta, f, F, \Delta^m)$ for bounded $f$) does not hold. In [`Modulus.lean`](Papers/arxiv_1509_04529/Modulus.lean), `literalCounterexampleSeq` defines the sequence of crisp real fuzzy numbers taking value $2^r$ at $k = 2^r$ ($r \ge 1$) and $0$ otherwise. For $\theta = (2^r)$, $\beta = 1$, $m = 0$, $p_k = 1$, and the bounded rational modulus $f(x) = x / (1 + x)$:
  - `literalCounterexampleSeq_mem_lacunaryStatDiffSpace` proves `literalCounterexampleSeq ∈ lacunaryStatDiffSpace LacunaryIndexSeq.dyadic 1 0` (with limit $0$, since at most one index per dyadic block $(2^{r-1}, 2^r]$ is nonzero);
  - `literalCounterexampleSeq_mem_modulusLacunaryDiffSpace` proves membership in the intended modulus space `modulusLacunaryDiffSpace LacunaryIndexSeq.dyadic ModulusFun.bddRational (fun _ ↦ 1) 1 0`;
  - `literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace` proves `literalCounterexampleSeq ∉ literalVarExpLacunaryDiffSpace LacunaryIndexSeq.dyadic (fun _ ↦ 1) 1 0`, because for any candidate limit $X_0$, the single term at $k = 2^r$ contributes $(2^r - d(0, X_0)) / 2^{r-1} \to 2 \ne 0$.
- **Formalized statement**: `IsModulusLacunaryDiffSummableTo` and `modulusLacunaryDiffSpace` in [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) include the modulus composition $[f(d(\Delta^m X_k, X_0))]^{p_k}$, under which `Theorem 3.2`, `Theorem 3.3`, and `Theorem 3.4` hold and are proved in [`Modulus.lean`](Papers/arxiv_1509_04529/Modulus.lean).

### 2. Complex Scalar Multiplier $c \in \mathbb{C}$ on Real Fuzzy Numbers (`Section 2, Theorem 2.3(i)`, lines 344–346)

- **Source statement**: `Section 1` (lines 120–165) defines real fuzzy numbers $X : \mathbb{R} \to [0, 1]$ in $L(\mathbb{R})$ with compact real $\alpha$-level sets $[X]^\alpha = [u_1^\alpha, v_1^\alpha] \subseteq \mathbb{R}$ and real-interval arithmetic ($X + Y$, $X - Y$, $X \cdot Y$). `Theorem 2.3(i)` writes $c \in \mathbb{C}$ in place of $c \in \mathbb{R}$.
- **Formalized statement**: `IsLacunaryStatDiffConvergentTo.smul` in [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) states and proves scalar homogeneity for real scalars $c \in \mathbb{R}$ using real scalar multiplication on `FuzzyNumber`.

### 3. Upper Endpoint Exponent in the `Theorem 2.7` Witness Level Set (`Section 2`, line 541)

- **Source statement**: In the strictness example following `Theorem 2.7` (lines 513–545), $X_k$ equals the triangular fuzzy number with $\alpha$-level set $[2 + 2\alpha, 6 - 2\alpha]$ off positive squares $k = n^2$. Its first Minkowski difference has $\alpha$-level set
  $$[(2 + 2\alpha) - (6 - 2\alpha), (6 - 2\alpha) - (2 + 2\alpha)] = [4(\alpha - 1), 4(1 - \alpha)],$$
  and by induction on $m \ge 1$ the constant-tail limit $X_0$ satisfies $[X_0]^\alpha = [2^{m+1}(\alpha - 1), 2^{m+1}(1 - \alpha)]$. Line 541 prints $[2^{m+1}(\alpha - 1), 2^m(1 - \alpha)]$ with exponent $m$ instead of $m + 1$ on the upper endpoint.
- **Formalized statement**: `squareWitnessLimit_levelSet` in [`StrongWitnesses.lean`](Papers/arxiv_1509_04529/StrongWitnesses.lean) proves the symmetric $\alpha$-level interval $[2^{m+1}(\alpha - 1), 2^{m+1}(1 - \alpha)]$, and `squareWitnessSeq_isLacunaryStatDiffConvergentTo` together with `squareWitnessSeq_not_mem_strongLacunaryDiffSpace` establish the strict inclusion $N_{2^r}^\beta(1, F, \Delta^m) \subsetneq S_{2^r}^\beta(F, \Delta^m)$ for $1/2 < \beta \le 1$.

## Source & Attribution

- **Title**: *Lacunary statistical convergence of order $\beta$ in difference sequences of fuzzy numbers*
- **Author(s)**: Hıfsı Altınok, Damla Yağdıran
- **Copyright**: Copyright © 2015 Hıfsı Altınok, Damla Yağdıran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.04529 (`arXiv:1509.04529v1`, dated `2015-09-15`); arXiv `math.FA` (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This repository formalizes all definitions, lemmas, propositions, theorems, corollaries, and explicit triangular fuzzy-number sequence counterexamples in Sections 1–3 of `arXiv:1509.04529v1` (`hfs-dam-tez1.tex`).

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.
- **Canonical carriers**: Real fuzzy numbers are represented by `FuzzyNumber` (`PaperLib.Analysis.FuzzyNumber.{Defs,Arithmetic,Metric}`), equipped with $\alpha$-level intervals, Minkowski addition/subtraction, real scalar multiplication, and the supremum Hausdorff level metric. Iterated sequence differences $\Delta^m$, modulus functions, lacunary index sequences $\theta = (k_r)$, and order-$\beta$ statistical / strong Cesàro / lacunary convergence predicates are stated on `Function.iterSeqDiff`, `ModulusFun`, `LacunaryIndexSeq`, and the `Filter` predicates in `PaperLib.Analysis.LacunaryStatistical.{Modulus,Basic,Inclusions}`.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_1509_04529` across the modules under `Papers/arxiv_1509_04529/`.

## Module & Section Correspondence

| Source Reference (`arXiv:1509.04529v1`) | Lean Module | Key Declarations (`Papers.arxiv_1509_04529`) |
| --- | --- | --- |
| Section 1 ($L(\mathbb{R})$, $S^\beta(F)$, $\Delta^m$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `FuzzyNumber`, `IsOrderStatDiffConvergentTo`, `orderStatDiffSpace`, `statDiffSpace`, `Function.iterSeqDiff` |
| Section 2, `Definition 2.1` ($S_\theta^\beta(F, \Delta^m)$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `IsLacunaryStatDiffConvergentTo`, `lacunaryStatDiffSpace`, `lacunaryStatDiffSpace_dyadic_eq`, `lacunaryStatDiffSpace_dyadic_one_eq` |
| Section 2, `Lemma 2.2` ($\theta$-density of order $\beta$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `lacunaryOrderUpperDensity`, `lacunaryOrderUpperDensity_def`, `lacunaryOrderUpperDensity_antitone`, `lacunary_limit_le_of_le` |
| Section 2, Post-`Lemma 2.2` ($\beta > 1$ non-uniqueness) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean), [`StatisticalWitnesses.lean`](Papers/arxiv_1509_04529/StatisticalWitnesses.lean) | `IsLacunaryStatDiffConvergentTo.order_one`, `altOddEvenSeq`, `iterSeqDiff_altOddEvenSeq_zero_ne_one`, `altOddEvenSeq_isLacunaryStatDiffConvergentTo_both` |
| Section 2, `Theorem 2.3` (uniqueness & linearity) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `IsLacunaryStatDiffConvergentTo.unique`, `IsLacunaryStatDiffConvergentTo.smul`, `IsLacunaryStatDiffConvergentTo.add` |
| Section 2, `Definition 2.4` ($N_\theta^\beta(p, F, \Delta^m)$, $w_p^\beta(F, \Delta^m)$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `IsStrongLacunaryDiffSummableTo`, `strongLacunaryDiffSpace`, `IsStrongCesaroDiffSummableTo`, `strongCesaroDiffSpace`, `strongCesaroZeroDiffSpace`, `strongLacunaryDiffSpace_dyadic_eq` |
| Section 2, `Theorem 2.5` ($S_\theta^\beta(F, \Delta^m) \subsetneq S_\theta^\gamma(F, \Delta^m)$) | [`Inclusions.lean`](Papers/arxiv_1509_04529/Inclusions.lean), [`StatisticalWitnesses.lean`](Papers/arxiv_1509_04529/StatisticalWitnesses.lean) | `IsLacunaryStatDiffConvergentTo.mono_order`, `lacunaryStatDiffSpace_subset_of_le`, `lacunaryStatDiffSpace_ssubset`, `cubeWitnessSeq`, `cubeWitnessLimit_levelSet` |
| Section 2, `Corollary 2.6` ($S_\theta^\beta(F, \Delta^m) \subseteq S_\theta(F, \Delta^m)$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `lacunaryStatDiffSpace_subset_one` |
| Section 2, `Theorem 2.7` ($N_\theta^\beta(p, F, \Delta^m) \subsetneq S_\theta^\gamma(F, \Delta^m)$) | [`Inclusions.lean`](Papers/arxiv_1509_04529/Inclusions.lean), [`StrongWitnesses.lean`](Papers/arxiv_1509_04529/StrongWitnesses.lean) | `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`, `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace`, `strongLacunaryDiffSpace_ssubset_lacunaryStatDiffSpace`, `squareWitnessSeq`, `squareWitnessLimit_levelSet` |
| Section 2, `Corollary 2.8` (strong-to-statistical corollaries) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_self`, `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_one`, `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_self`, `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_one` |
| Section 2, `Theorem 2.9` ($S^\beta(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$) | [`LacunaryCesaro.lean`](Papers/arxiv_1509_04529/LacunaryCesaro.lean) | `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo`, `orderStatDiffSpace_subset_lacunaryStatDiffSpace` |
| Section 2, `Theorem 2.10` ($S(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$) | [`LacunaryCesaro.lean`](Papers/arxiv_1509_04529/LacunaryCesaro.lean) | `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo_of_one`, `statDiffSpace_subset_lacunaryStatDiffSpace` |
| Section 2, `Theorem 2.11` ($S_\theta^\beta(F, \Delta^m) \subseteq S(F, \Delta^m)$) | [`LacunaryCesaro.lean`](Papers/arxiv_1509_04529/LacunaryCesaro.lean) | `IsLacunaryStatDiffConvergentTo.isOrderStatDiffConvergentTo_one`, `lacunaryStatDiffSpace_subset_statDiffSpace` |
| Section 2, `Theorem 2.12` ($N_\theta^\beta(p, F, \Delta^m) \subsetneq N_\theta^\gamma(p, F, \Delta^m)$) | [`Inclusions.lean`](Papers/arxiv_1509_04529/Inclusions.lean), [`StrongWitnesses.lean`](Papers/arxiv_1509_04529/StrongWitnesses.lean) | `IsStrongLacunaryDiffSummableTo.mono_order`, `strongLacunaryDiffSpace_subset_of_le`, `strongLacunaryDiffSpace_ssubset`, `cubeStrongWitnessSeq`, `cubeStrongWitnessLimit_levelSet` |
| Section 2, `Corollary 2.13` (strong order-$1$ corollaries) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `strongLacunaryDiffSpace_eq_of_eq`, `strongLacunaryDiffSpace_subset_one` |
| Section 2, `Theorem 2.14` ($w_p^\beta(F, \Delta^m) \subseteq N_\theta^\beta(p, F, \Delta^m)$) | [`LacunaryCesaro.lean`](Papers/arxiv_1509_04529/LacunaryCesaro.lean) | `IsStrongCesaroDiffSummableTo.isStrongLacunaryDiffSummableTo`, `strongCesaroDiffSpace_subset_strongLacunaryDiffSpace` |
| Section 2, `Theorem 2.15` ($N_\theta(p, F, \Delta^m) \subseteq w_p^\beta(F, \Delta^m)$) | [`LacunaryCesaro.lean`](Papers/arxiv_1509_04529/LacunaryCesaro.lean) | `IsStrongLacunaryDiffSummableTo.isStrongCesaroDiffSummableTo`, `strongLacunaryDiffSpace_one_subset_strongCesaroDiffSpace` |
| Section 2, `Theorem 2.16` (common-limit agreement) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo`, `eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo_exponent` |
| Section 3, `Definition 3.1` ($w_p^\beta(\theta, f, F, \Delta^m)$) | [`Definitions.lean`](Papers/arxiv_1509_04529/Definitions.lean) | `IsModulusLacunaryDiffSummableTo`, `modulusLacunaryDiffSpace`, `IsLiteralVarExpLacunaryDiffSummableTo`, `literalVarExpLacunaryDiffSpace`, `modulusLacunaryDiffSpace_id_const_one` |
| Section 3, `Theorem 3.2` ($w_p^\beta(\theta, f, F, \Delta^m) \subseteq S_\theta^\gamma(F, \Delta^m)$) | [`Modulus.lean`](Papers/arxiv_1509_04529/Modulus.lean) | `IsModulusLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`, `modulusLacunaryDiffSpace_subset_lacunaryStatDiffSpace` |
| Section 3, `Theorem 3.3` ($S_\theta^\beta(F, \Delta^m) \subseteq w_p^\beta(\theta, f, F, \Delta^m)$ for bounded $f$) | [`Modulus.lean`](Papers/arxiv_1509_04529/Modulus.lean) | `IsLacunaryStatDiffConvergentTo.isModulusLacunaryDiffSummableTo`, `lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace`, `literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace` |
| Section 3, `Theorem 3.4` (uniqueness of $w_p^\beta(\theta, f, F, \Delta^m)$-limits when $\lim_k p_k > 0$) | [`Modulus.lean`](Papers/arxiv_1509_04529/Modulus.lean) | `IsModulusLacunaryDiffSummableTo.unique_of_tendsto_pos`, `IsModulusLacunaryDiffSummableTo.unique_of_bounded` |
