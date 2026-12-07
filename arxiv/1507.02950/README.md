# Random Fixed Point Theorems for Lower Semicontinuous Condensing Random Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monica Patriche, *Random fixed point theorems for lower semicontinuous condensing random operators* (`arXiv:1507.02950v1`).

## Formalization Notes

Statement discrepancies identified while formalizing Monica Patriche, *Random fixed point theorems for lower semicontinuous condensing random operators* (`arXiv:1507.02950v1`, `main.tex`). All declarations below reside in `namespace Papers.arxiv_1507_02950`.

---

### 1. Lemma 3.3 (`main.tex`, lines 265–277, `arXiv:1507.02950v1`)

- **Note**: Lemma 3.3 assumes $(X, d)$ is a metric space and $E \subseteq X$ is a nonempty closed separable subset, without assuming completeness of $E$ (or $X$). The proof extracts a convergent subsequence from $\gamma(\{x_n\}) = 0$, which requires $E$ to be complete: total boundedness alone yields a Cauchy subsequence that need not converge in an incomplete metric space. (The proof also relies on closedness of each $C \in \mathcal{C}$, as stated.)
- **Compiling Lean counterexample**: `exists_condensing_localDiagSeparation_not_almostHemicompact` (`Papers/arxiv_1507_02950/SeparationLemmas.lean`). Taking $X = \ell^2(\mathbb{N}, \mathbb{R}) \setminus \{0\}$, $E = \{x \in X \mid \|x\| \le 1\}$, $\mathcal{C} = \mathrm{nonemptyClosedSubsets}(E)$, and $T(x) = \{\frac{1}{2} x\}$, $E$ is closed, bounded, and separable in $X$ (and contains subsets of positive Kuratowski measure), and $T$ is $\frac{1}{2}$-Lipschitz (hence condensing) with nonempty closed values and local diagonal separation, yet $x_n = \frac{1}{n+1} e_0$ satisfies $d(x_n, C) + d(x_n, T(x_n)) \to 0$ for $C = E \in \mathcal{C}$ with no point $x_0 \in E$ satisfying $x_0 \in T(x_0)$.
- **Formalized statement**: `HasLocalDiagSeparation.isAlmostHemicompact` and `HasLocalDiagSeparation.isAlmostHemicompact_nonemptyClosedSubsets` (`Papers/arxiv_1507_02950/SeparationLemmas.lean`), adding completeness of $E$ (automatically satisfied when $E$ is closed in a complete metric space $X$).

---

### 2. Lemma 3.4 (`main.tex`, lines 314–323, `arXiv:1507.02950v1`)

- **Note**: Lemma 3.4 assumes only pointwise closedness of $T(x)$ and $T^{-1}(y)$ rather than joint closedness of the graph $\mathrm{Gr}(T) \subseteq E \times X$ (and also omits completeness of $E$ in its second conclusion). In lines 332–337 of the source proof, the radius $r_2 > 0$ satisfying $B(x_0, r_2) \cap T(x) = \emptyset$ depends on $x \in B(x_0, r_1)$ and need not admit a uniform positive lower bound independent of $x$.
- **Compiling Lean counterexample**: `exists_lsc_condensing_closedSections_not_localDiagSeparation` (`Papers/arxiv_1507_02950/SeparationLemmas.lean`). On $X = \mathbb{R}^2$ and the compact convex separable set $E = [0, 1]^2$, the correspondence $T(0, x_2) = \{(0, 1)\}$ and $T(x_1, x_2) = \{x_1\} \times [0, 1]$ for $x_1 > 0$ is lower semicontinuous, condensing, and nonempty closed convex valued with closed lower sections $T^{-1}(y)$, yet fails local diagonal separation at $x_0 = (0, 0) \notin T(0, 0)$ (since $(r', 0) \in T(r', 0)$ for arbitrarily small $r' > 0$) and fails $\mathcal{C}$-almost hemicompactness.
- **Formalized statement**: `hasLocalDiagSeparation_of_isClosed_graph` and `IsCondensingCorrespondence.isAlmostHemicompact_of_isClosed_graph` (`Papers/arxiv_1507_02950/SeparationLemmas.lean`), strengthening separate closedness of $T(x)$ and $T^{-1}(y)$ to `IsClosed (SetValuedMap.graph T)` (with `IsComplete E` and `HasNonemptyValues T` for $\mathcal{C}$-almost hemicompactness).

---

### 3. Lemma 3.5 (`main.tex`, lines 344–347, `arXiv:1507.02950v1`)

- **Note**: Lemma 3.5 states Michael's continuous selection theorem under the assumptions that $X$ is $T_1$ and paracompact. Michael (1956) requires $X$ to be paracompact and Hausdorff ($T_2$) — or normal — since $T_1$ paracompact spaces need not be normal and need not admit continuous partitions of unity.
- **Compiling Lean counterexample**: `exists_t1_paracompact_lsc_no_continuous_selection` (`Papers/arxiv_1507_02950/SelectionLemmas.lean`). On $X = \mathbb{N}$ equipped with the cofinite topology (which is $T_1$ and compact, hence paracompact) and $Y = \mathbb{R}$, the correspondence $T(0) = \{0\}$, $T(1) = \{1\}$, and $T(n) = [0, 1]$ for $n \ge 2$ is lower semicontinuous with nonempty closed convex values, yet admits no continuous selection because every two nonempty open sets in the cofinite topology intersect.
- **Formalized statement**: `exists_continuous_selection_of_t2_paracompact` (`Papers/arxiv_1507_02950/SelectionLemmas.lean`), adding `[T2Space X]`.

---

### 4. Lemma 3.6 (`main.tex`, lines 349–352, `arXiv:1507.02950v1`)

- **Note**: Lemma 3.6 is stated for an arbitrary Hausdorff locally convex topological vector space $E$ without completeness (or a metric structure for the Kuratowski measure $\gamma$). Even in an incomplete separable real normed space, the minimal closed convex $T$-invariant subset containing $x_0$ is totally bounded and closed in $X$ without being compact.
- **Compiling Lean counterexample**: `exists_incomplete_normed_condensing_no_compact_invariant` (`Papers/arxiv_1507_02950/SelectionLemmas.lean`). On the incomplete separable real normed space $E = \mathrm{span}_{\mathbb{R}}\{e_n\} \subset \ell^2(\mathbb{N}, \mathbb{R})$ of finitely supported sequences, with $X = \overline{B}_E(0, 1)$ and $T(x) = \{f(x)\}$ where $(f(x))_0 = \frac{1}{2}$ and $(f(x))_{n+1} = \frac{1}{2} x_n$, $T$ is $\frac{1}{2}$-Lipschitz (hence non-vacuously condensing) and maps $X$ into itself, yet the iterates $f^m(y_0)$ from any $y_0 \in X$ converge in $\ell^2$ to $(2^{-(k+1)})_{k \ge 0} \notin E$, so no nonempty compact $T$-invariant subset $K \subseteq X$ exists.
- **Formalized statement**: `exists_compact_convex_invariant_of_condensing` (`Papers/arxiv_1507_02950/SelectionLemmas.lean`), stated on nonempty closed convex subsets of a real Banach space (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`).

---

### 5. Theorem 3.1 (`main.tex`, lines 359–367, `arXiv:1507.02950v1`)

- **Note**: Theorem 3.1 exhibits two gaps relative to its proof:
  1. It does not assume the self-map condition $T(\omega, E) \subseteq E$ (or an inwardness condition), even though the proof invokes Lemma 3.6 on $E$ and Schauder's fixed point theorem for a continuous selection mapping $K(\omega) \subseteq E$ into $K(\omega) \subseteq E$.
  2. It assumes only pointwise closed lower sections $(T(\omega, \cdot))^{-1}(y)$ rather than a closed graph $\mathrm{Gr}(T(\omega, \cdot)) \subseteq E \times X$ or $\mathcal{C}$-almost hemicompactness, relying on Lemma 3.4 to pass from closed values and closed lower sections to $\mathcal{C}$-almost hemicompactness.
- **Compiling Lean counterexamples**:
  - Non-self-map: `exists_non_self_lsc_condensing_closedGraph_no_randomFixedPoint` (`Papers/arxiv_1507_02950/VitaliCounterexamples.lean`), taking $\Omega = \mathrm{PUnit}$, $X = \mathbb{R}$, $E = [0, 1]$, and $T(\omega, x) = \{2\}$ (closed graph, no fixed point).
  - Closed lower sections for a self-map: `exists_self_lsc_condensing_closedSections_no_randomFixedPoint` (`Papers/arxiv_1507_02950/VitaliCounterexamples.lean`), over a complete finite Vitali measure space $(\Omega, \mu)$ on $[\frac{1}{3}, \frac{1}{2}]$ and $E = [0, 1]^2 \subseteq \mathbb{R}^2$, defining $\Phi(\omega, x) = \{(\omega, 1_V(\omega))\}$ when $x_1 = \omega$ and $\{\frac{x_1 + \omega}{2}\} \times [0, 1]$ when $x_1 \ne \omega$ (with $V \subseteq [\frac{1}{3}, \frac{1}{2}]$ non-measurable). Here $\Phi$ is a self-map satisfying every hypothesis of Theorem 3.1 (Effros measurable, lower semicontinuous, condensing, nonempty closed convex values, closed lower sections), yet its unique pointwise fixed point $\xi(\omega) = (\omega, 1_V(\omega))$ is non-measurable.
- **Amended statements**: `randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact` and `randomFixedPoint_of_lowerSemicontinuous_condensing_closedGraph` (`Papers/arxiv_1507_02950/MainTheorems.lean`), adding $T(\omega, x) \subseteq E$ and either $\mathcal{C}$-almost hemicompactness or pointwise closed graph $\mathrm{Gr}(T(\omega, \cdot))$.

---

### 6. Theorem 3.2 (`main.tex`, lines 398–409, `arXiv:1507.02950v1`)

- **Note**: Theorem 3.2 assumes $T : \Omega \times E \to 2^X$ has closed values and $U(\omega, \cdot) = (T(\omega, \cdot))^{-1} : X \to 2^E$ is lower semicontinuous, condensing, closed convex valued, and measurable in $\omega$, and applies Theorem 3.1 to $U(\omega, \cdot)|_E$. However, closed values of $T(\omega, \cdot)$ ensure only closed lower sections of $U(\omega, \cdot)$ rather than a closed graph or $\mathcal{C}$-almost hemicompactness of $U(\omega, \cdot)|_E$.
- **Compiling Lean counterexample**: `exists_closedValues_lsc_condensing_lowerSection_no_randomFixedPoint` (`Papers/arxiv_1507_02950/Counterexamples.lean`), extending $\Phi$ on $[0, 1]^2$ to a continuous/lower semicontinuous condensing map $\widetilde{U}(\omega, y) \subseteq [0, 1]^2$ on all of $\mathbb{R}^2$ and setting $T(\omega, e) = \{y \in \mathbb{R}^2 \mid e \in \widetilde{U}(\omega, y)\}$ over the complete finite Vitali measure space. Here $T$ has nonempty closed values and $U(\omega, x) = \widetilde{U}(\omega, x)$ satisfies every hypothesis of Theorem 3.2, yet $T$ admits no random fixed point.
- **Amended statements**: `randomFixedPoint_of_lowerSection_isAlmostHemicompact` and `randomFixedPoint_of_lowerSection_closedGraph` (`Papers/arxiv_1507_02950/MainTheorems.lean`), adding either $\mathcal{C}$-almost hemicompactness of $U(\omega, \cdot)|_E$ or pointwise closed graph $\mathrm{Gr}(T(\omega, \cdot)) \subseteq E \times X$.

---

### 7. Theorem 3.4 (`main.tex`, lines 551–559, `arXiv:1507.02950v1`)

- **Note**: Theorem 3.4 applies Lemma 3.4 to conclude $\mathcal{C}$-almost hemicompactness from the condensing property, closed values of $T(\omega, \cdot)$, and closed lower sections $(T(\omega, \cdot))^{-1}$, and then invokes Theorem 3.3. Because closed values and closed lower sections do not yield local diagonal separation or $\mathcal{C}$-almost hemicompactness, $\mathrm{Fix}(T(\omega, \cdot))$ need not be measurable even under Condition $\alpha$.
- **Compiling Lean counterexample**: `exists_condensing_conditionAlpha_closedSections_no_randomFixedPoint` (`Papers/arxiv_1507_02950/VitaliCounterexamples.lean`), using the Vitali operator $\Phi$ on $E = [0, 1]^2 \subseteq \mathbb{R}^2$ over the complete finite Vitali measure space: $\Phi$ is condensing, Effros measurable, nonempty closed valued, has closed lower sections and nonempty fixed-point sets $F(\omega)$, and satisfies Condition $\alpha$ (being lower semicontinuous), yet has no measurable selector.
- **Amended statements**: `randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation` and `randomFixedPoint_of_condensing_conditionAlpha_closedGraph` (`Papers/arxiv_1507_02950/MainTheorems.lean`), replacing closed lower sections by pointwise `HasLocalDiagSeparation (T ω)` or pointwise `IsClosed (SetValuedMap.graph (T ω))`.

## Source & Attribution

- **Title**: Random fixed point theorems for lower semicontinuous condensing random operators
- **Author**: Monica Patriche (Faculty of Mathematics and Computer Science, University of Bucharest)
- **Copyright**: Copyright © 2015 Monica Patriche (retained under the source license; no separate copyright line appears in `main.tex`)
- **Source**: <https://arxiv.org/abs/1507.02950> (`arXiv:1507.02950v1`, submitted 2015-07-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this formalization are provided without warranties, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1507_02950/*.lean`) and the accompanying `README.md` file are an AI-generated adaptation of the source preprint, translating and formalizing its mathematical definitions, proofs, repaired statements, and counterexamples in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Axioms

- **Axioms**: Every theorem and counterexample in this formalization is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or unproven conjecture hypotheses.
- **Faithfulness & formalization notes scope**: All formalizable definitions, propositions, lemmas, and theorems in Sections 2 and 3 of `main.tex` (`arXiv:1507.02950v1`) are formalized. Proposition 2.1 (Kuratowski–Ryll-Nardzewski selection), Debreu's measurable-graph characterizations, the unnumbered Section 3 countably condensing proposition, Lemmas 3.1, 3.2, and 3.7, and Theorem 3.3 are proved directly as stated. For seven results whose unamended statements omit necessary hypotheses — Lemmas 3.3, 3.4, 3.5, and 3.6 and Theorems 3.1, 3.2, and 3.4 — this formalization supplies explicit compiling counterexamples to the unamended statements alongside sharp amended theorems (documented in [Formalization Notes](#formalization-notes)).
- **Intended-domain non-vacuity**: All main fixed point theorems (amended Theorems 3.1, 3.2, 3.4 and Theorem 3.3) are verified to be jointly satisfiable on concrete noncompact subsets of the infinite-dimensional separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ containing subsets of strictly positive Kuratowski measure of noncompactness.

## Module Structure & Source Correspondence

| Module | Contents | Source (`main.tex`, `arXiv:1507.02950v1`) |
|:--- |:--- |:--- |
| [Measurability.lean](Papers/arxiv_1507_02950/Measurability.lean) | Value predicates, lower sections, strong vs. lower (Effros) measurability, Debreu measurable-graph characterizations, random operators & fixed points, Proposition 2.1 | Section 2 (`lines 97–166`) |
| [Defs.lean](Papers/arxiv_1507_02950/Defs.lean) | Kuratowski subspace helpers (`Metric.eKuratowskiMeasure`), condensing & countably condensing operators, $h_T$, Condition (A), hemicompactness, $\sigma$-generated topologies, $\mathcal{C}$-almost hemicompactness, local diagonal separation, $\mathrm{Fix}(T)$, Condition (*), Condition $\alpha$ | Section 3 (`lines 179–240`, `272–274`, `434–457`, `502–507`) |
| [HemicompactLemmas.lean](Papers/arxiv_1507_02950/HemicompactLemmas.lean) | Sequence distance invariance (Lemma 3.2), countably condensing hemicompactness (unnumbered proposition), random fixed points for $\mathrm{cl}\, T$ (Lemma 3.1) | Section 3 (`lines 208–211`, `246–263`) |
| [SeparationLemmas.lean](Papers/arxiv_1507_02950/SeparationLemmas.lean) | Amended Lemmas 3.3 and 3.4, plus counterexamples on $\ell^2(\mathbb{N}, \mathbb{R}) \setminus \{0\}$ and $[0, 1]^2$ | Section 3 (`lines 265–339`) |
| [SelectionLemmas.lean](Papers/arxiv_1507_02950/SelectionLemmas.lean) | Amended Lemmas 3.5 and 3.6, Lemma 3.7, plus counterexamples on cofinite $\mathbb{N}$ and finitely supported $\ell^2$ sequences | Section 3 (`lines 344–352`, `462–466`) |
| [VitaliCounterexamples.lean](Papers/arxiv_1507_02950/VitaliCounterexamples.lean) | Complete finite Vitali measure space, shared $[0, 1]^2$ correspondence $\Phi$, and counterexamples to unamended Theorems 3.1 and 3.4 | Section 3 (`lines 359–367`, `551–559`) |
| [Counterexamples.lean](Papers/arxiv_1507_02950/Counterexamples.lean) | Counterexample to unamended Theorem 3.2 over the complete finite Vitali measure space | Section 3 (`lines 398–409`) |
| [MainTheorems.lean](Papers/arxiv_1507_02950/MainTheorems.lean) | Amended Theorems 3.1, 3.2, and 3.4, and Theorem 3.3 | Section 3 (`lines 359–367`, `398–409`, `487–496`, `551–559`) |
| [NonVacuity.lean](Papers/arxiv_1507_02950/NonVacuity.lean) | Infinite-dimensional joint non-vacuity checks on $\ell^2(\mathbb{N}, \mathbb{R})$ | Section 3 (`lines 359–559`) |

## Key Formalized Results

All public declarations live in `namespace Papers.arxiv_1507_02950`:

- **Section 2 & Kuratowski Measure (`Measurability`, `Defs`)**:
  - `isStrongMeasurableCorrespondence_iff_isEffrosMeasurable`, `isEffrosMeasurable_of_measurableGraph`, `measurableSet_graph_of_isEffrosMeasurable`, `hasClosedValues_and_inv_of_isClosed_graph`
  - `kuratowski_ryll_nardzewski_selection` (Proposition 2.1)
  - `eKuratowskiMeasure_eq_top_iff`, `eKuratowskiMeasure_image_subtype_coe`, `isSigmaGeneratedBy_closedBalls`, `isSigmaGeneratedBy_nonemptyClosedSubsets`, `isSigmaGeneratedBy_nonemptyCompacts`
  - `IsAlmostHemicompact.isClosed_fixedPointSet`
- **Auxiliary Lemmas, Repairs & Counterexamples (`HemicompactLemmas`, `SeparationLemmas`, `SelectionLemmas`)**:
  - `IsCountablyCondensingCorrespondence.isHemicompact`, `IsCountablyCondensingCorrespondence.isHemicompact_singleton`
  - `IsRandomOperator.exists_randomFixedPoint_closure` (Lemma 3.1)
  - `eKuratowskiMeasure_range_eq_of_tendsto_dist_zero` (Lemma 3.2)
  - `HasLocalDiagSeparation.isAlmostHemicompact` (amended Lemma 3.3) & `exists_condensing_localDiagSeparation_not_almostHemicompact`
  - `hasLocalDiagSeparation_of_isClosed_graph`, `IsCondensingCorrespondence.isAlmostHemicompact_of_isClosed_graph` (amended Lemma 3.4) & `exists_lsc_condensing_closedSections_not_localDiagSeparation`
  - `exists_continuous_selection_of_t2_paracompact` (amended Lemma 3.5) & `exists_t1_paracompact_lsc_no_continuous_selection`
  - `exists_compact_convex_invariant_of_condensing` (amended Lemma 3.6) & `exists_incomplete_normed_condensing_no_compact_invariant`
  - `SatisfiesConditionAlpha.satisfiesConditionStar` (Lemma 3.7)
- **Main Fixed Point Theorems, Counterexamples & Non-Vacuity (`VitaliCounterexamples`, `Counterexamples`, `MainTheorems`, `NonVacuity`)**:
  - Amended Theorem 3.1: `randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact`, `randomFixedPoint_of_lowerSemicontinuous_condensing_closedGraph`
  - Theorem 3.1 counterexamples: `exists_non_self_lsc_condensing_closedGraph_no_randomFixedPoint`, `exists_self_lsc_condensing_closedSections_no_randomFixedPoint`
  - Amended Theorem 3.2: `randomFixedPoint_of_lowerSection_isAlmostHemicompact`, `randomFixedPoint_of_lowerSection_closedGraph`
  - Theorem 3.2 counterexample: `exists_closedValues_lsc_condensing_lowerSection_no_randomFixedPoint`
  - Theorem 3.3: `randomFixedPoint_of_isAlmostHemicompact_conditionStar`
  - Amended Theorem 3.4: `randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation`, `randomFixedPoint_of_condensing_conditionAlpha_closedGraph`
  - Theorem 3.4 counterexample: `exists_condensing_conditionAlpha_closedSections_no_randomFixedPoint`
  - Non-vacuity witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$: `exists_infiniteDim_condensing_randomOperator_jointly_satisfies_hypotheses`, `exists_infiniteDim_lowerSection_operator_jointly_satisfies_hypotheses`

## Verification

```bash
lake build Papers_arxiv_1507_02950
```
