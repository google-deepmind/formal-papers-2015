# Relative Entailment Among Probabilistic Implications (`arXiv:1501.04826v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the relative and stand-alone entailment theory for probabilistic (partial)
implications from Albert Atserias, José L. Balcázar, and Marie Ely Piceno, *Relative Entailment
Among Probabilistic Implications* (`arXiv:1501.04826v5`, *Logical Methods in Computer Science*,
Vol. 15, Issue 1, 2019, DOI `10.23638/LMCS-15(1:10)2019`).

## Formalization Notes

- **Canonical finite-attribute reduction**: Datasets are modeled on `Multiset (Finset α)` over an
  arbitrary attribute type `α` equipped with `[DecidableEq α]` (with `dataSetEquivFun` giving the
  explicit equivalence to `Finset α → ℕ` when `[Fintype α]`). Linear programming duality
  (`LPDuality.lean`) and critical-ratio optimization (`CriticalThreshold.lean`) project
  transactions onto the finite combined attribute support `U`, preserving `B`-closedness and all
  cover counts so every characterization holds without restricting `α` to `[Fintype α]`.
- **Proposition 3.3 hypothesis clarification**: In Section 3.1, Proposition 3.3 states the
  non-tautology guard as `Y₀ ⊈ X₀` while its proof immediately applies Theorem 3.1 to the
  conclusion `X₁ X₂ → Y₁` (which requires `Y₁ ⊈ X₁ ∪ X₂`, under the section's standing assumption
  `γ ∈ (0, 1)`). `subset_support_iff_entails_union_ante` uses the matching hypothesis
  `¬ Y₁ ⊆ X₁ ∪ X₂` together with `γ ∈ (0, 1)` (without this guard, the tautological boundary
  `X₁ = ∅`, `Y₁ = {0}`, `X₂ = {0, 1}` violates the equivalence).
- **Proposition 4.2 non-emptiness guard**: Proposition 4.2 (Section 4.1) concludes that when
  `X₀ ⊆ cl_B(∅)`, entailment `B, X₁ → Y₁, ..., X_k → Y_k ⊨_γ X₀ → Y₀` implies
  `B, X_j → Y_j ⊨_γ X₀ → Y₀` for some `j ∈ {1, ..., k}`, which implicitly presupposes `k ≥ 1` so an
  index `j` exists in the tautological case `Y₀ ⊆ cl_B(X₀)`. Both the `k ≥ 1` implication
  (`relEntailsOn_of_ante_subset_closure_empty`, `relEntails_of_ante_subset_closure_empty`) and the
  unconditional `k ≥ 0` equivalence (`relEntailsOn_iff_of_ante_subset_closure_empty`) are
  formalized.
- **`0/0 = 0` convention and pole-guarded critical equation**: In Definition 6.1 (Section 6.1),
  `critRatio` follows the paper's convention `0 / 0 = 0` when no covered premise carries positive
  weight (and `relMaxCritRatioOn` defaults to `0` when no `B`-closed transaction avoids `X`). In
  Section 6.2 / Example 6.4, Eq. (6.2) (`1 - γ + (1 - γ)^2 / γ + (1 - γ)^3 / γ^2 = 1`) carries the
  domain guard `γ ≠ 0` (`existsUnique_critSum_eq_one`), excluding Lean's totalized `x / 0 = 0`
  evaluation at `γ = 0`.

## Source & Attribution

- **Title**: *Relative Entailment Among Probabilistic Implications*
- **Authors**: Albert Atserias, José L. Balcázar, and Marie Ely Piceno
- **Version Formalized**: `arXiv:1501.04826v5` (updated 2019-02-05; submitted 2015-01-20),
  compiled body of `journal_revision_with_bib.tex`
- **Publication**: *Logical Methods in Computer Science*, Vol. 15, Issue 1 (February 6, 2019),
  lmcs:3791, DOI `10.23638/LMCS-15(1:10)2019`
- **Source URL**: <https://arxiv.org/abs/1501.04826>
- **Copyright**: Copyright © 2015–2019 Albert Atserias, José L. Balcázar, and Marie Ely Piceno,
  retained under the source license
- **Source Paper License**: CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1501.04826.lean`,
  `Papers/arxiv-1501.04826/*.lean`, and `README.md`) is an AI-generated adapted work translating
  and formalizing the mathematical definitions, theorems, proofs, and concrete examples of the
  staged manuscript. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Axioms

All formalizable definitions, propositions, lemmas, theorems, equations, and concrete mathematical
examples in `arXiv:1501.04826v5` (Sections 1–7) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.

- Empirical Titanic dataset illustrations (Examples 1.2–1.4 in Section 1) are non-theorem data
  illustrations outside formalization scope.
- Section 7 consists primarily of algorithmic complexity remarks (algorithms exponential vs.
  polynomial in `n`, `NP` membership for `γ ≥ (k - 1) / k`) and open problems (`P` vs.
  `NP`-hardness; whether conditions (a)–(c) alone ensure proper entailment); those complexity
  remarks are outside formalization scope, while Section 7's mathematical observation that proper
  entailments avoid subset search is formalized as `relProperEntailsOn_conditions`.

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_1501_04826`.

| Module | Paper sections & results | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-1501.04826.lean` | Umbrella re-export (Sections 1–7) | Re-exports all five modules below |
| [`Defs.lean`](Papers/arxiv_1501_04826/Defs.lean) | Section 2 (Propositions 2.1–2.2, Eqs. (2.1)–(2.2)), Section 3.3 (Definition 3.6) | `PartialImpl`, `ClassicalEntails`, `DatasetSatisfiesClassical`, `closure`, `coverCount`, `dataSetEquivFun`, `datasetSatisfiesClassical_tfae`, `PartialImpl.Satisfies`, `RelEntailsOn`, `RelEntails`, `RelProperEntailsOn`, `RelProperEntails`, `EntailsOn`, `Entails`, `relEntailsOn_iff_exists_relProperEntailsOn`, `weight`, `relWeight` |
| [`LPDuality.lean`](Papers/arxiv_1501_04826/LPDuality.lean) | Sections 3.2–3.3 (Theorem 3.5, Eq. (3.2), Theorem 3.7, Eq. (3.3), Lemma 3.8, Definition 3.9, Lemmas 3.10–3.11) | `satisfies_iff_sum_relWeight_mul_count`, `IsRelDualWeightSol`, `IsDualWeightSol`, `relEntailsOn_iff_exists_isRelDualWeightSol`, `entailsOn_iff_exists_isDualWeightSol`, `violatingPremises`, `witnessingPremises`, `coveringPremises`, `relWeight_sum_properties`, `relProperEntailsOn_chaos` |
| [`Thresholds.lean`](Papers/arxiv_1501_04826/Thresholds.lean) | Section 1 (Example 1.1), Section 3.1 (Theorems 3.1–3.2, Eq. (3.1), Propositions 3.3–3.4), Section 4 (Theorem 4.1, Proposition 4.2, Theorem 4.3), Section 5 (Definition 5.1, Lemma 5.2, Theorem 5.3, Lemmas 5.4–5.6) | `classicalEntails_singleton_counterexample`, `entails_singleton_iff`, `entails_pair_iff_of_half_le`, `entails_pair_iff_of_lt_half`, `exampleOfTwo_entails_iff`, `subset_support_iff_entails_union_ante`, `pair_ante_subset_iff_classicalEntails`, `relEntails_singleton_iff`, `relEntailsOn_of_ante_subset_closure_empty`, `relEntailsOn_tfae_of_lt_inv_card`, `RelEnforcesHomogeneityOn`, `relEnforcesHomogeneityOn_of_relProperEntailsOn`, `relEntailsOn_tfae_of_sub_one_div_le`, `relEnforcesHomogeneityOn_pair_iff`, `relEnforcesHomogeneityOn_iff_classicalEntails`, `relEnforcesHomogeneityOn_of_common_closure_ante` |
| [`CriticalThreshold.lean`](Papers/arxiv_1501_04826/CriticalThreshold.lean) | Section 6.1 (Definition 6.1, Eq. (6.1), Proposition 6.2, Theorem 6.3), Section 7 | `critRatio`, `IsWeightSimplex`, `relUncoveredTransactions`, `relMaxCritRatioOn`, `relGammaStarOn`, `relGammaStar`, `exists_isWeightSimplex_relMaxCritRatio_eq`, `relProperEntailsOn_conditions`, `relEntailsOn_tfae`, `relEntails_tfae` |
| [`Benchmark.lean`](Papers/arxiv_1501_04826/Benchmark.lean) | Section 6.2 (Example 6.4, Eqs. (6.2)–(6.5)) | `critPoly`, `critSum`, `gammaCrit`, `lambdaCrit`, `fiveAttrTarget`, `gammaStarOn_threePremiseBench`, `threePremiseBench_entails_iff_gammaCrit_le`, `threePremiseBench_properEntails_iff_gammaCrit_le`, `threePremiseBench_uniform_isDualWeightSol_iff`, `lambdaCrit_isDualWeightSol_gammaCrit` |
