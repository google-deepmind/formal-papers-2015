# Characterizations of Fuzzy Fated Filters of $R_0$-Algebras Based on Fuzzy Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Young Bae Jun, J. Kavikumar, and Muhmmad Akram, *Characterizations of
Fuzzy Fated Filters of $R_0$-algebras Based on Fuzzy Points* (`arXiv:1507.01448v1`).

## Formalization Notes

1. **Section 3 remark on $FF(L)$ (`mysample.tex`, lines 287–289 in `arXiv:1507.01448v1`)**:
   - **Compiled statement**: The set $FF(L)$ of all fated filters of $L$ is a complete lattice
     under set inclusion with largest element $L$ and least element $\{1\}$.
   - **Note**: While $FF(L)$ is indeed a complete lattice under set inclusion with largest element
     $L$ (since arbitrary intersections of fated filters are fated filters), the singleton $\{1\}$
     need not be a fated filter when $L$ is a non-Boolean $R_0$-algebra. On the $6$-element
     $R_0$-algebra `R0SixChain` from Example 3.4, $(c \to 0) \to c = b \to c = 1$ gives
     $1 \to ((c \to 0) \to c) = 1 \in \{1\}$ while $c \notin \{1\}$, so $\{1\}$ is not fated;
     the least fated filter of `R0SixChain` is $\{c, d, 1\}$.
   - **Formalized statement**: `Papers.arxiv_1507_01448.FatedFilter.instCompleteLattice` and
     `Papers.arxiv_1507_01448.FatedFilter.instBot` (`Basic.lean`) define the bottom element of
     $FF(L)$ as the intersection of all fated filters (`sInf Set.univ`), which gives the true
     least element for every $R_0$-algebra $L$ (and coincides with $\{1\}$ whenever $\{1\}$ is
     fated, such as on Boolean algebras).

2. **Theorem 3.30 (`mysample.tex`, lines 964–969 in `arXiv:1507.01448v1`)**:
   - **Compiled statement**: Let $\mu$ be an $(\in, \in \vee q_k)$-fuzzy fated filter of an
     $R_0$-algebra $L$ ($k \in [0, 1)$) such that $\#\{\mu(x) \mid \mu(x) < \frac{1-k}{2}\} \ge 2$.
     Then there exist two proper non-equivalent $(\in, \in \vee q_k)$-fuzzy fated filters $\nu$ and
     $\gamma$ of $L$ such that $\mu = \nu \cup \gamma$.
   - **Note**: Level subsets $U(\eta; t) = \{x \in L \mid \eta(x) \ge t\}$ are indexed by
     strictly positive thresholds $t \in (0, 1]$ (`mysample.tex`, line 224), so the membership
     grade $0$ is not realized as a distinct positive-threshold level subset. When
     $\mathrm{Im}(\mu) = \{0, c\}$ with $0 < c < \frac{1-k}{2}$ and the positive support
     $F = \{x \in L \mid \mu(x) > 0\}$ is a minimal fated filter of $L$ (such as $\{\mathrm{true}\}$
     in `Bool`), the set $\{\mu(x) \mid \mu(x) < \frac{1-k}{2}\} = \{0, c\}$ still has cardinality
     $2$, yet every proper $(\in, \in \vee q_k)$-fuzzy fated filter $\eta \le \mu$ has the exact
     same positive-threshold level-subset family $\{F, \emptyset\}$ (for any $t \in (0, 1]$ with
     $U(\eta; t) \neq \emptyset$, necessarily $t \le c < \frac{1-k}{2}$, so Theorem 3.12 forces
     $U(\eta; t)$ to be a fated filter contained in $F$, hence equal to $F$, while
     $U(\eta; 1) = \emptyset$). Consequently, any decomposition $\mu = \nu \sqcup \gamma$ into
     proper $(\in, \in \vee q_k)$-fuzzy fated filters forces $\nu$ and $\gamma$ to be equivalent.
     (By contrast, a decomposition can still exist when $\mu$ also takes a grade $\ge \frac{1-k}{2}$,
     or when $F$ strictly contains a smaller fated filter — e.g., on `Bool × Bool` with $k = 0$,
     $\mu(b_1, b_2) = 1/4$ if $b_1 = \mathrm{true}$ else $0$ decomposes as $\mu = \mu \sqcup \gamma$
     where $\gamma(b_1, b_2) = 1/4$ if $(b_1, b_2) = (\mathrm{true}, \mathrm{true})$ else $0$.)
   - **Counterexample**: On the two-element Boolean $R_0$-algebra `Bool` with $k = 0$, define
     $\mu(\mathrm{false}) = 0$ and $\mu(\mathrm{true}) = 1/4$. Then $\mu$ is an
     $(\in, \in \vee q_0)$-fuzzy fated filter with
     $\{\mu(x) \mid \mu(x) < \frac{1-0}{2}\} = \{0, 1/4\}$ of cardinality $2$ and minimal
     positive support $\{\mathrm{true}\}$, while any proper fuzzy subsets $\nu, \gamma$ with
     $\nu \sqcup \gamma = \mu$ satisfy $\nu(\mathrm{false}) = \gamma(\mathrm{false}) = 0$ and
     $0 < \nu(\mathrm{true}), \gamma(\mathrm{true}) \le 1/4$, so both have the exact same
     level-subset family $\{\{\mathrm{true}\}, \emptyset\}$. Formalized in
     `Papers.arxiv_1507_01448.not_exists_proper_nonEquivalent_union_eq_bool`
     (`Papers/arxiv_1507_01448/ChainsAndDecomposition.lean`).
   - **Formalized statement**: Assuming additionally that $\mu$ takes at least two distinct
     strictly positive grades (`({r : ℝ | ∃ x : L, (μ x : ℝ) = r ∧ 0 < r}).Nontrivial`), the
     decomposition $\mu = \nu \sqcup \gamma$ into proper non-equivalent
     $(\in, \in \vee q_k)$-fuzzy fated filters holds unconditionally in full generality (without
     assuming finiteness of the image of $\mu$). Formalized in
     `Papers.arxiv_1507_01448.exists_proper_nonEquivalent_union_eq`
     (`Papers/arxiv_1507_01448/ChainsAndDecomposition.lean`).

## Source & Attribution

- **Title**: *Characterizations of Fuzzy Fated Filters of $R_0$-algebras Based on Fuzzy Points*
- **Author(s)**: Young Bae Jun, J. Kavikumar, Muhmmad Akram
- **Copyright**: Copyright © 2015 Young Bae Jun, J. Kavikumar, Muhmmad Akram (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1507.01448 (`arXiv:1507.01448v1`); arXiv math.GM (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, lemma, proposition, theorem, corollary, and concrete example in the
compiled source `mysample.tex` (`arXiv:1507.01448v1`) is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated
over the canonical `R0Algebra` class (`PaperLib.Logic.NonClassical.R0Algebra`) and
`FuzzySet.LFuzzySet unitInterval` (`PaperLib.Logic.ManyValued.FuzzySet`).

- All formalizations in `Papers/arxiv_1507_01448/` are isolated inside
  `namespace Papers.arxiv_1507_01448`.
- Two local refinements (Section 3's remark on the least element of $FF(L)$, and the boundary
  positivity hypothesis in Theorem 3.30 with its compiling counterexample on `Bool`) are
  documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_1507_01448/Basic.lean`](Papers/arxiv_1507_01448/Basic.lean) | Filters, fated filters, complete lattice $FF(L)$, Lemmas 3.1–3.2, fuzzy filters (Definition 2.1, Theorem 2.2), fuzzy points, $q_k$ quasi-coincidence, and $(\in, \in \vee q_k)$-fuzzy fated filters (Definition 3.3). |
| [`Papers/arxiv_1507_01448/Characterizations.lean`](Papers/arxiv_1507_01448/Characterizations.lean) | Theorems 3.5, 3.8, 3.12, 3.14, 3.18, 3.20, 3.24, Proposition 3.16, and Corollaries 3.6, 3.9–3.11, 3.13, 3.17, 3.19, 3.21–3.22, 3.25. |
| [`Papers/arxiv_1507_01448/ChainsAndDecomposition.lean`](Papers/arxiv_1507_01448/ChainsAndDecomposition.lean) | Realization of finite chains of fated filters (Theorem 3.26, Corollary 3.27), supremum construction from decreasing chains (Theorem 3.28, Corollary 3.29), and union decomposition (Theorem 3.30 with boundary counterexample). |
| [`Papers/arxiv_1507_01448/Examples.lean`](Papers/arxiv_1507_01448/Examples.lean) | Explicit verifications of Examples 3.4, 3.7, 3.15, and 3.23 on the $6$-element $R_0$-algebra `R0SixChain`. |

## Statement Correspondence

| Source Item (`mysample.tex`) | Lean Declaration(s) (`Papers.arxiv_1507_01448.*`) |
|:--- |:--- |
| Filter equivalence (`(b1)`–`(b4)`) | `IsFilter`, `isFilter_iff_odot_and_upper` |
| Definition 2.1 | `IsFuzzyFilter` |
| Theorem 2.2 | `isFuzzyFilter_iff_top_himp`, `levelSet`, `isFuzzyFilter_iff_levelSet` |
| Fuzzy points & $q_k$ | `FuzzyPoint`, `FuzzyPoint.BelongTo`, `FuzzyPoint.QuasiCoincident`, `FuzzyPoint.BelongOrQuasi`, `FuzzyPoint.QuasiCoincidentK`, `FuzzyPoint.BelongOrQuasiK` |
| Fated filters & $FF(L)$ | `IsFatedFilter`, `FatedFilter`, `FatedFilter.instBot`, `FatedFilter.instCompleteLattice` |
| Lemma 3.1 | `isFatedFilter_iff_himp_trans` |
| Lemma 3.2 | `isFatedFilter_iff_peirce` |
| Definition 3.3 | `IsFuzzyFatedFilter`, `IsInOrQuasiKFuzzyFatedFilter`, `IsStrongInOrQuasiKFuzzyFatedFilter`, `IsInOrQuasiFuzzyFatedFilter`, `IsStrongInOrQuasiFuzzyFatedFilter` |
| Example 3.4 | `exampleMu`, `isStrongInOrQuasiKFuzzyFatedFilter_exampleMu`, `isInOrQuasiKFuzzyFatedFilter_exampleMu`, `exampleNu`, `isInOrQuasiKFuzzyFatedFilter_exampleNu`, `not_isStrongInOrQuasiKFuzzyFatedFilter_exampleNu` |
| Theorem 3.5 & Corollary 3.6 | `IsFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter`, `IsFuzzyFatedFilter.isInOrQuasiFuzzyFatedFilter` |
| Example 3.7 | `not_isFuzzyFatedFilter_exampleNu` |
| Theorem 3.8 & Corollaries 3.9–3.11 | `isInOrQuasiKFuzzyFatedFilter_iff_min`, `IsInOrQuasiKFuzzyFatedFilter.isFuzzyFatedFilter_of_top_lt`, `isInOrQuasiFuzzyFatedFilter_iff_min_half`, `IsStrongInOrQuasiKFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter`, `IsStrongInOrQuasiKFuzzyFatedFilter.min_le` |
| Theorem 3.12 & Corollary 3.13 | `isInOrQuasiKFuzzyFatedFilter_iff_levelSet`, `isInOrQuasiFuzzyFatedFilter_iff_levelSet` |
| Theorem 3.14 & Example 3.15 | `IsInOrQuasiKFuzzyFatedFilter.mono_param`, `exampleRho`, `isInOrQuasiKFuzzyFatedFilter_exampleRho`, `not_isInOrQuasiKFuzzyFatedFilter_exampleRho` |
| Proposition 3.16 & Corollary 3.17 | `IsInOrQuasiKFuzzyFatedFilter.himp_trans_min`, `IsInOrQuasiKFuzzyFatedFilter.peirce_min`, `IsInOrQuasiKFuzzyFatedFilter.himp_trans_and_peirce`, `IsInOrQuasiFuzzyFatedFilter.himp_trans_min`, `IsInOrQuasiFuzzyFatedFilter.peirce_min`, `IsInOrQuasiFuzzyFatedFilter.himp_trans_and_peirce` |
| Theorem 3.18 & Corollary 3.19 | `twoValuedFuzzySubset`, `isInOrQuasiKFuzzyFatedFilter_twoValuedFuzzySubset`, `isInOrQuasiFuzzyFatedFilter_twoValuedFuzzySubset` |
| Theorem 3.20, Corollaries 3.21–3.22 & Example 3.23 | `quasiLevelSet`, `quasiKLevelSet`, `IsInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter`, `IsInOrQuasiFuzzyFatedFilter.quasiLevelSet_eq_empty_or_isFatedFilter`, `IsStrongInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter`, `quasiKLevelSet_exampleNu_of_mem_Ioc_high`, `quasiKLevelSet_exampleNu_of_mem_Ioc_mid` |
| Theorem 3.24 & Corollary 3.25 | `inOrQuasiLevelSet`, `inOrQuasiKLevelSet`, `isInOrQuasiKFuzzyFatedFilter_iff_inOrQuasiKLevelSet`, `isInOrQuasiFuzzyFatedFilter_iff_inOrQuasiLevelSet` |
| Theorem 3.26 & Corollary 3.27 | `exists_isInOrQuasiKFuzzyFatedFilter_of_chain`, `exists_isInOrQuasiFuzzyFatedFilter_of_chain` |
| Theorem 3.28 & Corollary 3.29 | `sSupChainFuzzySubset`, `isInOrQuasiKFuzzyFatedFilter_sSup_chain`, `isInOrQuasiFuzzyFatedFilter_sSup_chain` |
| Theorem 3.30 | `IsProperFuzzySubset`, `AreEquivalentFuzzySubsets`, `exists_proper_nonEquivalent_union_eq`, `not_exists_proper_nonEquivalent_union_eq_bool` |
