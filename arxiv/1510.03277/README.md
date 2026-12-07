# A Robust Generalized Chinese Remainder Theorem for Two Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoping Li, Xiang-Gen Xia, Wenjie Wang, and Wei Wang, *A Robust Generalized Chinese Remainder Theorem for Two Integers*, `arXiv:1510.03277v1` (2015), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Robust Generalized Chinese Remainder Theorem for Two Integers*
- **Author(s)**: Xiaoping Li, Xiang-Gen Xia, Wenjie Wang, Wei Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1510.03277 (`arXiv:1510.03277v1`); arXiv cs.IT (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Error-free generalized CRT and dynamic ranges (Section 3)**: Formalizes Definition 1 (`dynamicRange`), Lemma 1 (`dynamicRange_coprime_eq`, `dynamicRange_coprime_eq_of_ne_two_odd`), Theorem 1 (`dynamicRange_scaled_eq`), Corollary 1 (`unique_determination_scaled_distinct_commonRem`, `crtReconstructDistinct_eq`, `unique_determination_scaled_eq_commonRem`, `crtReconstructEqual_eq`), and numerical Examples 1–2 (`example1_dynamicRange`, `example1_reconstruction`, `example2_reconstruction`).
- **Circular gaps, clusters, and $\tau < M / 8$ analysis (Section 4, Appendices A–B)**: Formalizes `realMod`, `circDist`, cyclic sorting (`cyclic_sort_of_monotone`), Lemma 2 (`existsUnique_splitIndex_pairedGap_gt`, `splitIndex_pairedGap_gt`, `splitIndex_isMax_pairedGap`, `cluster1_diam_le`, `cluster2_diam_le`), Case 1/Case 2 structural cluster decompositions (`case1_cluster_decomposition`, `case2_cluster_decomposition`), Corollary 2 (`omega_m4_membership`, `omega_m4_disjoint`), and Examples 3–4 (`ex3_sortedCommonRem` through `ex4_reconstructCoprimePair`).
- **Repaired main theorem, rounding, and Example 5 (Section 4, Appendix C)**: Formalizes the 7-step reconstruction (`robustEstimate`) under standard Lean axioms, proving unordered per-modulus permutation invariance (`th_n_estimate_repaired`, `th_n_estimate_repaired_ordered`, `th_n_estimate_repaired_maxErr`, `th_n_estimate_repaired_scaled`) on the sharp interior range $M \le N_1, N_2 < M (d - 1)$ with modulo-$m_k$ quotient matching in Steps 5–7, integer rounding error bounds (`th_n_estimate_repaired_round`), and Example 5 (`example5_evaluation`).
- **Boundary and quotient-reduction statement discrepancies (Section 4)**: Both the $Q_l \in \{0, d - 1\}$ boundary restriction and the Steps 5–7 modulo-$m_k$ quotient reduction are documented in [Formalization Notes](#formalization-notes) and backed by explicit counterexamples (`literal_th_n_estimate_false_pure_lower`, `literal_th_n_estimate_false_pure_upper`, `literal_th_n_estimate_false_lower`, `literal_th_n_estimate_false_upper`, `literal_step5_unreduced_false`) alongside joint standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`) in [`RobustErrata.lean`](Papers/arxiv_1510_03277/RobustErrata.lean).
- **Simulations and conclusions (Sections 5–6)**: Section 5 (`bound` / `non_robust_R1` Monte-Carlo simulation experiments over $10{,}000$ random trials and AWGN waveform frequency estimation) and Section 6 prose conclusions contain no additional mathematical theorems.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1510_03277/Defs.lean) | Residue sets, `dynamicRange`, `ScaledModuli`, `realMod`, `circDist`, clustering, and `robustEstimate` |
| [`DynamicRange.lean`](Papers/arxiv_1510_03277/DynamicRange.lean) | Minimal collision shifting, Lemma 1, Theorem 1, Corollary 1, and Examples 1–2 |
| [`CyclicSort.lean`](Papers/arxiv_1510_03277/CyclicSort.lean) | Circular gap totals, cyclic sorting (`Appendix A`), cluster monotonicity, and permutation helpers |
| [`ClusterCases.lean`](Papers/arxiv_1510_03277/ClusterCases.lean) | Case 1 ($|d_M(r_0, r_1)| < M / 4$) and Case 2 ($M / 4 \le |d_M(r_0, r_1)|$) cluster cores |
| [`RobustClusters.lean`](Papers/arxiv_1510_03277/RobustClusters.lean) | Lemma 2, Step 2 maximization, Corollary 2, and Examples 3–4 |
| [`RobustErrata.lean`](Papers/arxiv_1510_03277/RobustErrata.lean) | Standing-hypothesis non-vacuity and explicit counterexamples for the boundary and Step 5–7 notes |
| [`RobustTheorem.lean`](Papers/arxiv_1510_03277/RobustTheorem.lean) | Repaired Theorem 2 (unordered/ordered/scaled/rounded) and Example 5 |

## Formalization Notes

The following two statement discrepancies were identified while formalizing Xiaoping Li, Xiang-Gen Xia, Wenjie Wang, and Wei Wang, *A Robust Generalized Chinese Remainder Theorem for Two Integers*, `arXiv:1510.03277v1` (`GCRT_one_cloumn.tex`). Both are local, repairable boundary/reduction statement discrepancies; all statements and counterexamples below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Interior Quotient Range $M \le N_1, N_2 < M (d - 1)$ in Theorem 2

- **Source location**: `GCRT_one_cloumn.tex:643`–`649` (Theorem 2, Equation `(44)`), relying on quotient range $[0, Md)$ from Section 3.
- **Statement discrepancy**: In Case 1 ($|d_M(r_1^c, r_2^c)| < M/4$) and Case 2 ($M/4 \le |d_M(r_1^c, r_2^c)|$), the estimated quotient integers produced by Step 5 satisfy $\hat q_{l,k} \equiv Q_l + s_l \pmod{m_k}$ where the wrap-around / rounding integer shift satisfies $s_l \in \{-1, 0, 1\}$. Consequently, $Q_l + s_l$ can fall outside $[0, d)$ whenever $Q_l = 0$ with $s_l = -1$ (i.e., $N_l < M$) or $Q_l = d - 1$ with $s_l = +1$ (i.e., $M(d - 1) \le N_l < M d$). When that happens, Step 6 (`reconstructCoprimePair` over $[0, d)$) either finds no valid pair (defaulting to $(0, 0)$) or recovers an unrelated pair in $[0, d)$.
- **Formalized counterexamples (in [`RobustErrata.lean`](Papers/arxiv_1510_03277/RobustErrata.lean))**:
  - `Papers.arxiv_1510_03277.literal_th_n_estimate_false_pure_lower`: for `example1Moduli` ($M = 100$, $m = (3, 5, 7)$, $d = 22$), `N = ![1, 2]` (both strictly below $M(d - 1) = 2100$), and $\Delta r_{l,k} = -3$ ($\tau = 3 < 100/8$), Step 6 finds no quotient pair in $[0, 22)$ and `robustEstimate` returns `(99, 98)`.
  - `Papers.arxiv_1510_03277.literal_th_n_estimate_false_pure_upper`: for `example1Moduli`, `N = ![101, 2199]` (both at least $M = 100$ and below $Md = 2200$), and $\Delta r_{l,k} = 0$ ($\tau = 0$), Step 6 finds no quotient pair in $[0, 22)$ and `robustEstimate` returns `(-1, 1)`.
  - Additional combined boundary counterexamples: `Papers.arxiv_1510_03277.literal_th_n_estimate_false_lower` (`N = ![1, 2102]`, $\Delta r = -3$) and `Papers.arxiv_1510_03277.literal_th_n_estimate_false_upper` (`N = ![1, 2199]`, $\Delta r = 0$).
  - Universal `[0, D_2(\mathcal{M}))` disproof: `Papers.arxiv_1510_03277.literal_th_n_estimate_not_universal`.
  - Joint standing-hypothesis non-vacuity: `Papers.arxiv_1510_03277.standing_hypotheses_nonvacuous` and `Papers.arxiv_1510_03277.repaired_scaled_hypotheses_nonvacuous` (witnessed by `example1Moduli` and `N = ![1098, 1898]`).
- **Repair**: Restrict $N_1, N_2$ to the sharp interior interval $M \le N_l < M(d - 1)$ (equivalently $1 \le Q_l \le d - 2$). Under this restriction, `Papers.arxiv_1510_03277.th_n_estimate_repaired` (and `_ordered`, `_maxErr`, `_scaled`, `_round` in `RobustTheorem.lean`) proves the error bound $|\hat N_l - N_l| \le \tau$ unconditionally in Lean.

### 2. Modulo-$m_k$ Reduction in Steps 5–7 Quotient Matching

- **Source location**: `GCRT_one_cloumn.tex:578` (Equation `(39)`, Steps 5–7; see also Equations `(33)`–`(43)` and Appendix C).
- **Statement discrepancy**: Equation `(39)` literally writes $\hat q_{l, k_i} = \langle \hat Q_l \rangle_{m_{k_i}}$ as an equality of integers. However, $\hat q_{l,k} = [(\tilde r_{l,k} - \overline\omega_t)/M]$ can equal $q_{l,k} + s_l$ with $q_{l,k} = m_k - 1$ and $s_l = +1$ (producing $\hat q_{l,k} = m_k$) or $q_{l,k} = 0$ and $s_l = -1$ (producing $\hat q_{l,k} = -1$). In both boundary residue cases, $\hat q_{l,k} \equiv \hat Q_l \pmod{m_k}$ holds, whereas literal integer equality $\hat q_{l,k} = \hat Q_l \bmod m_k$ fails.
- **Formalized counterexample (in [`RobustErrata.lean`](Papers/arxiv_1510_03277/RobustErrata.lean))**:
  - `Papers.arxiv_1510_03277.literal_step5_unreduced_false`: for `example1Moduli` and `N = ![299, 1001]` inside the repaired interior $[100, 2100)$ with zero remainder error ($\tau = 0$), Step 6 reconstructs $(\hat Q_1, \hat Q_2) = (3, 10)$ and modulus $m_0 = 3$ separates the estimates, yet `estQuotient ... 0 0 = 3` differs from `3 % 3 = 0` and the unreduced set `{3, 1}` differs from `{0, 1}`.
- **Repair**: Reduce $\hat q_{l,k}$ modulo $m_k$ both when forming $R_k(\hat Q_1, \hat Q_2)$ in Step 5 (`estQuotientResidueSets` in `Defs.lean`) and when matching $\hat Q_l \bmod m_{k_i}$ against $\hat q_{l, k_i} \bmod m_{k_i}$ in Step 7 (`modifiedCommonRem` in `Defs.lean`).
