# Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds (`arXiv:1501.00793v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
- **Author:** Songbo Hou
- **Source:** [`arXiv:1501.00793v2`](https://arxiv.org/abs/1501.00793) (*Differential Geometry and its Applications* **52** (2017), 20–41)

**Scope & Section 10.2 Refutation Disclosure:** All sound definitions and results in Sections 1–9 and Class **A9i** (Section 10.1) are formalized and proved in full (including repairs for Section 3 and the `k = 0` boundary of Section 4). In Section 10.2 (Class **A9ii** on `U3S1 = SL₂(ℝ)~ × ℝ`), the exact Koszul calculation on `GroupA9` gives `dD/dt = 0` rather than `4 a₃²`, so the 2-parameter claims of **Lemma 10.1** (`main.tex:1004`) and **Theorem 10.2** (`main.tex:1085`) do not hold; those claims are disproved under standard Lean axioms alongside the verified 1-parameter classifications (see `## Formalization Notes` below).

## Formalization Notes

1. **Section 3, Class A2 (`main.tex:170–175, 209–221`, `arXiv:1501.00793v2`):** The printed matrix `Λ` places `1` instead of `0` in entry `(3, 4)` (`main.tex:173, 212, 219`), which fails Lie-bracket preservation (`⁅Y₂, Y₃⁆` vs `Y₃` terms). We verify this counterexample (`Papers.arxiv_1501_00793.a2_printed_lambda_counterexample`), use the bracket-preserving lower-triangular matrix `matLambdaA2` with `(0, 0, 1, 0)` in row 3, and prove `lemma_3_1_A2` and `theorem_3_1_A2` in full.
2. **Section 4, Class A3 (`main.tex:313–322`, `arXiv:1501.00793v2`):** Lemma 4.1 (`[g]_α` is 2-parameter) and the cross-frame 2-parameter classification hold under `k ≠ 0` (`lemma_4_1_A3`, `theorem_4_2_A3`). When `k = 0`, `D(t) → asympDA3 lam1 lam2 lam4 < ∞`, forcing full frame rigidity and 1-parameter `[g]_α` and `[g]`, proved via counterexample `Papers.arxiv_1501_00793.a3_k_zero_counterexample` and sharp classifications `Papers.arxiv_1501_00793.a3_k_zero_classification`, `Papers.arxiv_1501_00793.a3_k_zero_twoFrames_iff`.
3. **Section 10.2, Class A9ii (`main.tex:993–1086`, `arXiv:1501.00793v2`):** Exact Koszul calculation in `frameA9ii a₃` (`Y₀ = X₀, Y₁ = X₁, Y₂ = X₂, Y₃ = a₃ X₂ + X₃`) gives `-2 Ric[Y₂, Y₃] = a₃ (A - B)² / (A B)` and `-2 Ric[Y₃, Y₃] = a₃² (A - B)² / (A B)` (`a9ii_ricci_23`, `a9ii_ricci_diag`, `Papers.arxiv_1501_00793.disproof_a9ii_ricci_33_formula`), rather than `a₃² (A + B)² / (A B)` (`main.tex:993, 996`). Thus for `a₃ ≠ 0` any positive diagonal Ricci flow satisfies `A t = B t` and `HasDerivAt D 0 t` (hence never `HasDerivAt D (a₃² (A + B)² / (A B)) t` or `HasDerivAt D (4 a₃²) t`), and `D(t) = λ₄` is constant for all `a₃ ∈ ℝ` (`Papers.arxiv_1501_00793.disproof_a9ii_dD_dt_ode`):
   - **Lemma 10.1 (`main.tex:1004`, `arXiv:1501.00793v2`):** `Papers.arxiv_1501_00793.disproof_lemma_10_1_a9ii` proves under all standing hypotheses that `[g]_α` is not a 2-parameter family (`λ̄₄ ≠ λ₄` prevents `QuasiConvergesTo gBar g` for every `a₃ ∈ ℝ`, with explicit `a₃ = 1` witness `(1, 1, 1, 1)` vs `(1, 1, 1, 2)`).
   - **Theorem 10.2 (`main.tex:1085`, `arXiv:1501.00793v2`):** `Papers.arxiv_1501_00793.disproof_theorem_10_2_a9ii` proves under all standing hypotheses that `[g]` is not a 2-parameter family (`a₃' ≠ a₃ ∨ λ̄₄ ≠ λ₄` prevents `QuasiConvergesTo gBar g`, refuting both `(1, 1, 1, 2)` and opposite-sign `(-1, 1, 1, 1)` against `(1, 1, 1, 1)`).
   - **Standing-hypothesis non-vacuity (`GroupA9`, Class A9ii):** `Papers.arxiv_1501_00793.a9ii_standing_hypotheses_nonvacuous` exhibits distinct nontrivial smooth Ricci flows `(1, 1, 1, 1)` and `(1, 2/7, 2, 1)` on `GroupA9` over `[0, ∞)` satisfying `QuasiConvergesTo gBar g`.
   - **Downstream results omitted:** The 2-parameter assertions of **Lemma 10.1** (`main.tex:1004`) and **Theorem 10.2** (`main.tex:1085`) relying on `D(t) = λ₄ + 4 a₃² t → ∞` are not formalized (no conditional `(hFalse : ...) → ...` wrappers are stated); instead, `Papers.arxiv_1501_00793.a9ii_sameFrame_iff`, `Papers.arxiv_1501_00793.a9ii_twoFrames_iff`, `Papers.arxiv_1501_00793.a9ii_sameFrame_unique_params`, and `Papers.arxiv_1501_00793.a9ii_twoFrames_unique_params` prove the exact 1-parameter classifications on `GroupA9`.

## Formalized Statements

| Paper Statement / Topic | Module | Key Declarations |
| --- | --- | --- |
| Eq. (1)–(2), Definition 1.1 (`[h]`, normalized flow volume) | `QuasiConvergence.lean`, `NormalizedFlowWitness.lean` | `QuasiConvergesTo`, `equivalence_quasiConvergesTo`, `IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq`, `isSmoothNormalizedRicciFlowOn_normalizedRicciFlowA4Quotient`, `normalizedRicciFlowA4Quotient_metricTotalVolume_eq` |
| Left-invariant frames, `ḡ_α = A ḡ_β Aᵀ`, quotient descent | `LeftInvariantRicciFrame.lean` | `diagBasisBilin`, `frameTransform`, `gramMatrix_frameTransform`, `isMetricFlowOn_ricci_diagBasisBilin_iff`, `quasiConvergesTo_quotient_iff` |
| 4D unimodular solvable groups `A1`–`A6` & compact quotient `Γ \ A4` | `SolvableLieGroups4D.lean` | `GroupA1`–`GroupA6`, `basisA1`–`basisA6`, `LatticeA4`, `CompactManifoldA4` |
| 4D unimodular groups `A7` (`U3I0`), `A8` (`U3I2`), `A9` (`U3S1`) | `UnimodularLieGroups4D.lean` | `GroupA7`, `GroupA8`, `SL2Cover`, `GroupA9`, `basisA7`–`basisA9` |
| Section 2 (`A1`): 0-parameter class | `ClassesA1ToA2.lean` | `theorem_A1_quasiConvergesClass` |
| Section 3 (`A2`): Lemma 3.1, Theorem 3.1, `Λ` matrix repair | `ClassesA1ToA2.lean` | `lemma_3_1_A2`, `theorem_3_1_A2`, `a2_printed_lambda_counterexample` |
| Section 4 (`A3`): Lemma 4.1 (`k ≠ 0`), 2-frame thm, `k = 0` boundary | `ClassA3.lean` | `lemma_4_1_A3`, `theorem_4_2_A3`, `a3_k_zero_counterexample`, `a3_k_zero_classification`, `a3_k_zero_twoFrames_iff` |
| Section 5 (`A4`): Lemma 5.1, Theorem 5.1, quotient `CompactManifoldA4` | `ClassA4.lean`, `NormalizedFlowWitness.lean` | `lemma_5_1_A4`, `theorem_5_1_A4`, `theorem_5_1_A4_quotient`, `normalizedRicciFlowA4Quotient` |
| Section 6 (`A5`): Lemma 6.1, Theorem 6.1 | `ClassA5.lean` | `quasiConvergesTo_frameA5_sameFrame_iff`, `quasiConvergesTo_frameA5_iff`, `frameA5_sameFrame_two_param_family` |
| Section 7 (`A6`): Lemma 7.1, Theorem 7.1, 6 coordinate pairs | `ClassA6.lean`, `ClassA6Pairs.lean` | `quasiConvergesTo_frameA6_sameFrame_iff`, `quasiConvergesTo_frameA6_iff`, `a6_unique_of_pair_{12..34}` |
| Section 8 (`A7i`, `A7ii`): Lemmas 8.1–8.2, Theorems 8.1–8.2 | `ClassA7i.lean`, `ClassA7ii.lean` | `lemma_8_1_sameFrame_iff`, `theorem_8_1_twoFrames_iff`, `lemma_8_2_sameFrame_iff`, `theorem_8_2_twoFrames_iff` |
| Section 9 (`A8`): Lemma 9.1, Theorem 9.1 | `ClassA8Flow.lean`, `ClassA8.lean` | `lemma_9_1_sameFrame_iff`, `theorem_9_1_twoFrames_iff` |
| Section 10 (`A9i`, `A9ii`): product flow, true 1-param classes, Section 10.2 disproofs | `ClassA9.lean` | `isSmoothRicciFlowOn_ricciFlowA9i`, `a9ii_sameFrame_iff`, `a9ii_twoFrames_iff`, `disproof_a9ii_dD_dt_ode`, `disproof_lemma_10_1_a9ii`, `disproof_theorem_10_2_a9ii`, `a9ii_standing_hypotheses_nonvacuous` |

## Modules

- [`Papers/arxiv-1501.00793.lean`](Papers/arxiv_1501_00793/) — top-level export umbrella
- [`QuasiConvergence.lean`](Papers/arxiv_1501_00793/QuasiConvergence.lean) — Definition 1.1 and normalized Ricci flow volume preservation
- [`LeftInvariantRicciFrame.lean`](Papers/arxiv_1501_00793/LeftInvariantRicciFrame.lean) — left-invariant frame calculus and quotient descent
- [`SolvableLieGroups4D.lean`](Papers/arxiv_1501_00793/SolvableLieGroups4D.lean) — `GroupA1`–`GroupA6`, `CompactManifoldA4`, and ODE existence helpers
- [`UnimodularLieGroups4D.lean`](Papers/arxiv_1501_00793/UnimodularLieGroups4D.lean) — `GroupA7`–`GroupA9` (`SL2Cover × ℝ`)
- [`UnimodularFlowHelpers.lean`](Papers/arxiv_1501_00793/UnimodularFlowHelpers.lean) — shared asymptotic, rpow, and 4D frame helpers
- [`ClassesA1ToA2.lean`](Papers/arxiv_1501_00793/ClassesA1ToA2.lean) — Classes **A1** and **A2**
- [`ClassA3.lean`](Papers/arxiv_1501_00793/ClassA3.lean) — Class **A3** (`k ≠ 0` and `k = 0`)
- [`ClassA4.lean`](Papers/arxiv_1501_00793/ClassA4.lean) — Class **A4** and compact quotient `CompactManifoldA4`
- [`NormalizedFlowWitness.lean`](Papers/arxiv_1501_00793/NormalizedFlowWitness.lean) — unconditional non-flat normalized Ricci flow witness on `CompactManifoldA4`
- [`ClassA5.lean`](Papers/arxiv_1501_00793/ClassA5.lean) — Class **A5**
- [`ClassA6.lean`](Papers/arxiv_1501_00793/ClassA6.lean), [`ClassA6Pairs.lean`](Papers/arxiv_1501_00793/ClassA6Pairs.lean) — Class **A6** and six coordinate-pair determinations
- [`ClassA7i.lean`](Papers/arxiv_1501_00793/ClassA7i.lean), [`ClassA7ii.lean`](Papers/arxiv_1501_00793/ClassA7ii.lean) — Classes **A7i** and **A7ii**
- [`ClassA8Flow.lean`](Papers/arxiv_1501_00793/ClassA8Flow.lean), [`ClassA8.lean`](Papers/arxiv_1501_00793/ClassA8.lean) — Class **A8**
- [`ClassA9.lean`](Papers/arxiv_1501_00793/ClassA9.lean) — Class **A9i**, true 1-parameter **A9ii**, Section 10.2 disproofs, and non-vacuity

## Source & Attribution

- **Title:** *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
- **Author:** Songbo Hou
- **Source & Identifier:** [https://arxiv.org/abs/1501.00793](https://arxiv.org/abs/1501.00793) (`arXiv:1501.00793v2`; *Differential Geometry and its Applications* **52** (2017), 20–41)
- **Copyright:** Copyright (c) 2015 the author(s)
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties (CC BY 4.0 §5):** The adapted work is provided as-is without representations or warranties of any kind.
- **Modifications / Adaptation Notice:** This Lean 4 formalization and `README.md` are an AI-generated mathematical formalization adapted from `arXiv:1501.00793v2` (translated and verified in Lean 4, with repairs in Sections 3–4 and refutations in Section 10.2). No endorsement by or affiliation with the original author or copyright holders is implied.
