# Lean 4 Formalization of *Paper On Statistics Of Repetitions* (`arXiv:1505.04715v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Alan M. Turing's declassified Second World
War manuscript *Paper On Statistics Of Repetitions* (UK National Archives reference HW 25/38,
typeset by Ian Taylor as `arXiv:1505.04715v2`).

All definitions, theorems, counterexamples, and repairs are proved entirely under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.
One local typesetting slip in the compiled wrong-comparison ratio display (`main.tex:67–70`) is
documented, counterexampled, sharply repaired, and reconciled with Turing's downstream urn
derivation, and the finite-circle aperiodicity hypothesis (`IsAperiodicCircle`) for the circular
repeat expansion and card-count identities (`main.tex:120–123, 142–149`) is recorded alongside the
unconditional periodic-remainder identity; see [Formalization Notes](#formalization-notes).

## Module Overview

- `Papers/arxiv_1505_04715/BayesianHatted.lean` (`main.tex:55–70, 185`):
  - Odds `odds`, finite-universe fit probability `fitProbability`, and Bayes' rule in odds form
    (`odds_fitProbability_bayes`, `odds_condProb_bayes`).
  - Repetition figures `repFigure`, repeat counts `repeatCount`, exact uniform pair counting
    (`card_matchingPairs`, `hatted_wrong_ratio_general`, `hatted_wrong_ratio_eq`), and invariance
    under uniform additive keys on `ZMod 26` (`hatted_encipher_wrong_ratio_zmod26`).
  - Formal counterexamples to the two typesetting slips in the printed wrong-comparison formula
    (`hatted_wrong_ratio_printed_counterexample`,
    `hatted_wrong_ratio_printed_counterexample_L_mismatch`,
    `hatted_wrong_ratio_printed_counterexample_factorial_mismatch`).
- `Papers/arxiv_1505_04715/CircularRepeats.lean` (`main.tex:99–157`):
  - Circular text comparisons on `ZMod N`, rotational orbit decomposition for $1 \le d \le N / 2$
    (including the exact $180^\circ$ half-rotation case), and total overlap $N(N - 1) / 2$
    (`card_distinctPairs_eq_div_two`, `card_rotationPairs_lt_half`, `card_rotationPairs_half`,
    `sum_card_rotationPairs`).
  - Apparent ($M_r$) and actual ($N_r$) $r$-gramme repeats, the Hollerith frequency formula
    $M_r = \sum_w n_w(n_w - 1) / 2$ (`apparentRepeats_eq_sum_choose_two`), first- and
    second-difference inversion $N_r = M_r - 2 M_{r+1} + M_{r+2}$
    (`actualRepeats_eq_second_diff_nat`, `actualRepeats_eq_second_diff_int`), the unconditional
    decomposition $M_r = M_N + \sum_{k=0}^{N - r - 1} (k + 1) N_{r + k}$
    (`apparentRepeats_eq_apparentRepeats_N_add_sum_actualRepeats`), and the expansion
    $M_r = \sum_{m=r}^{N-1} (m - r + 1) N_m$ for aperiodic circles
    (`IsAperiodicCircle.apparentRepeats_eq_sum_Ico`, `heptagramme_contribution_to_tetragramme`).
  - Total urn card count $N(N - 1) / 2 - M_1$ (`totalCircularCards_eq_overlap_sub_M1`) and
    $N(N - 1) / 2 - \sum r N_r$ (`IsAperiodicCircle.totalCircularCards_eq`), no-repeat card count
    (`IsAperiodicCircle.noRepeatCards_eq`), non-vacuity witness (`exists_aperiodicCircle`), and the
    hatted urn derivation yielding $r$-gramme proportions $25 / 26^{r+1}$ and no-repeat proportion
    $25 / 26$ (`hattedActual_eq`, `hattedTotalCards_eq`, `hatted_rgramme_proportion`,
    `hatted_noRepeat_proportion`).
- `Papers/arxiv_1505_04715/UrnRenewal.lean` (`main.tex:71–94, 162–166`):
  - Urn card words `X^r O` (`cardWord`), drawn repetition figures (`drawFigure`), draw-count and
    no-repeat card-count identities (`draw_count_eq`, `count_zero_eq_sub_sum_cardCounts`), and
    unique figure decomposition (`encodeFigure`, `drawFigure_encodeFigure`, `drawFigure_injective`).
  - Greedy comparison extraction (`extractComparisons`) verified on Turing's overlap-12 example
    (`turing_overlap12_example`, `turing_overlap12_first`, `turing_overlap12_second`).
  - Urn distributions `IsUrnDistribution`, discrete renewal kernel `urnStepKernel` on canonical
    renewal-measure carriers, acceptance-probability recurrence (`acceptanceProb_zero`,
    `acceptanceProb_succ`), Turing's Renewal Limit Theorem
    `acceptanceProb α n → 1 / (1 + ∑' r, r * α r)` (`tendsto_acceptanceProb`), and the hatted
    urn specialization proving `acceptanceProb hattedAlpha n = 25 / 26` for every $n \ge 1$
    (`acceptanceProb_hattedAlpha_eq`, `tendsto_acceptanceProb_hattedAlpha`).
- `Papers/arxiv_1505_04715/LogOdds.lean` (`main.tex:168–218`):
  - Exact i.i.d. draw probability of a concrete card sequence (`cardsDrawProb_eq_rightDrawProb`),
    exact finite-overlap and large-overlap right/wrong comparison probabilities
    (`exactRightComparisonProb`, `rightComparisonProb`, `wrongComparisonProb`), asymptotic
    convergence of the inverse acceptance factor (`tendsto_inv_acceptanceProb_succ`), and exact
    equality between the hatted urn wrong-comparison formula and the repaired Page II ratio
    (`wrongComparisonProb_eq_repaired_hatted_ratio`, `wrongComparisonProb_eq_hatted_wrong_ratio`).
  - Turing's posterior odds formula `q` (`posteriorOdds_eq`) and log-odds scoring formula
    `log q = log λ + ∑ μ_r k_r - ν L + log [(1 - ∑ α_r)(1 + ∑ r α_r)]` (`log_posteriorOdds_eq`)
    with weights `weightMu` ($\mu_r$) and `weightNu` ($\nu$).
  - Quantitative two-sided error bounds verifying $\nu = \log(25 / (26 A)) \approx \sum \alpha_r - 2/51$
    (`weightNu_approx_bounds`, `abs_weightNu_sub_approx_le`), exact overlap-zero discrepancy
    analysis contrasting the asymptotic and exact finite-$L$ odds at $L = 0, k = 0$
    (`log_posteriorOdds_overlap_zero`, `exact_overlap_zero_no_discrepancy`,
    `overlapZeroDiscrepancy_argument_sub_one`), hatted specialization
    (`hattedAlpha_weights_and_odds`), and a non-vacuity witness on Turing's Page I overlap-105
    example (`exists_nonHatted_turing_example`).

## Axioms

All definitions and theorems in this formalization depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s (verified across 522 audited declarations).

## Source & Attribution

- **Title**: *Alan M. Turing: Paper on Statistics of Repetitions* (*Paper On Statistics Of Repetitions*)
- **Author(s)**: Alan M. Turing (underlying UK National Archives manuscript HW 25/38); typeset and submitted to arXiv by Ian Taylor
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification (original Crown copyright expired).
- **Source**: https://arxiv.org/abs/1505.04715 (`arXiv:1505.04715v2`); arXiv math.HO (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

These notes record statement discrepancies and explicit finite-circle hypotheses clarified when
formalizing `main.tex` (`arXiv:1505.04715v2`, Alan M. Turing's *Paper On Statistics Of
Repetitions*, typeset from UK National Archives HW 25/38 by Ian Taylor), together with formal
counterexamples and repairs proved under standard Lean axioms.

### 1. Wrong-comparison ratio formula (`main.tex:67–70`, Turing Script page II)

**Compiled statement (`main.tex:67–70`, `arXiv:1505.04715v2`):**
For a repetition figure of overlap $L$ with $R$ repeated letters under uniform ("hatted") 26-letter
encipherment keys, the typeset text prints
$$\frac{\text{Number of relevant wrong comparisons}}{\text{Total number of wrong comparisons}}
  = \left(\frac{L}{26}\right)^R \left(\frac{25}{26!}\right)^{L - R}.$$

**Statement discrepancy:**
This display contains two transcription/typesetting slips relative to the intended binomial
product: the first base prints $L / 26$ in place of $1 / 26$, and the second denominator prints
$26!$ in place of $26$. Both are confirmed as local typesetting slips by Turing's own later
derivation of the same quantity via the hatted urn at `main.tex:178–179`, which equals
$$\frac{26}{25} \left(\frac{25}{26}\right)^{L + 1 - \sum (r + 1) k_r}
  \prod_{r=1}^{\infty} \left(\frac{25}{26^{r+1}}\right)^{k_r}
  = \left(\frac{1}{26}\right)^R \left(\frac{25}{26}\right)^{L - R}.$$

**Formal counterexamples (standard Lean axioms only):**
- `Papers.arxiv_1505_04715.hatted_wrong_ratio_printed_counterexample` (`BayesianHatted.lean`):
  at overlap $L = 2$ with repetition figure `![true, false]` ($R = 1$), the true proportion is
  $25 / 676$, whereas the printed formula evaluates to $(2 / 26) \cdot (25 / 26!) \neq 25 / 676$.
- `Papers.arxiv_1505_04715.hatted_wrong_ratio_printed_counterexample_L_mismatch`
  (`BayesianHatted.lean`): isolates the $L$ vs. $1$ slip at $L = 2$, `![true, true]` ($R = 2$),
  where the true proportion is $1 / 676$ versus $(2 / 26)^2 = 4 / 676$.
- `Papers.arxiv_1505_04715.hatted_wrong_ratio_printed_counterexample_factorial_mismatch`
  (`BayesianHatted.lean`): isolates the $26!$ vs. $26$ slip at $L = 1$, `![false]` ($R = 0$),
  where the true proportion is $25 / 26$ versus $25 / 26!$.

**Sharp repair and downstream reconciliation:**
- `Papers.arxiv_1505_04715.hatted_wrong_ratio_eq` (`BayesianHatted.lean`) proves the exact
  proportion `(1 / 26)^R * (25 / 26)^(L - R)` over `Fin 26` (generalized to any finite nonempty
  alphabet in `hatted_wrong_ratio_general` and verified invariant under uniform additive keys on
  `ZMod 26` in `hatted_encipher_wrong_ratio_zmod26`).
- `Papers.arxiv_1505_04715.wrongComparisonProb_eq_repaired_hatted_ratio` (`LogOdds.lean`) proves
  that Turing's urn-derived wrong-comparison formula (`main.tex:178–179`) simplifies identically to
  this repaired expression `(1 / 26)^R * (25 / 26)^(L - R)`, and all downstream odds and log-odds
  results (`main.tex:185–218`) are proved intact.

### 2. Aperiodicity hypothesis for finite-circle repeat expansion and urn card counts (`main.tex:120–123, 142–149`, Turing Script pages V–VI)

**Compiled statements (`main.tex:120–123, 142–149`, `arXiv:1505.04715v2`):**
For circular comparisons on a text of length $N$ written around a circle (`main.tex:105–108`),
Turing expresses the apparent $r$-gramme count $M_r$ in terms of actual repeat counts $N_m$ as
$$M_r = N_r + 2 N_{r+1} + 3 N_{r+2} + \dotsc$$
(`main.tex:120–123`), and writes the total number of urn cards as $N(N - 1)/2 - \sum r N_r$
(`main.tex:142–149`), with no-repeat card count $N_0 = N(N - 1)/2 - \sum (r + 1) N_r$
(`main.tex:101, 142–149`).

**Clarified finite-circle hypothesis:**
On a finite cyclic circle `ZMod N`, the first- and second-difference inversions
($M_r - M_{r+1} = \sum_{k < N - r} N_{r+k}$ and $N_r = M_r - 2 M_{r+1} + M_{r+2}$) and the
total-card identity `totalCircularCards s = N * (N - 1) / 2 - M_1` hold unconditionally for every
circular text $s : \mathrm{ZMod}\, N \to \alpha$. However, if $s$ has a nontrivial rotational
period ($s(i + d) = s(i)$ for all $i$ and some $d \neq 0$), then pairs of positions separated by $d$
match at all $N$ offsets and contribute full-circle wrap-around apparent repeats $M_N > 0$ (hence
$M_r \ge M_N > 0$) while having no differing flanking letters and contributing $0$ to $N_m$ for
every $m$. For instance, on the constant circle $s(i) = 0$ over $\mathrm{ZMod}\, 4$
($N(N - 1)/2 = 6$), every pair matches everywhere, so $M_1 = M_4 = 6$, $N_m = 0$ for all $m$, and
`totalCircularCards s = 0`, whereas $\sum_{k=0}^{2} (k + 1) N_{1+k} = 0$ and
$4 \cdot 3 / 2 - \sum_{r=1}^{3} r N_r = 6$.

**Formalization in `CircularRepeats.lean`:**
- **Unconditional periodic-remainder identity:**
  `Papers.arxiv_1505_04715.apparentRepeats_eq_apparentRepeats_N_add_sum_actualRepeats` proves
  $M_r = M_N + \sum_{k=0}^{N - r - 1} (k + 1) N_{r + k}$ for all circular texts $s$, alongside the
  unconditional inversion and card-count identities
  `Papers.arxiv_1505_04715.apparentRepeats_sub_succ_eq_sum_actualRepeats`,
  `Papers.arxiv_1505_04715.actualRepeats_eq_second_diff_int`, and
  `Papers.arxiv_1505_04715.totalCircularCards_eq_overlap_sub_M1`.
- **Aperiodic specialization (matching Turing's formulas):** assuming
  `Papers.arxiv_1505_04715.IsAperiodicCircle s` (no nonzero rotation preserves $s$, inhabited by
  `Papers.arxiv_1505_04715.exists_aperiodicCircle` on `ZMod 5 → Fin 26`),
  `Papers.arxiv_1505_04715.IsAperiodicCircle.apparentRepeats_N_eq_zero` gives $M_N = 0$, yielding
  `Papers.arxiv_1505_04715.IsAperiodicCircle.apparentRepeats_eq_sum_mul_actualRepeats`,
  `Papers.arxiv_1505_04715.IsAperiodicCircle.apparentRepeats_eq_sum_Ico`,
  `Papers.arxiv_1505_04715.IsAperiodicCircle.totalCircularCards_eq`, and
  `Papers.arxiv_1505_04715.IsAperiodicCircle.noRepeatCards_eq`.
