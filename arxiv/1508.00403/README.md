# Formalization of *On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs* (`arXiv:1508.00403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Victoria Horan, *"On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs"*,
> `arXiv:1508.00403v1` (2015-08-03), `main.tex`.

## Formalization Notes

Formalization notes for Victoria Horan, *"On the Existence of $t$-Identifying Codes in Undirected De
Bruijn Graphs"* (`arXiv:1508.00403v1`, 2015-08-03; compiled source
`main.tex`).

### 1. Metric-ball characterization in Lemma 2.2 (`main.tex`, lines 115–122)

- **Source location**: Section 2, Lemma 2.2 (lines 115–122).
- **Note**: Items (2) and (3) state that every string in $B_t(x)$ belongs either
  to $\{x\}$, to $[d]^g \oplus x_{b-f+1} \dots x_{n-f} \oplus [d]^{b-g}$ with strict inequalities
  $b > f$, $b > g$, $f + b + g \le t$, or to $[d]^{f-c} \oplus x_{b+1} \dots x_{n-f+b} \oplus [d]^c$
  with strict inequalities $f > b$, $f > c$, $b + f + c \le t$. Requiring strict inequalities omits
  boundary shift walks such as $B^1 F^1$ ($f = b = 1, g = 0$) and $F^1 B^1$ ($f = 0, b = g = 1$,
  or $b = f = 1, c = 0$), which preserve an $(n - 1)$-prefix or $(n - 1)$-suffix of $x$.
- **Lean counterexamples** (`Papers/arxiv_1508_00403/Errata.lean`, in
  `namespace Papers.arxiv_1508_00403`):
  - `ball_lemma_counterexample`: in `deBruijnGraph (Fin 3) 4`, the vertex
    `y = [0, 1, 2, 1]` lies in `metricBall [0, 1, 2, 0] 2` (sharing the prefix `[0, 1, 2]`), yet
    violates `IsStrictPaperBallRel`.
  - `ball_lemma_counterexample_bfb`: in `deBruijnGraph (Fin 3) 4`, `y = [1, 0, 1, 2]`
    lies in `metricBall [0, 0, 1, 2] 2` (sharing the suffix `[0, 1, 2]`), yet violates
    `IsStrictPaperBallRel`.
- **Formalized statement**: `ball_lemma_repaired` (`Errata.lean`) and
  `mem_metricBall_deBruijnGraph_iff` replace the strict inequalities with the weak inequalities
  $f \le b$, $g \le b$ (with $0 < b$) in the FBF branch and $b \le f$, $c \le f$ (with $0 < f$) in
  the BFB branch.

### 2. Upper bound on $t$-prefixes in Lemma 2.3 (`main.tex`, lines 133–135, 208–240)

- **Source location**: Section 2, Lemma 2.3 (lines 133–135) and proof formulas
  (lines 208–210, 228–235, 240).
- **Note**: Lemma 2.3 states that for $n \ge 2t$, the number of
  distinct $t$-prefixes appearing in $B_t(y) \setminus ([d]^t \oplus y_1 \dots y_{n-t})$ is at
  most $1 - d^{\lfloor t/2 \rfloor} + 2 \sum_{j=0}^{t-1} d^j$. Because of the omitted boundary cases
  from Lemma 2.2 and an algebraic sign/endpoint slip in the proof's case (3) sum
  (omitting $i = t$ and subtracting $d^{t/2}$ for even $t$ on line 233), the stated bound is too
  small whenever $t \ge 2$ and $d \ge 3$ (the actual sharp worst-case prefix bound is
  $2 \sum_{j=0}^{t-1} d^j$, which still remains strictly less than $d^t$ for $d \ge 3$ and $t \ge 1$,
  so Theorem 2.1 remains true).
- **Lean counterexamples** (`Papers/arxiv_1508_00403/Errata.lean`, in
  `namespace Papers.arxiv_1508_00403`):
  - `counting_lemma_counterexample_ternary`: in `deBruijnGraph (Fin 3) 4` ($d = 3$,
    $n = 4$, $t = 2$) with $y = [0, 1, 2, 2]$, the set `metricBall y 2 \ prefixFiber 2 y` has `8`
    distinct $2$-prefixes, exceeding `paperCountingFormula 3 2 = 6`.
  - `counting_lemma_counterexample_quaternary`: in `deBruijnGraph (Fin 4) 4`
    ($d = 4$, $n = 4$, $t = 2$) with $y = [0, 1, 2, 3]$, `metricBall y 2 \ prefixFiber 2 y` has
    `10` distinct $2$-prefixes, exceeding `paperCountingFormula 4 2 = 7`.
- **Formalized statement**: `ncard_prefixVertex_metricBall_diff_prefixFiber_le`
  (`NonBinary.lean`) and `counting_lemma_repaired` (`Errata.lean`) prove the sharp
  bound `2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j`, and `two_mul_sum_range_pow_lt_pow`
  (`Basic.lean`) proves this amended bound is strictly less than `Fintype.card α ^ t` for all
  `Fintype.card α ≥ 3`.

### 3. Auxiliary proof steps in Theorem 3.1 for $n = 4$ (`main.tex`, lines 510, 541–555)

- **Source location**: Section 3, proof of Theorem 3.1 for $\mathcal{B}(2, n)$ ($n \ge 4$),
  Case 1(a) (line 510) and Case 2(a) (lines 541–543).
- **Proof-step discrepancies** (Theorem 3.1 itself holds for all $n \ge 3$):
  1. **Case 1(a) (line 510)**: the proof claims that for $n \ge 4$, $B_1(x)$ has no strings with
     distinct second-to-last and third-to-last letters when $x = 0 a \dots a$. For $n = 4$ and
     $a = 1$, $x = 0111$ has $1$-neighbors $0011$ and $1011$, both of which have $0 \ne 1$ in
     positions $2$ and $3$ (second- and third-to-last).
  2. **Case 2(a) (lines 541–543)**: the equation $1 y_1 0 x_2 \dots x_{n-2} = 1 0 x_2 \dots x_{n-1}$
     forces $y_1 = 0$ and $x_2 = \dots = x_{n-1} = 0$ (so only $a = 0$ is possible, not an
     arbitrary $a \in \{0, 1\}$, and $x_n$ is not constrained to equal $0$ by that equation alone).
- **Lean witness & clarification** (`Papers/arxiv_1508_00403/Errata.lean`):
  - `binary_four_case1a_counterexample`: exhibits $x = 0111$, $y = 1110$, and the two distinct
    $1$-neighbors $z_1 = 0011, z_2 = 1011 \in B_1(x)$ with `z₁.val[1]? ≠ z₁.val[2]?` and
    `z₂.val[1]? ≠ z₂.val[2]?`.
  - `binary_case2a_forced_zero`: proves that the Case 2(a) string equality forces `y.val[0] = 0` and
    `x.val[i] = 0` for all `1 ≤ i < n - 1`.
  - `deBruijnGraph_two_isBallIdentifiable_one` (`Binary.lean`) provides a complete uniform proof valid
    for all $n \ge 4$ by inspecting coordinate `n - 2` directly.

## Source & Attribution

- **Title**: *On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs*
- **Author(s)**: Victoria Horan (Air Force Research Laboratory, Information Directorate)
- **Source**: https://arxiv.org/abs/1508.00403 (`arXiv:1508.00403v1`, 2015-08-03; `math.CO`)
- **Copyright / Dedication**: Public domain dedication under Creative Commons CC0 1.0 Universal
  (arXiv metadata; preprint public release notice `88ABW-2015-3796`).
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication)
  (https://creativecommons.org/publicdomain/zero/1.0/,
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties (Section 4(b) of CC0 1.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv_1508_00403/*.lean`)
  and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the
  source preprint; no endorsement by the original author or her institution is implied.

## Scope & Axiom Status

- **Complete compiled coverage**: Formalizes every compiled theorem, lemma, fact, example, and
  open conjecture in `main.tex` (Sections 1–4, excluding `%`-commented
  draft notes on lines 275–288 and 422–466):
  - Section 1 (Definitions 1.1–1.2, Fact 1.3, Definition 1.4): $t$-identifying codes,
    $t$-identifiability, $t$-twins, the equivalence between $t$-identifiability and having no
    $t$-twins, and undirected de Bruijn graphs $\mathcal{B}(d, n)$.
  - Section 2 & Abstract bullets 1–2: Bermond–Liu–Syska metric-ball characterization (repaired
    Lemma 2.2), repaired $t$-prefix counting bound (Lemma 2.3), $t$-identifiability of
    $\mathcal{B}(d, n)$ for $d \ge 3$ and $n \ge 2t$ (Theorem 2.1), $2$-identifiability of
    $\mathcal{B}(d, 3)$ and $\mathcal{B}(d, n)$ for $d \ge 3$ and $n \ge 3$ (Theorem 2.4), exact
    distance-$n$ existence (Theorem 2.5) with eccentricity/radius/diameter/center corollaries, and
    Figure 1 ($\mathcal{B}(2, 3)$ counterexample).
  - Section 3 (Theorem 3.1): minimum $1$-identifying code `{001, 010, 011, 101}` of size $4$ in
    $\mathcal{B}(2, 3)$, $n = 2$ non-identifiability witness, and $1$-identifiability of
    $\mathcal{B}(2, n)$ for all $n \ge 3$.
  - Section 4: formalization of the open conjecture (`HoranDeBruijnIdentifiableConjecture`) for
    $d \ge 3$, $n \ge 2$, $1 \le t \le n - 1$ and equivalence to the remaining $n < 2t, t \ne 2$
    regime.
- **Standard Lean axioms**: Every declaration in `Papers.arxiv_1508_00403` depends
  exclusively on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero external axioms and zero `sorry`s.
- **Formalization notes**: Compiled-source discrepancies in Lemma 2.2, Lemma 2.3, and
  two `n = 4` auxiliary proof steps in Theorem 3.1 are documented with compiling counterexamples
  and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_1508_00403/Errata.lean).

## Canonical Carriers Reused

- Simple graph extended distance, eccentricity, radius, diameter, and center
  (`SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.radius`,
  `SimpleGraph.ediam`, `SimpleGraph.diam`, `SimpleGraph.center`):
  `Mathlib.Combinatorics.SimpleGraph.Diam`
- Closed metric balls and identifying codes (`SimpleGraph.metricBall`,
  `SimpleGraph.IsBallIdentifyingCode`, `SimpleGraph.IsBallIdentifiable`, `SimpleGraph.HasTTwins`,
  `SimpleGraph.IsTTwinFree`, `SimpleGraph.ballIdentCodeNum`,
  `SimpleGraph.isBallIdentifiable_iff_not_hasTTwins`,
  `SimpleGraph.IsBallIdentifyingCode.card_add_one_le_two_pow`):
  `PaperLib.Combinatorics.SimpleGraph.MetricBall`, `IdentifyingCode.DistanceCode`
- Undirected de Bruijn graphs, reversal automorphisms, diameter bounds, and metric-ball
  characterization (`DeBruijnVertex`, `DeBruijnAdj`, `deBruijnDigraph`, `deBruijnGraph`,
  `DeBruijnVertex.revIso`, `Equiv.deBruijnGraphIso`, `edist_deBruijnGraph_le`,
  `mem_metricBall_deBruijnGraph_iff`, `mem_metricBall_one_deBruijnGraph_iff`,
  `mem_metricBall_two_deBruijnGraph_iff`):
  `PaperLib.Combinatorics.Words.DeBruijn`, `DeBruijnGraph`

All paper declarations live in `namespace Papers.arxiv_1508_00403`.

## Module Architecture & Source Correspondence

| Module | Source items (`main.tex`) | Main Lean declarations (`Papers.arxiv_1508_00403.*`) |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_1508_00403/Basic.lean) | Section 1 (Definitions 1.1–1.2, Fact 1.3, Definition 1.4); Section 4 item 2 | `deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins`, `deBruijnGraph_isBallIdentifiable_iff_of_card_eq`, `prefixVertex`, `prefixFiber`, `prefixFiber_subset_metricBall`, `prefixPattern`, `ncard_prefixPattern_le`, `sum_Icc_two_mul_pow_half_eq`, `two_mul_sum_range_pow_lt_pow`, `HoranDeBruijnIdentifiableConjecture` |
| [NonBinary.lean](Papers/arxiv_1508_00403/NonBinary.lean) | Section 2 (Theorem 2.1, repaired Lemma 2.3, Theorem 2.4, Theorem 2.5, Figure 1), Abstract bullets 1–2, lines 381 & 575 | `ncard_prefixVertex_metricBall_diff_prefixFiber_le`, `deBruijnGraph_isBallIdentifiable_of_two_mul_le`, `deBruijnGraph_three_isBallIdentifiable_two`, `deBruijnGraph_isBallIdentifiable_two_of_three_le`, `exists_edist_eq_of_three_le`, `eccent_deBruijnGraph_eq_of_three_le`, `radius_deBruijnGraph_eq_of_three_le`, `ediam_deBruijnGraph_eq_of_three_le`, `not_exists_edist_three_binary_three_zeroOneOne`, `radius_binary_three_eq_two`, `not_isBallIdentifiable_binary_three_two`, `horanDeBruijnIdentifiableConjecture_iff_remaining_cases` |
| [Binary.lean](Papers/arxiv_1508_00403/Binary.lean) | Section 3 (Theorem 3.1) | `binaryThreeIdentCode`, `isBallIdentifyingCode_binaryThreeIdentCode`, `isBallIdentifiable_binary_three_one`, `ballIdentCodeNum_binary_three_one`, `not_isBallIdentifiable_binary_two_one`, `deBruijnGraph_two_isBallIdentifiable_one`, `deBruijnGraph_isBallIdentifiable_one_of_card_two` |
| [Errata.lean](Papers/arxiv_1508_00403/Errata.lean) | Discrepancy counterexamples & repairs for Lemma 2.2, Lemma 2.3, and Theorem 3.1 (`n = 4`) | `IsStrictPaperBallRel`, `ball_lemma_counterexample`, `ball_lemma_counterexample_bfb`, `ball_lemma_repaired`, `paperCountingFormula`, `counting_lemma_counterexample_ternary`, `counting_lemma_counterexample_quaternary`, `counting_lemma_repaired`, `binary_four_case1a_counterexample`, `binary_case2a_forced_zero` |

## Joint Non-Vacuity & Benchmark Witnesses

- **Non-binary $2$-identifiability witnesses**: `deBruijnGraph_three_four_isBallIdentifiable_two` and
  `deBruijnGraph_three_three_isBallIdentifiable_two` inhabit the exact parameter regimes $n \ge 2t$
  and $(n, t) = (3, 2)$ over `Fin 3`.
- **Binary $1$-identifying code & sharpness**: `isBallIdentifyingCode_binaryThreeIdentCode` and
  `ballIdentCodeNum_binary_three_one` certify $\{001, 010, 011, 101\}$ as a minimum $1$-identifying
  code of size $4$ in $\mathcal{B}(2, 3)$, while `not_isBallIdentifiable_binary_two_one` and
  `not_isBallIdentifiable_binary_three_two` show sharpness of $n \ge 3$ and $t = 1$ in the binary case.
- **Distance & radius contrast**: `exists_edist_eq_of_three_le` and
  `radius_deBruijnGraph_eq_of_three_le` show radius $n$ for $d \ge 3$, contrasted with
  `eccent_binary_three_zeroOneOne_eq_two` and `radius_binary_three_eq_two` in $\mathcal{B}(2, 3)$.

## Verification Commands

- `lake build --no-ansi -q`
- `lake exe runLinter --no-build Papers.arxiv_1508_00403.Basic Papers.arxiv_1508_00403.NonBinary Papers.arxiv_1508_00403.Binary Papers.arxiv_1508_00403.Errata`
- `lake exe module-system Papers.arxiv_1508_00403.Basic Papers.arxiv_1508_00403.NonBinary Papers.arxiv_1508_00403.Binary Papers.arxiv_1508_00403.Errata`
- `lake exe axioms --module Papers.arxiv_1508_00403.Basic --module Papers.arxiv_1508_00403.NonBinary --module Papers.arxiv_1508_00403.Binary --module Papers.arxiv_1508_00403.Errata`
