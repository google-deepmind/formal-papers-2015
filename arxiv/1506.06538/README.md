# *A Study on Linear Jaco Graphs* (`arXiv:1506.06538v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *A Study on Linear Jaco Graphs* by Johan Kok, Susanth C., and Sunny Joseph Kalayathankal (`arXiv:1506.06538v1`, compiled source `Linear_Function_Jaco__V2.tex`).

## Formalization Notes

All items below refer strictly to compiled LaTeX in `Linear_Function_Jaco__V2.tex` (`arXiv:1506.06538v1`). Standing assumptions of the paper are $m \in \mathbb{N}$ ($m \ge 1$) and $c \in \mathbb{N}_0$, except where Section 3.1 explicitly relaxes to $m \ge 0$.

1. **Definition 1.2, Lemma 1.1(d), and Corollary 1.2** (`arXiv:1506.06538v1`, lines 60–83)
   - *Discrepancy*: Definition 1.2 prints $c_{f(x), n} = \min \{ k < n : m k + c_{f(x), k} \ge n \}$, omitting $+ c$ (implicit in Lemma 1.1(d)'s proof at line 79, where $\ell + d^+(v_\ell) = m\ell + c + c_{f(x),\ell} \ge n$, though line 79 itself miswrites $\ell + d^+(v_\ell) = ((m-1)\ell + c) + c_{f(x),\ell} \ge n$) and leaving the lower bound $1 \le k$ implicit (needed when $c \ge n \ge 2$). Under the literal series `jacoSeqPaper`, Lemma 1.1(d) ($d^+(v_n) = (m-1)n + c + c_{f(x), n}$) and Corollary 1.2 ($d^-(v_{n+1}) = (n+1) - c_{f(x), n+1}$) do not hold for $c \ge 1$.
   - *Lean counterexamples*: `Papers.arxiv_1506_06538.erratum_def12_lemma11d_counterexample` ($m = 1, c = 1, n = 3$: `rootJacoOutDeg 1 1 3 = 2` whereas `0 * 3 + 1 + jacoSeqPaper 1 3 = 3`) and `Papers.arxiv_1506_06538.erratum_cor12_counterexample` ($m = 1, c = 1, n = 2$: `jacoInDeg 1 1 3 = 2` whereas `3 - jacoSeqPaper 1 3 = 1`).
   - *Repaired formalization*: `jacoSeq m c n` (incorporating $+ c$ and $1 \le k < n$) together with `rootJacoOutDeg_eq_jacoSeq`, `rootJacoDigraph_outDegree_eq_jacoSeq`, and `jacoInDeg_succ_eq_sub_jacoSeq` in `Papers.arxiv_1506_06538.RootJacoGraph`.

2. **Proposition 1.3** (`arXiv:1506.06538v1`, lines 84–91)
   - *Discrepancy*: Proposition 1.3 states that for $k \in \mathbb{N}$ and $0 \le g(x) < f(x)$ (where $g(x) = m_1 x + c_1$, $m_1 \ge 1$), $c_{f(x), m k + c_{f(x), k} - g(x)} = k$. First, the subscript omits $+ c$. Second, the global function inequality $g(x) < f(x)$ is insufficient for $k \ge 3$ even when $c = 0$: taking $f(x) = 2x$ ($m = 2, c = 0$) and $g(x) = x$ ($m_1 = 1, c_1 = 0$) satisfies $0 < g(x) < f(x)$ for all $x \ge 1$, yet at $k = 3$ (where $c_{2x, 3} = 1$) we have $2 \cdot 3 + c_{2x, 3} - 3 = 4$ and $c_{2x, 4} = 2 \ne 3$.
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_prop13_counterexample` (covering $m = 2, c = 0, g(x) = x, k = 3$ as well as $m = 1, c = 1, g(x) = x, k = 3$ at $x = 3$).
   - *Repaired formalization*: `jacoSeq_shift_sub_eq_iff` (and `jacoSeq_shift_sub_eq`, `jacoSeq_shift_sub_eq_of_lt`) in `Papers.arxiv_1506_06538.RootJacoGraph`, proving that `jacoSeq m c (m * k + c + jacoSeq m c k - g) = k` holds if and only if $g \le m + c$ (when $k = 1$) or $g < m + (c_{f(x), k} - c_{f(x), k-1})$ (when $k \ge 2$).

3. **Proposition 2.2** (`arXiv:1506.06538v1`, lines 128–135)
   - *Discrepancy*: Proposition 2.2 states its prime Jaconian vertex ($v_i$) and Jaconian set ($\{v_\ell : i \le \ell \le f(1) + 1\}$) claims for $J_{f(i)}(f(x))$ ($1 \le i \le f(1)$), whereas the accompanying proof (lines 133–134) analyzes $J_{f(i)+1}(f(x))$. In $J_{f(1)}(f(x))$, the vertex $v_{f(1)+1}$ does not lie in the vertex set, and for $f(x) = x + 1$ ($m = 1, c = 1$) and $i = 2 \le f(1) = 2$, the graph $J_{f(2)}(f) = J_3(x + 1)$ is $K_3$, whose prime Jaconian vertex is $v_1$ rather than $v_2$.
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_prop22_counterexample`.
   - *Repaired formalization*: `prop22_repaired` in `Papers.arxiv_1506_06538.FiniteJacoGraph`, proving the exact statement for `J_{linearFun m c i + 1}` when $1 \le m$ and $1 \le i \le f(1)$.

4. **Remark on maximum-degree increments** (`arXiv:1506.06538v1`, line 161)
   - *Discrepancy*: The remark following Proposition 2.5 asserts that whenever $\Delta(J_n(f(x)))$ increases from $n$ to $n + 1$, it always satisfies $\Delta(J_{n+1}(f(x))) = \Delta(J_n(f(x))) + m$. In fact, adding a single vertex increases each existing vertex degree by at most $1$ and sets the new vertex's degree to $d^-(v_{n+1}) \le d^-(v_n) + 1 \le \Delta(J_n(f(x))) + 1$, so any jump equals $+1$ rather than $+m$. For $f(x) = 2x$ ($m = 2, c = 0$), $\Delta(J_3(2x)) = 2$ while $\Delta(J_4(2x)) = 3 \ne 2 + 2$.
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_remark_maxDegree_jump_counterexample`.
   - *Repaired formalization*: `maxDegree_succ_eq_or_eq_add_one` in `Papers.arxiv_1506_06538.FiniteJacoGraph`, proving `(finiteJacoGraph m c (n + 1)).maxDegree ∈ {(finiteJacoGraph m c n).maxDegree, (finiteJacoGraph m c n).maxDegree + 1}`.

5. **Theorem 3.2** (`arXiv:1506.06538v1`, lines 193–202)
   - *Discrepancy*: Theorem 3.2 writes $\epsilon(J_n(mx)) = \epsilon(\mathbb{H}(J_n(mx))) + \sum_{i=1}^k d^+(v_i)$ with $k = \Delta(J_n(mx))$ and the infinite root-digraph out-degrees $d^+(v_i)$. Two conditions can fail for $m \ge 2$ or unsaturated vertices: (a) $\Delta(J_n(mx))$ need not equal the 1-based index $p$ of the prime Jaconian vertex, and (b) for $i \le p$, the finite out-degree in $J_n(mx)$ is $\min(n - i, d^+(v_i))$ rather than $d^+(v_i)$. For $m = 2, n = 3$ ($\Delta = 2$, $p = 1$, $3$ edges), summing either `rootJacoOutDeg` or `finiteJacoOutDeg` up to $k = 2$ gives $6 \ne 3$ and $4 \ne 3$; for $m = 2, n = 2$ ($p = 1 = \Delta$, $1$ edge), replacing `finiteJacoOutDeg` with `rootJacoOutDeg` gives $2 \ne 1$. (The literal published formula holds for the unit-slope case $m = 1, c = 0, n \ge 2$.)
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_thm32_counterexample`.
   - *Repaired formalization*: `thm32_repaired`, `thm32_saturated_rootOutDeg`, and `thm32_unit_slope` in `Papers.arxiv_1506_06538.ArcCountZeckendorf`.

6. **Lemma 3.6** (`arXiv:1506.06538v1`, line 234)
   - *Discrepancy*: The right-hand side of Lemma 3.6 prints an extra nested index $d^+(v_{i + d^+(v_{i + d^+(v_{i-1})})}) = i$, whereas the proof (line 237, $\ell = i + d^+(v_{i-1})$) proves $d^+(v_{i + d^+(v_{i-1})}) = i$. At $i = 3$, since $d^+(v_2) = 1$, $d^+(v_4) = 3$, and $d^+(v_6) = 4$, the nested expression evaluates to $4 \ne 3$.
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_lemma36_counterexample`.
   - *Repaired formalization*: `lemma36_repaired` in `Papers.arxiv_1506_06538.ArcCountZeckendorf`.

7. **Theorem 3.8** (`arXiv:1506.06538v1`, lines 256–264)
   - *Discrepancy*: Both expressions in Theorem 3.8 contain index typos: line 257 writes $f(f(1)+1)+1)+1$ for the vertex count (instead of $f(f(1)+1)+1$) and $f(f(1)+1) - f(1)$ for the Hope clique order (instead of $f(f(1)+1) - f(1) + 1$), while line 258 writes $m^2 + m(c+1) + 2$ (instead of $m^2 + m(c+1) + c + 1$) and $m^2 + m(c-1) - c + 2$ (instead of $m^2 + m c + 1$). At $m = 2, c = 0$ ($N = 7$ gives $15$ edges; $N = 8$ gives $19$ edges), the line 257 formula yields $11$ and the line 258 formula yields $11$ over $\mathbb{Z}$ (and $20$ under truncated natural-number subtraction). At $m = 2, c = 1$ (where $c - 1 = 0$ avoids integer underflow; $N = 10$ gives $33$ edges and $N = 11$ gives $39$ edges), line 257 yields $27$ and line 258 yields $22$.
   - *Lean counterexample*: `Papers.arxiv_1506_06538.erratum_thm38_counterexample`.
   - *Repaired formalization*: `thm38_repaired` in `Papers.arxiv_1506_06538.ArcCountZeckendorf`.

## Source & Attribution

- **Title**: *A Study on Linear Jaco Graphs*
- **Author(s)**: Johan Kok, Susanth C., Sunny Joseph Kalayathankal
- **Copyright**: Copyright © 2015 Johan Kok, Susanth C., Sunny Joseph Kalayathankal (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.06538v1 (`arXiv:1506.06538v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, structural property, illustration, lemma, proposition, corollary, and theorem across Sections 1, 2, 3, and 3.1 of `arXiv:1506.06538v1` is formalized under standard Lean axioms inside `namespace Papers.arxiv_1506_06538`, using `Digraph`, `SimpleGraph`, and Zeckendorf representation infrastructure (`Nat.zeckendorf`). Seven published statement discrepancies identified during formalization are documented with explicit Lean counterexamples and proved in sharp amended form; see `## Formalization Notes`.

## Module Overview

| Section(s) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 | `Papers.arxiv_1506_06538.RootJacoGraph` ([`RootJacoGraph.lean`](Papers/arxiv_1506_06538/RootJacoGraph.lean)) | `linearFun`, `jacoInDeg`, `rootJacoDigraph`, `rootJacoOutDeg`, `jacoSeqPaper`, `jacoSeq`, Lemma 1.1, Corollary 1.2, Proposition 1.3 (counterexample & sharp criteria) |
| Section 2 | `Papers.arxiv_1506_06538.FiniteJacoGraph` ([`FiniteJacoGraph.lean`](Papers/arxiv_1506_06538/FiniteJacoGraph.lean)) | `finiteJacoDigraph`, `finiteJacoGraph`, degree laws, `jaconianSet`, `primeJaconian`, `hopeVerts`, `hopeSubgraph`, Properties 1–4, Illustration 1, Lemmas 2.1, 2.3, 2.4, Propositions 2.2 & 2.5, `Δ` step bound, Theorem 2.6 |
| Section 3 | `Papers.arxiv_1506_06538.ArcCountZeckendorf` ([`ArcCountZeckendorf.lean`](Papers/arxiv_1506_06538/ArcCountZeckendorf.lean)) | General edge/arc sums, Proposition 3.1, Theorem 3.2 (counterexample & repaired), Corollary 3.3, Lemma 3.4, Corollary 3.5, Lemma 3.6 (counterexample & repaired), Bettina's Theorem (`bettina_theorem`, Theorem 3.7), Illustration 2 (`J_15(x)`, `44` edges), Theorem 3.8 (counterexample & repaired) |
| Section 3.1 | `Papers.arxiv_1506_06538.LinearRecovery` ([`LinearRecovery.lean`](Papers/arxiv_1506_06538/LinearRecovery.lean)) | Simultaneous recovery (`recover_linearFun_params`), minimal order `J_{f(2)+1}(f)`, Proposition 3.9, `IsFRelated`, `m = 0` disjoint clique union (`cliqueQuotGraph`), Illustration 3 (`J_15(3)`, `21` edges), complete-graph characterization, positive-slope connectivity, `K_s ⊔ K_t` uniqueness |

## Verification

Build the package from its root directory:

```bash
lake build
```
