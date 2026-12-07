# On the Equitable Vertex Arboricity of Complete Tripartite Graphs (`arXiv:1506.03530v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Zhiwei Guo, Haixing Zhao, and Yaping Mao, *On the equitable vertex arboricity of complete
tripartite graphs* (`arXiv:1506.03530v1`, `2015-06-10`).

## Formalization Notes

This document records three parallel statement discrepancies identified in the compiled LaTeX
source `main.tex` of Zhiwei Guo, Haixing Zhao, and Yaping Mao,
*On the equitable vertex arboricity of complete tripartite graphs* (`arXiv:1506.03530v1`,
`2015-06-10`). All other theorems, propositions, corollaries, and lemmas in the paper hold as
stated. Every counterexample and repaired characterization below is formalized under standard Lean
axioms in `Papers/arxiv_1506_03530/Errata.lean` on Mathlib's canonical
`SimpleGraph.completeEquipartiteGraph 3 n` carrier.

---

### 1. Lemma 6 (`main.tex` lines 585–608) and Theorem 2(iv) (`main.tex` lines 179–180)

* **Compiled source statement (`arXiv:1506.03530v1`)**:
  For every positive integer $k \equiv 4 \pmod 5$, Lemma 6 states
  $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \ge \frac{12k - 3}{5}$, and Theorem 2(iv) combines this
  with Lemma 5 ($\le \frac{12k - 3}{5}$) to conclude
  $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) = \frac{12k - 3}{5}$.
* **Mathematical analysis**:
  Writing $k = 5m + 4$ ($m \ge 0$), the proof of Lemma 6 (`main.tex` lines 591–608) considers an
  equitable $(12m + 8, 3)$-tree-coloring of $K_{4k, 4k, 4k}$, solves $5 c_5 + 6 c_6 = 60m + 48$ and
  $c_5 + c_6 = 12m + 8$ to obtain $c_5 = 12m$ and $c_6 = 8$, notes that every color class of size
  $5$ or $6$ lies inside a single partite set of size $4k = 20m + 16$, and concludes that no such
  coloring exists.
  * When $m = 0$ ($k = 4$, $K_{16, 16, 16}$), each partite set has size $16 < 36$, and $16$ admits
    no nonnegative integer representation $5 a + 6 b = 16$ with $b \ge 6$ (in fact $c_5 = 0$,
    $c_6 = 8$, and $6 \nmid 16$), so Lemma 6 and Theorem 2(iv) hold at $k = 4$:
    $\mathrm{va}_3^\equiv(K_{16, 16, 16}) = 9 = \frac{12 \cdot 4 - 3}{5}$.
  * For every $m \ge 1$ ($k = 5m + 4 \ge 9$), each partite set has size $20m + 16 \ge 36$. Splitting
    one partite set into $6$ classes of size $6$ and $4m - 4$ classes of size $5$
    ($6 \cdot 6 + 5(4m - 4) = 20m + 16$) and each of the other two partite sets into $1$ class of
    size $6$ and $4m + 2$ classes of size $5$ ($1 \cdot 6 + 5(4m + 2) = 20m + 16$) yields
    $c_6 = 6 + 1 + 1 = 8$ and $c_5 = (4m - 4) + 2(4m + 2) = 12m$, giving a proper equitable
    $(12m + 8)$-coloring (and hence an equitable $(12m + 8, 3)$-tree-coloring) of $K_{4k, 4k, 4k}$.
    Moreover, $t = 12m + 7$ is realized by $c_6 = 6 + 6 + 1 = 13$ and
    $c_5 = 2(4m - 4) + (4m + 2) = 12m - 6$, and $t = 12m + 6 = 3(4m + 2)$ is a multiple of $3$, so
    $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \le 12m + 6 = \frac{12k - 18}{5} < \frac{12k - 3}{5}$ for
    all $m \ge 1$. At $m = 1$ ($k = 9$, $K_{36, 36, 36}$),
    $\mathrm{va}_3^\equiv(K_{36, 36, 36}) = 18 \neq 21 = \frac{12 \cdot 9 - 3}{5}$.
* **Lean counterexamples and amended statements**:
  * `Papers.arxiv_1506_03530.equitablyTreeColorable_four_mul_five_mul_add_four_eight`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_three_thirtySix`
  * `Papers.arxiv_1506_03530.counterexample_lemma6_theorem2_iv`
  * `Papers.arxiv_1506_03530.le_strongEquitableVertexArboricity_four_mul_four` and
    `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_four_eq` (`ModZero.lean`)
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_eq_iff_of_mod_five_eq_four`:
    for $k > 0$ with $k \equiv 4 \pmod 5$,
    $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) = \frac{12k - 3}{5} \iff k = 4$.

---

### 2. Lemma 16 (`main.tex` lines 902–925) and Theorem 3(iv) (`main.tex` lines 200–201)

* **Compiled source statement (`arXiv:1506.03530v1`)**:
  For every positive integer $k \equiv 0 \pmod 5$, Lemma 16 states
  $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) \ge \frac{12k}{5}$, and Theorem 3(iv) combines this
  with Lemma 15 ($\le \frac{12k}{5}$) to conclude
  $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) = \frac{12k}{5}$.
* **Mathematical analysis**:
  Writing $k = 5m + 5$ ($m \ge 0$), Lemma 16 (`main.tex` lines 908–925) tests $t = 12m + 11$, solves
  $5 c_5 + 6 c_6 = 60m + 63$ and $c_5 + c_6 = 12m + 11$ to find $c_5 = 12m + 3$ and $c_6 = 8$, and
  concludes that no equitable $(12m + 11, 3)$-tree-coloring exists.
  * When $m = 0$ ($k = 5$, $K_{21, 21, 21}$), each partite set has size $21 < 36$, so $5 a + 6 b =
    21$ forces $b = 1$ on every part ($1 + 1 + 1 = 3 \neq 8$), and Lemma 16 / Theorem 3(iv) hold:
    $\mathrm{va}_3^\equiv(K_{21, 21, 21}) = 12 = \frac{12 \cdot 5}{5}$.
  * For every $m \ge 1$ ($k = 5m + 5 \ge 10$), each partite set has size $20m + 21 \ge 41 \ge 36$.
    Partitioning one partite set into $6$ classes of size $6$ and $4m - 3$ classes of size $5$
    ($36 + 5(4m - 3) = 20m + 21$) and each of the other two partite sets into $1$ class of size $6$
    and $4m + 3$ classes of size $5$ ($6 + 5(4m + 3) = 20m + 21$) gives $c_6 = 8$ and
    $c_5 = 12m + 3$ at $t = 12m + 11$. Similarly, $t = 12m + 10$ is realized by $c_6 = 6 + 6 + 1 =
    13$ and $c_5 = 2(4m - 3) + (4m + 3) = 12m - 3$, and $t = 12m + 9 = 3(4m + 3)$ is a multiple of
    $3$, giving $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) \le 12m + 9 = \frac{12k - 15}{5} <
    \frac{12k}{5}$ for all $m \ge 1$. At $m = 1$ ($k = 10$, $K_{41, 41, 41}$),
    $\mathrm{va}_3^\equiv(K_{41, 41, 41}) = 21 \neq 24 = \frac{12 \cdot 10}{5}$.
* **Lean counterexamples and amended statements**:
  * `Papers.arxiv_1506_03530.equitablyTreeColorable_four_mul_add_one_five_mul_add_five_eleven`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_three_fortyOne`
  * `Papers.arxiv_1506_03530.counterexample_lemma16_theorem3_iv`
  * `Papers.arxiv_1506_03530.le_strongEquitableVertexArboricity_four_mul_five_add_one` and
    `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_five_add_one_eq`
    (`ModOne.lean`)
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_add_one_eq_iff_of_mod_five_eq_zero`:
    for $k > 0$ with $k \equiv 0 \pmod 5$,
    $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) = \frac{12k}{5} \iff k = 5$.

---

### 3. Lemma 25 (`main.tex` lines 1232–1255) and Theorem 4(iv) (`main.tex` lines 222–223 and line 1367)

* **Compiled source statement (`arXiv:1506.03530v1`)**:
  For every positive integer $k \equiv 1 \pmod 5$ with $k \neq 1$, Lemma 25 states
  $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \ge \frac{12k + 3}{5}$, and Theorem 4(iv) combines
  this with Lemma 24 ($\le \frac{12k + 3}{5}$) to conclude
  $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) = \frac{12k + 3}{5}$ (note also that line 1367 in the
  proof of Theorem 4 writes $\frac{12k + 5}{5}$, a minor typographical slip for $\frac{12k + 3}{5}$
  from line 223).
* **Mathematical analysis**:
  Writing $k = 5m + 6$ ($m \ge 0$), Lemma 25 (`main.tex` lines 1238–1255) tests $t = 12m + 14$,
  solves $5 c_5 + 6 c_6 = 60m + 78$ and $c_5 + c_6 = 12m + 14$ to find $c_5 = 12m + 6$ and $c_6 = 8$,
  and concludes that no equitable $(12m + 14, 3)$-tree-coloring exists.
  * When $m = 0$ ($k = 6$, $K_{26, 26, 26}$), each partite set has size $26 < 36$, so $5 a + 6 b =
    26$ forces $b = 1$ on every part ($1 + 1 + 1 = 3 \neq 8$), and Lemma 25 / Theorem 4(iv) hold:
    $\mathrm{va}_3^\equiv(K_{26, 26, 26}) = 15 = \frac{12 \cdot 6 + 3}{5}$ (moreover, at $k = 1$,
    $\mathrm{va}_3^\equiv(K_{6, 6, 6}) = 3 = \frac{12 \cdot 1 + 3}{5}$ also holds).
  * For every $m \ge 1$ ($k = 5m + 6 \ge 11$), each partite set has size $20m + 26 \ge 46 \ge 36$.
    Partitioning one partite set into $6$ classes of size $6$ and $4m - 2$ classes of size $5$
    ($36 + 5(4m - 2) = 20m + 26$) and each of the other two partite sets into $1$ class of size $6$
    and $4m + 4$ classes of size $5$ ($6 + 5(4m + 4) = 20m + 26$) gives $c_6 = 8$ and
    $c_5 = 12m + 6$ at $t = 12m + 14$. Similarly, $t = 12m + 13$ is realized by $c_6 = 6 + 6 + 1 =
    13$ and $c_5 = 2(4m - 2) + (4m + 4) = 12m$, and $t = 12m + 12 = 3(4m + 4)$ is a multiple of $3$,
    giving $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \le 12m + 12 = \frac{12k - 12}{5} <
    \frac{12k + 3}{5}$ for all $m \ge 1$. At $m = 1$ ($k = 11$, $K_{46, 46, 46}$),
    $\mathrm{va}_3^\equiv(K_{46, 46, 46}) = 24 \neq 27 = \frac{12 \cdot 11 + 3}{5}$.
* **Lean counterexamples and amended statements**:
  * `Papers.arxiv_1506_03530.equitablyTreeColorable_four_mul_add_two_five_mul_add_six_fourteen`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_three_fortySix`
  * `Papers.arxiv_1506_03530.counterexample_lemma25_theorem4_iv`
  * `Papers.arxiv_1506_03530.le_strongEquitableVertexArboricity_four_mul_six_add_two` and
    `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_six_add_two_eq`
    (`ModTwo.lean`)
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le`
  * `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one_ne_one`
    and `Papers.arxiv_1506_03530.strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one`:
    for $k > 0$ with $k \equiv 1 \pmod 5$ and $k \neq 1$,
    $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) = \frac{12k + 3}{5} \iff k = 6$ (and across all
    $k > 0$ with $k \equiv 1 \pmod 5$, $\iff k = 1 \lor k = 6$).

## Source & Attribution

- **Title**: *On the equitable vertex arboricity of complete tripartite graphs*
- **Authors**: Zhiwei Guo, Haixing Zhao, and Yaping Mao
- **Copyright**: Copyright © 2015 Zhiwei Guo, Haixing Zhao, and Yaping Mao (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1506.03530 (`arXiv:1506.03530v1`, submitted `2015-06-10`;
  compiled LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind and
  subject to the disclaimer of warranties and limitation on liability in Sections 5–6 of `CC BY 3.0`
  (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1506_03530/`
  together with `README.md` are an AI-generated formalization adapted from `arXiv:1506.03530v1`,
  translating its definitions, propositions, corollaries, lemmas, and theorems into Lean 4 and
  supplying sharp repairs for the three lower-bound discrepancies noted in `## Formalization Notes`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every section of the compiled preprint (`Sections 1–3`, lines 1–1425 of `main.tex`) is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero `megatheorem`s, and zero open-conjecture hypotheses:

- **Carriers and invariants**: Complete equipartite graphs $K_\ell(n)$ (and in particular complete
  balanced tripartite graphs $K_{n, n, n}$) are represented directly by Mathlib's
  `SimpleGraph.completeEquipartiteGraph ℓ n` on `Fin ℓ × Fin n`. Equitable vertex maps
  (`Function.IsEquitableMap`), Meyer's equitable chromatic number
  (`SimpleGraph.equitableChromaticNumber`, from
  `PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber`), the
  Fan–Kierstead–Liu–Molla–Wu–Zhang equitable chromatic threshold
  (`SimpleGraph.equitableChromaticThreshold`), Wu–Zhang–Li's $(t, k)$-tree-colorings
  (`SimpleGraph.IsTreeColoring`, `SimpleGraph.IsEquitableTreeColoring`,
  `SimpleGraph.EquitablyTreeColorable`), equitable vertex $k$-arboricity
  (`SimpleGraph.equitableVertexArboricity`), and strong equitable vertex $k$-arboricity
  (`SimpleGraph.strongEquitableVertexArboricity`) are developed generally in
  `PaperLib.Combinatorics.SimpleGraph.VertexArboricity.EquitableThreshold`,
  `PaperLib.Combinatorics.SimpleGraph.VertexArboricity.TreeColoring`, and
  `PaperLib.Combinatorics.SimpleGraph.VertexArboricity.CompleteEquipartite`.
- **Statement discrepancies and adjusted formulations**: Theorem 1, Theorem 5, clauses (i)–(iii) and (v) of
  Theorems 2–4, Propositions 1–4, Corollaries 1–3, and Lemmas 1–5, 7–15, 17–24, and 26–28 hold as
  stated. In the three parallel lower-bound lemmas where $c_6 = 8$ size-$6$ color classes arise —
  Lemma 6 / Theorem 2(iv) ($K_{4k, 4k, 4k}$, $k \equiv 4 \pmod 5$), Lemma 16 / Theorem 3(iv)
  ($K_{4k+1, 4k+1, 4k+1}$, $k \equiv 0 \pmod 5$), and Lemma 25 / Theorem 4(iv)
  ($K_{4k+2, 4k+2, 4k+2}$, $k \equiv 1 \pmod 5$, $k \neq 1$) — the claimed lower bound holds at the
  base value $m = 0$ ($k = 4, 5, 6$), whereas for $m \ge 1$ ($k \ge 9, 10, 11$) each partite set has
  size $\ge 36$ and admits the partition $8 = 6 + 1 + 1$ of the eight size-$6$ color classes across
  the three parts. Both the $m = 0$ equalities, concrete counterexamples ($k = 9, 10, 11$), general
  strengthened upper bounds for $m \ge 1$, and sharp if-and-only-if characterizations are proved in
  `Papers/arxiv_1506_03530/Errata.lean` and documented in `## Formalization Notes`.

## Module Guide

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_1506_03530.Preliminary` | Sections 1, 2, and 3.1 | `va_0^= = χ^=` & `va_0^≡ = χ^≡`, $K_{2m+1, 2m+1}$ separation, Proposition 1, Theorem 5, Theorem 1, $\mathrm{va}_3^\equiv(K_{3, 3, 3}) = 3$, and tripartite $(t, 3)$-tree-coloring assembly & obstruction lemmas |
| `Papers.arxiv_1506_03530.ModZero` | Section 1 (Theorem 2) & Section 3.2 | Proposition 2, Corollary 1, Lemmas 1–5 & 7–10, Lemma 6 at $k = 4$, and Theorem 2 on $K_{4k, 4k, 4k}$ |
| `Papers.arxiv_1506_03530.ModOne` | Section 1 (Theorem 3) & Section 3.3 | Proposition 3, Corollary 2, Lemmas 11–15 & 17–19, Lemma 16 at $k = 5$, and Theorem 3 on $K_{4k+1, 4k+1, 4k+1}$ |
| `Papers.arxiv_1506_03530.ModTwo` | Section 1 (Theorem 4) & Section 3.4 | Proposition 4, Corollary 3, Lemmas 20–24 & 26–28, Lemma 25 at $k = 6$, and Theorem 4 on $K_{4k+2, 4k+2, 4k+2}$ |
| `Papers.arxiv_1506_03530.Errata` | Sections 3.2–3.4 (Lemmas 6, 16, and 25) | Exact counterexamples $\mathrm{va}_3^\equiv(K_{36,36,36}) = 18$, $\mathrm{va}_3^\equiv(K_{41,41,41}) = 21$, $\mathrm{va}_3^\equiv(K_{46,46,46}) = 24$, strengthened $m \ge 1$ bounds, sharp `↔` characterizations, and intended-domain witnesses |
