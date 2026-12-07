# Invariant Subspaces of the Shift Plus Complex Volterra Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Željko Čučković and Bhupendra Paudyal, *Invariant subspaces of the shift
plus complex Volterra operator* (`arXiv:1501.05985v1`, *J. Math. Anal. Appl.* 426(2), 1174–1181,
2015).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing
Željko Čučković and Bhupendra Paudyal, *Invariant subspaces of the shift plus complex Volterra
operator* (`arXiv:1501.05985v1`, *J. Math. Anal. Appl.* 426(2), 1174–1181, 2015). Each item cites
the compiled LaTeX source (`main.tex`), provides a machine-checked
Lean 4 counterexample on the paper's genuine analytic function spaces, and points to the repaired
statement proved in `Papers/arxiv_1501_05985/Main.lean`.

---

### 1. Lemma 1 (`main.tex` lines 227–238): Closedness on the Right-Hand Side

#### Source Statement (`arXiv:1501.05985v1`)

> **Lemma 1.** *$J$ is a closed ideal of $\mathcal{S}_0^2(\mathbb{D})$ if and only if $J$ is an
> ideal of $\mathcal{S}^2(\mathbb{D})$ contained in $\mathcal{S}_0^2(\mathbb{D})$.*

In the proof (`main.tex` line 237), the reverse implication states: *"On the other hand, if $J$ is
an ideal of $\mathcal{S}^2(\mathbb{D})$ contained in $\mathcal{S}_0^2(\mathbb{D})$, then it is
clear that $J$ is a closed ideal of $\mathcal{S}_0^2(\mathbb{D})$."* (A parallel omission of
"closed" appears in line 261 of the proof of Corollary 2, though Corollary 2's statement on lines
255–256 explicitly restricts to closed ideals.)

#### Note

While the subspace topology on $\mathcal{S}_0^2(\mathbb{D})$ coincides with the norm topology
inherited from $\mathcal{S}^2(\mathbb{D})$, $\mathcal{S}^2(\mathbb{D})$ contains non-closed ideals
lying inside $\mathcal{S}_0^2(\mathbb{D})$. Specifically, consider the principal ideal
\[
  I = (z - z^2)\mathcal{S}^2(\mathbb{D}) \subseteq \mathcal{S}_0^2(\mathbb{D}).
\]
Every element of $I$ vanishes at $0$, so $I$ is an ideal of $\mathcal{S}^2(\mathbb{D})$ contained
in $\mathcal{S}_0^2(\mathbb{D})$. However, let
\[
  g(z) = \sum_{k=1}^\infty \frac{z^k}{k} \in H^2(\mathbb{D}), \qquad
  f(z) = (1 - z) g(z) = z - \sum_{n=2}^\infty \frac{z^n}{n(n-1)} \in \mathcal{S}_0^2(\mathbb{D}).
\]
For $0 < r < 1$, the dilated functions $q_r(z) = \sum_{n=0}^\infty \frac{r^{n+1}}{n+1} z^n$ belong
to $\mathcal{S}^2(\mathbb{D})$, and $(z - z^2) q_r(z) = (1 - z) g(rz) \in I$ converges to $f$ in
the $\mathcal{S}^2(\mathbb{D})$ norm as $r \to 1^-$. Yet $f \notin I$: if $f = (z - z^2) a$ for
some $a \in \mathcal{S}^2(\mathbb{D})$, then $g(x) = x a(x)$ for all $x \in (0, 1)$, contradicting
Proposition 1(i) ($\mathcal{S}^2(\mathbb{D}) \subseteq H^\infty(\mathbb{D})$) because
$\lim_{x \to 1^-} g(x) = +\infty$ by divergence of the harmonic series.

#### Formal Counterexample and Amended Theorem

* **Counterexample**: `Papers.arxiv_1501_05985.lemma1_nonclosed_ideal_counterexample` in
  `Papers/arxiv_1501_05985/Main.lean` (proved under standard Lean axioms).
* **Formalized statement**: `Papers.arxiv_1501_05985.isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`
  proves that a subspace $J \subseteq \mathcal{S}_0^2(\mathbb{D})$ is a closed ideal of
  $\mathcal{S}_0^2(\mathbb{D})$ if and only if $J$ is a **closed** ideal of
  $\mathcal{S}^2(\mathbb{D})$ contained in $\mathcal{S}_0^2(\mathbb{D})$. With this hypothesis,
  the proof of Corollary 2 (`Papers.arxiv_1501_05985.korenblum_closed_ideals_zeroSubspace`) and
  Theorem 3 (Main Theorem, `Papers.arxiv_1501_05985.lat_shiftPlusVolterra`) go through unchanged.

---

### 2. Remark 2 (`main.tex` lines 282–284): Zero vs. Positive Arc-Length Measure of $K$

#### Source Statement (`arXiv:1501.05985v1`)

> **Remark 2.** *One can notice that if $K$ is of Lebesgue arc length measure zero, then the ideal
> $I_{\mathcal{S}_0^2}(G; K)$ is the zero ideal.*

#### Note

The measure condition in Remark 2 is inverted: non-zero Korenblum ideals $I_{\mathcal{S}_0^2}(G; K)$
occur *only* when the closed boundary zero set $K \subseteq \partial\mathbb{D}$ has Lebesgue
arc-length measure zero (for instance, finite subsets of $\partial\mathbb{D}$, or more generally
Carleson–Beurling sets of finite entropy). Taking $K = \{1\} \subseteq \partial\mathbb{D}$ (which
is closed and has arc-length measure zero) and the constant inner function $G = 1$ (which has no
zeros in $\mathbb{D}$ and zero singular measure, hence is associated with $K$ under Definition 3),
the polynomial $f(z) = z - z^2$ satisfies $f \in \mathcal{S}_0^2(\mathbb{D})$, $1 \mid f$, and
$f(1) = 0$, so $0 \ne z - z^2 \in I_{\mathcal{S}_0^2}(1; \{1\})$.

Conversely, if $K \subseteq \partial\mathbb{D}$ has **positive** Lebesgue arc-length measure, then
every $f \in I_{\mathcal{S}_0^2}(G; K) \subseteq A(\mathbb{D})$ vanishes on a boundary set of
positive arc-length measure, so $f = 0$ by the F. and M. Riesz / Fatou–Jensen boundary uniqueness
theorem for the disc algebra.

#### Formal Counterexample and Amended Theorem

* **Counterexample**: `Papers.arxiv_1501_05985.remark_zero_measure_counterexample` in
  `Papers/arxiv_1501_05985/Main.lean` (proved under standard Lean axioms).
* **Formalized statement**: `Papers.arxiv_1501_05985.korenblumZeroIdeal_eq_bot_of_measure_pos` in
  `Papers/arxiv_1501_05985/Main.lean` proves that if $K \subseteq \partial\mathbb{D}$ satisfies
  `Complex.unitCircleMeasure K ≠ 0`, then `korenblumZeroSubmodule G K = ⊥` for every $G$ (proved
  under standard Lean axioms).

## Source & Attribution

* **Title**: Invariant subspaces of the shift plus complex Volterra operator
* **Authors**: Željko Čučković and Bhupendra Paudyal
* **Source**: <https://arxiv.org/abs/1501.05985> (`arXiv:1501.05985v1`); published in *Journal of
  Mathematical Analysis and Applications*, vol. 426, no. 2, pp. 1174–1181, 2015
* **Source Paper License**: Creative Commons Public Domain Dedication
  (<https://creativecommons.org/licenses/publicdomain/>; compare CC0 1.0 Universal,
  <https://creativecommons.org/publicdomain/zero/1.0/> and
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
* **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors on arXiv
  (`https://creativecommons.org/licenses/publicdomain/`)
* **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any
  kind (consistent with Creative Commons public-domain terms, e.g., Section 4(b) of CC0 1.0).
* **Modifications / Adaptation Notice**: The Lean 4 module `Papers/arxiv_1501_05985/Main.lean` and
  this `README.md` constitute an AI-generated formalization adapted from `arXiv:1501.05985v1`. No
  endorsement by or affiliation with the original authors is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, corollaries, theorems, and remarks
in `arXiv:1501.05985v1`:

* **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  * Construction of the shift-plus-Volterra operator
    $(Tf)(z) = z f(z) + \int_0^z f(w)\,dw$ (`Papers.arxiv_1501_05985.shiftPlusVolterraOp`) on the
    Hardy Hilbert space $H^2(\mathbb{D})$ (`TauCeti.HardySpace`) and its pointwise integral formula
    on the open unit disc (`Papers.arxiv_1501_05985.shiftPlusVolterraOp_diskFunction`).
  * **Proposition 1** (`Papers.arxiv_1501_05985.hardySobolev_props`): continuous injective
    algebra embedding $\mathcal{S}^2(\mathbb{D}) \hookrightarrow H^\infty(\mathbb{D})$,
    completeness and existence of an equivalent $\mathbb{C}$-homogeneous submultiplicative
    Banach-algebra norm on $\mathcal{S}^2(\mathbb{D})$, and density of analytic polynomials in
    $\mathcal{S}^2(\mathbb{D})$.
  * **Definition 1 & Corollary 1** (`Papers.arxiv_1501_05985.zeroSubspace_props`): closedness and
    completeness of $\mathcal{S}_0^2(\mathbb{D}) = \{f \in \mathcal{S}^2(\mathbb{D}) : f(0) = 0\}$,
    equivalent $\mathbb{C}$-homogeneous submultiplicative norm, direct-sum decomposition
    $\mathcal{S}^2(\mathbb{D}) = \mathbb{C}\cdot 1 \oplus \mathcal{S}_0^2(\mathbb{D})$, closed-span
    representation $\mathcal{S}_0^2(\mathbb{D}) = \overline{\mathrm{span}}\{z^n : n \ge 1\}$, and
    cyclicity of $z \in \mathcal{S}_0^2(\mathbb{D})$.
  * **Theorem 1** (`Papers.arxiv_1501_05985.volterra_isomorphism_and_similarity`):
    $\mathrm{ran}(\mathcal{V}) = \mathcal{S}_0^2(\mathbb{D})$, bounded linear isomorphism
    $\mathcal{V} : H^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{S}_0^2(\mathbb{D})$ with inverse
    $D$, and operator similarity $\mathcal{V} T = M_z \mathcal{V}$ and
    $\mathcal{V} T \mathcal{V}^{-1} = M_z$.
  * **Definition 2 & Proposition 2**
    (`Papers.arxiv_1501_05985.closedInvtSubmodules_mul_cyclic_eq_closedIdeals`): in any Hausdorff
    topological $\mathbb{C}$-algebra with continuous multiplication, the closed invariant subspaces
    of left multiplication by a cyclic element coincide with the closed two-sided ideals (including
    automatic commutativity).
  * **Lemma 1 (repaired) & Counterexample**
    (`Papers.arxiv_1501_05985.isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`,
    `Papers.arxiv_1501_05985.lemma1_nonclosed_ideal_counterexample`): repaired equivalence
    between closed ideals of $\mathcal{S}_0^2(\mathbb{D})$ and closed ideals of
    $\mathcal{S}^2(\mathbb{D})$ contained in $\mathcal{S}_0^2(\mathbb{D})$, together with a
    disproof of the unclosed converse using $I = (z - z^2)\mathcal{S}^2(\mathbb{D})$.
  * **Non-vacuity witness**
    (`Papers.arxiv_1501_05985.exists_nontrivial_closedInvtSubmodule_shiftPlusVolterra`): explicit
    nontrivial proper closed invariant subspace
    $S = \{Df : f \in I_{\mathcal{S}_0^2}(1; \{1\})\} \in \mathrm{Lat}(T)$ with
    $S \ne \bot$ and $S \ne \top$.
  * **Remark 2 (Counterexample & Repaired Vanishing Theorem)**
    (`Papers.arxiv_1501_05985.remark_zero_measure_counterexample`,
    `Papers.arxiv_1501_05985.korenblumZeroIdeal_eq_bot_of_measure_pos`): disproof of the
    zero-measure phrasing at $K = \{1\}, G = 1$ and proof that $I_{\mathcal{S}_0^2}(G; K) = \{0\}$
    whenever $K \subseteq \partial\mathbb{D}$ has positive Lebesgue arc-length measure.

## Axioms

Aside from Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), this formalization
depends on a single external literature pillar (`@[megatheorem]`) from `PaperLib`:

* **`PaperLib.Complex.HardySobolevSpace.korenblum_closed_ideals`** (declared in
  `PaperLib.Analysis.Complex.HardySobolev.Korenblum`): B. I. Korenblum's characterization of all
  closed ideals of $\mathcal{S}^2(\mathbb{D})$ (*Mat. Sb. (N.S.)* 89(131), 110–137, 1972,
  Theorem 1). It is used only by **Theorem 2**
  (`Papers.arxiv_1501_05985.korenblum_closed_ideals_hardySobolev`), **Corollary 2**
  (`Papers.arxiv_1501_05985.korenblum_closed_ideals_zeroSubspace`), and **Theorem 3 (Main
  Theorem)** (`Papers.arxiv_1501_05985.lat_shiftPlusVolterra`). Note that the forward direction
  (every $I_{\mathcal{S}^2}(G; K)$ and $I_{\mathcal{S}_0^2}(G; K)$ is a closed ideal, hence every
  $\{Df : f \in I_{\mathcal{S}_0^2}(G; K)\}$ belongs to $\mathrm{Lat}(T)$) is proved in Lean under
  standard axioms (`PaperLib.Complex.HardySobolevSpace.isClosedIdeal_korenblumSubmodule` and
  `PaperLib.Complex.HardySobolevSpace.isClosedIdeal_korenblumZeroSubmodule`).

## Mathematical Overview and Module Mapping

All paper-specific results are implemented and exported in `Papers/arxiv_1501_05985/Main.lean` on
top of reusable Banach-algebra and Hardy–Sobolev infrastructure in
`PaperLib.Analysis.BanachAlgebra.CyclicIdeal` and `PaperLib.Analysis.Complex.HardySobolev`:

| Source item (`arXiv:1501.05985v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (2): $(Tf)(z) = z f(z) + \int_0^z f(w)\,dw$ | `Papers.arxiv_1501_05985.shiftPlusVolterraOp`, `Papers.arxiv_1501_05985.shiftPlusVolterraOp_diskFunction` | Bounded operator on `TauCeti.HardySpace` |
| Proposition 1 | `Papers.arxiv_1501_05985.hardySobolev_props` | Embedding into $H^\infty(\mathbb{D})$, Banach-algebra norm, polynomial density |
| Definition 1 & Corollary 1 | `PaperLib.Complex.HardySobolevSpace.zeroSubspace`, `Papers.arxiv_1501_05985.zeroSubspace_props` | Closed subalgebra $\mathcal{S}_0^2(\mathbb{D})$, $\mathbb{C}\cdot 1 \oplus \mathcal{S}_0^2(\mathbb{D})$, cyclicity of $z$ |
| Theorem 1 (Volterra isomorphism & similarity) | `PaperLib.Complex.HardySobolevSpace.volterraEquiv`, `Papers.arxiv_1501_05985.volterra_isomorphism_and_similarity` | $\mathcal{V} : H^2(\mathbb{D}) \simeq \mathcal{S}_0^2(\mathbb{D})$ and $\mathcal{V} T = M_z \mathcal{V}$ |
| Definition 2 & Proposition 2 | `NonUnitalAlgebra.IsCyclicElement`, `Papers.arxiv_1501_05985.closedInvtSubmodules_mul_cyclic_eq_closedIdeals` | Generalized to Hausdorff topological $\mathbb{C}$-algebras |
| Lemma 1 | `Papers.arxiv_1501_05985.isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`, `Papers.arxiv_1501_05985.lemma1_nonclosed_ideal_counterexample` | Repaired with closedness on RHS; see `## Formalization Notes` |
| Definition 3 & Theorem 2 | `PaperLib.Complex.IsAssociatedInner`, `PaperLib.Complex.HardySobolevSpace.korenblumSubmodule`, `Papers.arxiv_1501_05985.korenblum_closed_ideals_hardySobolev` | Uses Korenblum (1972) pillar `korenblum_closed_ideals` |
| Corollary 2 | `PaperLib.Complex.HardySobolevSpace.korenblumZeroSubmodule`, `Papers.arxiv_1501_05985.korenblum_closed_ideals_zeroSubspace` | Closed ideals of $\mathcal{S}_0^2(\mathbb{D})$ |
| Theorem 3 (Main Theorem) | `Papers.arxiv_1501_05985.lat_shiftPlusVolterra`, `Papers.arxiv_1501_05985.exists_nontrivial_closedInvtSubmodule_shiftPlusVolterra` | Complete description of $\mathrm{Lat}(T)$ + nontrivial proper witness |
| Remark 2 (concluding remark) | `Papers.arxiv_1501_05985.remark_zero_measure_counterexample`, `Papers.arxiv_1501_05985.korenblumZeroIdeal_eq_bot_of_measure_pos` | Counterexample for measure-zero $K$ and positive-measure repair; see `## Formalization Notes` |
