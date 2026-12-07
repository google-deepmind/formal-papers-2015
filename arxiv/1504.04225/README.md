# On the Second Largest Distance Eigenvalue of a Graph (`arXiv:1504.04225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper by Ruifang Liu, Jie Xue, and Litao Guo proving that every
connected finite simple graph $G$ with second largest distance eigenvalue
$\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$ is determined by its distance spectrum.

## Source & Attribution

- **Title**: *On the second largest distance eigenvalue of a graph*
- **Authors**: Ruifang Liu, Jie Xue, Litao Guo
- **Copyright**: Copyright © 2015 Ruifang Liu, Jie Xue, and Litao Guo (retained under the terms of
  the Creative Commons Attribution 3.0 Unported License)
- **Source**: [arXiv:1504.04225v1](https://arxiv.org/abs/1504.04225) (submitted 2015-04-16)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  <https://creativecommons.org/licenses/by/3.0/> (legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original work and its adapted formalization are provided "as
  is" without warranties of any kind (see Sections 5–6 of
  <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules under
  `Papers/arxiv_1504_04225/`, along with this `README.md`, are an AI-generated formalization
  adapted from the source preprint. Mathematical definitions, statements, and proofs were
  translated and formalized in Lean 4. No endorsement by or affiliation with the original authors
  or licensors is implied.

## Mathematical Scope & Axioms

- **Axioms**: Every declaration in `Papers.arxiv_1504_04225` compiles under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms.
- **Cardinality guard**: Indexing the second largest distance eigenvalue
  `G.distEigenvalues ⟨1, hV⟩` requires `2 ≤ Fintype.card V` in Lean's totalized type theory. On the
  trivial one-vertex connected graph (`Fintype.card V = 1`, necessarily isomorphic to `⊤`), the
  graph is separately determined by its distance spectrum via
  `Papers.arxiv_1504_04225.isDeterminedByDistSpectrum_top`.
- **Theorem correspondence**:
  - Section 1 introduces `Papers.arxiv_1504_04225.distEigenvalues`,
    `Papers.arxiv_1504_04225.distCharpoly`, `Papers.arxiv_1504_04225.AreDistCospectral`,
    `Papers.arxiv_1504_04225.IsDeterminedByDistSpectrum`, the clique-pendant family
    $\mathbb{K}_s^t$ (`Papers.arxiv_1504_04225.cliquePendantGraph`,
    `Papers.arxiv_1504_04225.InCliquePendantFamily`), and the cone-of-cliques family
    $\mathbb{K}_n^{n_1,\ldots,n_k}$ (`Papers.arxiv_1504_04225.coneCliquesGraph`,
    `Papers.arxiv_1504_04225.InConeCliquesFamily`).
  - Section 2 (Lemma 2.1, Lemma 2.2, Theorem 2.3, Remark 2.4, Lemma 2.5, Lemma 2.6) establishes
    distance-submatrix Cauchy interlacing, the spectral lower bound `-1 ≤ λ₂(D(G))` (with equality
    iff `G ≃g ⊤`), the spectral gap `(-1, 1 - √3)`, the six forbidden induced subgraphs
    $C_4, C_5, P_5, H_1, H_2, H_3$, and the structural classification into
    $K_n \cup \mathbb{K}_s^t \cup \mathbb{K}_n^{n_1,\ldots,n_k}$.
  - Section 3 (Lemma 3.1, Corollary 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5, Theorem 3.6,
    Theorem 3.7) computes the distance characteristic polynomials and `-1` multiplicities of both
    extremal families, proves $\lambda_2(D(K_s^t)) = \sqrt{2} - 2$, shows uniqueness within each
    family and disjointness across families, and concludes spectral determination
    (`Papers.arxiv_1504_04225.Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le`).

## Module Structure

| Module | Contents | Source results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1504_04225/Defs.lean) | Distance spectrum, cospectrality, determination, threshold, Fig. 2 graphs, $K_s^t$, $K_n^{n_1,\ldots,n_k}$ | Sec. 1–3 |
| [`Preliminaries.lean`](Papers/arxiv_1504_04225/Preliminaries.lean) | Interlacing, `K_n`/`P_2`/`P_3` spectra, `-1` lower bound, gap, forbidden subgraphs, $K_{1,6}$ bound | Lemmas 2.1–2.2, Theorem 2.3, Remark 2.4, Lemma 2.5, Theorem 3.6 ($K_{1,6}$ bound) |
| [`Classification.lean`](Papers/arxiv_1504_04225/Classification.lean) | Diameter `≤ 3`, common-neighbor dichotomy, classification into $K_n$, $\mathbb{K}_s^t$, $\mathbb{K}_n^{n_1,\ldots,n_k}$ | Lemma 2.6 |
| [`ConeCliquesSpectrum.lean`](Papers/arxiv_1504_04225/ConeCliquesSpectrum.lean) | Charpoly, `-1` multiplicity, `(X + 1)`-shift recurrence, determination in $\mathbb{K}_n^{n_1,\ldots,n_k}$ | Lemma 3.4, Theorem 3.5 |
| [`CliquePendantCharpoly.lean`](Papers/arxiv_1504_04225/CliquePendantCharpoly.lean) | Block-elimination charpoly of $K_s^t$ for `t < s` and `s = t` | Lemma 3.1 |
| [`CliquePendantSpectrum.lean`](Papers/arxiv_1504_04225/CliquePendantSpectrum.lean) | $\lambda_2(D(K_s^t)) = \sqrt{2} - 2$, multiplicities, determination in $\mathbb{K}_s^t$ | Corollary 3.2, Theorem 3.3 |
| [`MainResults.lean`](Papers/arxiv_1504_04225/MainResults.lean) | Non-cospectrality between $\mathbb{K}_s^t$ and $\mathbb{K}_n^{n_1,\ldots,n_k}$, main theorem, non-vacuity checks | Theorems 3.6–3.7 |
