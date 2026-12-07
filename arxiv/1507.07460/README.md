# Characterizations of the Spectral Radius of Nonnegative Weakly Irreducible Tensors via Digraph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Lizhu Sun, Baodong Zheng, Yimin Wei, and Changjiang Bu, *Characterizations of the spectral radius of nonnegative weakly irreducible tensors via digraph* (`arXiv:1507.07460v1`).

## Source & Attribution

- **Title**: *Characterizations of the spectral radius of nonnegative weakly irreducible tensors via digraph*
- **Authors**: Lizhu Sun, Baodong Zheng, Yimin Wei, and Changjiang Bu
- **Copyright / Dedication**: Dedicated to the public domain under CC0 1.0 Universal (no copyright claimed by the original authors).
- **Source**: [`https://arxiv.org/abs/1507.07460`](https://arxiv.org/abs/1507.07460) (`arXiv:1507.07460v1`, 2015-07-27; LaTeX source `main.tex`)
- **Source Paper License**: CC0 1.0 Universal ([`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind under Section 4(b) of CC0 1.0 ([`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1507_07460/*.lean` and `README.md`) is an AI-generated work adapted from the source preprint (`arXiv:1507.07460v1`, `main.tex`). No endorsement by or affiliation with the original authors is implied.

## Overview & Scope

All formalizable definitions, lemmas, theorems, remarks, and corollaries of Sections 1–3 of `main.tex` (`arXiv:1507.07460v1`) are formalized under `namespace Papers.arxiv_1507_07460` and proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s:

- **Mathematical carriers**: order-`m` real tensors are modeled as `Hypermatrix m V ℝ`, associated digraphs as `Digraph V` (`Hypermatrix.digraph`), directed circuits via `Digraph.IndexedCycle`, `k`-uniform hypergraphs via `Hypergraph V` with Cooper–Dutle adjacency tensor `H.adjTensor k` and Qi signless Laplacian tensor `H.signlessLapTensor k`, and positive diagonal matrices via `Papers.arxiv_1507_07460.posDiagMatrices V : Set (Matrix V V ℝ)`.
- **Concrete sharpness checks**: private examples in `VariationalBounds.lean` verify non-vacuity and sharpness on a non-symmetric order-`3` weakly irreducible tensor on `Fin 3` (slice sums `1, 4, 16`, digirth `3`, positive eigenpair `(4, ![1, 2, 2])`, spectral radius `4`) and on a connected non-regular `3`-uniform hypergraph on `Fin 4` with strictly positive diagonal entries in its signless Laplacian tensor.

## Formalization Notes

- **Definition 1.1 (`main.tex:73-75`) — Nonnegative order-`m ≥ 2` convention**: Definition 1.1 defines weak irreducibility of a real tensor via strong connectivity of its associated digraph `G_A`, whereas `PaperLib`'s `Hypermatrix.IsWeaklyIrreducible` uses the nonnegative cut characterization requiring strictly positive entries across cuts. Under the paper's standing hypotheses `2 ≤ m` and `A.IsNonneg` (which apply throughout Sections 2–3), `isWeaklyIrreducible_iff_digraph_isStronglyConnected` establishes exact equivalence between the two formulations; for signed real tensors with negative entries, strong connectivity of `G_A` does not imply the positive-entry cut condition.
- **Theorems 3.1, 3.5, and 3.6 (`main.tex:145-150`, `main.tex:243-249`, `main.tex:271-277`) — Degenerate `n = 1, A = 0` boundary guard**: For a `1`-vertex zero tensor (`Subsingleton V`, `A = 0`), nonnegativity and weak irreducibility hold vacuously (`G_A` has no pairs of distinct vertices, so it is strongly connected), yet `G_A` has no arcs (`G_A^+(v) = ∅`) and its circuit set `C(G_A)` is empty. The formalization makes explicit the minimal boundary guard `Nontrivial V ∨ A ≠ 0` (together with `2 ≤ m`), ensuring nonempty out-neighborhoods and a nonempty circuit set `C(G_A)`. In Theorems 3.3 and 3.7 (`main.tex:205-210`, `main.tex:281-285`), the finite-girth assumption `A.digraph.egirth = (g : ℕ∞)` automatically rules out `n = 1, A = 0`.
- **Theorem 3.2 and girth `2`/`1` remarks (`main.tex:189-198`, `main.tex:228-231`), plus minor notation typos in Lemma 2.4 (`main.tex:136`) and Theorem 3.2 (`main.tex:192-196`)**: On `n = 1` vertex (`Subsingleton V`), the edgeless `k`-uniform (`2 ≤ k`) hypergraph is connected, yet both `A_H` and `Q_H` vanish identically, so `C(G_{A_H}) = C(G_{Q_H}) = ∅` and both associated digraphs have infinite digirth (`⊤`) rather than `2` and `1`. The formalization accordingly includes `[Nontrivial V]` (`n ≥ 2`, along with `2 ≤ k` and `V(H) = Set.univ`) in `degree_cycleGeomMean_bounds_spectralRadius`, `egirth_digraph_adj_and_signlessLap`, and `sortedDegree_girth_bounds_spectralRadius`, while `regular_adj_and_signlessLap_spectralRadius_eq` (Corollary 3.4, `main.tex:234-236`) holds for every finite nonempty `V` (including `n = 1, d = 0`). Minor source notation slips—`[m, n]` for `[k, n]` in Lemma 2.4 (`main.tex:136`) and `C(_{A_H})` / `C(_{Q_H})` for `C(G_{A_H})` / `C(G_{Q_H})` in Theorem 3.2 (`main.tex:192, 196`)—are formalized with their intended mathematical meanings.

## Module Structure & Source Correspondence

| Source item (`main.tex`, `arXiv:1507.07460v1`) | Module | Lean declaration(s) (in `Papers.arxiv_1507_07460`) |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 (`main.tex:73-75`) | `Preliminary.lean` | `isWeaklyIrreducible_iff_digraph_isStronglyConnected`, `forall_outNeighborSet_digraph_nonempty_of_isWeaklyIrreducible`, `ne_zero_of_egirth_digraph_ne_top` |
| Section 2, Lemma 2.1 (`main.tex:117-119`) | `Preliminary.lean` | `exists_extremal_outNeighbor_circuits_digraph` |
| Section 2, Lemma 2.2 (`main.tex:122-125`) | `Preliminary.lean` | `perronFrobenius_weaklyIrreducible` |
| Section 2, Lemma 2.3 (`main.tex:127-133`) | `Preliminary.lean` | `diag_ne_zero_of_isDiag_of_isUnit`, `diagSim_matrix_entry`, `diagSim_matrix_same_spectrum`, `digraph_diagSim_matrix`, `isWeaklyIrreducible_diagSim_matrix_iff` |
| Section 2, Lemma 2.4 (`main.tex:135-138`) | `Preliminary.lean` | `isWeaklyIrreducible_adj_and_signlessLap_iff` |
| Section 3, Theorem 3.1 (`main.tex:145-150`) | `SpectralBounds.lean` | `sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup` |
| Section 3, Remark following Theorem 3.1 (`main.tex:184`) | `SpectralBounds.lean` | `sInf_eq_spectralRadius_eq_sSup_of_forall_sliceSum_eq` |
| Section 3, Theorem 3.2 (`main.tex:189-198`) | `SpectralBounds.lean` | `degree_cycleGeomMean_bounds_spectralRadius` |
| Section 3, Theorem 3.3 (`main.tex:205-210`) | `SpectralBounds.lean` | `sortedSliceSum`, `prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix`, `prod_prefix_sliceSum_le_spectralRadius_le_prod_suffix` |
| Section 3, Girth `2`/`1` remarks (`main.tex:228-231`) | `SpectralBounds.lean` | `egirth_digraph_adj_and_signlessLap`, `sortedDegree`, `sortedDegree_girth_bounds_spectralRadius` |
| Section 3, Corollary 3.4 (`main.tex:234-236`) | `SpectralBounds.lean` | `regular_adj_and_signlessLap_spectralRadius_eq` |
| Section 3, Theorem 3.5 (`main.tex:243-249`) | `VariationalBounds.lean` | `min_max_cycleGeomMeanSet_ratio_eq_spectralRadius` |
| Section 3, Theorem 3.6 (`main.tex:271-277`) | `VariationalBounds.lean` | `sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup` |
| Section 3, Theorem 3.7 (`main.tex:281-285`) | `VariationalBounds.lean` | `posDiagMatrices`, `min_max_sortedSliceSum_diagSim_eq_spectralRadius` |

## Verification

```bash
lake build Papers_arxiv_1507_07460
```
