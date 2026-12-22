# Computing annular Khovanov homology (`arXiv:1505.04484v1`)

> This formalization is of v1 of the paper on arXiv; see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Computing annular Khovanov homology*
- **Author(s)**: Hilary Hunt, Hannah Keese, Anthony Licata, Kim Morrison
- **Copyright**: Copyright (c) 2015 Hilary Hunt, Hannah Keese, Anthony Licata, Kim Morrison (retained under CC BY 3.0).
- **Source**: <https://arxiv.org/abs/1505.04484> (`arXiv:1505.04484v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (<https://creativecommons.org/licenses/by/3.0/>, legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5 and 6 of CC BY 3.0; see <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology* (`arXiv:1505.04484v1`) in Lean 4, on top of Mathlib, TauCeti (planar diagram codes, braid words and their closures, the braid group, and Khovanov homology) and PaperLib (planarity of braid closures).

A point in the complement of a link diagram gives the Khovanov chain groups a third, annular, grading, and the Khovanov differential splits as `d_Kh = d_Kh^0 + d_Kh^{-2}`. The homology of `d_Kh^0` is sutured annular Khovanov homology. The paper introduces a parameter `β` of annular grading `+2` and studies the complex with differential `d̃ = d_Kh^0 + β d_Kh^{-2}` over `ℚ[β]`. A complex of free graded `ℚ[β]`-modules is homotopy equivalent to a direct sum of shifted copies of `0 → ℚ[β] → 0` and `0 → ℚ[β] --(β^k)--> ℚ[β] → 0` with `k > 0`, and the multiplicity spaces `W_0` and `W_k` of these summands are invariants of the homotopy type. So an annular link has triply graded invariants `W_i`, `i ≥ 0`. Setting `β = 1` shows that `W_0` is Khovanov homology with an extra grading, setting `β = 0` recovers sutured annular Khovanov homology from all the `W_i`, and the `W_i` determine every page of the spectral sequence between the two.

Everything in Section 1 is formalized: the annular grading and the decomposition of the differential, the `sl_2` action on sutured annular Khovanov homology, Lemmas 1.1, 1.2 and 1.4, Corollary 1.3, Theorem 1.5 and the description of the spectral sequence. The homological algebra is done over an arbitrary field `K` in place of `ℚ`. Khovanov homology is the one defined in TauCeti, for an oriented planar diagram code. The gradings are written `(s, q, a)` for the homological, quantum (Euler) and annular gradings, matching the variables `t`, `q` and `z` of the paper's Poincaré polynomials, and `dimW C i s q a` is the dimension of `W_i` in tridegree `(s, q, a)`.

The invariance statements (Lemma 1.1 and the first sentence of Theorem 1.5) are proved for closed braids, the setting of the paper's implementation: conjugate braids have homotopy equivalent complexes, over any commutative ring. The paper's one-paragraph proof of Lemma 1.1 does not work as written (see the notes below), so this is proved directly, by checking each of the moves relating two words for conjugate braids with Gaussian elimination on the complexes. This accounts for close to half of the package.

Sections 2 and 3 describe a Mathematica implementation and its output. Section 2 is not formalized. From Section 3 we verify, inside the Lean kernel and without `native_decide`, the parts of the computations that carry the paper's conclusions: the leading terms `t^4 q^9 z` and `t^4 q^9 z^3` that distinguish the two braids of Example 3.1, with the conclusion that the two braids are not conjugate, and one quantum degree of the stabilized unknot example, which locates a misprint. The two conjectures of Section 4 are stated as propositions, and their base cases are proved.

## Main Results

| Source Result | Statement | Lean Declaration |
| :--- | :--- | :--- |
| Section 1, annular grading | The annular grading of an enhanced state, defined from a point in the complement of the diagram; each nonzero matrix entry of the Khovanov differential changes it by `0` or `-2`, so `d_Kh = d_Kh^0 + d_Kh^{-2}` | `AnnularCut`, `AnnularCut.circleEssential`, `AnnularCut.enhancedAnnularDegree`, `khovanovMatrix_annular_shift`, `annularFilteredComplex`, `AnnularFilteredComplex.d_eq_dZero_add_dMinusTwo` |
| Section 1, `sl_2` action | Operators `e`, `f`, `h` on the chain groups with `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`, commuting with `d_Kh^0`, and the induced action on sutured annular Khovanov homology | `AnnularSign`, `sl2E`, `sl2F`, `sl2H`, `sl2H_comm_sl2E`, `sl2H_comm_sl2F`, `sl2E_comm_sl2F`, `dZero_comm_sl2E`, `dZero_comm_sl2F`, `dZero_comm_sl2H`, `sl2ECohom`, `sl2FCohom`, `sl2HCohom`, `sl2HCohom_comp_sl2ECohom_sub`, `sl2HCohom_comp_sl2FCohom_sub`, `sl2ECohom_comp_sl2FCohom_sub` |
| Lemma 1.1, the complex | `d̃ = d_Kh^0 + β d_Kh^{-2}` gives a graded complex of free `K[β]`-modules | `AnnularFilteredComplex.deformToPolyComplex`, `annularDeformedComplex`, `braidAnnularDeformedComplex` |
| Lemma 1.1, invariance | For closed braids: conjugate braids have homotopy equivalent complexes | `braidAnnularDeformedComplex_homotopyEquiv_of_isConj`, `braidAnnularDeformedComplex_homotopyEquiv_of_toBraid_eq` |
| Lemma 1.1, the paper's argument | A chain map preserving the annular grading commutes with `d̃`; a homotopy equivalence preserving the annular filtration lifts to the complexes over `K[β]` | `AnnularFilteredComplex.comm_deformed_of_aDeg_preserving`, `AnnularFilteredComplex.liftHomotopyEquiv` |
| Section 1, remark after Lemma 1.1 | Moving a strand across the puncture changes the annular grading of every enhanced state by `±1` | `AnnularCut.toggleHalfEdge`, `AnnularCut.enhancedAnnularDegree_toggleHalfEdge_shift_pm_one` |
| Section 1, maps `K[β]{n} → K[β]{m}` | A homogeneous matrix entry is a scalar multiple of a power of `β` | `IsHomogEntry`, `IsHomogEntry.eq_C_mul_X_pow` |
| Lemma 1.2 | A complex of free graded `K[β]`-modules is isomorphic to a direct sum of shifted copies of `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0`, `k ≥ 0` | `GradedFreePolyComplex.exists_iso_normalForm` |
| Corollary 1.3 | Such a complex is homotopy equivalent to a direct sum of the same kind with `k > 0` | `GradedFreePolyComplex.exists_homotopyEquiv_reducedNormalForm` |
| Lemma 1.4 | The representative of Corollary 1.3 is unique: homotopy equivalent direct sums have `W_i ≅ W'_i` for all `i ≥ 0` | `GradedFreePolyComplex.reducedNormalForm_unique`, `GradedFreePolyComplex.dimW`, `GradedFreePolyComplex.dimW_eq_of_homotopyEquiv`, `GradedFreePolyComplex.wEquivOfHomotopyEquiv` |
| Theorem 1.5, invariance | For closed braids: conjugate braids have the same `dim W_i` in every tridegree | `braidDimW`, `braidDimW_eq_of_isConj`, `braidDimW_eq_of_toBraid_eq` |
| Theorem 1.5, first part | `dim Kh^{s, q} = ∑_a dim W_0^{s, q, a}` | `GradedFreePolyComplex.finrank_evalOneCohom_eq_sum_dimW_zero`, `evalOneCohomEquivKhovanovHomology`, `finrank_khovanovHomology_eq_sum_dimW_zero` |
| Theorem 1.5, second part | `dim SKh^{s, q, a} = dim W_0^{s, q, a} + ∑_{i ≥ 1} (dim W_i^{s, q, a} + dim W_i^{s - 1, q, a + 2i})` | `GradedFreePolyComplex.finrank_evalZeroCohom_eq_dimW`, `finrank_suturedAnnular_eq_dimW` |
| Section 1, spectral sequence | For `j ≥ 1`: `dim E_j^{s, q, p} = dim W_0^{s, q, p} + ∑_{2k ≥ j} (dim W_k^{s, q, p} + dim W_k^{s - 1, q, p + 2k})` | `GradedFreePolyComplex.SpectralPage`, `GradedFreePolyComplex.HomotopyEquiv.spectralPageEquiv`, `GradedFreePolyComplex.finrank_spectralPage_eq_dimW`, `finrank_annularSpectralPage_eq_dimW` |
| Example 3.1 | For `b_1`, `dim W_0^{4, 9, 1} = 1` and `dim W_0^{4, 9, 3} = 0`; for `b_2`, `dim W_0^{4, 9, 3} = 1` and `dim W_0^{4, 9, 1} = 0`; hence `b_1` and `b_2` are not conjugate | `braid812B1`, `braid812B2`, `braidDimW_8_12_b1_q9_a1`, `braidDimW_8_12_b1_q9_a3`, `braidDimW_8_12_b2_q9_a3`, `braidDimW_8_12_b2_q9_a1`, `example_3_1_not_homotopyEquiv`, `example_3_1_not_isConj` |
| Section 3, stabilized unknot | For `Stabilization[BR[1, {}], {-1, -1, 1, -1}]`, `W_0` vanishes in quantum degree `3`, and `dim W_1^{0, 3, 5} = 1` | `stabUnknotEx`, `stabilizedUnknot_example_eq`, `braidDimW_stabUnknotEx_q3_zero`, `braidDimW_stabUnknotEx_q3_step1` |
| Conjecture 4.1 | The stabilized unknot `σ_n^{ε_n} ⋯ σ_1^{ε_1}` has `dim W_0 = z^{-∑ ε_i} (q z + q^{-1} z^{-1})` (stated; proved for `n = 0`) | `stabilizedUnknot`, `Conjecture_4_1`, `braidDimW_unknot1_zero` |
| Conjecture 4.2 | `W_k = 0` for all `k ≥ 2` (stated; proved for the 1-strand unknot) | `Conjecture_4_2`, `Conjecture_4_2.braid`, `braidAnnularCut_isAnnularRay`, `braidDimW_unknot1_higher` |

## Formalization Notes

The first group of notes records places where the formalization had to depart from the text of the paper. The statements of Lemmas 1.1, 1.2, 1.4 and Corollary 1.3 are all correct; the corrections concern two proofs, three displayed formulas and one remark.

1. **Proof of Lemma 1.1.** The proof asserts that the chain map `f` of an annular Reidemeister move preserves the annular grading, and deduces that `f` commutes with `d_Kh^0` and `d_Kh^{-2}` separately. The deduction is right (`AnnularFilteredComplex.comm_deformed_of_aDeg_preserving`), but the assertion is not: the standard chain maps only preserve the annular filtration. For example, take a Reidemeister II move between two parallel arcs of two concentric essential circles `C_1`, `C_2`. In the two-crossing diagram, one resolution has two trivial circles `U` and `T`, and the Reidemeister map sends `v_-(U) ⊗ v_-(T)`, of annular grading `0`, to `-v_-(C_1) ⊗ v_-(C_2)`, of annular grading `-2`. (This example is not formalized.) The lemma holds because the component of `f` of annular degree `-2m` can be weighted by `β^m`: a homotopy equivalence all of whose maps and homotopies preserve the filtration lifts to the complexes over `K[β]` (`AnnularFilteredComplex.liftHomotopyEquiv`). For closed braids we prove invariance without choosing chain maps at all, by Gaussian elimination over `K[β]`, where the powers of `β` appear automatically (`braidAnnularDeformedComplex_homotopyEquiv_of_isConj`).

2. **Remark after Lemma 1.1.** The paper says that when a strand is moved across the puncture, "each homogeneous representative of sutured annular Khovanov homology changes annular grading by `±1`". This is true of the chain groups, where each enhanced state changes annular grading by exactly `±1` (`AnnularCut.enhancedAnnularDegree_toggleHalfEdge_shift_pm_one`), and hence of `W_0`, in agreement with the abstract. It is not true of sutured annular Khovanov homology as a whole, because the move changes which matrix entries of the differential belong to `d_Kh^0`. For the one-crossing diagram of the unknot `BR[2, {-1}]`, sutured annular Khovanov homology has dimension `4`, and dimension `2` after one strand is moved across the puncture. (This example is not formalized.)

3. **Maps `ℚ[β]{n} → ℚ[β]{m}`.** The paper says that the only degree `0` maps are `z β^{n - m}` for `n - m ≥ 0`. Since `β` has annular grading `2`, they are `z β^{(n - m)/2}` when `n - m` is even and non-negative, and zero otherwise. This is the definition `IsHomogEntry`.

4. **Proof of Lemma 1.4.** The proof computes the homology of the summands after imposing `β = 1` or `β^i = 0`, and solves for the `W_n`. Several details need changing. The ideal `(β - 1)` is not homogeneous, and the count that follows ignores the annular grading, so the argument determines the `W_n` only as bigraded vector spaces. In the displayed homology of `0 → ℚ[β] --(β^k)--> ℚ[β] → 0` modulo `β^i`, `min(i - k, 0)` should be `max(i - k, 0)`, and the `t` summand needs an annular shift `z^{-2k}`. Ignoring the annular grading the homology is `(1 + t) ℚ^i` for `i ≤ k`, not `(1 + t) ℚ^{i - 1}`. With that correction the first difference is `W_0 ⊕ (1 + t) ⨁_{k ≥ n + 1} W_k`, and the second difference `-H(β^{n+2}) + 2H(β^{n+1}) - H(β^n)` is `(1 + t) W_{n+1}`, so `W_1` has to be found from `n = 0`. The formalization proves the triply graded statement by a variant of this argument that keeps all three gradings: it uses the homology of the complex itself, as a graded `K[β]`-module, and reads off `W_0` from its free part and `W_k` from its `β^k`-torsion (`GradedFreePolyComplex.Cohom` in `HomogeneousCohom.lean`, and `Uniqueness.lean`).

5. **Theorem 1.5, second part.** The summand `0 → ℚ[β] --(β^i)--> ℚ[β] → 0` contributes `ℚ ⊕ t ℚ` to the homology at `β = 0`, but the two generators differ in annular grading by `2i`. As triply graded vector spaces, sutured annular Khovanov homology is `W_0 ⊕ ⨁_{i ≥ 1} (ℚ ⊕ t z^{-2i} ℚ) ⊗ W_i`. This is visible in the trefoil example of Section 2, where the two terms `1/(q^5 t)` and `1/q^5` that cancel in passing to Khovanov homology lie in `V[0]/(q^5 t)` and in the lowest weight space of `V[2]/q^3`, in annular gradings `0` and `-2`.

6. **The spectral sequence.** The displayed formula `E_j ≅ W_0 ⊕ (1 + t) ⨁_{k > j/2} W_k` should have `k ≥ j/2`, for `j ≥ 1`, and `(1 + t)` should be `(1 + t z^{-2k})`. As the paper explains in the next sentences, the summand with exponent `k` survives to the page `E_{2k}`, on which its differential appears; so it is still present on `E_{2k}`, which the strict inequality excludes. The page `E_0` is the chain complex itself and is not given by the formula. The formalization constructs the pages directly from the annular filtration of the complex at `β = 1` (`GradedFreePolyComplex.SpectralPage`) and proves the corrected formula (`GradedFreePolyComplex.finrank_spectralPage_eq_dimW`).

7. **The stabilized unknot in Section 3.** For `Stabilization[BR[1, {}], {-1, -1, 1, -1}]` the paper displays the coefficient of `E` as `q z + q^3 z^3`. At `z = 1` this is `q + q^3`, which is not the Khovanov homology `q^{-1} + q` of the unknot, and it is not what Conjecture 4.1 predicts for this braid, namely `z^2 (q z + q^{-1} z^{-1}) = q z^3 + q^{-1} z`. The display appears to be off by a factor of `q^2`. We verify the part of this that concerns quantum degree `3`: there `W_0` vanishes, and the two generators of the complex in that quantum degree form a summand `0 → K[β] --(β)--> K[β] → 0` contributing to `W_1` (`braidDimW_stabUnknotEx_q3_zero`, `braidDimW_stabUnknotEx_q3_step1`).

The remaining notes describe choices made in the formalization and the limits of what is proved.

8. **Marked points and annular diagrams.** A point in the complement of a diagram `D` is recorded by an `AnnularCut`: a set of arcs, to be thought of as the arcs crossed by a ray from the point to infinity, and a winding parity for each component without crossings. The definitions and theorems of Section 1 make sense for any such set of arcs, and are stated in that generality. Where the paper refers to annular links as such, in Conjecture 4.2, we add the condition `AnnularCut.IsAnnularRay` that the arcs are those crossed by a path between two faces. For the closure of a braid word the cut `braidAnnularCut` consists of the closing arcs of the strands, and satisfies this condition (`braidAnnularCut_isAnnularRay`).

9. **Scope of the invariance statements.** Invariance under isotopy in the annulus is proved for diagrams that are braid closures, in the form: conjugate braids have homotopy equivalent complexes. Invariance under Reidemeister moves between arbitrary annular diagrams is not formalized.

10. **The `sl_2` action.** The paper assigns `V_1` or `V_1^*` to a nontrivial circle according to the parity of its nesting depth. The formalization takes this parity as a datum `AnnularSign`: a sign for each circle of each resolution, subject to the compatibility with saddles that the nesting parity satisfies. All statements about the `sl_2` action are proved for an arbitrary `AnnularSign`. We do not construct the nesting parity for a general annular diagram; `AnnularSign` is constructed for the diagrams `BR[1, {}]`, `BR[2, {1}]` and `BR[3, {1, 2}]` (`unknot1AnnularSign`, `braid2PosAnnularSign`, `braid3PosAnnularSign`), which between them contain every kind of saddle that the conditions constrain.

11. **Extent of the Section 3 computations.** Example 3.1 displays two Poincaré polynomials with fifteen terms each. We certify the terms in quantum degree `9`, one of the places where the two polynomials differ, and not the remaining terms. The complexes of these braid closures have thousands of generators; in quantum degree `9` there is one generator for `b_1` and there are five for `b_2`, and the normal forms of these two pieces are worked out explicitly in `Examples.lean`. That the closures of `b_1` and `b_2` are both the knot `8_{12}` is not formalized, and neither are the remaining displays of Section 3.

12. **Choice.** The spaces `W_i` are defined by choosing a reduced normal form (`GradedFreePolyComplex.chosenReducedNormalForm`), using classical choice. By Lemma 1.4 their dimensions do not depend on the choice (`GradedFreePolyComplex.dimW_eq_of_reducedNormalForm`).

## Module Structure

Homological algebra over `K[β]` (Section 1):

- [`GradedPolyComplex.lean`](Papers/arxiv_1505_04484/GradedPolyComplex.lean): triply graded complexes of finite rank free `K[β]`-modules, given by matrices; chain maps, homotopies, direct sums, and the summands `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0`.
- [`ReesLifting.lean`](Papers/arxiv_1505_04484/ReesLifting.lean): complexes over `K` with `d = d^0 + d^{-2}`, the differential `d̃ = d^0 + β d^{-2}`, and the lifting of filtered homotopy equivalences (Lemma 1.1).
- [`GaussianElim.lean`](Papers/arxiv_1505_04484/GaussianElim.lean): Gaussian elimination, in the sense of Bar-Natan, for complexes over `K[β]` with `K` any commutative ring.
- [`NormalForm.lean`](Papers/arxiv_1505_04484/NormalForm.lean): Lemma 1.2 and Corollary 1.3.
- [`HomogeneousCohom.lean`](Papers/arxiv_1505_04484/HomogeneousCohom.lean): the homology of a complex in each tridegree, and multiplication by `β` on it.
- [`Uniqueness.lean`](Papers/arxiv_1505_04484/Uniqueness.lean): Lemma 1.4, and the invariants `dimW` and `W`.
- [`Specializations.lean`](Papers/arxiv_1505_04484/Specializations.lean): the complex at `β = 1` and at `β = 0` (Theorem 1.5).
- [`SpectralSequence.lean`](Papers/arxiv_1505_04484/SpectralSequence.lean): the pages of the spectral sequence of the annular filtration.
- [`QSplit.lean`](Papers/arxiv_1505_04484/QSplit.lean): splitting a complex by quantum degree.

The annular Khovanov complex (Section 1):

- [`AnnularCut.lean`](Papers/arxiv_1505_04484/AnnularCut.lean): marked points, essential circles and the annular grading.
- [`AnnularComplex.lean`](Papers/arxiv_1505_04484/AnnularComplex.lean): the Khovanov differential as a matrix on enhanced states, the decomposition `d_Kh = d_Kh^0 + d_Kh^{-2}`, the complex of Lemma 1.1 for a diagram and for a braid closure, and Theorem 1.5 for diagrams.
- [`PunctureShift.lean`](Papers/arxiv_1505_04484/PunctureShift.lean): moving a strand across the puncture.
- [`Sl2Action.lean`](Papers/arxiv_1505_04484/Sl2Action.lean): the `sl_2` action on the chain groups and on sutured annular Khovanov homology.

Invariance for closed braids (Lemma 1.1 and Theorem 1.5):

- [`DiagramRelabel.lean`](Papers/arxiv_1505_04484/DiagramRelabel.lean): the complex does not depend on the numbering of the crossings.
- [`BraidMoves.lean`](Papers/arxiv_1505_04484/BraidMoves.lean): cyclic rotation of a braid word and commutation of distant generators.
- [`BraidR2Circles.lean`](Papers/arxiv_1505_04484/BraidR2Circles.lean), [`BraidR2.lean`](Papers/arxiv_1505_04484/BraidR2.lean): cancellation of `σ_i σ_i^{-1}` (Reidemeister II).
- [`BraidR3Circles.lean`](Papers/arxiv_1505_04484/BraidR3Circles.lean), [`BraidR3Ports.lean`](Papers/arxiv_1505_04484/BraidR3Ports.lean), [`BraidR3Reduce.lean`](Papers/arxiv_1505_04484/BraidR3Reduce.lean), [`BraidR3.lean`](Papers/arxiv_1505_04484/BraidR3.lean): the braid relation `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` (Reidemeister III).
- [`BraidInvariance.lean`](Papers/arxiv_1505_04484/BraidInvariance.lean): conjugate braids have homotopy equivalent complexes and equal `dim W_i`.

Examples and conjectures (Sections 3 and 4):

- [`BraidCertificates.lean`](Papers/arxiv_1505_04484/BraidCertificates.lean): tools for computing with the circles of a resolution of a concrete braid closure inside the kernel.
- [`Examples.lean`](Papers/arxiv_1505_04484/Examples.lean): Example 3.1 and the stabilized unknot of Section 3.
- [`Conjectures.lean`](Papers/arxiv_1505_04484/Conjectures.lean): Conjectures 4.1 and 4.2.
- [`Unknot.lean`](Papers/arxiv_1505_04484/Unknot.lean): the 1-strand unknot, the base case of both conjectures.
- [`Sl2Witnesses.lean`](Papers/arxiv_1505_04484/Sl2Witnesses.lean): sign data for the `sl_2` action on small braid closures.
