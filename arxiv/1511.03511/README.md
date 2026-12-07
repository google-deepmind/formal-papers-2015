# On the Signed Graphs with Two Distinct Eigenvalues (`arXiv:1511.03511v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **F. Ramezani**, *"On the signed graphs with two distinct eigenvalues"*,
`arXiv:1511.03511v5` (`math.CO`, 2015).

## Formalization Notes

The notes below record statement discrepancies and proof-display notes encountered while formalizing
F. Ramezani, *"On the signed graphs with two distinct eigenvalues"*, `arXiv:1511.03511v5`, together
with the corresponding Lean 4 counterexamples and amended statements inside
`namespace Papers.arxiv_1511_03511`.

### 1. Positivity Condition in the Williamson Criterion (Section 3, Theorem 1, `main.tex` lines 393–406)

- **Source statement**: For symmetric $(0, \pm 1)$-matrices $A_1, A_2, A_3, A_4$ of order $n$ having
  a constant number of zeros in each row (so $k_i$ nonzero entries per row) and commuting pairwise,
  the $4n \times 4n$ block matrix $H$ is an orthogonal signed matrix if and only if
  $\sum_{i=1}^4 A_i^2 = \bigl(\sum_{i=1}^4 k_i\bigr) I_n$.
- **Note**: Section 1 (`main.tex` lines 129–131) defines an orthogonal signed matrix $C$ to
  have entries in $\{0, 1, -1\}$ and satisfy $C C^t = C^t C = \alpha I$ for a *positive* integer
  $\alpha > 0$. When $A_1 = A_2 = A_3 = A_4 = O_n$ ($n \ge 1$), every $A_i$ is symmetric with
  entries in $\{0, 1, -1\}$, has constant $n$ zeros ($k_i = 0$ nonzeros) per row, commutes with the
  others, and satisfies $\sum_{i=1}^4 A_i^2 = O_n = 0 \cdot I_n$, yet $H = O_{4n}$ satisfies
  $H H^t = 0 \cdot I_{4n}$ and therefore does not meet $\alpha > 0$.
- **Counterexample and formalization**:
  - Counterexample on $n = 2$ (`Fin 2`): `williamsonMatrix_zero_counterexample` in
    `Papers/arxiv_1511_03511/OrthogonalConstructions.lean`.
  - Repaired biconditional requiring $0 < \sum_{i=1}^4 k_i$:
    `williamsonMatrix_isOrthogonalSigned_iff` and
    `williamsonMatrix_isOrthogonalSigned_iff_of_const_zeros` (plus the unconditional algebraic
    identity `williamsonMatrix_mul_transpose_eq_smul_one_iff` for arbitrary scalar $c$).

### 2. Diagonal Block Scalar in the Proof of Lemma 4 (Section 3, Lemma 4, `main.tex` lines 362–373)

- **Source proof display**: For a symmetric $n \times n$ orthogonal signed matrix $C$ with zero
  diagonal and $C^2 = \alpha I_n$, the proof writes $(C + I)^2 + (C - I)^2 = C^2 + 2 I =
  (\alpha + 2) I$ (`main.tex` lines 366–371).
- **Note**: Expanding $(C + I)^2 + (C - I)^2$ gives $2 C^2 + 2 I_n = (2\alpha + 2) I_n$ rather than
  $(\alpha + 2) I_n$. Because $2\alpha + 2 > 0$, the statement of Lemma 4 itself ($B$ is a symmetric
  orthogonal signed matrix) holds without modification (`IsOrthogonalSigned.doubledSymmOrthogonal`),
  with exact orthogonality parameter $2\alpha + 2$ (`sq_doubledSymmOrthogonal` and
  `IsOrthogonalSignedWith.doubledSymmOrthogonal`), separated from $\alpha + 2$ at $n = 2, \alpha = 1$
  by `sq_doubledSymmOrthogonal_lemmaFourScalarWitness` in
  `Papers/arxiv_1511_03511/OrthogonalConstructions.lean`.

### 3. Zero-Diagonal Hypothesis in Proposition 4 (Section 4, Proposition 4, `main.tex` lines 474–479)

- **Source statement**: Let $C$ be a symmetric orthogonal signed matrix of order $n$ with
  $C C^t = \alpha I$, $\alpha \ge 2$, and $k = n - 1 - \alpha$ satisfying
  $\frac{1}{4}(k - 1)^2 + k + 2 \le n$; then the ground graph $G$ corresponding to $C$ is a
  Ramanujan graph and $C$ is a good signature of $G$.
- **Note**: As noted in Section 1 (`main.tex` lines 112–115) and stated explicitly in Section
  3, Lemmas 4–5 and Proposition 2, a symmetric $(0, \pm 1)$-matrix corresponds to a simple signed
  graph only when its diagonal entries vanish; general symmetric orthogonal signed matrices (such as
  $I_n \otimes H_2$ in Corollary 4) need not have zero diagonal. Taking $n = 4$ and
  $C = I_2 \otimes H_2$ gives a symmetric orthogonal signed matrix with $\alpha = 2$,
  $k = 4 - 1 - 2 = 1$, and $\frac{1}{4}(1 - 1)^2 + 1 + 2 = 3 \le 4$, but $C$ has diagonal entries
  $\pm 1$; its loopless off-diagonal graph is $1$-regular ($2 K_2$) on $4$ vertices with adjacency
  eigenvalues $\{1, 1, -1, -1\}$, which is neither $2$-regular nor Ramanujan
  ($\lambda_2 = 1 > 0 = 2\sqrt{1 - 1}$).
- **Counterexample and formalization**:
  - Counterexample on $4$ vertices (`Fin 2 × Fin 2`): `propFour_counterexample_without_zero_diag` in
    `Papers/arxiv_1511_03511/RamanujanGraphs.lean`.
  - Amended statement with `IsZeroDiagSignedSymm C`:
    `isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix` in
    `Papers/arxiv_1511_03511/RamanujanGraphs.lean` (witnessed on both bipartite `C_4` and
    non-bipartite `K_6` via `paleyConferenceSix`).

### 4. Eigenvalue Multiset in Summary Table Row 3 (Section 4, `main.tex` lines 584–587)

- **Source table entry**: For the $4n$-vertex $(2n - 2)$-regular graph $G = (n C_4)_b^c$ signed by
  $A^s = \bigl(\begin{smallmatrix} Co_n & Co_n \\ -Co_n & Co_n \end{smallmatrix}\bigr)^*$, the third
  column ("eigenvalues of $\tilde{G}_s$") lists $\pm(2n - 2), (\pm 2)^{n - 1}, 0^{2n}$.
- **Note**: Because $G$ has $4n$ vertices, its `2`-lift $\tilde{G}_s$ has $8n$ vertices. By
  Lemma 10 (`main.tex` lines 568–570), the eigenvalue multiset of $A(\tilde{G}_s)$
  is the multiset union of the eigenvalues of $A(G)$ and $A^s$. The expression
  $\pm(2n - 2), (\pm 2)^{n - 1}, 0^{2n}$ has cardinality $4n$ and equals only the ordinary
  adjacency spectrum of the base graph $(n C_4)_b^c$ from Lemma 8 (`main.tex` line 523), omitting
  the $4n$ signed eigenvalues $(\pm\sqrt{2n - 2})^{2n}$ of $A^s$.
- **Counterexample and formalization**:
  - Concrete $n = 4$ (`32`-vertex `2`-lift on `conferenceFour`) counterexample showing
    $\sqrt{6} \in \mathrm{spec}\bigl(A(\tilde{G}_s)\bigr)$ and
    $\sqrt{6} \notin \{6, -6, 2, -2, 0\}$: `tableRowThree_spectrum_discrepancy_conferenceFour` in
    `Papers/arxiv_1511_03511/RamanujanLiftFamilies.lean`.
  - Exact $8n$-eigenvalue multiset
    $\pm(2n - 2), (\pm\sqrt{2n - 2})^{2n}, (\pm 2)^{n - 1}, 0^{2n}$:
    `roots_charpoly_twoLift_rowThree` and `tableRowThree_conference` in
    `Papers/arxiv_1511_03511/RamanujanLiftFamilies.lean`.

### 5. Small-Order Degree-`1` Thresholds in Lemma 9 and Summary Table Rows 1–3 (Section 4, `main.tex` lines 526–529 & 582–587)

- **Source statements**:
  - Lemma 9 (`main.tex` lines 526–529): If $C$ is an orthogonal signed matrix of size $n$ and the
    ground graph $G$ corresponding to $C^*$ is a Ramanujan graph, then $C^*$ is a good signature of
    $G$.
  - Summary Table Rows 1–3 (`main.tex` lines 576–588): For a Hadamard matrix $H_n$ and conference
    matrix $Co_n$ of order $n$, the pairs $(K_{n,n}, H_n^*)$, $(K_{n,n} \setminus M, Co_n^*)$, and
    $\bigl((n C_4)_b^c, \bigl(\begin{smallmatrix} Co_n & Co_n \\ -Co_n & Co_n \end{smallmatrix}\bigr)^*\bigr)$
    are Ramanujan graphs with good signatures yielding Ramanujan `2`-lifts.
- **Note**: For an orthogonal signed matrix with $C C^t = \alpha I$, the top signed
  eigenvalue of $C^*$ is $\sqrt{\alpha}$, while the good-signature bound for regularity degree
  $d = \alpha$ requires $\sqrt{\alpha} \le 2\sqrt{\alpha - 1}$, which holds for positive integers
  $\alpha$ if and only if $\alpha \ge 2$:
  1. In Lemma 9 and Row 1 at $n = 1$ with $C = H_1 = [1]$ ($\alpha = 1$), the ground graph
     $K_{1,1} \cong K_2$ is $1$-regular Ramanujan ($\lambda_2(K_2) = -1 \le 0$), whereas
     $\lambda_1(H_1^*) = 1 > 0 = 2\sqrt{1 - 1}$ is not a good signature and the $4$-vertex `2`-lift
     $\widetilde{K_{1,1}} \cong 2 K_2$ is not Ramanujan.
  2. In Row 2 at $n = 2$ with the antisymmetric conference matrix
     $Co_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$ ($\alpha = n - 1 = 1$),
     the crown graph $K_{2,2} \setminus M \cong 2 K_2$ on $4$ vertices has eigenvalues
     $\{1, 1, -1, -1\}$, so neither the crown graph, the signature $Co_2^*$, nor the $8$-vertex
     `2`-lift satisfies the Ramanujan / good-signature bound.
  3. In Row 3 at $n = 1$ with $Co_1 = [0]$, $(1 C_4)_b^c$ is edgeless ($0$-regular) and the skew
     block matrix is identically zero.
- **Counterexample and formalization**:
  - Counterexamples: `lemmaNine_counterexample_fin_one`
    (`Papers/arxiv_1511_03511/BipartiteComplRamanujan.lean`),
    `not_isRamanujan_crownGraph_fin_two` (`Papers/arxiv_1511_03511/CrownAndSkewBlocks.lean`), and
    `tableRowOne_counterexample_fin_one`, `tableRowTwo_counterexample_conferenceTwo`, and
    `tableRowThree_counterexample_fin_one` (`Papers/arxiv_1511_03511/RamanujanLiftFamilies.lean`).
  - Amended statements: `isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card` and
    `isGoodSignature_of_isOrthogonalSigned_of_two_le_card` ($n \ge 2$), `tableRowOne_hadamard`
    ($n \ge 2$), `tableRowTwo_conference` ($n \ge 3$), and `tableRowThree_conference` ($n \ge 2$).

## Source & Attribution

- **Title**: *On the signed graphs with two distinct eigenvalues*
- **Author(s)**: F. Ramezani
- **Copyright**: Copyright © 2015 F. Ramezani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.03511 (`arXiv:1511.03511v5`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:1511.03511v5`. Minor boundary conditions and a summary-table eigenvalue multiset discrepancy documented in `## Formalization Notes` are formalized with explicit hypotheses alongside concrete counterexamples. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, example, figure, and summary-table
construction in `arXiv:1511.03511v5` is formalized inside `namespace Papers.arxiv_1511_03511` and
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axioms or conditional conjecture hypotheses.

Where statements in `arXiv:1511.03511v5` omit a positivity, zero-diagonal, or small-order threshold
(or omit the signed-eigenvalue half of the `2`-lift multiset in Row 3 of the Section 4 summary
table), the sharp hypotheses and full `8n`-eigenvalue multiset are proved together with concrete
counterexamples recorded in `## Formalization Notes`.

## Module Map

All modules are re-exported by `Papers/arxiv_1511_03511.lean` (`Papers.arxiv_1511_03511`):

1. **`Papers/arxiv_1511_03511/SignedGraphSpectrum.lean`** — *Sections 1 & 2 (Preliminaries)*:
   - Signed adjacency matrices `signedAdjMatrix G s R`, absolute-value relation with `G.adjMatrix`,
     and bijection with zero-diagonal symmetric `(0, ±1)` matrices (`IsZeroDiagSignedSymm`,
     `groundGraphOfMatrix`, `signatureOfMatrix`).
   - Ordered signed eigenvalues `signedEigenvalues`, `signedSpectrum`,
     `HasTwoDistinctSignedEigenvalues`, `bipartiteBlockMatrix`, `IsOrthogonalSignedWith`,
     `IsOrthogonalSigned`, `IsOrthogonalSignedGraph`, and `IsConferenceMatrix`.
   - Switching equivalence (`SimpleGraph.IsSwitchingEquiv`), spectral switching invariance,
     Proposition 1 (`card_switchingClasses_eq`: `2 ^ (m + c - n) = 2 ^ G.cyclomaticNumber`),
     minimal-polynomial quadratic annihilation, and Lemma 1
     (`HasTwoDistinctSignedEigenvalues.exists_isRegularOfDegree`).
2. **`Papers/arxiv_1511_03511/TwoGraphs.lean`** — *Section 2.1 (Complete signed graphs)*:
   - Pair degrees `twoGraphPairDegree` on `TauCeti.UniformHypergraph 3 V` and regular two-graphs
     (`IsRegularTwoGraphWith`, `IsRegularTwoGraph`).
   - Equivalence `completeSignatureEquiv` between simple graphs and signatures on `⊤`, Seidel matrix
     and switching equivariance, Taylor's characterization
     (`hasTwoDistinctSignedEigenvalues_top_iff_isRegularTwoGraph`), and the `6`-vertex regular
     two-graph example (`exampleSixTwoGraph`, `exampleSixMatrix`, spectrum `{±√5}`).
3. **`Papers/arxiv_1511_03511/BipartiteTwoEigenvalues.lean`** — *Section 2.2 (Bipartite signed graphs)*:
   - Bipartite signed graphs induced by `(0, ±1)` matrices (`bipartiteSignedGraphOfMatrix`,
     `bipartiteSignatureOfMatrix`).
   - Lemma 2 (`bipartite_hasTwoDistinctSignedEigenvalues_iff`), Corollary 1 characterizing complete
     bipartite two-eigenvalue signatures via Hadamard matrices
     (`completeBipartiteGraph_hasTwoDistinctSignedEigenvalues_iff`), Corollary 2 characterizing
     `(n - 1)`-regular `2n`-vertex bipartite two-eigenvalue signatures via conference matrices
     (`bipartite_pred_regular_hasTwoDistinctSignedEigenvalues`), and witnesses `hadamardTwo`,
     `conferenceTwo`, and `conferenceFour`.
4. **`Papers/arxiv_1511_03511/OrthogonalConstructions.lean`** — *Section 3 (Orthogonal constructions)*:
   - Kronecker product symmetry, eigenvalue product multiset `roots_charpoly_kronecker_of_isSymm`,
     and Lemma 3 (`IsOrthogonalSignedWith.kronecker`, `IsOrthogonalSigned.kronecker`).
   - Corollaries 3 and 4 (`exists_bipartite_hasTwoDistinctSignedEigenvalues_four_mul_mul`,
     `kronIdentityHadamardTwo` with spectrum `(±√2)^n`).
   - Lemma 4 (`doubledSymmOrthogonal`, `IsOrthogonalSignedWith.doubledSymmOrthogonal`) and Lemma 5
     (`IsOrthogonalSignedWith.add_one_of_transpose_eq_neg`).
   - Theorem 1 (`williamsonMatrix_isOrthogonalSigned_iff`), Propositions 2 and 3
     (`IsOrthogonalSignedWith.williamsonMatrix_cases_of_isSymm`,
     `IsOrthogonalSignedWith.williamsonMatrix_const`), and Paley symmetric conference matrices over
     finite fields with `q ≡ 1 (mod 4)` (`paleyConferenceMatrix`,
     `exists_symm_isConferenceMatrix_prime_pow`, `paleyConferenceSix`).
5. **`Papers/arxiv_1511_03511/RamanujanGraphs.lean`** — *Section 4, Part 1 (Ramanujan graphs & complements)*:
   - Simultaneous orthogonal diagonalization of commuting real symmetric matrices
     (`exists_orthonormalBasis_of_isSymm_of_commute`, `exists_perm_eigenvalues₀_add_of_commute`).
   - `IsRamanujanGraph`, `IsRamanujan`, and Bilu–Linial good signatures `IsGoodSignature`.
   - Exact ordered complement eigenvalues (`adjEigenvalues_compl_of_regular`), Lemma 6
     (`isRamanujanGraph_compl_of_regular`), and Proposition 4
     (`isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix`).
6. **`Papers/arxiv_1511_03511/BipartiteComplRamanujan.lean`** — *Section 4, Part 2 (Bipartite complements)*:
   - Bipartite complements `bipartiteCompl` / `bipartiteComplOn`, interior eigenvalue preservation,
     and Lemma 7 (`isRamanujanGraph_bipartiteCompl`, `isRamanujanGraph_bipartiteComplOn`).
   - Disjoint four-cycles `disjointFourCycles k` and Lemma 8
     (`roots_charpoly_bipartiteCompl_disjointFourCycles`,
     `isRamanujanGraph_bipartiteCompl_disjointFourCycles`).
   - Lemma 9 (`isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card`,
     `isGoodSignature_of_isOrthogonalSigned_of_two_le_card`).
7. **`Papers/arxiv_1511_03511/TwoLifts.lean`** — *Section 4, Part 3 (Signed `2`-lifts & Figure 1)*:
   - Signed `2`-lift `twoLift G s` (`fiberFlip`), degree/regularity/bipartiteness preservation, and
     switching isomorphism `twoLiftSwitchIso`.
   - Lemma 10 (`charpoly_adjMatrix_twoLift`, `roots_charpoly_twoLift`, `spectrum_adjMatrix_twoLift`),
     the Ramanujan `2`-lift theorem (`isRamanujanGraph_twoLift`), and the Figure 1 `C_4 → C_8`
     signed `2`-lift (`figureOneGraph`, `figureOneSignature`, `connected_twoLift_figureOne`,
     `roots_charpoly_twoLift_figureOne`).
8. **`Papers/arxiv_1511_03511/CrownAndSkewBlocks.lean`** — *Sylvester–Hadamard tower, crown graphs & skew blocks*:
   - Complete bipartite spectra, `sylvesterHadamard`, `crownGraph n` ($K_{n,n} \setminus M$)
     spectra and Ramanujan criterion (`isRamanujanGraph_crownGraph`), `conferenceSkewBlock` and
     `rowThreeSignature` on `(k C_4)_b^c`, and the `K_6` Paley witness
     `isRamanujanGraph_and_isGoodSignature_paleyConferenceSix`.
9. **`Papers/arxiv_1511_03511/RamanujanLiftFamilies.lean`** — *Summary Table & infinite Ramanujan families*:
   - Section 4 Summary Table Rows 1–3 (`tableRowOne_hadamard`, `tableRowTwo_conference`,
     `tableRowThree_conference`) and infinite regular bipartite Ramanujan `2`-lift families from
     Sylvester–Hadamard (`infiniteFamily_bipartite_ramanujan_sylvesterHadamard`) and Paley
     conference matrices (`infiniteFamily_bipartite_ramanujan_paley_rowTwo`,
     `infiniteFamily_bipartite_ramanujan_paley_rowThree`).
