# Isomorphy up to Complementation (`arXiv:1501.05181v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Isomorphy up to complementation* by Maurice Pouzet and Hamza Si Kaddour
(`arXiv:1501.05181v1`). Every compiled definition, lemma, proposition, theorem, corollary, claim,
and example in `main.tex` is formalized inside
`namespace Papers.arxiv_1501_05181` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems and no assumed conjecture hypotheses.

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered while formalizing the
compiled LaTeX source of Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to complementation*
(`arXiv:1501.05181v1`, `main.tex`). Each item cites the exact
location in `main.tex`, points to a compiling counterexample or boundary case on canonical carriers
satisfying the paper's standing and local assumptions, and identifies the amended theorem proved in
`Papers.arxiv_1501_05181`.

### 1. Vertex Threshold for $h = 2^\ell + 1$ (Theorem 2(2), lines 145 and 528; Problem 1, line 150)

- **Compiled source**: Theorem 2(2) (`main.tex` line 145) states
  $v(h) \le s(h) + h$ when $h = 2^\ell$ or $h = 2^\ell + 1$, and Section 4 (`main.tex` line 528)
  cites Theorem 7 (lines 320–348) directly for the case
  $h = 2^\ell + 1$ ($\ell \ge 1$, where $s(h) = 2^{\ell + 1} + 1$ and
  $s(h) + h = 3 \cdot 2^\ell + 2$).
- **Note**: Theorem 7 establishes equality up to complementation on $|V| \ge 3 \cdot 2^\ell + 2$
  vertices assuming equal induced edge counts up to complementation for **both**
  $k = 2^{\ell + 1}$ and $k = 2^{\ell + 1} + 1$. When only $s(h)$-hypomorphy up to complementation
  ($k = 2^{\ell + 1} + 1$) is assumed, deducing $2^{\ell + 1}$-hypomorphy via Proposition 1
  (line 205) requires $2^{\ell + 1} \le |V| - (2^{\ell + 1} + 1)$, i.e.,
  $|V| \ge 2^{\ell + 2} + 1$. At $\ell = 1$ ($h = 3$, $s(3) = 5$), the unamended bound
  $v(3) \le s(3) + 3 = 8$ does not hold.
- **Counterexample (`BinaryReconstructionTwoGraph.lean`, `ThresholdValues.lean`)**: On $V = \mathrm{Fin}\, 8$,
  `twoGraphCounterexampleH` and `twoGraphCounterexampleH'` (constructed from the regular $10$-edge
  $3$-uniform two-graph on $6$ vertices together with two cone vertices) are $3$-uniform on the
  same $8$-element vertex set and $5$-hypomorphic up to complementation
  (`isKHypomorphicUpToCompl_twoGraphCounterexample`), yet not equal up to complementation
  (`not_isEqUpToCompl_twoGraphCounterexample`, `exists_fin_eight_isKHypomorphicUpToCompl_not_isEqUpToCompl`).
  Consequently $v(3) = 9 > 8 = s(3) + 3$ (`vertexThreshold_three`, `not_vertexThreshold_three_le_add`),
  which also resolves Problem 1 (`main.tex` lines 149–151, asking whether $v(h) = s(h) + h$ for
  every $h$) in the negative (alongside $v(1) = 2 \neq 3 = s(1) + 1$, `vertexThreshold_one_ne_add`).
- **Amended theorems**: `isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl` (in
  `BinaryReconstruction.lean`) and `vertexThreshold_two_pow_add_one_le` (in `ThresholdValues.lean`)
  prove reconstruction on $|V| \ge 2^{\ell + 2} + 1$ vertices and $v(2^\ell + 1) \le 2^{\ell + 2} + 1$
  for all $\ell \ge 1$, while `isEqUpToCompl_of_two_pow_add_one_induce_size` proves Theorem 7
  verbatim at $|V| \ge 3 \cdot 2^\ell + 2$ when both $k \in \{2^{\ell + 1}, 2^{\ell + 1} + 1\}$ are
  given.

### 2. Co-Set Cardinality Hypothesis in Theorem 9 (`main.tex` line 429)

- **Compiled source**: Theorem 9 (`main.tex` lines 426–433) assumes that
  $\mathcal{H}$ and $\mathcal{H}'$ are $F$-constant $h$-uniform hypergraphs on $V$ with
  $|V \setminus F| \ge h$ that are $\psi(h)$-hypomorphic up to complementation, and concludes that
  $\mathcal{H}$ and $\mathcal{H}'$ are equal up to complementation.
- **Note**: In the inductive step on line 449, for an $h$-subset $A$ with
  $|A \cap F| = \ell \ge 1$ (so $|A \setminus F| = h - \ell$ can be as large as $h - 1$ when
  $\ell = 1$), choosing $S \subseteq V \setminus (F \cup A)$ of size
  $s = 2^{\lfloor \log_2 h \rfloor} = \psi(h) - h$ requires
  $|V \setminus F| \ge (h - 1) + s = \psi(h) - 1$ whenever $F \neq \emptyset$.
- **Counterexample (`Monomorphic.lean`)**: At $h = 2$ ($\psi(2) = 4$), on $V = \mathrm{Fin}\, 4$
  with $F = \{0, 1\}$, we have $|V \setminus F| = 2 \ge h$. The $2$-uniform hypergraphs
  `seuilCounterexampleH` (edges $\{\{0, 2\}, \{0, 3\}\}$) and `seuilCounterexampleH'` (edges
  $\{\{1, 2\}, \{1, 3\}\}$) are both $F$-constant and $4$-hypomorphic up to complementation (being
  isomorphic on $V = \mathrm{Fin}\, 4$ via swapping $0 \leftrightarrow 1$), yet neither equal nor
  complementary (`seuil_counterexample_card_sdiff_eq`).
- **Amended theorems**: `isEqUpToCompl_of_isSetConstant` and
  `isEqUpToCompl_of_isSetConstant_of_le_encard` (in `Monomorphic.lean`) prove the conclusion for
  all $h \ge 0$ under the sharp hypothesis `F = ∅ ∨ (psi h - 1 : ℕ∞) ≤ (V(H) \ F).encard` (and
  `isEqUpToCompl_of_isSetConstant_of_infinite` specializes to infinite $V$ with finite $F$, as
  invoked in Section 3 on line 521).

### 3. Arity $h = 0$ Base Case in Theorem 2(1) and Theorem 10 (`main.tex` lines 143 and 531)

- **Compiled source**: Theorem 1 (line 137) quantifies over non-negative integers
  $h \ge 0$, line 139 defines $s(h)$ and $v(h)$ for all such $h$, Theorem 2(1)
  (line 143) states $s(h) = h + 2^{\lfloor \log_2 h \rfloor}$, and Theorem 10 (line
  531) states that for an integer $h$ there exist two infinite $h$-uniform hypergraphs on the same
  domain not equal up to complementation that are $k$-hypomorphic up to complementation for all
  $k \le \varphi(h)$.
- **Note**: At $h = 0$, $[V]^0 = \{\emptyset\}$ has a single element, so the only two
  $0$-uniform hypergraphs on $V$ (edge sets $\emptyset$ and $\{\emptyset\}$) are complements of one
  another. Every pair of $0$-uniform hypergraphs on the same vertex set is therefore already equal
  up to complementation, giving $s(0) = 0$ and $v(0) = 0$.
- **Counterexample (`Defs.lean`, `CompactnessThreshold.lean`, `ThresholdValues.lean`)**:
  `isEqUpToCompl_zero` proves `IsEqUpToCompl 0 H H'` for any `0`-uniform `H, H'` with
  `V(H) = V(H')`, yielding `not_exists_zero_not_isEqUpToCompl`,
  `hypomorphyThreshold_zero : hypomorphyThreshold 0 = 0`, and
  `vertexThreshold_zero : vertexThreshold 0 = 0`.
- **Amended theorems**: `hypomorphyThreshold_eq_psi` and
  `exists_infinite_not_isEqUpToCompl_isKHypomorphicUpToCompl_le_phi` (in `ThresholdValues.lean`)
  prove the exact statements under `1 ≤ h` (covering both $h = 1$ via a singleton $F = \{x_0\}$ and
  $h \ge 2$ via $r = 2^{\lfloor \log_2 h \rfloor} \ge 2$).

### 4. Palette Co-Range Equinumerosity in Lemma 3 (`main.tex` lines 705–718)

- **Compiled source**: Section 5.2, Lemma 3 (lines 705–718) states for
  arbitrary sets $V, V', W$ and $W$-valued $h$-uniform hypergraphs $\mathcal{H} = (V, c)$ and
  $\mathcal{H}' = (V', c')$ that a map $f : V \to V'$ satisfies: `(i)` $f$ is an isomorphism up to
  $\mathfrak{S}(W)$ if and only if `(ii)` $f$ is bijective and preserves coloring-kernel equality
  $Eq_c$ on $[V]^h$ if and only if `(iii)` $f$ is an isomorphism of the associated $2h$-ary
  relational structures $\widetilde{\mathcal{H}}$ and $\widetilde{\mathcal{H}'}$.
- **Note**: Implications `(i) → (ii)` and `(ii) ↔ (iii)` hold unconditionally, and `(ii)`
  induces a bijection between the coloring images $c([V]^h) \subseteq W$ and
  $c'([V']^h) \subseteq W$. Extending that bijection to a permutation $\sigma \in \mathfrak{S}(W)$
  of the entire palette $W$ requires the unused palette sets $W \setminus c([V]^h)$ and
  $W \setminus c'([V']^h)$ to have equal cardinality, which can fail when both $V$ and $W$ are
  infinite.
- **Counterexample (`ValuedRelational.lean`)**: For $h = 1$, $V = V' = \mathbb{N}$, and
  $W = \mathbb{N}$, `infValuedH` ($c(\{n\}) = n$, range $\mathbb{N}$) and `infValuedH'`
  ($c'(\{n\}) = n + 1$, range $\mathbb{N} \setminus \{0\}$) satisfy both `(ii)` and `(iii)` for
  $f = \mathrm{id}_{\mathbb{N}}$ (`isColoringKernelIso_infValued_id`,
  `isValuedTupleIso_infValued_id`), yet are not isomorphic up to $\mathfrak{S}(\mathbb{N})$ via
  $\mathrm{id}_{\mathbb{N}}$ or any bijection (`not_isValuedIsoMapUpToGroup_infValued_id`,
  `not_isValuedIsoUpToGroup_infValued`).
- **Amended theorems**: `ValuedRelational.lean` proves `(i) → (ii)`
  (`IsValuedIsoMapUpToGroup.isColoringKernelIso`) and `(ii) ↔ (iii)`
  (`isColoringKernelIso_iff_isValuedTupleIso`) unconditionally, proves the exact equivalence with
  co-range equinumerosity (`isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv`),
  and proves the full equivalence `(i) ↔ (ii) ↔ (iii)` whenever `Finite V ∨ Finite W`
  (`isValuedIsoMapUpToGroup_top_iff_of_finite_or_finite`), which covers all finite-vertex
  applications including Proposition 4 (`IsValuedKHypomorphicUpToGroup.mono_of_le_min`).

### 5. Kneser Adjacency vs. $W_{0, v}$ at $t = 0$ (Theorem 4, `main.tex` lines 191–197)

- **Compiled source**: Section 2.2 defines $W_{t, k}$ for non-negative integers $t, k$ (line 180),
  states on lines 191–193 that for $k := v - t$ and up to relabelling, $W_{t, k}$ is the
  adjacency matrix $A_{t, v}$ of the Kneser graph $KG(t, v)$, and states Theorem 4
  (line 196) that $A_{t, v}$ is non-singular for $t \le v / 2$.
- **Note**: For $t = 0$, $[V]^0 = \{\emptyset\}$ has a single vertex and
  $\emptyset \cap \emptyset = \emptyset$, so $W_{0, v}$ is the $1 \times 1$ matrix $(1)$ with
  determinant $1$, whereas an irreflexive simple graph cannot encode a self-loop at $\emptyset$:
  the adjacency matrix of `SimpleGraph.kneserGraph V 0` is the $1 \times 1$ zero matrix with
  determinant $0$.
- **Counterexample (`IncidenceMatrices.lean`)**: `det_adjMatrix_kneserGraph_zero_eq_zero` proves
  `((SimpleGraph.kneserGraph V 0).adjMatrix ℚ).det = 0` for every finite vertex type `V` (even
  though `2 * 0 ≤ Fintype.card V`).
- **Amended theorems**: `det_subsetIncidenceMatrix_compl_rat_ne_zero` (in `IncidenceMatrices.lean`)
  proves that the reindexed $W_{t, |V| - t}$ over $\mathbb{Q}$ has nonzero determinant for all
  $t \ge 0$ satisfying $2t \le |V|$ (including $t = 0$), while `rank_adjMatrix_kneserGraph_rat`,
  `det_adjMatrix_kneserGraph_rat_ne_zero`, and `isUnit_det_adjMatrix_kneserGraph_rat` establish the
  simple-graph Kneser adjacency formulation under $1 \le t$ and $2t \le |V|$.

### 6. Vertex Cardinality Hypothesis in Corollary 2 (`main.tex` line 261)

- **Compiled source**: Corollary 2 (`main.tex` line 261) states for positive integers $h$ and $k$
  that the rank of $W_{h, k}$ modulo $2$ equals $\binom{v}{h} - 1$ if and only if $h$ is a power
  of $2$ and $k = 2rh$ for a positive integer $r$, without explicitly repeating the standing
  hypothesis $k + h \le v$ (equivalently $h \le \min(k, v - k)$) from Wilson's Theorem (Theorem 5,
  `main.tex` line 216).
- **Note**: Applying Wilson's Theorem to $W_{h, k}$ requires $k + h \le v$. Without this guard, the
  forward implication fails at $v = 2, h = 2, k = 1$ (where $W_{2, 1}$ is $1 \times 2$ of rank
  $0 = \binom{2}{2} - 1$, yet $k = 1$ is not of the form $2rh$), and the converse fails at
  $v = 3, h = 2, k = 4$ (where $h = 2 = 2^1$ and $k = 4 = 2 \cdot 1 \cdot 2$, yet $W_{2, 4}$ is
  $3 \times 0$ of rank $0 \neq \binom{3}{2} - 1 = 2$).
- **Formalized theorem (`IncidenceMatrices.lean`)**:
  `rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff` proves the exact equivalence under the
  explicit domain guard `k + h ≤ Fintype.card V` (alongside `1 ≤ h` and `1 ≤ k`).

## Source & Attribution

- **Title**: *Isomorphy up to complementation*
- **Author(s)**: Maurice Pouzet, Hamza Si Kaddour
- **Copyright**: Copyright © 2015 Maurice Pouzet, Hamza Si Kaddour (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1501.05181 (`arXiv:1501.05181v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**: Uniform hypergraphs are represented on `Hypergraph α` (`V(H)`, `E(H)`,
  `Hypergraph.IsUniform`, `Hypergraph.induce`, `Hypergraph.Iso`, and `SimpleGraph.toHypergraph`),
  subset incidence matrices on `Matrix (Set.powersetCard V t) (Set.powersetCard V k) R`, Kneser
  graphs on `SimpleGraph.kneserGraph`, infinite Ramsey reductions via
  `Finset.exists_infinite_isUniformMono` / `Hypergraph` Ramsey machinery, and compactness
  via Mathlib's Tychonoff product topology on `Bool`-valued configuration spaces.
- **Open problems in the preprint**: The four open `problem` environments in `main.tex` (Problem 1
  on line 149 asking whether $v(h) = s(h) + h$ for every $h$, Problem 2 on line 354 on $h = 6$,
  Problem 3 on line 625 on valued graph reconstruction, and Problem 4 on line 692 on $k \ge 2|W|$)
  are open research questions in the paper rather than theorems; notably, Problem 1 is answered in
  the negative in `ThresholdValues.lean` (`vertexThreshold_three : vertexThreshold 3 = 9` vs.
  `hypomorphyThreshold 3 + 3 = 8`, and `vertexThreshold_one : vertexThreshold 1 = 2` vs.
  `hypomorphyThreshold 1 + 1 = 3`).
- **Statement discrepancies**: Six compiled-source statement discrepancies in `arXiv:1501.05181v1`
  (with explicit counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

| Module | Source Sections | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1501_05181/Defs.lean` | Sections 1, 2.1 | `[V]^k` (`kSubsetsOn`), `h`-uniform complement `ucompl`, `IsIso`, `IsIsoUpToCompl`, `IsEqUpToCompl`, `IsKHypomorphicUpToCompl`, `IsKReconstructibleUpToCompl`, Johnson-swap finite witnesses, and `SimpleGraph` (`h = 2`) bridges. |
| `Papers/arxiv_1501_05181/IncidenceMatrixRank.lean` | Section 2.2 | Subset incidence matrix `subsetIncidenceMatrix` ($W_{t, k}$) and R. M. Wilson's general field rank formula (`rank_subsetIncidenceMatrix_field`). |
| `Papers/arxiv_1501_05181/IncidenceMatrices.lean` | Section 2.2 | Wilson's mod-$p$ rank (`rank_subsetIncidenceMatrix_zmod`, Theorem 5), Gottlieb–Kantor full row rank over $\mathbb{Q}$ (`rank_subsetIncidenceMatrix_rat`, Theorem 3), Kneser and complementary incidence non-singularity (`det_adjMatrix_kneserGraph_rat_ne_zero`, `det_subsetIncidenceMatrix_compl_rat_ne_zero`, Theorem 4), Lucas's theorem (`lucas_choose_modEq`, Theorem 6), Corollary 1, and Corollary 2 (`rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff`). |
| `Papers/arxiv_1501_05181/BinaryReconstructionTwoGraph.lean` | Section 2.2, Theorem 2(2) | Explicit $3$-uniform hypergraphs on `Fin 8` (`twoGraphCounterexampleH`, `twoGraphCounterexampleH'`) built from the $6$-vertex regular two-graph that are $5$-hypomorphic up to complementation yet not equal up to complementation. |
| `Papers/arxiv_1501_05181/BinaryReconstruction.lean` | Section 2.2 | Edge-count reconstruction (`eq_of_forall_induce_size_eq`), downward $k$-hypomorphy (`IsKHypomorphicUpToCompl.mono_of_le_min`, Proposition 1), $h = 2^\ell$ parity & hypomorphy reconstruction (Proposition 2, Corollary 3), and $h = 2^\ell + 1$ mod-$2$ kernel intersection reconstruction (Theorem 7). |
| `Papers/arxiv_1501_05181/Monomorphic.lean` | Section 2.3 | `IsSetConstant`, `IsConstantBlock`, `IsAlmostConstant`, `IsMonomorphicDecomp`, graph constant blocks (Example 1), block-cardinality criterion (Lemma 1), $\equiv_{\mathcal{H}}$ components and coarsest monomorphic decomposition (Proposition 3), Fraïssé's Ramsey theorem (Theorem 8), and the $\psi(h)$-hypomorphy threshold theorem (Theorem 9) with `Fin 4` sharpness witness. |
| `Papers/arxiv_1501_05181/CompactnessThreshold.lean` | Sections 1, 3 | `IsThresholdPair` and universe-polymorphic lifting, Tychonoff compactness on $\mathbb{N}^*$ (Claim 2), threshold existence (`exists_threshold_forall_isEqUpToCompl`, Theorem 1), and canonical thresholds `hypomorphyThreshold` ($s(h)$) and `vertexThreshold` ($v(h)$). |
| `Papers/arxiv_1501_05181/ThresholdValues.lean` | Sections 1, 4 | Section 4 $F$-constant duality hypergraphs (`dualityHypergraphH`, `dualityHypergraphH'`), cyclic-shift orbit bipartition characterizing powers of $2$ (Claims 3–5, Theorem 10), exact threshold formula $s(h) = h + 2^{\lfloor \log_2 h \rfloor}$ for $h \ge 1$ (Theorem 2(1)), bounds $v(2^\ell) \le s(2^\ell) + 2^\ell$ and $v(2^\ell + 1) \le 2^{\ell + 2} + 1$ ($\ell \ge 1$), and exact values $v(0) = 0, v(1) = 2, v(2) = 6, v(3) = 9$. |
| `Papers/arxiv_1501_05181/ValuedHypergraphs.lean` | Section 5.1 | $W$-valued $h$-uniform hypergraphs (`ValuedHypergraph`), isomorphy/equality/$k$-hypomorphy up to $\mathfrak{G} \le \mathfrak{S}(W)$, bridges to complementation and $\{0, 1\}^n$ multigraphs, and the $\mathbb{N}$ $3$-color example failing equality up to $\mathfrak{S}_3$. |
| `Papers/arxiv_1501_05181/CylinderMoebius.lean` | Section 5.1 | Cylinder and Möbius band $2$-uniform valued graphs on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($n \ge 3$) with palette of size $3n + 2$ establishing the $(2/3)|W| - 2$ lower bound (Lemma 2). |
| `Papers/arxiv_1501_05181/ValuedRelational.lean` | Section 5.2 | Kernel equivalence $Eq_c$ and $2h$-ary relation $\rho_c$ (Lemma 3) with exact co-range criterion and infinite-palette $\mathbb{N}$ counterexample, plus downward $k$-hypomorphy up to an arbitrary subgroup $\mathfrak{G}$ (`IsValuedKHypomorphicUpToGroup.mono_of_le_min`, Proposition 4). |
| `Papers/arxiv-1501.05181.lean` | Umbrella | Publicly re-exports all eleven modules above. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1501_05181'
```
