# Formalization of `arXiv:1506.00740v5`: Asymmetric Lee Distance Codes for DNA-Based Storage

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Asymmetric Lee Distance Codes for DNA-Based Storage*
- **Author(s)**: Ryan Gabrys, Han Mao Kiah, Olgica Milenkovic
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1506.00740 (`arXiv:1506.00740v5`); arXiv cs.IT (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Axiom Status

This package formalizes the mathematical definitions, bounds, constructions, and examples of
`ALD-Olgica.tex` (`arXiv:1506.00740v5`) in Lean 4 inside `namespace Papers.arxiv_1506_00740`,
organized across eight modules under `Papers/arxiv_1506_00740/`.

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external theorem axioms.
- **Compiled-statement discrepancies**: Seven compiled-source statements exhibit discrepancies
  against the literal text. Six are locally repairable and are accompanied by both explicit
  counterexamples and sharp repaired theorems: Lemma 5, Theorem 11, Section 4 Claim 1(iv), the
  $v \geq 5$ threshold in the Section 5 quaternary sphere-packing comparison, the $v = 2, 3$
  boundary of the Section 5 binary BCH / $d_H \geq 9$ comparison, and the omitted $\lambda = 1$ /
  $n = q^\ell - 1$ hypotheses in the Section 6 displayed sandwich. One remaining unnumbered prose
  remark—the Section 6 $\mathbb{F}_4$ $d \geq 9$ comparison at `ALD-Olgica.tex:1385`—has no
  repair, because the claimed inequality reverses for all $r \geq 1$ and $n \geq 0$; it is
  formally refuted in `NonlinearBCH.lean`. See [Formalization Notes](#formalization-notes) for
  details.
- **Non-theorem prose & empirical illustrations**: Section 1 includes an empirical nanopore/DNA
  sequencing plot (`DNAPlot.pdf`), and Sections 3–7 include computed numeric tables (Tables I–V)
  and concluding remarks (Section 7); these non-theorem empirical illustrations and numeric table
  listings are outside the theorem scope, while the Section 2 illustrative example (Example 1) is
  formalized in `BallVolumes.lean`.

---

## Canonical Shared Carriers Reused

- `Fin n → ZMod 2`, `(Fin n → ZMod 2) × (Fin n → ZMod 2)`, `hammingDist`, `hammingNorm`
  (`Mathlib.InformationTheory.Hamming`)
- `ZMod.leeWeight`, `InformationTheory.Coding.leeNorm`, `InformationTheory.Coding.leeDist`
  (`PaperLib.InformationTheory.Coding.LeeMetric.Basic`)
- `Hypergraph`, `Hypergraph.ofFinsetFamily`, `Hypergraph.IsMatching`, `Hypergraph.matchingNum`,
  `Hypergraph.IsFracVertexCoverOn`, `Hypergraph.fracVertexCoverNum`,
  `Hypergraph.fracMatchingNum_eq_fracVertexCoverNum`
  (`PaperLib.Combinatorics.Hypergraph.FractionalPacking`)
- `Matrix.IsStrictlyRowDiagDominant.isUnit`
  (`PaperLib.LinearAlgebra.Matrix.DiagDominant`)
- `TauCeti.binaryHammingCode`, `TauCeti.hammingMinDist_binaryHammingCode`,
  `TauCeti.natCard_binaryHammingCode` (`PaperLib.InformationTheory.Coding.BinaryHamming`)
- `TauCeti.binaryBCHCode`, `TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode`,
  `TauCeti.le_finrank_binaryBCHCode` (`PaperLib.InformationTheory.Coding.BinaryBCH`)
- `TauCeti.sphere_packing_bound`, `TauCeti.hammingBallVolume`
  (`PaperLib.InformationTheory.Coding.SpherePacking`)
- `Set.hammingMinDist`, `Set.hammingMinDist_le_card`, `Set.hammingMinDist_eq_zero_iff`
  (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`)
- `InformationTheory.manhattanDist` (`PaperLib.InformationTheory.Coding.AmalgamatedCovering`)
- `Multiset.mul_esymm_eq_sum` (`TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities`)
- `MvPolynomial` (`Mathlib.Algebra.MvPolynomial.Basic`)

---

## Module Architecture & Source Correspondence

| Module | Source Scope (`ALD-Olgica.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_1506_00740/Basic.lean) | Section 2: indicators, Eqs. (1)–(4), supports/subsequences | `ind2`, `indN`, `ind4`, `aldCoord`, `aldDist`, `aldDist_triangle`, `aldDist_eq_class_counts`, `zMap`, `aldDist_eq_leeDist_sub`, `lam_mul_leeDist_le_two_mul_aldDist`, `lam_mul_hammingDist_le_two_mul_aldDist`, `aldBall`, `aldSphere`, `IsALDCode`, `aldMaxSize`, `suppPair`, `restrictPair`, `subseqPair`, `hammingDist_subseqPair_eq_class1Count` |
| [`BallVolumes.lean`](Papers/arxiv_1506_00740/BallVolumes.lean) | Section 2: Example 1, Lemmas 1–2, Corollaries 3–4, symmetries, $S_\lambda$, $V_\lambda$ | `aldSymmApply`, `exists_aldSymmApply_eq_of_hammingDist_eq`, `aldSphereCount`, `aldBallCount`, `card_aldSphere_eq_aldSphereCount`, `card_aldBall_eq_aldBallCount`, `card_aldBall_mono`, `example_intro_ball_one`, `example_intro_ball_zero` |
| [`HypergraphLP.lean`](Papers/arxiv_1506_00740/HypergraphLP.lean) | Section 3 (part 1): Eqs. (5)–(7), Lemma 5, Theorems 6–7, Propositions 8–9 | `aldHypergraph`, `lem_kk_eq_counterexample`, `aldMaxSize_le_matchingNum`, `aldMaxSize_le_fracVertexCoverNum`, `IsConfusionAut`, `aldOrbitMatrix`, `th_kkbound_eq`, `aldSymmGroup`, `eq_constraint_eq`, `eq_constraint_bound`, `th_naivew`, `prop_optimal1_tauStar`, `prop_optimal1`, `prop_simple` |
| [`HypergraphWeights.lean`](Papers/arxiv_1506_00740/HypergraphWeights.lean) | Section 3 (part 2): $K(n, r, i, j)$, Lemma 10 (Kaykobad), Theorem 11 | `kaykobadCount`, `card_aldBall_filter_hammingDist_eq_kaykobadCount`, `aldOrbitMatrix_transpose_eq_kaykobadCount`, `lemma_positive_kaykobad`, `hatALiteral`, `th_weights1_literal_negative_weight`, `th_weights1_literal_bound_counterexample`, `hatA`, `th_weights1_repaired` |
| [`DelsarteBounds.lean`](Papers/arxiv_1506_00740/DelsarteBounds.lean) | Section 4: $\phi^{(10)}$ (Figure 5), complete distance enumerator, Claim 1(i)–(iv), Lemma 12 & Eq. (8), Theorem 13, LP | `phi10Sym`, `phi10`, `profile`, `profileSupport`, `completeDistWeight`, `completeDistEnum`, `claim_i`, `claim_ii`, `claim_iii`, `claim_iv_unguarded_counterexample`, `claim_iv_repaired`, `chi10`, `delsarteSwitchPoly`, `lemma_delswitch`, `delsarteTransform`, `th_delsarte`, `delsarte_lp_bound` |
| [`LinearConstructions.lean`](Papers/arxiv_1506_00740/LinearConstructions.lean) | Section 5: $\mathcal{C}_l(2^v - 2)$, Lemma 14, Eq. (9), Corollary 15, $\mathcal{C}_L(n)$, Lemma 16 & Eq. (10), shortened BCH $d=5$, sphere-packing comparisons | `colsH01`, `codeCl`, `codeClCoset`, `lem_construct1`, `cor_construct1lc`, `aldMaxSize_d3_sandwich_prop_optimal1`, `codeCL`, `lem_d3linear`, `bch_v2_length_lt_five`, `exists_codeCL_bch_d5`, `binary_d9_sphere_packing_intermediate_counterexample`, `binary_d9_sphere_packing_le_codeCL`, `binary_d9_card_le_codeCL`, `aldMaxSize_d5_sandwich_prop_simple`, `quaternary_sphere_packing_counterexample_v5`, `quaternary_sphere_packing_repaired_v6` |
| [`NonlinearParity.lean`](Papers/arxiv_1506_00740/NonlinearParity.lean) | Section 6 (part 1): $\mathcal{C}_p(n)$, Proposition 17, $\mathcal{C}(2^v - 2)$, Lemmas 18–19 & Eq. (11) | `codeCp`, `prop_d2`, `isP1`, `isP2`, `codeC1`, `codeC2`, `codeC`, `lem_codeC_dist3`, `CH_std`, `polyB_ge_add_two`, `lem_codeC_card_v5` |
| [`NonlinearBCH.lean`](Papers/arxiv_1506_00740/NonlinearBCH.lean) | Section 6 (part 2): $\phi^{(4)}$, $\mathcal{C}_N(n, u, \mathbf{z})$ (Eq. (12)), Lemma 20, Eq. (13), lines 1385–1387 comparisons, $\mathcal{C}_\lambda(n, d)$ (Eq. (14)) & Lemma 21 | `phi4Sym`, `phi4`, `codeCN`, `lem_constr`, `eq_codesize20`, `hammingBallVolume_four_lt_odd_mul_pow`, `quaternary_eq_codesize20_comparison_disproof`, `eq_codesize20_lt_quaternary_sphere_packing`, `sandwich_1386_counterexample`, `sandwich_1386_repaired`, `sandwich_1386_repaired_lam`, `aldDistReal`, `sumVec`, `manhattanDist_sumVec_eq`, `codeCLam`, `lem_codeCLam_dist` |

---

## Proof & Scope Notes

- **Corollary 4 monotonicity proof** (`BallVolumes.lean`): The paper's short proof compares
  summands term-by-term via the ratio
  $\frac{\binom{w}{m}\binom{n-w}{k}\binom{n-k-m}{\ell} 2^\ell}{\binom{w-1}{m}\binom{n-w-1}{k}\binom{n-k-m}{\ell} 2^\ell} = \frac{w(n-w)}{(w-m)(n-w-k)} \geq 1$
  to conclude $\mathcal{V}_\lambda(n, w, r) / \mathcal{V}_\lambda(n, w - 1, r) \geq 1$ (where the
  denominator writes $\binom{n-w-1}{k}$ in place of $\binom{n-w+1}{k}$ and can vanish when
  $w = m$ or $n - w = k$). `card_aldBall_mono` establishes
  $\mathcal{V}_\lambda(n, w - 1, r) \leq \mathcal{V}_\lambda(n, w, r)$ unconditionally for all
  $1 \leq w \leq n$ and $r, \lambda$ via an explicit single-coordinate `(0, 1)`-swap injection.
- **Negative-weight convention in Theorem 7** (`HypergraphLP.lean`): Setting
  $\mathcal{V}_\lambda(n, w, r) = \mathcal{V}_\lambda(n, 0, r)$ for $w < 0$ aligns directly with
  truncated natural-number subtraction `i - (r / (1 + lam))` in `aldBallCount`, and
  `aldBallCount_pos` guarantees every denominator is strictly positive.
- **Shortened BCH $d = 5$ & binary sphere-packing at $v = 2, 3$** (`LinearConstructions.lean`): At
  $v = 2$, primitive BCH length $2^2 - 1 = 3 < 5$ precludes nontrivial $d_H \geq 5$ codes
  (`bch_v2_length_lt_five`), while `codeCL` on `{0}` (`H = 1`) achieves $1 \geq 1/4$
  (`exists_codeCL_bch_d5`). While the cardinal comparison $|\mathcal{C}| \leq |\mathcal{C}_L(n)|$
  holds across all $v \geq 2$ (`binary_d9_card_le_codeCL`, since $2n \leq 6 < 9$ forces
  $|\mathcal{C}| \leq 1$ for $v = 2, 3$), comparing the two displayed right-hand sides directly via
  $2^{2n} / V_2(2n, 4) \leq 4^n / (2n + 2)^2$ fails at $v = 2, 3$
  (`binary_d9_sphere_packing_intermediate_counterexample`) and holds for $v \geq 4$
  (`binary_d9_sphere_packing_le_codeCL`).
- **Component codes $\mathcal{C}_H(i)$ in Lemma 19 & Eq. (11)** (`NonlinearParity.lean`): The
  proof sketch at lines 1316–1317 mentions $|\mathcal{C}^{(i)}_b| \geq 2^i / (i + 1)$ (printed with
  $\binom{n}{i}$ in the numerator) for $i \in \{1, 3, 5, 7\}$ (though $A_2(5, 3) = 4 < 32 / 6$),
  whereas only $|\mathcal{C}^{(i)}_b| \geq 2^i / 8$ is needed for Eq. (11) and `lem_codeC_card_v5`.
  Using $\{0\}$ at length $1$, Hamming code $H_2$ at length $3$, two-bit shortened $H_3$ at
  length $5$, and $H_3$ at length $7$ gives sizes $1, 2, 4, 16 \geq 2^i / 8$ and proves Lemma 19
  (`lem_codeC_card_v5`) unconditionally for all $v \geq 5$.
- **Unconditional Newton-identities proof of Lemma 20** (`NonlinearBCH.lean`): Rather than
  invoking an external textbook oracle for BCH/alternant decoding, `lem_constr` is proved directly
  from Newton's identities (`Multiset.mul_esymm_eq_sum`) and polynomial unique factorization in
  $\mathbb{F}_{q^\ell}[X]$.
- **General real $\lambda > 0$ in $\mathcal{C}_\lambda(n, d)$ (Eq. (14) & Lemma 21)**
  (`NonlinearBCH.lean`): Lines 1434–1459 allow arbitrary real $\lambda > 0$ (including
  $0 < \lambda < 1$), so `lem_codeCLam_dist` is stated for `aldDistReal` over real `lam > 0` and
  specialized to integer `lam ≥ 1` in `isALDCode_of_subset_codeCLam`.

## Formalization Notes

Seven compiled mathematical discrepancies were identified against `ALD-Olgica.tex`
(`arXiv:1506.00740v5`) and are documented below. Six items (Entries 1–5 and 7) are locally
repairable, with both an explicit counterexample to the literal text and a sharp repaired theorem
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Entry 6 (the
unnumbered Section 6 quaternary $d \geq 9$ comparison at `ALD-Olgica.tex:1385`) is a universal
refutation with no repair, since the claimed inequality reverses for every $r \geq 1$ and
$n \geq 0$.

---

### 1. Matching number equality in Lemma 5

- **Location**: `ALD-Olgica.tex`, lines 637–639 (Lemma 5).
- **Literal statement**:
  $$A_\lambda(n, 2r + 1) = \nu(\mathcal{H}_{(r, \lambda), n}) \leq \tau^*(\mathcal{H}_{(r, \lambda), n}).$$
- **Discrepancy**: The equality $A_\lambda(n, 2r + 1) = \nu(\mathcal{H}_{(r, \lambda), n})$ fails
  when disjoint radius-$r$ balls can cover centers at distance strictly less than $2r + 1$ (since
  ball intersections only force $d_\lambda(\mathbf{x}, \mathbf{y}) \leq 2r$, not every pair of
  disjoint radius-$r$ balls has centers at distance $\geq 2r + 1$). Specifically, for
  $n = 1, r = 1, \lambda = 1$, the hypergraph $\mathcal{H}_{(1,1),1}$ has three pairwise
  disjoint edges $\mathcal{B}_{(1,1)}(0;0) = \{(0;0)\}$, $\mathcal{B}_{(1,1)}(1;1) = \{(1;1)\}$,
  and $\mathcal{B}_{(1,1)}(0;1) = \{(0;1), (1;0)\}$, so $\nu(\mathcal{H}_{(1,1),1}) = 3$,
  whereas $d_1((0;0), (0;1)) = 2 < 3$, giving $A_1(1, 3) = 2 < 3$.
- **Lean disproof**:
  - `Papers.arxiv_1506_00740.lem_kk_eq_counterexample` (with
    `Papers.arxiv_1506_00740.aldMaxSize_one_one_three` and
    `Papers.arxiv_1506_00740.matchingNum_aldHypergraph_one_one_one` in
    `Papers/arxiv_1506_00740/HypergraphLP.lean`).
- **Sharp repair**: Replace equality with
  $A_\lambda(n, 2r + 1) \leq \nu(\mathcal{H}_{(r, \lambda), n}) \leq \tau^*(\mathcal{H}_{(r, \lambda), n})$,
  which holds for all $n, r, \lambda$ and suffices for all hypergraph upper bounds in the paper:
  - `Papers.arxiv_1506_00740.aldMaxSize_le_matchingNum` and
    `Papers.arxiv_1506_00740.aldMaxSize_le_fracVertexCoverNum` in
    `Papers/arxiv_1506_00740/HypergraphLP.lean`.

---

### 2. Row vs. column diagonal denominator in $\hat{\mathbf{A}}(n, r)$ and Theorem 11

- **Location**: `ALD-Olgica.tex`, lines 861–863, 871–874 (Theorem 11), and 881.
- **Literal statement**: Off-diagonal entries of $\hat{\mathbf{A}}(n, r)$ are defined on line 862 as
  $$\hat{a}_{i,j} = \min\!\left(K(n, r, i - 1, j - 1), \frac{1}{r}\bigl(K(n, r, i - 1, i - 1) - 1\bigr)\right),$$
  and Theorem 11 states that for all positive integers $n, r$, the vector
  $\mathbf{w} = (w_0, \ldots, w_n) = \hat{\mathbf{A}}(n, r)^{-1} \mathbf{1}$ satisfies
  $A_1(n, 2r + 1) \leq 2^n \sum_{\ell=0}^n \binom{n}{\ell} w_\ell$ (written $w_i$ in line 872 as a
  minor subscript typo).
- **Discrepancy**: In Kaykobad's condition (Lemma 10) used on line 881, each off-diagonal entry
  $\hat{a}_{i,j}$ is divided by the *column* diagonal entry
  $\hat{a}_{j,j} = K(n, r, j - 1, j - 1)$, rather than the *row* diagonal entry
  $K(n, r, i - 1, i - 1)$ written on lines 862 and 881. Under the literal row-capped definition
  `hatALiteral`:
  1. For $n = 3, r = 4$, the weight vector $\mathbf{w} = \hat{\mathbf{A}}(3, 4)^{-1}\mathbf{1}$
     is not nonnegative ($w_2 = -212 / 16219 < 0$).
  2. For $n = 5, r = 8$, the resulting expression $2^5 \sum_{\ell=0}^5 \binom{5}{\ell} w_\ell =
     29594948194304 / 22516807874229 \approx 1.3143 < 2 \leq A_1(5, 17)$, falsifying the claimed
     upper bound.
- **Lean disproofs**:
  - `Papers.arxiv_1506_00740.th_weights1_literal_negative_weight` and
    `Papers.arxiv_1506_00740.th_weights1_literal_bound_counterexample` in
    `Papers/arxiv_1506_00740/HypergraphWeights.lean`.
- **Sharp repair**: Cap off-diagonal entry $(i, j)$ ($j \neq i$) by
  $\frac{1}{r}\bigl(K(n, r, j - 1, j - 1) - 1\bigr)$ (`hatA` in `HypergraphWeights.lean`). Then
  $\hat{a}_{i,j} / \hat{a}_{j,j} < 1 / r$ on the at most $2\lfloor r / 2 \rfloor \leq r$ nonzero
  off-diagonal columns in row $i$, so Lemma 10 applies unconditionally for all $n \geq 0$ and
  $r \geq 1$:
  - `Papers.arxiv_1506_00740.th_weights1_repaired` in
    `Papers/arxiv_1506_00740/HypergraphWeights.lean`.

---

### 3. Missing off-diagonal guard $m_0 < n$ in Section 4 Claim 1(iv)

- **Location**: `ALD-Olgica.tex`, lines 993–995 (Claim 1(iv)) and line 1052 (Delsarte LP
  formulation).
- **Literal statement**:
  $$w[m_0, \ldots, m_9] = 0 \quad \text{if } (1+\lambda)(m_1 + m_4 + m_6 + m_9) + \lambda(m_2 + m_8) + 2(1+\lambda)m_5 < d.$$
- **Discrepancy**: For any nonempty code $\mathcal{C}$ of length $n$ and $d \geq 1$, the all-zero
  difference profile $(m_0, m_1, \ldots, m_9) = (n, 0, \ldots, 0)$ satisfies the distance linear
  form $0 < d$, yet $w[n, 0, \ldots, 0] = 1 \neq 0$ by Claim 1(ii). For example, the nontrivial
  $(4, 1)$-code $\mathcal{C} = \{((0); (0)), ((1); (1))\}$ of length $n = 1$ violates literal
  Claim 1(iv) at $(1, 0, \ldots, 0)$.
- **Lean disproof**:
  - `Papers.arxiv_1506_00740.claim_iv_unguarded_counterexample` in
    `Papers/arxiv_1506_00740/DelsarteBounds.lean`.
- **Sharp repair**: Restrict Claim 1(iv) and the corresponding LP constraint to off-diagonal
  profiles $m \neq (n, 0, \ldots, 0)$ (equivalently $m_0 < n$ on `profileSupport n`):
  - `Papers.arxiv_1506_00740.claim_iv_repaired_ne` and
    `Papers.arxiv_1506_00740.claim_iv_repaired` (and `IsDelsarteLPFeasible`) in
    `Papers/arxiv_1506_00740/DelsarteBounds.lean`.

---

### 4. Threshold $v \geq 5$ in Section 5 quaternary sphere-packing comparison

- **Location**: `ALD-Olgica.tex`, lines 1207–1208 (Section 5).
- **Literal statement**: For $2n = 2^v - 2$ and quaternary codes of length $n$ with minimum
  Hamming distance $5$,
  $$|\mathcal{C}| \leq \frac{4^n}{\sum_{j=0}^2 \binom{n}{j} 3^j} < \frac{4^n}{(2n+2)^2} \leq |\mathcal{C}_L(n)| \quad \text{whenever } v \geq 5.$$
- **Discrepancy**: When $v = 5$, $n = 2^4 - 1 = 15$, so
  $\sum_{j=0}^2 \binom{15}{j} 3^j = 1 + 45 + 945 = 991 < 1024 = (2 \cdot 15 + 2)^2$. Thus the
  strict middle inequality reverses at $v = 5$: $4^{15} / 1024 < 4^{15} / 991$.
- **Lean disproof**:
  - `Papers.arxiv_1506_00740.quaternary_sphere_packing_counterexample_v5` in
    `Papers/arxiv_1506_00740/LinearConstructions.lean`.
- **Sharp repair**: The strict comparison holds for all $v \geq 6$ ($n = 2^{v-1} - 1 \geq 31$,
  where $\sum_{j=0}^2 \binom{n}{j} 3^j = (9n^2 - 3n + 2)/2 > 4n^2 + 8n + 4 = (2n + 2)^2$),
  witnessing both `codeCL H` and `aldMaxSize 1 n 5`:
  - `Papers.arxiv_1506_00740.quaternary_sphere_packing_repaired_v6` in
    `Papers/arxiv_1506_00740/LinearConstructions.lean`.

---

### 5. Shortened binary BCH $d = 5$ and $d_H \geq 9$ comparison at $v = 2, 3$

- **Location**: `ALD-Olgica.tex`, lines 1193–1198 (Section 5).
- **Literal statements**: For any binary code $\mathcal{C}$ of length $2n$ with minimum Hamming
  distance at least $9$, line 1194 states the sphere-packing bound
  $$|\mathcal{C}| \leq \frac{2^{2n}}{\sum_{j=0}^4 \binom{2n}{j}}.$$
  Separately, for $2n = 2^v - 2$ with $v \geq 2$ a positive integer, lines 1195–1197 state
  $$|\mathcal{C}_L(n)| \geq \frac{4^n}{(2n+2)^2},$$
  provided that one-bit shortened primitive binary BCH codes of minimum Hamming distance $5$ are
  used as defining codes $H_d$, and line 1198 concludes $|\mathcal{C}| \leq |\mathcal{C}_L(n)|$.
- **Discrepancy**:
  1. At $v = 2$, a primitive binary BCH code has length $2^2 - 1 = 3 < 5$, so no nontrivial
     binary code of length $3$ can have minimum Hamming distance $5$ (`bch_v2_length_lt_five`),
     and any binary parity-check code of length $2n = 2$ with kernel weight $\geq 5$ collapses
     to $\{0\}$ of cardinality $1$ (still satisfying $1 \geq 1/4 = 4^1 / (2 \cdot 1 + 2)^2$
     vacuously).
  2. While the paper's cardinal conclusion $|\mathcal{C}| \leq |\mathcal{C}_L(n)|$ holds for all
     $v \geq 2$ (because $2n \leq 6 < 9$ forces $|\mathcal{C}| \leq 1 \leq |\mathcal{C}_L(n)|$ at
     $v = 2, 3$), comparing the two displayed right-hand sides directly via
     $2^{2n} / V_2(2n, 4) \leq 4^n / (2n + 2)^2$ reverses at both $v = 2$ ($n = 1$,
     $V_2(2, 4) = 4 < 16$, $4/4 = 1 > 1/4$) and $v = 3$ ($n = 3$, $V_2(6, 4) = 57 < 64$,
     $64/57 > 1$), holding only for $v \geq 4$.
- **Lean disproofs**:
  - `Papers.arxiv_1506_00740.bch_v2_length_lt_five` and
    `Papers.arxiv_1506_00740.binary_d9_sphere_packing_intermediate_counterexample` in
    `Papers/arxiv_1506_00740/LinearConstructions.lean`.
- **Sharp repairs**:
  - `Papers.arxiv_1506_00740.exists_codeCL_bch_d5` ($v \geq 2$, using $\{0\}$ via `H = 1` at
    $v = 2$ and one-bit shortened primitive binary BCH codes for $v \geq 3$),
    `Papers.arxiv_1506_00740.binary_d9_card_le_codeCL` ($v \geq 2$), and
    `Papers.arxiv_1506_00740.binary_d9_sphere_packing_le_codeCL` (direct real comparison for
    $v \geq 4$) in `Papers/arxiv_1506_00740/LinearConstructions.lean`.

---

### 6. Reversed Section 6 $\mathbb{F}_4$ $d \geq 9$ comparison (no repair)

- **Location**: `ALD-Olgica.tex`, line 1385 (Section 6).
- **Literal statement**: Describing $4^n / \sum_{j=0}^r 3^j \binom{n}{j}$ as the largest cardinality
  of a quaternary code of Hamming distance $d = 2r + 1$, the text states that for $d \geq 9$ and
  $n$ large enough, the lower bound $4^n / (d(n+1)^r)$ from Eq. (13) is strictly larger than
  $4^n / \sum_{j=0}^r 3^j \binom{n}{j}$.
- **Discrepancy**: First, $4^n / V_4(n, r)$ is the sphere-packing *upper bound* (not in general
  the exact maximum code size). Second, since $2 \cdot 3^j \leq 9 \cdot j!$ for all $j \geq 0$
  and $j! \binom{n}{j} \leq n^j$, for every $r \geq 1$ (including all odd $d = 2r + 1 \geq 9$) and
  every $n \geq 0$ we have
  $$V_4(n, r) = \sum_{j=0}^r \binom{n}{j} 3^j < (2r + 1)(n + 1)^r,$$
  so the inequality reverses for **every** $n \geq 0$:
  $$\frac{4^n}{(2r + 1)(n + 1)^r} < \frac{4^n}{\sum_{j=0}^r 3^j \binom{n}{j}}.$$
  Because the reverse strict inequality holds for all $r \geq 1$ and $n \geq 0$, this comparison
  remark has no parameter-threshold repair (no downstream theorem in the paper depends on it).
- **Lean disproofs**:
  - `Papers.arxiv_1506_00740.hammingBallVolume_four_lt_odd_mul_pow`,
    `Papers.arxiv_1506_00740.quaternary_eq_codesize20_comparison_disproof`, and
    `Papers.arxiv_1506_00740.eq_codesize20_lt_quaternary_sphere_packing` in
    `Papers/arxiv_1506_00740/NonlinearBCH.lean`.

---

### 7. Missing $\lambda = 1$ and $n = q^\ell - 1$ hypotheses in Section 6 sandwich

- **Location**: `ALD-Olgica.tex`, lines 1386–1387 (Section 6).
- **Literal statement**:
  $$\frac{4^n}{d(n+1)^r} \leq A_\lambda(n, 2r + 1) \leq 2^n \sum_{\ell=0}^n \frac{\binom{n}{\ell}}{\sum_{j=0}^r \binom{\ell}{j}} \quad (d = 2r + 1).$$
- **Discrepancy**: The upper bound invokes Proposition 9, whose denominator sums
  $\binom{\ell}{j}$ up to $\lfloor r / \lambda \rfloor$, which equals $r$ only when $\lambda = 1$;
  the lower bound invokes Eq. (13), which assumes $\lambda = 1$ (lifting to integer
  $\lambda \geq 1$ by monotonicity in $\lambda$) and $n = q^\ell - 1$ for an odd prime
  $q \geq d + 1$ and $\ell \geq 1$. Without $\lambda = 1$, at $\lambda = 2, n = 2, r = 1$ ($d = 3$),
  the code `codeCp 2` satisfies `IsALDCode 2 3 (codeCp 2)` with cardinality $10$, strictly
  exceeding the literal RHS $2^2 (1 + 2/2 + 1/3) = 28 / 3$.
- **Lean disproof**:
  - `Papers.arxiv_1506_00740.sandwich_1386_counterexample` in
    `Papers/arxiv_1506_00740/NonlinearBCH.lean`.
- **Sharp repairs**: Restrict to $\lambda = 1$ and $n = q^\ell - 1$ ($q \geq 2r + 2$ odd prime,
  $\ell \geq 1$), or for general integer $\lambda \geq 1$ use the $\lfloor r / \lambda \rfloor$
  cutoff from Proposition 9:
  - `Papers.arxiv_1506_00740.sandwich_1386_repaired` ($\lambda = 1$) and
    `Papers.arxiv_1506_00740.sandwich_1386_repaired_lam` ($\lambda \geq 1$) in
    `Papers/arxiv_1506_00740/NonlinearBCH.lean`.
