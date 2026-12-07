# Formalization of *Quantum Walks with Gremlin* (`arXiv:1511.06278`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marko A. Rodriguez and Jennifer H. Watkins,
*Quantum Walks with Gremlin* (`arXiv:1511.06278`, GraphDay '16), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Walks with Gremlin*
- **Author(s)**: Marko A. Rodriguez, Jennifer H. Watkins
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1511.06278 (`arXiv:1511.06278v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical definitions, operational semantics, unitary evolution
theorems, exact analytical probability tables, boundary-reflecting 1D and 2D lattice walks, and
stateless frequentist-spin traversal equivalences presented in `main.tex`
(`arXiv:1511.06278`). Numerical simulation plots (Figures 1–6 beyond the exact tabulated analytical
values) are empirical illustrations outside the formal theorem scope.

All declarations live in `namespace Papers.arxiv_1511_06278`, reusing canonical upstream carriers
and theorems from `Mathlib` (`Matrix.unitaryGroup`, `Matrix.kronecker`, `Equiv.Perm.permMatrix`,
`PMF`, `symmDiff`), `CslibFrontier` (`Cslib.Quantum.ket`, `Cslib.Quantum.measure`,
`Cslib.Quantum.measureProb`, `Cslib.Quantum.Gate.hadamardMatrix`,
`Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`,
`Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`), and `PaperLib`
(`Matrix.groverMatrix` from `PaperLib.LinearAlgebra.Matrix.Permutative.Grover`).

## Module Map

| Module | Source section (`main.tex`) | Main formalized results |
| :--- | :--- | :--- |
| `Papers.arxiv_1511_06278.Machine` | §2.1–§2.4 (`L38–236`) | `PropertyGraph`, `Traverser`, `mergeAt`, global/distributed wavefunction equivalence, `vertexProb`, `vertexMeasure`, unitary group/Kronecker/permutation/heterogeneous-coin closure (`vertexCoinMatrix_mem_unitaryGroup`), probability conservation (`sum_vertexProb_unitary_mulVec`), reversibility (`unitary_reversible_pow`), and Formalization Note 1 (`footnoteAdjoint_ne_conjTranspose`, `footnoteAdjoint_mul_self_ne_one`). |
| `Papers.arxiv_1511_06278.CoinsAndShift` | §2.4, §3.2–§3.5 (`L212–236, 419–655`) | Unitary coins `hadamardCoin` (bridged to `Cslib.Quantum.Gate.hadamardMatrix`), `balancedCoin`, `reflectCoin`, and `groverCoin` (`Matrix.groverMatrix 4 ℂ`); reflecting `AxisGraph` shift bijection (`shiftEquiv`, `shiftMatrix_mem_unitaryGroup`), exact equivalence of distributed Gremlin steps with $U = S \cdot (\bigoplus_v C_v)$ (`gremlinStep_eq_stepMatrix_mulVec`, `gremlinStep_iterate_eq_pow`), probability conservation, and exact $n$-step reversibility (`gremlinStepInv_iterate_gremlinStep_iterate`). |
| `Papers.arxiv_1511_06278.LineWalks` | §3.1–§3.3 (`L241–514`) | Classical Gremlin bulking walk closed-form binomial law (`classicalWalk_eq_choose`), total bulk $2^t$ (`sum_classicalWalk`), Tables 1–2 (`table1_classical_frequency`, `table2_classical_prob`), exact 50-step counts (`classicalWalk_fifty_counts`); unbounded 1D Hadamard walk Table 3 (`table3_hadamard_prob`), left-bias asymmetry (`hadamard_leftSpin_asymmetric`), 50-step reversibility (`hadamard_fifty_step_reversible`), probability conservation (`sum_lineWalkProb_eq_one`); and Formalization Note 2 on Section 3.3 (`lineWalkProb_balancedCoin_leftSpin_eq_hadamard`, `not_symmetric_balancedCoin_leftSpin`, `lineWalkProb_equalModulus_leftSpin_step3`, `lineWalkProb_balancedCoin_symSpin_neg`, `table4_balanced_repaired`). |
| `Papers.arxiv_1511_06278.BoundedAndLatticeWalks` | §3.4–§3.5 (`L515–655`) | Finite reflecting line `boundedLineAxisGraph` (endpoint reflection, heterogeneous unitary coins, 100-vertex 100-iteration Hadamard conservation & reversibility `boundedLine_hundred_hadamard_conservation`); 2D lattice `latticeAxisGraph` with arbitrary symmetric barriers and `doubleSlitGraph` (20×20 double-slit Grover walk unitarity, probability conservation, 26-step reversibility `doubleSlit_grover_unitary_prob_reversible`, and barrier-reflection vs. slit-transmission witness `doubleSlit_barrier_and_slit_witness`). |
| `Papers.arxiv_1511_06278.FrequentistSpin` | §4.1–§4.2 (`L656–856`) | Frequentist `spinMerge`, `spinShift`, `spinSplit`, `spinNorm`, `multiBranchSpin_apply`, `spinIntersect_multiBranchSpin_iff`, `spinSymDiffSum_iff_spinSymDiffCount_of_ne_zero`, `spinSymDiff_two_eq_symmDiff`, Formalization Note 3 (`spinSymDiffSum_zero_not_count`, `toyGraph_threeBranch_symDiff_vs_iterated`), exact verification of the 4-vertex/8-edge Figure 7 graph (`toyGraph_twoBranch_output`, `toyGraph_twoBranch_intersect_and_norm`, `toyGraph_twoBranch_symDiff`, `toyGraph_threeBranch_output`), and exact equivalence of stateless spin traversals with global side-effect `aggregate`/`where` (`statelessDiffFilter_eq_globalDiffSet`, `friendsOfFriends_stateless_eq_global`). |

## Formalization Notes

Three statement-level discrepancies and convention clarifications in compiled `arXiv:1511.06278`
(`main.tex`) were identified and verified with compiling witnesses
under standard Lean axioms:

1. **Conjugate-transpose footnote (`main.tex:199-207`, Section 2.4)**: The displayed 2×2 adjoint
   example transposes and conjugates the off-diagonal entries while leaving the diagonal entries
   unconjugated ($a + bi$ and $g - hi$ rather than $a - bi$ and $g + hi$). The theorems
   `Papers.arxiv_1511_06278.footnoteAdjoint_ne_conjTranspose` and
   `Papers.arxiv_1511_06278.footnoteAdjoint_mul_self_ne_one` verify that this literal formula
   disagrees with `Matrix.conjTranspose` on the unitary scalar matrix $i I_2$ and fails
   $A^\dagger A = I_2$. All unitary results in the formalization use the standard conjugate
   transpose `Matrix.conjTranspose`.

2. **Balanced $Y$-coin walk initial spin (`main.tex:481, 491, 511`, Section 3.3 & Table 4)**:
   Section 3.3 initializes the balanced $Y$-coin traversal with the pure basis spin `[1, 0]ᵀ`
   (`withSack([one,zero],merge)` at `main.tex:481`, repeated in the caption of Table 4 at
   `main.tex:511`) and states that the resulting left and right probability distributions centered at
   vertex 50 are identical (`main.tex:491`), tabulating `3/8, 3/8` at $n = 4$ and `6/16, 6/16` at
   $n = 5$ in Table 4 (`main.tex:506-507`). Using the diagonal unitary phase gauge
   `gaugeTransform`, `Papers.arxiv_1511_06278.lineWalkProb_balancedCoin_leftSpin_eq_hadamard`
   proves that starting from `[1, 0]ᵀ`, the $Y$-coin walk produces the *exact same* vertex
   probability distribution as the unbalanced Hadamard walk at every step $t \in \mathbb{N}$ and
   every vertex $x \in \mathbb{Z}$. In particular,
   `Papers.arxiv_1511_06278.not_symmetric_balancedCoin_leftSpin` proves that at step 3 ($n = 4$),
   the probabilities are `5/8` at offset `-1` and `1/8` at offset `+1` rather than `3/8` and `3/8`.
   More generally, `Papers.arxiv_1511_06278.lineWalkProb_equalModulus_leftSpin_step3` proves that
   *no* $2\times 2$ unitary coin with equal-modulus entries ($|C_{ij}| = 1/\sqrt{2}$) yields a
   symmetric distribution at step 3 from `[1, 0]ᵀ`.
   - **Sharp repair**: Initializing the $Y$-coin walk with the balanced unit spin
     `symSpin = (1/√2)[1, 1]ᵀ` (equivalently, the Hadamard walk with
     `hadamardSymSpin = (1/√2)[1, i]ᵀ`, proved distribution-identical in
     `lineWalkProb_balancedCoin_symSpin_eq_hadamardSymSpin`) yields exact left-right reflection
     symmetry for all steps $t \in \mathbb{N}$ and offsets $x \in \mathbb{Z}$
     (`Papers.arxiv_1511_06278.lineWalkProb_balancedCoin_symSpin_neg`) and reproduces every exact
     fraction in Table 4 (`Papers.arxiv_1511_06278.table4_balanced_repaired`).

3. **Symbolic `symDiff` zero-vector boundary and multi-branch arity (`main.tex:729-735, 760, 820`,
   Section 4.1)**: The displayed predicate $\exists i,\, \varsigma(t)_i = \sum_j \varsigma(t)_j$
   (`main.tex:732`) agrees with the Gremlin filter `count(> 0) = 1` (`main.tex:760`) on every
   active (nonzero) merged traverser spin (`spinSymDiffSum_iff_spinSymDiffCount_of_ne_zero`), while
   on the zero vector `0` (for $k > 0$) the sum equation holds vacuously whereas the positive-count
   filter rejects `0` (`spinSymDiffSum_zero_not_count`). For $k = 2$ branches, both characterize
   the exact set-theoretic symmetric difference `symmDiff R₀ R₁` (`spinSymDiff_two_eq_symmDiff`);
   for $k \ge 3$ branches, `spinSymDiffCount` characterizes 1-of-$k$ exclusive branch membership
   rather than iterated parity symmetric difference (`toyGraph_threeBranch_symDiff_vs_iterated`).

4. **Step indexing and boundary conventions (`main.tex:243, 270-298, 380-391, 500-512`)**:
   In Tables 1–4, rows labeled $n = 1, 2, 3, 4, 5$ correspond to $t = 0, 1, 2, 3, 4$ transition
   steps (starting from the initial basis state at $t = 0$), whereas row $50$ and the 50-step
   counts in `main.tex:270` ($\binom{50}{25} = 126{,}410{,}606{,}437{,}752$ and
   $2^{50} = 1{,}125{,}899{,}906{,}842{,}624$) correspond to $t = 50$ steps (`times(50)`). On a
   finite line graph, executing $t = 50$ steps without touching either boundary requires offsets
   $[-50, 50]$ (101 vertices), so the unbounded walks in Section 3.1–3.3 are formalized directly on
   $\mathbb{Z}$, while Section 3.4 formalizes reflecting boundaries on `Fin N` for arbitrary $N$
   including $N = 100$.
