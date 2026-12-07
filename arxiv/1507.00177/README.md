# An exponential lower bound for homogeneous depth-5 circuits over finite fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mrinal Kumar and Ramprasad Saptharishi, *"An exponential lower
bound for homogeneous depth-5 circuits over finite fields"* (`arXiv:1507.00177v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`.

## Source & Attribution

- **Title**: *An exponential lower bound for homogeneous depth-5 circuits over finite fields*
- **Author(s)**: Mrinal Kumar, Ramprasad Saptharishi
- **Copyright**: Copyright © 2015 Mrinal Kumar, Ramprasad Saptharishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.00177 (`arXiv:1507.00177v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_1507_00177` and build directly on upstream
arithmetic circuit and complexity-class carriers from `Mathlib`, `Cslib`
(`Cslib.Circuits.Arithmetic`, `Cslib.Circuits.DepthFive.Circuit`), and `CslibFrontier`
(`CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin`,
`CslibFrontier.Computability.Complexity.Algebraic.VP`):

- **Explicit `VNP` family (`NisanWigdersonVNP.lean`)**: `nwFamily K` is a homogeneous polynomial
  family in `VNP` over every commutative ring `K` (`nwFamily_mem_VNP`, `isHomogeneous_nwPolyFin`,
  `isPFamily_nwFamily`), parameterized independently of the ground field `K`.
- **Main lower bound in the Goldilocks regime (`MainTheorem.lean`, Theorem 6.1)**:
  `depthFive_size_gt_of_goldilocks` proves that every depth-5 circuit over a finite field `K` of
  size `q` with formal degree `≤ 2d` computing `nwPoly K ι p.e` has size strictly greater than
  `2 ^ (√d / 100)` (for `d ≥ D₀(q)`).
- **Universal finite-field lower bound (`UniversalMainTheorem.lean`, Theorem 1.1 / Theorem 6.4)**:
  `nwFamily_depthFive_size_gt` and `nwFamily_homogeneous_depthFive_size_gt` (directly stated for
  `Cslib.Circuits.DepthFive.Circuit`) prove that over every fixed finite field `K`, every
  homogeneous depth-5 circuit computing `(nwFamily K).poly d` has size `> 2 ^ (√d / 200)` for all
  sufficiently large `d`.
- **Non-homogeneous bounded-upper-fan-in lower bound (`UniversalMainTheorem.lean`, Theorem 1.2 /
  Theorem 6.5)**: `nwFamily_depthFive_nonhom_size_gt` proves the same `2 ^ (√d / 200)` size lower
  bound for non-homogeneous depth-5 circuits whose upper product fan-in is `≤ C * √d`.
- **Characteristic-independent depth-6 reduction (`HomDag.lean`, `DepthSixReduction.lean`,
  Lemma 7.1)**: `depth_six_reduction_poly` proves via Strassen homogenization and two-tier
  VSBR/Tavenas degree splitting that every degree-`d` polynomial in `poly(d)` variables with a
  `poly(d)`-size arithmetic circuit (`ComputedWithin P s`) has a homogeneous depth-6 circuit of
  size `exp(O(d^(1/3) log d))` and all product fan-ins `O(d^(1/3))` over every commutative
  semiring.
- **Characteristic-zero depth-5 reduction (`DepthFiveReduction.lean`, Lemma 7.2)**:
  `depth_five_reduction_poly` combines the depth-6 reduction with Fischer's identity, finite-
  difference extraction, factorization of `1 ± (sL)^b` in a cyclotomic `AdjoinRoot` extension, and
  Lagrange field descent back to the base field to produce a non-homogeneous depth-5 circuit of
  size `exp(O(d^(1/3) log d))`, upper product fan-in `O(d^(1/3))`, bottom-layer product arities
  `exp(O(d^(1/3) log d))`, and combined size-plus-bottom-arity sum `exp(O(d^(1/3) log d))` over
  every field of characteristic zero.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `BinomialEstimates.lean` | Stronger inclusion--exclusion (Lemma A.2, Corollary A.3) and binomial ratio bounds (Lemma A.6) |
| `Defs.lean` | Multilinear projection, `nwPoly` (Definition 2.1), shifted partial evaluation measure `Γ_{k,ℓ,S}` (Definition 3.1), multiplicity at a point (Definition 4.4), `DepthFiveCircuit` (Definition 4.2), `GoldilocksParams` (Definition 6.2) |
| `Multilinearization.lean` | Hypercube multilinearization (Lemma 4.7), Hamming-ball shift (Observation 5.4), evaluation-matrix rank bounds (Observation 5.5, Lemma 5.6, Lemma 5.7, Lemma 5.2, Eq. (5.1)) |
| `CircuitUpperBound.lean` | Low-rank degree reduction (Lemma 4.3), high-multiplicity zeros (Observation 4.5, Corollary 4.6), circuit measure upper bounds (Claim 4.9, Claim 4.10, Lemma 4.8, Remark 4.11) |
| `NisanWigdersonDerivatives.lean` | Leading-monomial sets `A(α,β)` and `S(α,β)`, Eq. (A.1), Lemma A.4, Lemma A.5, Observation A.9, and NW derivative support structure |
| `NisanWigdersonLowerBound.lean` | Lemma A.7, Lemma A.10, tight KS14 projected shifted partials lower bound (Lemma 5.3), and `NW` evaluation-measure lower bounds (Lemma 5.8, Lemma 5.9) |
| `NisanWigdersonVNP.lean` | Field-independent `nwFamily K`, homogeneity, `p`-family verification, and `VNP` membership (`nwFamily_mem_VNP`) |
| `MainTheorem.lean` | Analytic inequalities, pruning/degree tradeoff, and Theorem 6.1 (`depthFive_size_gt_of_goldilocks`) |
| `UniversalMainTheorem.lean` | Goldilocks projection (Lemma 6.3), Theorem 1.1 / Theorem 6.4, Theorem 1.2 / Theorem 6.5, and joint non-vacuity witnesses |
| `HomDag.lean` | `DepthSixCircuit`, homogeneous fan-in-2 DAG `HomDag`, VSBR/Tavenas heavy-child frontier identities, and two-tier degree splitting |
| `DepthSixReduction.lean` | Strassen homogenization (`exists_homDag_of_computedWithin`) and Lemma 7.1 (`depth_six_reduction_poly`) |
| `DepthThreeReduction.lean` | `DepthThreeRep`, `DepthFiveCircuit.ofDepthSix`, Fischer's identity, finite-difference power extraction, cyclotomic factorization, and Lagrange field descent |
| `DepthFiveReduction.lean` | GKKS13b depth-4 to depth-3 reduction for `DepthSixCircuit` middle gates and Lemma 7.2 (`depth_five_reduction_poly`) |

## Formalization Notes

Three minor statement-level slips in the compiled text of `arXiv:1507.00177v1` were noticed during
formalization; in each case the paper's own proof and downstream applications use the intended
strengthened statement. For each item we include a public `0`-`sorry` counterexample theorem under
standard Lean axioms alongside the repaired theorem used in the main proof:

1. **Reversed inequality in Corollary 4.6 (`main.tex:292-301`, `arXiv:1507.00177v1`)**:
   The statement writes $\exp(\tau/(8q)) < 2^{\sqrt{d}/50}$ (with no separate proof displayed),
   whereas applying the union bound over at most $2^{\sqrt{d}/100}$ high-rank terms using
   Observation 4.5 (with $\delta = 1/2$) gives failure probability at most
   $2^{\sqrt{d}/100} \cdot \exp(-\tau/(8q))$, which is bounded by $2^{-\sqrt{d}/50}$ under the
   opposite inequality $2^{3\sqrt{d}/100} \le \exp(\tau/(8q))$. Under the literal hypothesis
   $\exp(\tau/(8q)) < 2^{\sqrt{d}/50}$, taking $d = 40000$, $\tau = 1$, and a single rank-$2$ term
   $x_0 \cdot x_1$ gives a circuit of size $1 \le 2^{\sqrt{d}/100}$ whose bad set has probability
   exceeding $2^{-\sqrt{d}/50}$.
   - Counterexample: `Papers.arxiv_1507_00177.cor_corollarywp_literal_counterexample`
     (`CircuitUpperBound.lean`)
   - Repaired statement used downstream: `Papers.arxiv_1507_00177.card_badPoints_le_of_exp_ge`
     (`CircuitUpperBound.lean`)

2. **Missing Hamming-weight hypothesis in Lemma 5.6 (`main.tex:525-530`, `arXiv:1507.00177v1`)**:
   The lemma states $\mathrm{rank}(V_t(S - \mathbf{c})) = |S|$ for an arbitrary subset
   $S \subseteq \{0,1\}^n$. The proof (`main.tex:532`) and downstream invocation in Lemma 5.7
   restrict $S$ to points in the shifted Hamming ball $S \subseteq \mathbf{c} +
   \mathcal{H}_{\le t}$, so that $S - \mathbf{c} \subseteq \mathcal{H}_{\le t}$ and every row
   indicator is represented by a multilinear monomial of degree $\le t$. Without
   $S \subseteq \mathbf{c} + \mathcal{H}_{\le t}$, taking $t = 0$, $\mathbf{c} = \mathbf{0}$, and
   $S = \{0,1\}^n$ with $n \ge 1$ gives $\mathrm{rank}(V_0(S - \mathbf{c})) \le 1 < 2^n = |S|$.
   - Counterexample: `Papers.arxiv_1507_00177.rank_shifted_matrix_literal_counterexample`
     (`Multilinearization.lean`)
   - Repaired statement used downstream: `Papers.arxiv_1507_00177.rank_evalMatrixShifted_eq_card`
     (`Multilinearization.lean`)

3. **Missing positivity requirement on $k$ in Lemma 5.3 (`main.tex:479-489` and
   `main.tex:804-813`, `arXiv:1507.00177v1`)**:
   The statement allows any $k = O(\sqrt{d})$ (including $k = 0$), whereas the parameter
   construction at `main.tex:823` uses $k = \Theta(\sqrt{d})$ so that $m^k = \exp(\Theta(\sqrt{d}
   \log d))$ can dominate $(1+\varepsilon)^{2(d-k)}$. When $k = 0$, the required constraint
   $m^k \ge (1+\varepsilon)^{2(d-k)}$ reduces to $1 \ge (1+\varepsilon)^{2d}$, which fails for
   every $\varepsilon > 0$ and $d \ge 1$.
   - Counterexample: `Papers.arxiv_1507_00177.lem_ks_tight_bound_k_zero_counterexample`
     (`NisanWigdersonLowerBound.lean`)
   - Repaired statements used downstream: `Papers.arxiv_1507_00177.exists_goldilocksParams_of_k`
     and `Papers.arxiv_1507_00177.projectedShiftedPartials_nw_ge`
     (`NisanWigdersonLowerBound.lean`)

## Source-to-Lean Reference Table

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1507_00177.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`main.tex:95-97`, Theorem 6.4 at `main.tex:671-673`) | `nwFamily_mem_VNP`, `nwFamily_depthFive_size_gt`, `nwFamily_homogeneous_depthFive_size_gt` | `NisanWigdersonVNP`, `UniversalMainTheorem` |
| Theorem 1.2 (`main.tex:104-106`, Theorem 6.5 at `main.tex:688-694`) | `nwFamily_depthFive_nonhom_size_gt` | `UniversalMainTheorem` |
| Definition 2.1 (`main.tex:165-175`) | `nwPoly`, `isHomogeneous_nwPoly`, `isMultilinear_nwPoly`, `nwFamily` | `Defs`, `NisanWigdersonVNP` |
| Definition 3.1 ("The complexity measure", `main.tex:213-218`) | `evalOnSet`, `shiftedPartialsSpace`, `evalShiftedPartialMeasure` | `Defs` |
| Definition 4.2 ("Terms of a circuit, and rank", `main.tex:228-238`) | `AffineForm`, `AffineProdTerm`, `AffineProdTerm.rank`, `DepthFiveCircuit`, `DepthFiveCircuit.circuitRank` | `Defs` |
| Lemma 4.3 (`main.tex:244-247`) | `exists_totalDegree_le_eval_eq_of_rank_le` | `CircuitUpperBound` |
| Definition 4.4 ("Multiplicity at a point", `main.tex:266-269`) | `VanishesWithMult`, `pointMult` | `Defs` |
| Observation 4.5 (`main.tex:273-279`) | `card_hasLowPointMult_le_of_rank_ge` | `CircuitUpperBound` |
| Corollary 4.6 (`main.tex:292-301`) | `card_badPoints_le_of_exp_ge`, `cor_corollarywp_literal_counterexample` | `CircuitUpperBound` |
| Lemma 4.7 (`main.tex:318-320`) | `exists_unique_multilinear_eval_eq_on_cube` | `Multilinearization` |
| Lemma 4.8 (`main.tex:335-340`) | `evalShiftedPartialMeasure_circuit_le` | `CircuitUpperBound` |
| Claim 4.9 (`main.tex:353-355`) | `evalShiftedPartialMeasure_prune_eq` | `CircuitUpperBound` |
| Claim 4.10 (`main.tex:356-359`) | `evalShiftedPartialMeasure_prune_upperPoly_le` | `CircuitUpperBound` |
| Remark 4.11 (`main.tex:416-427`) | `evalShiftedPartialMeasure_circuit_le_of_upperArityLe` | `CircuitUpperBound` |
| Eq. (5.1) (`main.tex:445`) | `rank_evalLambdaMatrix_eq_measure` | `Multilinearization` |
| Lemma 5.2 (`main.tex:463-465`) | `rank_mul_ge` | `Multilinearization` |
| Lemma 5.3 (`main.tex:479-489`, `main.tex:804-813`) | `exists_goldilocksParams_of_k`, `projectedShiftedPartials_nw_ge`, `lem_ks_tight_bound_k_zero_counterexample` | `NisanWigdersonLowerBound` |
| Observation 5.4 (`main.tex:495-501`) | `exists_translate_inter_hammingBall_le` | `Multilinearization` |
| Observation 5.5 (`main.tex:515-517`) | `rank_evalMatrix_shift_eq` | `Multilinearization` |
| Lemma 5.6 (`main.tex:525-530`) | `rank_evalMatrixShifted_eq_card`, `rank_shifted_matrix_literal_counterexample` | `Multilinearization` |
| Lemma 5.7 (`main.tex:543-549`) | `exists_subset_rank_evalMatrix_ge` | `Multilinearization` |
| Lemma 5.8 (`main.tex:553-560`) | `rank_coeffMatrix_nw_ge`, `exists_subset_evalShiftedPartialMeasure_nw_ge` | `NisanWigdersonLowerBound` |
| Lemma 5.9 (`main.tex:579-585`) | `exists_subset_evalShiftedPartialMeasure_nw_ge` | `NisanWigdersonLowerBound` |
| Theorem 6.1 (`main.tex:588-596`) | `depthFive_size_gt_of_goldilocks`, `depthFive_highRank_or_upper_ge_of_goldilocks` | `MainTheorem` |
| Definition 6.2 (Goldilocks Zone, `main.tex:639-645`) | `GoldilocksParams`, `goldilocksParams_nonempty_witness` | `Defs`, `UniversalMainTheorem` |
| Lemma 6.3 (`main.tex:648-654`) | `exists_goldilocks_projection_nw` | `UniversalMainTheorem` |
| Lemma 7.1 (`main.tex:749-755`) | `exists_depthSixCircuit_of_computedWithin`, `depth_six_reduction_poly` | `HomDag`, `DepthSixReduction` |
| Lemma 7.2 (`main.tex:764-770`) | `depth_five_reduction_poly` | `DepthFiveReduction` |
| Eq. (A.1) (`main.tex:862`) | `card_biUnion_Aset_le_projectedShiftedPartialsMeasure` | `NisanWigdersonDerivatives` |
| Lemma A.2 (`main.tex:872-881`) | `card_biUnion_ge_of_pairwise_le` | `BinomialEstimates` |
| Corollary A.3 (`main.tex:882-888`) | `card_biUnion_ge_min`, `sq_div_add_le_card_biUnion` | `BinomialEstimates` |
| Lemma A.4 (`main.tex:907-912`) | `card_biUnion_Sset_le_sum_card_Aset` | `NisanWigdersonDerivatives` |
| Lemma A.5 (`main.tex:935-939`) | `sum_card_Sset_eq` | `NisanWigdersonDerivatives` |
| Lemma A.6 (`main.tex:944-950`) | `binom_approx_explicit` | `BinomialEstimates` |
| Lemma A.7 (`main.tex:977-982`) | `nw_T2_bound` | `NisanWigdersonLowerBound` |
| Observation A.9 (`main.tex:1039-1044`) | `card_inter_Aset_le` | `NisanWigdersonDerivatives` |
| Lemma A.10 (`main.tex:1055-1060`) | `nw_T3_pair_bound` | `NisanWigdersonLowerBound` |
