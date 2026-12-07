# Quadratic polynomials of small modulus cannot represent OR (`arXiv:1509.08896`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Holden Lee, *"Quadratic polynomials of small modulus cannot represent OR"* (`arXiv:1509.08896`, `v2`).

All definitions, intermediate lemmas, propositions, theorems, and the main lower bound (**Theorem 1.2**) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Quadratic polynomials of small modulus cannot represent OR*
- **Author(s)**: Holden Lee
- **Copyright**: Copyright © 2015 Holden Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.08896 (`arXiv:1509.08896v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The formalization builds on canonical carriers from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` (`Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.threshold`, `Cslib.BitString.bitVal`, `Cslib.BitString.lowDegree`, `Cslib.BitString.weight`, `ZMod.stdAddChar`), with all paper declarations isolated in `namespace Papers.arxiv_1509_08896` and exported via `Papers/arxiv_1509_08896.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1509_08896/Defs.lean` | Core definitions (`WeaklyRepresents`, `orFunc`, `weakDegree`, `groupRank`, `matrixRank`, `polyRank`, `boolRank`, `davenportConst`, `quadOffDiagMatrix`, `IsDiagonalRigid`, `diagRigidity`, `degreeRank`) |
| `Papers/arxiv_1509_08896/LinearAlgebraZMod.lean` | Appendix A linear algebra over `ZMod m` (Smith normal form rank duality, Proposition A.2, Proposition A.3, Proposition A.4 + `ZMod 4` note) |
| `Papers/arxiv_1509_08896/LowRank.lean` | Section 3 Davenport-constant bounds (Theorem 3.5, Lemma 3.6, Theorem 3.3, Theorem 3.2 + `n = 1` notes) |
| `Papers/arxiv_1509_08896/QuadraticStructure.lean` | Canonical quadratic Boolean expansion, Weyl differencing, Proposition 4.3 repairs & even prime-power decomposition |
| `Papers/arxiv_1509_08896/Rigidity.lean` | Section 4 exponential sums (Lemma 4.4), off-diagonal full-rank submatrix extraction (Lemma 4.5), and Hamming weight bound (Lemma 4.6) |
| `Papers/arxiv_1509_08896/HighRankEven.lean` | Two-sided Weyl differencing for even maximal prime powers `q = 2^α ‖ m` |
| `Papers/arxiv_1509_08896/HighRank.lean` | Theorem 4.1 (`thm:rigid`): high Boolean rank implies equidistribution for all `m ≥ 2` and all odd & even `q ‖ m` |
| `Papers/arxiv_1509_08896/ZeroCount.lean` | Character-sum zero counting (`eq:ct`, `eq:split`), unified odd+even `diagRigidity` low-rank bridge, and decreasing-order sorting |
| `Papers/arxiv_1509_08896/MainTheorem.lean` | **Theorem 1.2 (`thm:main`)** (`quadratic_small_modulus_cannot_represent_or`) and non-degenerate joint-hypothesis non-vacuity witnesses |
| `Papers/arxiv_1509_08896/HigherDegree.lean` | Section 6 discrete-derivative degree drop and unconditional proof of **Bogdanov–Viola Lemma 24** |

## Theorem Map

| Paper item (`file:line`) | Lean declaration (`Papers.arxiv_1509_08896.*`) |
| :--- | :--- |
| Definition 1.1 (`or_poly.tex:17-25`, `df:1`) | `WeaklyRepresents`, `orFunc`, `weakDegree` |
| **Theorem 1.2** (`or_poly.tex:65-71`, `thm:main`) | `quadratic_small_modulus_cannot_represent_or` |
| Equation (`eq:ct`, `or_poly.tex:147-152`) | `card_zeros_eq_expect_stdAddChar`, `card_zeros_eq_one_div_add_expect_stdAddChar` |
| Definition 3.1 (`or_poly.tex:166-174`, `df:1rank`) | `polyRank`, `boolRank` |
| Theorem 3.2 (`or_poly.tex:177-191`, `thm:2soln`) | `card_quadZero_ge_two`, `card_quadZero_ge` |
| Theorem 3.3 (`or_poly.tex:194-202`, `thm:2soln2`) | `card_linearSystem_solns_ge_two`, `card_linearSystem_solns_ge` |
| Definition 3.4 (`or_poly.tex:205-212`) | `davenportConst` |
| Theorem 3.5 (`or_poly.tex:213-219`, `thm:davenport`) | `davenportConst_le_log`, `davenportConst_le_logb` |
| Lemma 3.6 (`or_poly.tex:222-233`, `lem:dav-num`) | `card_zeroSumSolns_mul_ball_ge`, `card_zeroSumSolns_ge` |
| **Theorem 4.1** (`or_poly.tex:266-283`, `thm:rigid`) | `norm_expect_stdAddChar_lt_of_boolRank_ge` |
| Definition 4.2 (`or_poly.tex:312-314`, `df:rigid`) | `IsDiagonalRigid`, `diagRigidity` |
| Proposition 4.3 (`or_poly.tex:319-325`, `pr:rr2`) | `boolRank_le_of_not_isDiagonalRigid`, `boolRank_le_diagRigidity_add_one`, `exists_factors_two_mul_of_diagRigidity`, `even_lowRigidity_decomp_with_diag` |
| Lemma 4.4 (`or_poly.tex:328-335`, `lem:linear-sum`) | `norm_expect_stdAddChar_linear_le` |
| Lemma 4.5 (`or_poly.tex:349-353`, `lem:rigid`) | `exists_disjoint_fullRank_submatrix_of_isDiagonalRigid` |
| Lemma 4.6 (`or_poly.tex:475-483`, `lem:wt`) | `card_hammingWeight_add_mulVec_le` |
| Equation (`eq:split`, `or_poly.tex:553-560`) | `card_zeros_split_factor` |
| Section 6 Green–Tao Def. 1.5 (`or_poly.tex:621-626`) | `FactorsThroughDegree`, `degreeRank` |
| Section 6 Bogdanov–Viola Lem. 24 (`or_poly.tex:634-640`) | `bogdanov_viola_lemma24` |
| Appendix A Definition A.1 (`appendix.tex:6-17`) | `groupRank`, `matrixRank`, `polyRank` |
| Appendix A Proposition A.2 (`appendix.tex:21-26`) | `rowSpace_equiv_colSpace`, `matrixRowRank_eq_matrixRank` |
| Appendix A Proposition A.3 (`appendix.tex:28-34`, `pr:fullrank`) | `exists_spanning_rows_of_primePow`, `exists_fullRank_submatrix_of_primePow` |
| Appendix A Proposition A.4 (`appendix.tex:46-54`, `pr:rr`) | `polyRank_quadForm_eq_matrixRank`, `polyRank_quadForm_le_matrixRank`, `matrixRank_two_smul_le_polyRank_quadForm` |

**Scope note on Section 6**: Section 6 (`or_poly.tex:650-652`) additionally cites Green–Tao Theorem 1.7 solely as background in speculative remarks on degree `d ≥ 3`; it is neither proved nor invoked by any theorem in `arXiv:1509.08896`, and is not axiomatized here. Bogdanov–Viola Lemma 24 (`or_poly.tex:634-640`), which appears alongside it in Section 6, is proved unconditionally over prime fields `ZMod p` in `HigherDegree.lean`.

## Formalization Notes

During formalization of `arXiv:1509.08896`, three minor statement-level boundary or direction nuances in the compiled TeX were identified, verified with compiling counterexample theorems under standard Lean axioms, and paired with sharp repaired statements used throughout the downstream proof of Theorem 1.2:

1. **Proposition A.4 (`appendix.tex:46-54`, `pr:rr`) at `p = 2`**:
   - The printed statement asserts `rank(f) = rank(A_f)` over `ZMod (p ^ α)` for all primes `p`, assuming at `p = 2` that all coefficients of `f` are even.
   - Over `ZMod 4` (`p = 2, α = 2`), the diagonal matrix `A = diag(2, 2)` is symmetric with all entries divisible by `2` and has `matrixRank A = 2`, while the associated quadratic form `f(x₀, x₁) = 2 x₀² + 2 x₁² = 2 (x₀ + x₁)²` factors through one linear form, giving `polyRank f = 1 < 2 = matrixRank A` (proved in `Papers.arxiv_1509_08896.propA4_even_counterexample`).
   - The equality `polyRank (quadForm A) = matrixRank A` holds for every odd prime power `p ^ α` (`polyRank_quadForm_eq_matrixRank`), and the two-sided inequality `matrixRank (2 • A) ≤ polyRank (quadForm A) ≤ matrixRank A` holds for all prime powers including `p = 2` (`matrixRank_two_smul_le_polyRank_quadForm`, `polyRank_quadForm_le_matrixRank`). To handle even prime powers `q = 2 ^ α ‖ m` cleanly in Theorems 4.1 and 1.2 without losing rank modulo `2`, we prove the exact rank-`2` decomposition `even_lowRigidity_decomp_with_diag` and two-sided Weyl differencing bound (`HighRankEven.lean`).

2. **Lemma 3.6 (`or_poly.tex:222-233`, `lem:dav-num`) and Theorems 3.2–3.3 (`or_poly.tex:177-202`) at `n = 1`**:
   - The printed quantitative lower bounds `2 ^ (n - (d(G) + 1) * log₂ n)` and `2 ^ (n - m * r * log₂ m * log₂ n)` omit the side condition `n ≥ 2`. At `n = 1`, `log₂ 1 = 0`, so the formula evaluates to `2 ^ 1 = 2`, whereas for `G = ZMod 2` and `g = ![1]` (or `f(x₀) = x₀` over `ZMod 2`), `0` is the unique Boolean solution (`card = 1 < 2`; proved in `Papers.arxiv_1509_08896.lem_dav_num_one_counterexample` and `Papers.arxiv_1509_08896.thm_2soln_one_counterexample`).
   - The underlying Hamming-ball covering inequality `2 ^ n ≤ #solns * ∑_{k ≤ d(G)} C(n, k)` holds for every `n` (`card_zeroSumSolns_mul_ball_ge`), and the logarithmic lower bounds hold for all `n ≥ 2` (`card_zeroSumSolns_ge`, `card_linearSystem_solns_ge`, `card_quadZero_ge`).

3. **Proposition 4.3 (`or_poly.tex:319-325`, `pr:rr2`) implication direction**:
   - The printed statement reads *"If `A_f` is `r`-rigid, then `brank(f) ≤ r + 1`"*, reversing the direction intended by the preceding paragraph (`or_poly.tex:309`) and used in the proof of Theorem 4.1 (`or_poly.tex:417`). At `n = 3, m = 3, r = 0`, the polynomial `f(x₀, x₁, x₂) = x₀ x₁ + x₂` has `0`-rigid matrix `B_f` (every matrix is `0`-rigid), yet `boolRank f ≥ 2 > 0 + 1` (proved in `Papers.arxiv_1509_08896.prop_rr2_literal_counterexample`).
   - The intended sharp direction — if `B_f` is *not* `(r + 1)`-diagonal rigid, then `boolRank f ≤ r + 1`, equivalently `boolRank f ≤ diagRigidity B_f + 1` — is proved for all odd prime powers (`boolRank_le_of_not_isDiagonalRigid`, `boolRank_le_diagRigidity_add_one`), together with the modulus-`2q` factorization (`exists_factors_two_mul_of_diagRigidity`) and exact decomposition (`even_lowRigidity_decomp_with_diag`) for `p = 2`.
