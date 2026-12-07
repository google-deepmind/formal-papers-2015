# Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2015.72`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abhishek Bhowmick and Shachar Lovett,
*Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds* (LIPIcs CCC 2015,
doi:10.4230/LIPIcs.CCC.2015.72).

## Source & Attribution

- **Title**: *Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds*
- **Author(s)**: Abhishek Bhowmick, Shachar Lovett
- **Copyright**: Copyright © Abhishek Bhowmick, Shachar Lovett (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2015-72`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2015.72; LIPIcs CCC 2015
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations reside strictly in `namespace Papers.lipics_ccc_2015_72`, built on canonical
`Mathlib` (`UnitAddCircle`, `AddCircle.toCircle`, `MvPolynomial`, `ZMod`) and `PaperLib` carriers
(`GroupPolynomial.IsGroupPolynomialOfDegLe`, `GroupPolynomial.groupPolynomialDegree`,
`MultilinearMap.nonClassicalMonomial`, `AddCommGroup.gowersNorm`,
`PaperLib.MvPolynomial.eval_esymm_prime_pow_boolCubePoint`,
`PaperLib.BooleanFunction.odd_central_binom_le`, `PaperLib.BooleanCube.choose_half_ge_two_pow_div`,
`PaperLib.BooleanCube.choose_half_sub_ratio_bounds`).

- [`Papers/lipics_ccc_2015_72.lean`](Papers/lipics_ccc_2015_72/): umbrella module importing all
  sections.
- [`Defs.lean`](Papers/lipics_ccc_2015_72/Defs.lean): shared definitions (`torusChar`, `IsNonclassicalPolyOfDegLe`,
  `nonclassicalDeg`, `torusSubgroup`, `HasDepthLt`, `boolToZMod`, `hammingWeight`, `boolWeight`,
  `hammingBall`, `omegaRoot`, `majBool`, `majTorus`, `WeaklyRepresentsOR`,
  `WeaklyRepresentsORSingle`, `WeaklyRepresentsORMod`) and basic API lemmas.
- [`TaoZiegler.lean`](Papers/lipics_ccc_2015_72/TaoZiegler.lean): Section 2.1 — depth bounds
  (`hasDepthLt_of_isNonclassicalPolyOfDegLe`, `hasDepthLt_two_self`), truncated Tao–Ziegler
  normal form (`taoZiegler_normal_form_of_hasDepthLt`), classical translation on `{0,1}^n`
  (`lemma_2_2`), and the classical OR degree lower bound (`totalDegree_ge_of_computes_OR`).
- [`ModularSums.lean`](Papers/lipics_ccc_2015_72/ModularSums.lean): Section 2.2, Section 3, and Theorem 1.1 — Gowers norm
  invariance under nonclassical polynomial phase multiplication (`gowersNorm_mul_torusChar_eq`),
  tensor-product multiplicativity (`gowersNorm_pi_prod`), Viola–Wigderson correlation upper bound
  for odd moduli (`theorem_3_1`, `theorem_3_1_bool`), logarithmic-degree matching construction
  (`theorem_3_2`, `theorem_3_2_nonclassicalDeg`), and the `m = 3` specializations
  (`theorem_1_1_upper`, `theorem_1_1_lower`).
- [`Majority.lean`](Papers/lipics_ccc_2015_72/Majority.lean): Section 4 and Theorems 1.2–1.3 — `O(log n)`-degree
  nonclassical polynomial correlating at `Omega(1)` with `(-1)^{MAJ(x)}` (`theorem_4_1`,
  `theorem_1_2`), the classical Razborov–Smolensky bound (`razborov_smolensky_majority`), and
  exact agreement upper bounds (`theorem_4_2`, `theorem_1_3`).
- [`WeakOR.lean`](Papers/lipics_ccc_2015_72/WeakOR.lean): Section 5 and Theorem 1.5 — `O(p ceil(log_p n))`-degree weak OR
  representation (`lemma_5_2`, `lemma_5_2_ceil_logb`, `theorem_1_5_upper`, `theorem_1_5_upper_log`),
  common-root and Hamming-ball interpolation claims (`claim_5_4`, `claim_5_5`, `claim_5_6`),
  combinatorial cube vanishing (`lemma_5_7`), the `Omega((log_p n)^{1/r})` lower bound
  (`theorem_5_3_exp`, `theorem_5_3`, `theorem_1_5_lower`), and non-degenerate witnesses
  (`weaklyRepresentsORSingle_witness`, `weaklyRepresentsOR_witness`).
- [`ClassicalWeakOR.lean`](Papers/lipics_ccc_2015_72/ClassicalWeakOR.lean): Appendix A (numbered Theorem 1.1 in Appendix A)
  — modulus-independent `2 ceil(n^{1/r})`-degree symmetric polynomial weakly representing OR modulo
  a squarefree product of distinct primes (`theorem_app_A_1`).

## Theorem Coverage

| Source Item | Formalized Declaration(s) | Module |
| --- | --- | --- |
| Definition 2.1 | `IsNonclassicalPolyOfDegLe`, `nonclassicalDeg` | `Defs.lean` |
| Tao–Ziegler normal form & depth (Sec. 2.1) | `hasDepthLt_of_isNonclassicalPolyOfDegLe`, `hasDepthLt_two_self`, `taoZiegler_normal_form_of_hasDepthLt` | `TaoZiegler.lean` |
| Lemma 2.2 | `lemma_2_2` | `TaoZiegler.lean` |
| Gowers norm properties (Sec. 2.2) | `gowersNorm_mul_torusChar_eq`, `gowersNorm_pi_prod` | `ModularSums.lean` |
| Theorem 3.1 | `theorem_3_1`, `theorem_3_1_bool` | `ModularSums.lean` |
| Theorem 3.2 | `theorem_3_2`, `theorem_3_2_nonclassicalDeg` | `ModularSums.lean` |
| Theorem 1.1 | `theorem_1_1_upper`, `theorem_1_1_lower` | `ModularSums.lean` |
| Theorem 4.1 & Theorem 1.2 | `theorem_4_1`, `theorem_1_2` | `Majority.lean` |
| Theorem 4.2 & Theorem 1.3 | `razborov_smolensky_majority`, `theorem_4_2`, `theorem_1_3` | `Majority.lean` |
| Definition 5.1 | `WeaklyRepresentsOR`, `WeaklyRepresentsORSingle` | `Defs.lean` |
| Lemma 5.2 & Theorem 1.5 (upper) | `lemma_5_2`, `lemma_5_2_ceil_logb`, `theorem_1_5_upper`, `theorem_1_5_upper_log` | `WeakOR.lean` |
| Claim 5.4 | `claim_5_4` | `WeakOR.lean` |
| Claim 5.5 | `claim_5_5` | `WeakOR.lean` |
| Claim 5.6 | `claim_5_6` | `WeakOR.lean` |
| Lemma 5.7 | `lemma_5_7` | `WeakOR.lean` |
| Theorem 5.3 & Theorem 1.5 (lower) | `theorem_5_3_exp`, `theorem_5_3`, `theorem_1_5_lower` | `WeakOR.lean` |
| Appendix A, Theorem 1.1 | `theorem_app_A_1` | `ClassicalWeakOR.lean` |

(Open Problems 1.4 and 1.6 in Section 1 are explicitly unproved open questions in the paper.)

## Formalization Notes

- **Theorem 5.3 without distinct-prime hypothesis:** The paper states Theorem 5.3 for pairwise
  distinct primes `p₁, …, p_r` (mirroring Definition 5.1), whereas the proof (repeatedly passing
  to combinatorial cubes via Lemma 5.7) uses only that each `p_i` is prime. Accordingly,
  `theorem_5_3_exp`, `theorem_5_3`, and `theorem_1_5_lower` are proved without requiring pairwise
  distinctness; `weaklyRepresentsOR_witness` separately exhibits a concrete joint witness with
  pairwise distinct primes `(2, 3)`.
- **Zero-shift assumption (Section 2.1):** In Section 2.1 the paper notes without loss of
  generality that polynomials have zero shift `f(0) = 0`. Wherever depth truncation `HasDepthLt`
  is translated to `𝔽_p` via `lemma_2_2`, the formalization tracks the exact hypothesis
  `f 0 ∈ torusSubgroup p k` (or handles `f 0 ∉ torusSubgroup 2 k` explicitly in `theorem_4_2`
  where any non-empty agreement set forces `f 0 ∈ torusSubgroup 2 k`).
- **Edge cases at `k = 0`, `d = 0`, `n = 0`:** In `theorem_4_2` and `theorem_1_3`, the bound
  is stated for `1 ≤ n` and `1 ≤ d` (matching the asymptotic `d / sqrt(n)` scaling). Similarly,
  `lemma_5_7` explicitly requires `1 ≤ d` (consistent with the paper's positive-integer
  convention `ℕ = {1, 2, ...}`, so `2 d p^k l^{d+1}` does not degenerate to `0` at `d = 0`).
  In `theorem_5_3`, `1 ≤ n` ensures `log n` is well-behaved while `theorem_5_3_exp` holds for
  all `n : ℕ`.
