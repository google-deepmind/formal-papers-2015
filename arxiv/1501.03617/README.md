# Confidential Algorithm for Golden Cryptography Using Haar Wavelet (`arXiv:1501.03617`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, recurrence matrix identities,
lifting Haar wavelet transforms, chosen-plaintext cryptanalysis formulas, synchronized adaptive
Huffman compression, authenticated encryption/decryption algorithms, complexity counts, and
correlation properties in:

> Marghny H. Mohamed, Yousef B. Mahdy, and Wafaa Abd El-Wahed Shaban,
> *Confidential Algorithm for Golden Cryptography Using Haar Wavelet*, `arXiv:1501.03617` (2015).

All declarations live inside `namespace Papers.arxiv_1501_03617` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section III plots and
Tables I–II report empirical test-string simulations rather than formal mathematical theorems and
are outside the theorem scope.

## Source & Attribution

- **Title**: *Confidential Algorithm for Golden Cryptography Using Haar Wavelet*
- **Author(s)**: Marghny H. Mohamed, Yousef B. Mahdy, Wafaa Abd El-Wahed Shaban
- **Copyright**: Copyright © 2015 Marghny H. Mohamed, Yousef B. Mahdy, Wafaa Abd El-Wahed Shaban (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1501.03617 (`arXiv:1501.03617v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Source Coverage | Main Formalized Content |
| :--- | :--- | :--- |
| [RecurrenceMatrices.lean](Papers/arxiv_1501_03617/RecurrenceMatrices.lean) | Section I.B, Eqs. (1)–(14) | Fibonacci `Q`-matrix powers/inverses, generalized `Q_p`-matrices (`det Q_p = (-1)^p`, `Q_p^n` via `pFib`), general Fibonacci-type matrices, Lucas & ELC matrices, and source-note counterexamples/repairs for Eqs. (11)–(12). |
| [HaarWavelet.lean](Papers/arxiv_1501_03617/HaarWavelet.lean) | Section I.C (Eqs. (15)–(18)) & Section IV worked examples | 1D lifting Haar transform (Split/Predict/Update), mean and weighted-energy preservation, `LinearEquiv` invertibility, single-level (`H A Hᵀ`) and multi-level Mallat pyramidal 2D Haar transforms, zero-padding singularity, and exact verification of the `L = 1` and `L = 2` Section IV worked examples. |
| [Cryptanalysis.lean](Papers/arxiv_1501_03617/Cryptanalysis.lean) | Section II, Eqs. (19)–(27) | Continuous hyperbolic Fibonacci functions (`sFs`, `cFs`, `stakhovQ2x`), Rey & Sanchez (2008) CPA key recovery, Tahghighi et al. (2012) Hadamard-product and generalized `k`-golden CPA key recovery, and source-note counterexamples/repairs for Eqs. (19), (21), (24), (25). |
| [AdaptiveHuffman.lean](Papers/arxiv_1501_03617/AdaptiveHuffman.lean) | Section I.A & Algorithms 1–2 | One-pass synchronized adaptive Huffman coding with single-NYT initial tree, per-step optimality, lossless bit-stream and byte-framed round-trip theorems built on `Cslib.Algorithms.Lean.Huffman`. |
| [Scheme.lean](Papers/arxiv_1501_03617/Scheme.lean) | Section II (Algorithms 1–2) & Section IV | Full sender/receiver pipeline (`ASCII`, adaptive Huffman, `Cslib.Crypto.HMAC.hmacSHA256`, `-1`-padded `Z × Z` matrix blocks), end-to-end correctness and tamper detection, arithmetic operation counts, linearity/KPA clarifications, Pearson correlation theorems, and an unconditional concrete witness. |
| [../arxiv_1501_03617.lean](Papers/arxiv_1501_03617/) | Top-level export | Re-exports all five modules. |

## Upstream Reuse

- **Mathlib**: `Int.fib` (`Mathlib.Data.Int.Fib.Basic`, `Mathlib.Data.Int.Fib.Lemmas`), `Real.goldenRatio` / `Real.goldenConj` (`Mathlib.NumberTheory.Real.GoldenRatio`), `Real.logb` (`Mathlib.Analysis.SpecialFunctions.Log.Base`), `Real.sqrt` (`Mathlib.Analysis.Real.Sqrt`), `Matrix` determinants and inverses (`Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`).
- **CslibFrontier**: `Cslib.Algorithms.Lean.Huffman` (`CodeTree`, `huffman`, `huffman_spec`, `huffman_optimal`, `CodeTree.decodeOne_append_of_mem_codewords`), `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.byteBitsBE`, `Cslib.Crypto.byteOfBitsBE` (`CslibFrontier.Crypto.Primitives.ByteString`), and `Cslib.Crypto.HMAC.hmacSHA256` (`CslibFrontier.Crypto.Primitives.Hash.HMAC`).

## Formalization Notes

During formalization of `arXiv:1501.03617`, several typographical and algebraic discrepancies in
the compiled preprint were identified, verified with compiling counterexamples under standard Lean
axioms, and paired with exact repaired statements:

1. **Lucas matrix `L^1` and inverse formula — Section I.B.2, Eqs. (11)–(12)**:
   - Substituting `n = 1` into Eq. (10) with `L_0 = 2, L_1 = 1` (Eq. (9)) yields `L^{(1)} = [[3, 1], [1, 2]]` rather than `[[2, 1], [1, 3]]` in Eq. (11) (proved in `Papers.arxiv_1501_03617.lucasMatrix_one_ne_paper_eq11`). Moreover, `L^{(n)}` is generated by left multiplication `L^{(n)} = Q^n L^{(0)}` rather than matrix exponentiation of `L^{(1)}` (`lucasMatrix_not_matrix_pow`).
   - By Cassini's identity for Lucas numbers, `det(L^{(n)}) = (-1)^(n+1) * 5` (`det_lucasMatrix`), not `(-1)^n * 4`. Multiplying Eq. (10) by the literal Eq. (12) matrix yields `(-5 / 4) • I_2 ≠ I_2` for every `n : ℤ` (`lucasMatrix_mul_paperLucasEq12_eq_smul`, `lucasMatrix_mul_paperLucasEq12_ne_one`). The repaired inverse `lucasInvMatrix` replaces the denominator with `(-1)^(n+1) * 5` (`lucasMatrix_mul_lucasInvMatrix`, `lucasInvMatrix_mul_lucasMatrix`).

2. **Rey & Sanchez key-recovery formula — Section II, Eq. (19)**:
   - Eq. (19) contains an extraneous square root over `k₁ √5 + √(5 k₁² + 4)`. At `x = 0` (`k₁ = 0`), the literal expression evaluates to `(1/2) log_φ(√2 / 2) < 0 ≠ 0` (`paper_eq19_counterexample`). Removing the outer radical yields the exact recovery formula `x = (1/2) log_φ((k₁ √5 + √(5 k₁² + 4)) / 2)` (`reySanchez_key_recovery`), consistent with Eq. (20) (`reySanchez_eq20`).

3. **Tahghighi et al. Hadamard-product CPA — Section II, Eqs. (21), (24)–(25)**:
   - From Eqs. (22)–(23), `t₂ - t₁ = 2 sFs(2x)² = (2/5)(φ^(4x) + φ^(-4x) - 2)` (`hadamard_t2_sub_t1_rpow`), so the quadratic in `φ^(4x)` has discriminant `6.25(t₁ - t₂)² - 10(t₁ - t₂)` (`hadamard_discriminant_eq_sq`), giving exact recovery for `x ≥ 0` and `x ≤ 0` (`tahghighi_hadamard_key_recovery_nonneg`, `tahghighi_hadamard_key_recovery_nonpos`). The literal Eq. (21) radicand `6.25(t₁ - t₂)² + 5(t₁ - t₂)` is strictly negative at `x = 1/4` (`paper_eq21_discriminant_neg`).
   - Literal Eqs. (24)–(25) omit the factor `cFs(2x - 1)` and the square on `sFs(2x)`; at `x = 0`, Eqs. (22)–(23) evaluate to `1`, whereas the literal Eqs. (24)–(25) expressions evaluate to `√5 / 5 ≠ 1` (`paper_eq24_counterexample`, `paper_eq25_counterexample`).

4. **Unperturbed Haar matrix singularity and linearity clarifications — Section IV**:
   - Both Section IV worked-example matrices (`L = 1` and `L = 2`) match the Mallat pyramidal 2D lifting Haar transform entry-for-entry (`example_L1_final`, `example_L2_final`) and both have determinant `0` (`det_example_L1_eq_zero`, `det_example_L2_eq_zero`). More generally, any strictly zero-padded matrix (`r < 2m`) has singular single-level 2D Haar transform (`det_haar2DStep_padMatrix_eq_zero`), formally justifying the additive perturbation matrix in Algorithm 1 (Section II, Algorithm 1; Section IV) required for decryption invertibility (realized concretely in `witnessKeyMatrix_mul_inv` and `end_to_end_nonvacuity_witness`).
   - While adaptive Huffman compression is stateful and nonlinear in the raw plaintext, both the multi-level 2D lifting Haar transform (`haar2DLevelLinearEquiv`, `haar2DLevel_bijective`) and block right-multiplication `B ↦ B * E` (`block_encrypt_linear`) are linear maps; knowing an invertible compressed block `B` and ciphertext `C = B * E` linearly recovers `E = B⁻¹ C` (`known_compressed_block_recovers_E`), and knowing the perturbation matrix linearly recovers the padded golden matrix (`known_perturbation_recovers_padded_golden`).

5. **Pearson correlation coefficient — Section IV**:
   - Identical and negated non-constant vectors achieve `r = +1` and `r = -1`, respectively, with `|r| ≤ 1` (`abs_pearsonCorr_le_one`, `pearsonCorr_self`, `pearsonCorr_neg_self`). As a precision note, `r(x, y) = 1` holds for every positive affine transformation `y = a x + b` (`a > 0`), not solely `y = x` (`pearsonCorr_pos_affine`, `pearsonCorr_nonidentical_witness`).
