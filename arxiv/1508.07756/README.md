# Formalization of *On a new fast public key cryptosystem* (`arXiv:1508.07756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Samir Bouftass, *On a new fast public key cryptosystem*
(`arXiv:1508.07756v1`, `main.tex`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a new fast public key cryptosystem*
- **Author(s)**: Samir Bouftass
- **Copyright**: Copyright © 2015 Samir Bouftass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.07756 (`arXiv:1508.07756v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Architecture

Every protocol, complexity claim, circuit construction, and algebraic/logical/polynomial
characterization in `main.tex` (§1–§6.1, Appendix A, Appendix B)
is formalized inside `namespace Papers.arxiv_1508_07756` in
[`Papers/arxiv_1508_07756/`](Papers/arxiv_1508_07756/), reusing canonical upstream
declarations from `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.Crypto.Negligible`,
`Cslib.Crypto.KeyExchange`, `Cslib.Circuits.Boolean.Modular.multiply`,
`Cslib.Circuits.Boolean.carryLookaheadAdd`, `Cslib.Circuits.Boolean.tseitinSatCNF`,
`Cslib.Complexity.NP`, `Cslib.Complexity.SAT`, `Cslib.Complexity.CookLevin.SAT_npHard`,
`Turing.MultiTapeTM.ComputableInPolyTime`, and `MvPolynomial (Fin m) (ZMod 2)`).

| Module | Paper sections | Main results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1508_07756/Defs.lean) | Abstract, §1–§4, §6 | `modDiv`, `KexParams`, `PkePublicKey`, `SigParams`, `ModDivInstance`, `modDivLanguage`, non-degenerate witnesses |
| [`KeyExchange.lean`](Papers/arxiv_1508_07756/KeyExchange.lean) | §2, §3, Appendix A | `kex_agree_iff`, `kex_agree_of_nonzero_guard_bits`, `kex_zmod_diff_le_one`, `card_filter_kexBadZ_succ`, `kexDisagreeProb_negligible`, `kexAvgDisagreeProb_exactBits_negligible`, `kexProtocol`, `pkeDecryptWith_pkeEncryptWith_eq_of_agree`, `pkeDecryptXor_pkeEncryptXor_eq_iff` |
| [`Signature.lean`](Papers/arxiv_1508_07756/Signature.lean) | §4, Appendix B | `sig_verify_iff`, `sig_verify_of_nonzero_guard_bits`, `sig_zmod_diff_le_one`, `card_filter_sigBadY_succ`, `sigDisagreeProb_negligible`, `sig_universal_forgery_zero`, `sig_universal_forgery_family`, `sig_appendix_b_degenerate_witness` |
| [`CircuitEfficiency.lean`](Papers/arxiv_1508_07756/CircuitEfficiency.lean) | §5 | `modDivCircuit`, `val_eval_modDivCircuit`, `size_modDivCircuit_le`, `depth_modDivCircuit_le`, `kexEndToEndCircuit`, `sigSignCircuit`, `sigVerifyCircuit`, `size_sigVerifyCircuit_le`, `modDivCircuit_size_isBigO`, `kex_linear_speedup_over_cubic`, `modDivCheckCircuit` |
| [`HardnessNP.lean`](Papers/arxiv_1508_07756/HardnessNP.lean) | §6 | `modDivVerifier_computableInPolyTime`, `modDivLanguage_mem_NP`, `modDivLanguage_polyTimeReducible_SAT`, `modDivToCNF`, `modDivToCNF_satisfiable_iff`, `modDivToCNF_is_threeCNF`, `length_modDivToCNF_le` |
| [`AlgebraicEquations.lean`](Papers/arxiv_1508_07756/AlgebraicEquations.lean) | §6.1 | `mulBit_eq_bitNat_mul`, `modDiv_iff_colEquations`, `mulCarry_lt_m`, `modDiv_iff_logicalXorEquations`, `exists_nandExpr_eq`, `eval_toMvPoly_eq`, `modDiv_iff_mvPoly_zero`, `totalDegree_modDivPoly_pow_two_add_three_ge`, `totalDegree_modDivPoly_le_m`, `totalDegree_modDivPoly_pow_two_le_one` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:1508.07756v1`), several
precise statement discrepancies and edge cases were identified and resolved with compiling
standard-Lean-axiom witnesses and sharp repaired theorems:

1. **Modular wraparound in key-exchange disagreement (Appendix A, `main.tex:373`; §2,
   `main.tex:70`)**:
   - Appendix A writes `$W_a = W_b \pm 1$` when `r = 0` and Alice's and Bob's keys disagree, and
     §2 (`main.tex:70`) displays `W_a = W_b` without repeating the probabilistic guard from
     `main.tex:65-67`.
   - Because both keys lie in `0 .. 2 ^ keyBits - 1`, carry propagation differs by `± 1`
     *modulo `2 ^ keyBits`* rather than in `ℤ`: when one key is `0`, the other wraps to
     `2 ^ keyBits - 1`.
   - **Witness**: `Papers.arxiv_1508_07756.kex_not_abs_diff_one_in_int` exhibits exact-bit
     parameters `l = 6, m = 2, p = 6, q = 2, r = 0, Z = 43, X = 2, Y = 3` yielding `W_a = 0` and
     `W_b = 3` (`|W_a - W_b| = 3 ≠ 1`, while `0 ≡ 3 + 1 (mod 4)`).
   - **Repaired results**: `Papers.arxiv_1508_07756.kex_zmod_diff_le_one` proves the exact
     modular off-by-one identity in `ZMod (2 ^ P.keyBits)`;
     `Papers.arxiv_1508_07756.kex_agree_iff` and
     `Papers.arxiv_1508_07756.kex_agree_of_nonzero_guard_bits` characterize exact equality; and
     `Papers.arxiv_1508_07756.card_filter_kexBadZ_succ` proves that incrementing `r` divides
     the disagreement probability by **exactly 2**, giving
     `Pr[W_a ≠ W_b] = 2 ^ (-r) * Pr[W_a(0) ≠ W_b(0)] ≤ 2 ^ (-r)`.
   - **Empirical constant note (§2, `main.tex:65`)**: The paper reports experimentally
     `Pr[W_a = W_b] = 1 - 0.3 * 2 ^ (-r)`. On finite bit-lengths, the `r = 0` coefficient depends
     on `(m, q)`: `Papers.arxiv_1508_07756.kexAvgDisagreeCount_exact_small_benchmark` verifies
     exact counts `24 / 256 = 3 / 32 ≠ 3 / 10` for `l = 7, m = 2, p = 6, q = 3, r = 0` and exact
     halving to `24 / 512` at `r = 1`.

2. **Digital signature universal forgery and Appendix B parameter guard (§4, `main.tex:112,138-140`;
   Appendix B, `main.tex:460`)**:
   - Section 4.2 (`main.tex:140`) states that `Msg` is authenticated as sent by Bob whenever
     `W_a = W_b`, where `W_a = modDiv H (p - q) (l + r) (S1 + U)` and
     `W_b = modDiv Z (p - q) (l + r) S2`.
   - Because `S1` is added linearly to the public key `U` modulo `2 ^ (p - q)`, any party knowing
     only the public key `(P, U)` can cancel `U` modulo `2 ^ (p - q)` and forge valid signatures
     for every message digest `H` with probability `1`.
   - **Witnesses**: `Papers.arxiv_1508_07756.sig_universal_forgery_zero` proves that
     `(2 ^ (P.p - P.q) - U, 0)` always passes verification with `W_a = W_b = 0`;
     `Papers.arxiv_1508_07756.sig_universal_forgery_family` generalizes this to the full
     family `((k * Z + 2 ^ (p - q) - U) % 2 ^ (p - q), (k * H) % 2 ^ (p - q))` for every `k : ℕ`,
     with non-zero concrete witness `sig_universal_forgery_concrete_witness`.
   - **Honest completeness & `r ≥ 1` / `r ≥ 2` thresholds**: In §4.2, the carry error `e₁` is
     bounded by `2 ^ (l + 1)` (not `2 ^ l`), so exact halving and the modular off-by-one
     characterization hold for all `r ≥ 1` (`sig_verify_iff`, `sig_zmod_diff_le_one`,
     `card_filter_sigBadY_succ`, `sigDisagreeProb_negligible`), while the deterministic non-zero
     guard-bit condition requires `r ≥ 2` (`sig_verify_of_nonzero_guard_bits`).
   - **Appendix B guard discrepancy (`main.tex:460`)**: The Python script in Appendix B checks
     `m + q + r < p` instead of §4's `l + q + r < p` (`main.tex:112`). When `m < l` and
     `p - q ≤ l + r`, both verification values collapse identically to `0`
     (`Papers.arxiv_1508_07756.sig_appendix_b_degenerate_witness`).

3. **Carry recurrence typos and multi-bit carries in Equations (1)–(2) (§6.1,
   `main.tex:190,194,198,200,207,211,217`)**:
   - At `main.tex:190,207` (Zone 1, `0 ≤ j ≤ m - 1`), the printed carry `c_{j+1}` sums over
     `i = 0 .. j - 1`, omitting the `i = j` term `a_0 * x_j`.
   - At `main.tex:194,211` (Zone 2, `m - 1 ≤ j ≤ n - 1`), the printed carry `c_{j+1}` uses
     `a_{j - 1 - i}` instead of `a_{j - i}` (and at `main.tex:198,217`, the lower limit starts at
     `j - n` instead of `j - n + 1`).
   - At `main.tex:200`, `c_j` is called a single "retenue bit", whereas column carries can exceed
     `1` for `m ≥ 3` (they satisfy `0 ≤ c_j < m`, proved in `mulCarry_lt_m`).
   - **Witnesses**: `Papers.arxiv_1508_07756.eq1_zone1_printed_carry_counterexample`,
     `Papers.arxiv_1508_07756.eq1_zone2_printed_carry_counterexample`, and
     `Papers.arxiv_1508_07756.mulCarry_not_single_bit`.
   - **Repaired results**: `Papers.arxiv_1508_07756.mulBit_eq_bitNat_mul` and
     `Papers.arxiv_1508_07756.modDiv_iff_colEquations` prove exact bit-level correctness of
     Equations (1)–(2) with the corrected column carry `c_{j+1} = (colSum j + c_j) / 2` and
     exact window `q ≤ j < p`.

4. **Zone-2 XOR index range in Equations (3) (§6.1, `main.tex:228-232`)**:
   - At `main.tex:230`, the printed middle-zone logical XOR sums `i` from `j - m` to `j` instead
     of `0` to `m - 1` (omitting `i = 0` whenever `j > m`).
   - **Witness**: `Papers.arxiv_1508_07756.eq3_zone2_printed_xor_counterexample` (`n = 4, m = 2,
     A = 8, X = 1, j = 3`).
   - **Repaired result**: `Papers.arxiv_1508_07756.modDiv_iff_logicalXorEquations` proves the
     exact logical XOR equivalence using the corrected column ranges and carry parity
     `c_j mod 2`.

5. **Multivariate polynomial degree bound over `𝔽₂` (§6.1, `main.tex:256`)**:
   - Section 6.1 concludes that breaking the system requires solving multivariate polynomial
     equations over `𝔽₂` "with degrees superior or equal to parameter `q`".
   - This degree bound depends on both `q ≤ m` and the choice of multiplier `A`: every reduced
     multilinear polynomial in `m` variables over `𝔽₂` has total degree at most `m`
     (`Papers.arxiv_1508_07756.totalDegree_modDivPoly_le_m`), and for an exact `n`-bit
     power-of-two multiplier `A = 2 ^ (n - 1)` all carries vanish identically, giving degree
     `≤ 1` (`Papers.arxiv_1508_07756.totalDegree_modDivPoly_pow_two_le_one`).
   - Conversely, `Papers.arxiv_1508_07756.totalDegree_modDivPoly_pow_two_add_three_ge` proves
     that for the exact `n`-bit multiplier `A = 2 ^ (n - 1) + 3` with `2 ≤ q ≤ m < n`, every
     equation `modDivPoly I j` (`q ≤ j ≤ m`) achieves exact multilinear degree `≥ j ≥ q`.
