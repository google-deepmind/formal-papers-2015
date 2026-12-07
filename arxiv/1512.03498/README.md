# A Secure Database System using Homomorphic Encryption Schemes (`arXiv:1512.03498`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Youssef Gahi, Mouhcine Guennoun, and Khalil El-Khatib,
*A Secure Database System using Homomorphic Encryption Schemes* (`arXiv:1512.03498`).

## Source & Attribution

- **Title**: *A Secure Database System using Homomorphic Encryption Schemes*
- **Author(s)**: Youssef Gahi, Mouhcine Guennoun, Khalil El-Khatib
- **Copyright**: Copyright © 2015 Youssef Gahi, Mouhcine Guennoun, Khalil El-Khatib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1512.03498 (`arXiv:1512.03498v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, algebraic circuits, integer somewhat
homomorphic encryption constructions, bootstrapping correctness theorems, and server-blindness
privacy guarantees from `arXiv:1512.03498v1`, built on `Mathlib`, `Cslib`, and
`CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`.

Specifically, the formalization covers:

1. **Section III — Secured SQL Operations (`SqlAlgebra.lean`, `SqlCircuits.lean`)**:
   Exact bit-level algebraic semantics over `ZMod 2` and explicit fan-in-2 De Morgan Boolean
   circuits (`Cslib.Circuits.Circuit`) for:
   - Sub-circuit 1: match indicator $I_R = \prod_{i=0}^{\text{size}-1} (1 \oplus c_i \oplus v_i)$ (`matchIndicator`, `matchIndicatorCircuit`),
   - Sub-circuit 2: running match count $S_R = \sum_{j \le R} I_j$ via linear-size ripple-carry binary increment (`prefixMatchCount`, `prefixSumZMod2`, `incCircuit`, `scanIncCircuit`) and $n$-th match indicator $I'_R = I_R \times \prod_{i=0}^{k-1} (1 \oplus \eta_i \oplus S_{R,i})$ (`nthMatchIndicator`),
   - Sub-circuit 3: record masking $R' = I'_R \times R$ and summation $R_S = \sum_{R' \in T'} R'$ returning the $n$-th matching record or the all-zero record if none exists (`maskedRecord`, `selectRecord`, `selectCircuit`), together with equivalence to relational list filtering (`selectRecord_eq_matchingRows_getD`),
   - SQL `UPDATE` ($R' = \overline{I_R} * R + I_R * U$, `updateTable`, `updateCircuit`), `DELETE` ($R' = \overline{I_R} * R$, `deleteTable`, `deleteCircuit`), and `COUNT` (`countMatches`),
   - Explicit polynomial Boolean gate-count bounds (`size_deleteCircuit`, `size_updateCircuit`, `size_selectCircuit_le`).
2. **Section IV & V — Integer Somewhat Homomorphic Encryption (`DGHV.lean`)**:
   The Dijk–Gentry–Halevi–Vaikuntanathan / Gentry integer scheme: security parameters
   $N = \lambda$, $P = \lambda^2$, $Q = \lambda^5$ (`fresh_noise_lt_half_secret` for $\lambda \ge 2$),
   centered remainder and base decryption (`baseDecrypt_of_isValidCiphertext`,
   `emod_eq_of_nonneg_noise`), squashed sparse subset-sum key generation (`SquashedKey`,
   `squashedKey_exists`), ciphertext post-processing $z_i = c \cdot y_i \bmod 2$ (`postProcess`),
   squashed decryption (`squashedDecrypt_correct`), sharpness of the $p / 2$ noise threshold
   (`noise_threshold_sharp`), homomorphic addition and multiplication (`isValidCiphertext_add`,
   `isValidCiphertext_mul`), and direct non-bootstrapped execution of `SELECT`, `UPDATE`, and
   `DELETE` over integer ciphertexts with explicit noise bounds
   (`encSelectRecord_baseDecrypt_correct`, `encSelectRecord_squashedDecrypt_correct`,
   `encUpdateTable_baseDecrypt_correct`, `encDeleteTable_baseDecrypt_correct`).
3. **Sections I, III, IV.E & VII — Bootstrapping, Multi-Hop Transactions & Blind Privacy (`SecureDatabase.lean`)**:
   Reusing `CslibFrontier`'s homomorphic encryption, Gentry bootstrapping, and multi-bit
   IND-CPA libraries (`Cslib.Crypto.Homomorphic.*`, `Cslib.Crypto.Encryption.Bitwise`):
   - Blind execution of `selectCircuit`, `updateCircuit`, and `deleteCircuit` under any correct
     `Cslib.Crypto.Homomorphic.Scheme` (`homomorphicSelect_nthMatch`, `homomorphicSelect_noMatch`,
     `homomorphicUpdate_correct`, `homomorphicDelete_correct`),
   - Gentry single-ciphertext recryption (`gentry_recrypt_correct`) and unlimited-depth /
     multi-hop fixed-key bootstrapped SQL execution (`bootstrapped_sql_correct`,
     `bootstrapped_update_then_select_correct`, `bootstrapped_delete_then_select_correct`),
   - Computational server-blindness (`Encryption.WordINDCPA` for bitwise-encrypted tables and
     queries, `bootstrapped_fhe_sql_privacy`).
4. **Unconditional Non-Degenerate Witnesses (`Witnesses.lean`)**:
   Concrete witnesses jointly inhabiting the relational SQL operations
   (`nonvacuity_sql_table_operations`), the `λ = 4` (`p = 32771`, `α = 3`, `β = 8`) DGHV SQL
   system (`nonvacuity_dghv_sql_system`), and a concrete 2-bit-key, 2-bit-ciphertext
   bootstrappable homomorphic encryption scheme (`nonvacuity_bootstrapped_homomorphic_sql_system`).

**Out-of-scope empirical/prose sections**: Section II is a literature survey of PIR; Section V
describes a 10-patient prototype UI mentioning wildcard characters (`*`, `?`), relational
operators (`<`, `>`), and `AVG` in prose without giving formulas; Section VI reports empirical
prototype gate counts (Table I) and benchmark timings (Figure 4). These non-theorem narrative
and empirical sections are not formalized as theorems (parametric circuit gate counts are
proved in `SqlCircuits.lean`).

## Axioms

- **Explicit computational assumptions (theorem parameters, not kernel axioms):**
  `bootstrapped_fhe_sql_privacy` takes `Encryption.INDCPA` and `Encryption.CircularSecure` as
  explicit hypotheses. All algebraic, circuit, DGHV, and bootstrapping correctness theorems
  are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1512_03498` | Root export umbrella |
| `Papers.arxiv_1512_03498.SqlAlgebra` | Section III algebraic `SELECT`/`UPDATE`/`DELETE`/`COUNT`, binary incrementer, source-note counterexamples |
| `Papers.arxiv_1512_03498.DGHV` | Section IV integer SHE, squashed decryption, `p / 2` sharpness, direct encrypted SQL |
| `Papers.arxiv_1512_03498.SqlCircuits` | Explicit `Cslib.Circuits` Boolean circuits for `SELECT`/`UPDATE`/`DELETE` and gate counts |
| `Papers.arxiv_1512_03498.SecureDatabase` | Homomorphic SQL execution, Gentry bootstrapping, multi-hop queries, `WordINDCPA` privacy |
| `Papers.arxiv_1512_03498.Witnesses` | Unconditional non-degenerate joint-hypothesis witnesses |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1512_03498`. Section and equation references
refer to `arXiv:1512.03498v1`.

| Source item (`arXiv:1512.03498v1`) | Lean declaration(s) |
| :--- | :--- |
| Sec. III, Eq. (1): match indicator $I_R$ | `matchIndicator`, `matchIndicator_eq_one_iff`, `matchIndicator_eq_ite`, `matchIndicatorCircuit`, `eval_matchIndicatorCircuit` |
| Sec. III, Eq. (2): running match sum $S_R$ | `prefixMatchCount`, `prefixSumZMod2_eq_natToBits`, `incCircuit`, `scanIncCircuit`, `eval_scanIncCircuit` |
| Sec. III, Eq. (3): $n$-th match indicator $I'_R$ | `nthMatchIndicator`, `nthMatchIndicator_eq_one_iff`, `nthMatchIndicator_unique` |
| Sec. III, Eqs. (4)–(5): masked table $T'$ & $R_S$ | `maskedRecord_eq`, `selectRecord_eq_nthMatch`, `selectRecord_eq_zero_of_no_nthMatch`, `selectRecord_eq_matchingRows_getD`, `selectCircuit`, `eval_selectCircuit` |
| Sec. III, Eq. (6): `UPDATE` circuit | `updateTable`, `updateTable_eq`, `updateCircuit`, `eval_updateCircuit` |
| Sec. III, Eq. (7): `DELETE` circuit | `deleteTable`, `deleteTable_eq`, `deleteCircuit`, `eval_deleteCircuit` |
| Sec. IV: parameters $N, P, Q$ | `dghvN`, `dghvP`, `dghvQ`, `fresh_noise_lt_half_secret` |
| Sec. IV.A–C: squashed key, post-processing & decryption | `SquashedKey`, `squashedKey_exists`, `postProcess`, `squashedDecrypt`, `squashedDecrypt_correct` |
| Sec. IV.D–E: homomorphic `+` and `*` | `isValidCiphertext_add`, `isValidCiphertext_mul`, `baseDecrypt_add`, `baseDecrypt_mul`, `squashedDecrypt_add`, `squashedDecrypt_mul` |
| Sec. IV.E: noise threshold `< p / 2` | `baseDecrypt_of_isValidCiphertext`, `emod_eq_of_nonneg_noise`, `noise_threshold_sharp` |
| Sec. IV.E: Gentry bootstrapping | `gentry_recrypt_correct`, `bootstrapped_sql_correct`, `bootstrapped_update_then_select_correct`, `bootstrapped_delete_then_select_correct` |
| Sec. V: non-bootstrapped SQL over DGHV | `encSelectRecord_baseDecrypt_correct`, `encSelectRecord_squashedDecrypt_correct`, `encUpdateTable_baseDecrypt_correct`, `encDeleteTable_baseDecrypt_correct` |
| Sec. V: SQL `COUNT` | `countMatches`, `countMatches_eq_card` |
| Sec. I, III, VII: server blindness | `bootstrapped_fhe_sql_privacy` |

## Formalization Notes

1. **Summation index in running match count (Sec. III, Eq. (2), `arXiv:1512.03498v1`)**:
   The display equation writes $S_R = \sum_{i \le R} I_R$, repeating $I_R$ in place of the
   summation index $I_i$. Evaluating the literal expression yields $(R + 1) \cdot I_R$, which
   fails to identify the first matching record whenever an earlier record does not match
   (proved in `Papers.arxiv_1512_03498.literal_prefixSum_typo_counterexample`). The
   formalization uses the intended prefix sum $S_R = \sum_{j \le R} I_j$ (`prefixMatchCount`).
2. **Counter bit-width in $I'_R$ (Sec. III, Eq. (3), `arXiv:1512.03498v1`)**:
   The second indicator formula reuses the column bit-width `size` as the number of bits
   compared between $\eta = \varepsilon_{pk}(n)$ and $S_R$. When the table has
   $m \ge 2^{\text{size}}$ rows, modulo-$2^{\text{size}}$ wrap-around assigns $I'_R = 1$ to
   multiple matching rows so $R_S$ mixes distinct records (proved for `size = 1`, `m = 3`,
   `n = 1` in `Papers.arxiv_1512_03498.literal_colWidth_counter_overflow_counterexample`).
   The formalization separates the counter bit-width `countBits` and establishes sharp
   correctness under `m < 2 ^ countBits` and `n < 2 ^ countBits`.
3. **Parity congruence and rounding in Section IV (Sec. IV.B–C, `arXiv:1512.03498v1`)**:
   Section IV.B states that $m'$ is a random $N$-bit integer with the same parity as $m$, written
   shorthand as $m' = m \% 2$; this is formalized as congruence `(e : ZMod 2) = m`
   (`IsValidCiphertext`). Section IV.C writes $\mathrm{LSB}(\sum_i s_i \cdot z_i)$ without an
   explicit rounding symbol even though $z_i = c \cdot y_i \bmod 2 \in [0, 2) \subset \mathbb{Q}$;
   consistent with Dijk–Gentry–Halevi–Vaikuntanathan [5] and Gentry [6], `squashedDecrypt`
   rounds $\sum_i s_i z_i$ to the nearest integer via `round` before taking parity modulo `2`
   (`squashedDecrypt_correct`).
