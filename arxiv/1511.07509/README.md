# Formalization of `arXiv:1511.07509`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Diana Savin, *"About split quaternion algebras over quadratic fields and symbol algebras of degree $n$"* (`arXiv:1511.07509v2`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Formalization Notes

Recorded against the staged source `main.tex` (`arXiv:1511.07509v2`, submitted 2015-11-23, updated 2016-10-23). All items below correspond strictly to compiled text before `\end{document}` and are backed by machine-checked counterexamples and adjusted formulations in `Papers/arxiv_1511_07509/`.

---

### 1. Theorem 4.1 & Remark 4.1 (`main.tex`, L215–216, L230, L251–252): quantifier `∀ l ∈ ℕ, l ∣ n` includes `l = 1`

- **Compiled paper statement**: Theorem 4.1 states *"Then there is an integer $\alpha$ not divisible by $p$, $\alpha$ is not a $l$ power residue modulo $p$, for $(\forall)\, l \in \mathbb{N}, l \mid n$"* (repeated in the proof at L230 and Remark 4.1 at L251–252).
- **Note**: Since $1 \mid n$ for every $n \in \mathbb{N}$ and every residue $\overline{\alpha} \in \mathbb{F}_p$ satisfies $\overline{\alpha}^1 = \overline{\alpha}$, the literal universal quantifier over all $l \in \mathbb{N}$ with $l \mid n$ is unsatisfiable for every $p, n, \alpha$, making the existence claim false and the subsequent claims (i)–(ii) vacuously true.
- **Disproof of literal statement**: `Papers.arxiv_1511_07509.erratum_thm_4_1_literal_vacuous` (`Papers/arxiv_1511_07509/SymbolNonSplitting.lean`) proves `¬ ∀ l : ℕ, l ∣ n → ∀ x : ZMod p, x ^ l ≠ (α : ZMod p)` for all `p, n, α`.
- **Amended formalization**: `IsNonPowerResidue p n α` requires `¬ (p : ℤ) ∣ α` and `∀ l : ℕ, 1 < l → l ∣ n → ∀ x : ZMod p, x ^ l ≠ (α : ZMod p)` (shown equivalent to quantifying over prime divisors `q ∣ n` in `isNonPowerResidue_iff_forall_prime`). Existence is proved in `thm_4_1_exists_alpha` (lifting a generator of $(\mathbb{Z}/p\mathbb{Z})^\times$), and parts (i)–(ii) hold for every such $\alpha$ in `thm_4_1_i`, `thm_4_1_ii`, and `thm_4_1`.

---

### 2. Theorem 2.1 (`main.tex`, L130–131): "prime of $F$" must include archimedean places

- **Compiled paper statement**: Theorem 2.1 (citing [Lin; 12]) states *"there is an embedding of $K$ into $H_F$ if and only if no prime of $F$ which ramifies in $H_F$ splits in $K$."*
- **Discrepancy / clarification**: In standard number-theoretic usage (matching [Lin; 12]), *"prime of $F$"* means *place* (both finite prime ideals and archimedean places). Under the narrower reading restricted strictly to finite prime ideals of $\mathcal{O}_F$ (as in Section 3's usage *"prime positive integer"*), the equivalence is false: over $F = \mathbb{Q}$, Hamilton's quaternion algebra $H_{\mathbb{Q}}(-1, -1)$ ramifies at $2$ and $\infty$; in $K = \mathbb{Q}(\sqrt{2})$, the finite prime $2$ ramifies (so no finite ramified prime splits in $K$), yet the real archimedean place $\infty$ splits into two real embeddings and $\mathbb{Q}(\sqrt{2})$ does not embed into $H_{\mathbb{Q}}(-1, -1)$.
- **Formalization & counterexample**: `thm_2_1_quadratic_embedding_iff_no_ramified_place_splits` (`Papers/arxiv_1511_07509/Preliminaries.lean`) states the exact condition over both finite and archimedean places, and `erratum_thm_2_1_infinite_place_necessary` proves the concrete finite-places-only counterexample $F = \mathbb{Q}$, $K = \mathbb{Q}(\sqrt{2})$, $H_{\mathbb{Q}}(-1, -1)$.

---

### 3. Section 3 Proof of Theorem 3.1 (`main.tex`, L163–168, L178–179, L183, L200): archimedean restriction column for $d > 0$ and quaternion algebra base field

- **Compiled paper text**: In the proof of Theorem 3.1 (which holds for all squarefree $d \neq 0, 1$ with $d \not\equiv 1 \pmod 8$, including $d > 0$), the commutative diagram displays $\bigoplus_P \mathrm{Br}(\mathbb{Q}(\sqrt{d})_P) \cong \bigoplus_P \mathbb{Q}/\mathbb{Z}$ on the bottom row and $\bigoplus_p \varphi_p \oplus 0$ on the middle vertical arrow (`main.tex`, L163–168). Moreover, L178–179 (and L183, L200) write *"Let $\Delta$ denote the discriminant of the quaternion algebra $H_{\mathbb{Q}(\sqrt{d})}(p, q)$. It is known that a prime positive integer $p'$ ramifies in $H_{\mathbb{Q}(\sqrt{d})}(p, q)$ if $p' \mid 2\Delta$ [implying] $p' \mid 2pq$."*
- **Note**:
  1. The displayed zero archimedean restriction map holds for imaginary quadratic fields ($d < 0$), where every infinite place of $\mathbb{Q}(\sqrt{d})$ is complex (`infiniteInvAt_eq_zero_of_neg_radicand`). For real quadratic fields ($d > 0$), $\mathbb{Q}(\sqrt{d})$ has two real places contributing $(\mathbb{Z}/2\mathbb{Z})^2$, and the restriction map at $\infty$ is diagonal rather than zero.
  2. The algebra whose ramified rational primes satisfy $p' \mid 2pq$ (resp. $p' \mid 2q$, $p' \mid 2\alpha p$) is the rational quaternion algebra $H_{\mathbb{Q}}(p, q)$ (resp. $H_{\mathbb{Q}}(2, q)$, $H_{\mathbb{Q}}(\alpha, p)$), whereas $H_{\mathbb{Q}(\sqrt{d})}(p, q)$ is split over $\mathbb{Q}(\sqrt{d})$ under the theorem's hypotheses.
- **Counterexample & proof repair**: `erratum_sec_3_real_quadratic_archimedean_nonzero` (`Papers/arxiv_1511_07509/QuaternionSplitting.lean`) exhibits the real quadratic field $K = \mathbb{Q}(\sqrt{3})$ ($d = 3 > 0$, squarefree, $3 \not\equiv 1 \pmod 8$), proving that the restriction of $[H_{\mathbb{Q}}(-1, -1)]$ to a real place of $K$ has nonzero archimedean invariant, and that $H_{\mathbb{Q}(\sqrt{3})}(7, 47)$ is split over $K$ while $H_{\mathbb{Q}}(7, 47)$ ramifies at $2$ and $7$ (and is unramified at $47$, since $(7/47) = +1$; the theorem verifies ramification at $7$ explicitly, and `remark_3_1_quat_7_47_Qsqrt3` verifies $(7, 47)_{47} = +1$). In Theorem 3.1 and Corollary 3.1, $q \ge 3 > 0$ (and $p \ge 3 > 0$) forces $H_{\mathbb{Q}}(p, q)$, $H_{\mathbb{Q}}(2, q)$, and $H_{\mathbb{Q}}(\alpha, p)$ to split over $\mathbb{R}$, so their archimedean invariants vanish at every infinite place of $\mathbb{Q}(\sqrt{d})$ regardless of the sign of $d$ (`thm_3_1_i`, `thm_3_1_ii`, `cor_3_1`).

## Source & Attribution

- **Title**: *About split quaternion algebras over quadratic fields and symbol algebras of degree $n$*
- **Author(s)**: Diana Savin
- **Copyright**: Copyright © 2015 Diana Savin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.07509v2 (`arXiv:1511.07509v2`, submitted `2015-11-23`, updated `2016-10-23`); arXiv math.NT (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Supporting `PaperLib/` Modules

Two paper-independent, universe-polymorphic library modules were added to `PaperLib/` under standard Lean axioms:

1. `PaperLib/NumberTheory/NumberField/KummerDiscriminant.lean`: Kummer ratio homomorphisms `NumberField.kummerRatioHom`, quotient order-$n$ irreducibility and cyclicity criteria modulo $n$-th powers, integral relative discriminant divisibility $\mathfrak{d}(\mathcal{O}_L/\mathcal{O}_K) \mid (n^n a^{n-1})$, and unramifiedness away from $na$.
2. `PaperLib/Algebra/CentralSimple/SymbolSplitting.lean`: opposite/root-inversion/base-change symmetries, prime-degree split-or-division dichotomy (and degree-$4$ counterexample), cohomological Brauer–Kummer identification, the Steinberg relation, Albert's norm-splitting criteria, and real classification for `Algebra.CyclicSymbolAlgebra` and `Algebra.cyclicSymbolBrauer`.

## Paper Modules (`namespace Papers.arxiv_1511_07509`)

- `Papers/arxiv_1511_07509/Preliminaries.lean`: Sections 1–2 (quaternion & symbol central simplicity, division-ring characterization, Brauer equivalence, Lemma 2.1, ABHN exact sequence, Remark 2.1, Proposition 2.1, Theorem 2.1, and the finite-places-only counterexample).
- `Papers/arxiv_1511_07509/QuaternionSplitting.lean`: Section 3 (scalar extension & odd-degree splitting invariance, quadratic Brauer restriction diagram, Theorem 3.1(i)–(ii) and concrete witness, Remark 3.1 worked examples and non-necessity counterexamples, $H(11, 47)$ intro example, Corollary 3.1 and concrete witness, and real-quadratic diagram counterexample).
- `Papers/arxiv_1511_07509/SymbolNonSplitting.lean`: Section 4 (Theorem 4.1(i)–(ii) with degree-$3$ and degree-$4$ witnesses, literal $l = 1$ vacuity disproof, and Remark 4.1's $(p, n, \alpha) = (7, 6, 2)$ factorization example and composite-degree dichotomy failure).

## Source-to-Lean Fidelity Table

| Paper Item | Source Location | Lean Declaration(s) | File | Axioms | Status | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Sec. 1 Quaternion & symbol CSA properties | `main.tex` L78–91 | `quat_isCentralSimple`, `symbol_isCentralSimple` | `Preliminaries.lean` | Standard Lean axioms | Exact | Uses canonical `ℍ[K, a, b]` and `Algebra.CyclicSymbolAlgebra m a b ζ`. |
| Sec. 2 Division ring vs. no zero divisors & Brauer equivalence | `main.tex` L117–121 | `csa_isDivision_iff_noZeroDivisors`, `brauer_eq_iff_tensor_matrix` | `Preliminaries.lean` | Standard Lean axioms | Exact | Stated on canonical `TauCeti.CSA K` and `TauCeti.BrauerGroup`. |
| Lemma 2.1 (Kummer extension, Galois generator, discriminant, unramified primes) | `main.tex` L110–114 | `lemma_2_1_kummer_extension`, `kummer_splittingField_numberField`, `lemma_2_1_discriminant_and_unramified` | `Preliminaries.lean` | Standard Lean axioms | Exact | Quantifies over all roots $\alpha$ of $X^n - a$; discriminant/unramifiedness assumes $a \in \mathcal{O}_K \setminus \{0\}$ (`KummerDiscriminant`). |
| Sec. 2 ABHN exact sequence | `main.tex` L121–122 | `abhn_exact_sequence` | `Preliminaries.lean` | Standard Lean axioms | Exact | Exactness of `0 → Br(K) → ⨁_v Br(K_v) → ℚ/ℤ → 0`. |
| Remark 2.1 (Prime-degree symbol dichotomy) | `main.tex` L124–126 | `remark_2_1_prime_symbol_dichotomy` | `Preliminaries.lean` | Standard Lean axioms | Exact | Backed by `PaperLib.Algebra.CentralSimple.SymbolSplitting`. |
| Proposition 2.1 (Quadratic splitting iff embedding) | `main.tex` L135–137 | `quat_isSplittingField_iff_nonempty_algEquiv_matrix`, `prop_2_1_quadratic_splits_iff_nonempty_algHom`, `prop_2_1_numberField` | `Preliminaries.lean` | Standard Lean axioms | Exact | Proved over arbitrary fields of char $\neq 2$ and specialized to number fields. |
| Theorem 2.1 (Local–global quadratic embedding) | `main.tex` L130–131 | `thm_2_1_quadratic_embedding_iff_no_ramified_place_splits`, `finitePlaceSplitsIn_iff_ncard_primesOver_eq_two`, `erratum_thm_2_1_infinite_place_necessary` | `Preliminaries.lean` | Standard Lean axioms | Clarified | Includes archimedean places ("prime" = place); counterexample proves finite places alone fail (`## Formalization Notes` §2). |
| Sec. 3 Scalar extension, odd-degree invariance & $H(11, 47)$ example | `main.tex` L145–149 | `quat_splits_over_extension_of_splits_rat`, `quat_splits_iff_of_odd_degree`, `example_sec_3_quat_11_47` | `QuaternionSplitting.lean` | Standard Lean axioms | Exact | $H_{\mathbb{Q}}(11, 47)$ non-split over $\mathbb{Q}$, split over $\mathbb{Q}(i)$. |
| Sec. 3 Brauer restriction diagram & proof ramification prose | `main.tex` L163–183, L200 | `finiteInvAt_baseChange_rat`, `brauer_local_invariant_scaling_quadratic`, `infiniteInvAt_eq_zero_of_neg_radicand`, `erratum_sec_3_real_quadratic_archimedean_nonzero` | `QuaternionSplitting.lean` | Standard Lean axioms | Clarified | Local scaling by $2$ (inert/ramified) and $1$ (split); archimedean map vanishes for $d < 0$ but can be nonzero for $d > 0$ (`## Formalization Notes` §3). |
| Theorem 3.1(i)–(ii) | `main.tex` L155–184 | `thm_3_1_i`, `thm_3_1_i_model`, `thm_3_1_ii`, `thm_3_1_ii_model`, `example_thm_3_1_ii_Qsqrt3_2_7` | `QuaternionSplitting.lean` | Standard Lean axioms | Generalizes | Proved both intrinsically and on `QuadraticAlgebra ℚ (d : ℚ) 0` for both $d < 0$ and $d > 0$; `Squarefree d` implies $d \ne 0$, and part (i) holds without $p \ne q$. |
| Remark 3.1 (Non-necessity & worked examples) | `main.tex` L188 | `remark_3_1_neg_one_iff`, `remark_3_1_neg_one_pair_iff`, `remark_3_1_quat_5_29_Qi`, `remark_3_1_quat_5_19_Qi`, `remark_3_1_quat_7_47_Qsqrt3` | `QuaternionSplitting.lean` | Standard Lean axioms | Exact | Covers $H_{\mathbb{Q}(i)}(5, 29)$, $H_{\mathbb{Q}(i)}(5, 19)$, split $H_{\mathbb{Q}(\sqrt{3})}(7, 47)$, and non-split $H_{\mathbb{Q}}(7, 47)$. |
| Corollary 3.1 | `main.tex` L196–200 | `cor_3_1`, `cor_3_1_model`, `example_cor_3_1_Qi_21_11` | `QuaternionSplitting.lean` | Standard Lean axioms | Exact | Carries explicit `α ≠ 0` from the Section 1 standing convention $a, b \in K^\ast$. |
| Theorem 4.1(i)–(ii) | `main.tex` L211–243 | `IsNonPowerResidue`, `thm_4_1_exists_alpha`, `zmod_pow_not_surjective`, `zmod_X_pow_sub_C_irreducible`, `exists_isPrimitiveRoot_padic`, `exists_algHom_cyclotomicField_padic`, `padic_kummer_unramified_and_not_mem_normGroup`, `thm_4_1_i`, `thm_4_1_ii`, `thm_4_1`, `thm_4_1_witness_three_seven`, `thm_4_1_witness_four_five`, `erratum_thm_4_1_literal_vacuous` | `SymbolNonSplitting.lean` | Standard Lean axioms | Repaired | Fixes literal `∀ l ∣ n` (which includes `l = 1`) to `1 < l ∧ l ∣ n` and proves vacuity of the literal form (`## Formalization Notes` §1); `thm_4_1_exists_alpha` lifts a primitive root mod $p$. |
| Remark 4.1 ($(7, 6, 2)$ example & composite dichotomy) | `main.tex` L246–258 | `remark_4_1_mod7_example`, `remark_4_1_four_dichotomy_fails`, `remark_4_1_composite_dichotomy_fails`, `remark_4_1_dichotomy_iff_prime` | `SymbolNonSplitting.lean` | Standard Lean axioms | Exact | Proves $X^6 - \overline{2} = (X^3 - \overline{3})(X^3 + \overline{3})$ in $\mathbb{F}_7[X]$ and proves the split-or-division dichotomy holds for degree $n \ge 3$ iff $n$ is prime. |

See `## Formalization Notes` for full details on every clarified or repaired item.
