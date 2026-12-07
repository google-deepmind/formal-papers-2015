# About special elements in quaternion algebras over finite fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Diana Savin, *"About special elements in quaternion algebras over finite
fields"* (`arXiv:1510.00318`).

## Formalization Notes

All citations refer to the compiled LaTeX source (`main.tex`, strictly before `\end{document}`) of
Diana Savin, *"About special elements in quaternion algebras over finite fields"*,
`arXiv:1510.00318` (submitted 2015-10-01, updated 2016-03-30).

### Statement Discrepancies

#### 1. Missing odd-entry-point hypothesis in Theorem 2.2(ii) (`main.tex`, lines 263 and 267, `arXiv:1510.00318`)

- **Compiled statement and proof claim**: Theorem 2.2(ii) states that for every prime $p > 5$,
  there are $4$ Fibonacci quaternions that are zero divisors and $k(p) - 4$ Fibonacci quaternions
  that are invertible in $\mathbb{H}_{\mathbb{Z}_p}(-1,-1)$. Its proof opens with *"Since
  $z(p)$ is an odd number..."* (`main.tex`, line 267).
- **Note**: The entry point $z(p)$ is even for many primes $p > 5$ (the smallest example
  being $p = 7$, where $z(7) = 8$ and $k(7) = 16$). Whenever $z(p)$ is even and $p > 5$, $z(p)$
  cannot divide the odd integer $2n + 3$, so no Fibonacci quaternion $F_n$ has norm zero in
  $\mathbb{Z}_p$. Consequently, all $k(p)$ distinct Fibonacci quaternions in
  $\mathbb{H}_{\mathbb{Z}_p}(-1,-1)$ are invertible ($0$ zero divisors and $k(p)$ units).
  Note that Theorem 2.2(i) remains valid for all $p > 5$ under exact multiplicative or rational
  arithmetic because both sides of the equivalence are false when $z(p)$ is even.
- **Counterexample witness (`Errata.lean`)**: `Papers.arxiv_1510_00318.fibEntryPoint_seven`
  (`fibEntryPoint 7 = 8`), `Papers.arxiv_1510_00318.pisanoPeriod_seven` (`pisanoPeriod 7 = 16`),
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_not_mem_nonZeroDivisors` (`= 0 ≠ 4`),
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_isUnit` (`= 16 ≠ 12`), and
  `Papers.arxiv_1510_00318.exists_prime_gt_five_theorem_two_two_ii_counterexample`.
- **Amended theorem (`FibQuaternions.lean`)**:
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_gt_five` and
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_gt_five` (together with the separated
  branches
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint`,
  and `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_even_fibEntryPoint`) prove that for
  $p > 5$, the counts are $(4, k(p) - 4)$ when $z(p)$ is odd and $(0, k(p))$ when $z(p)$ is even.

#### 2. Characteristic `p = 2` in the Section 2 introduction and Proposition 2.1(ii) proof (`main.tex`, lines 214–215 and 222, `arXiv:1510.00318`)

- **Compiled text**: The Section 2 introduction asserts that $\mathbb{H}_{\mathbb{Z}_p}(-1,-1)$
  is isomorphic to $M_2(\mathbb{Z}_p)$ for every prime $p$ (`main.tex`, lines 214–215), and the
  proof of Proposition 2.1(ii) applies Theorem 1.2 ($p^3 + p^2 - p$ zero divisors, stated in
  Section 1 for odd primes $p$) at $p = 2$ to claim that $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$ has
  $10$ zero divisors (`main.tex`, line 222).
- **Note**: In characteristic $2$, $-1 = 1$ in $\mathbb{Z}_2$, so $ij = k = -k = ji$ and
  $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$ is a commutative ring of order $16$. It cannot be isomorphic
  to the noncommutative ring $M_2(\mathbb{Z}_2)$. Moreover, the norm $x_1^2 + x_2^2 + x_3^2 + x_4^2
  = (x_1 + x_2 + x_3 + x_4)^2$ vanishes on exactly $8$ elements of $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$
  ($7$ nonzero zero divisors and $0$), leaving $8$ units—not $10$ zero divisors. The statement of
  Proposition 2.1(ii) itself ($1$ zero-divisor and $2$ invertible Fibonacci quaternions in
  $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$) remains true.
- **Counterexample witness (`Errata.lean` and `QuaternionStructure.lean`)**:
  `Papers.arxiv_1510_00318.hamilton_zmod_two_comm`,
  `Papers.arxiv_1510_00318.isEmpty_ringEquiv_matrix_zmod_two`,
  `Papers.arxiv_1510_00318.exists_prime_not_ringEquiv_matrix`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_two` (`= 8`),
  `Papers.arxiv_1510_00318.natCard_units_hamilton_zmod_two` (`= 8`), and
  `Papers.arxiv_1510_00318.exists_prime_not_card_zeroDivisors_formula`.
- **Amended statements (`QuaternionStructure.lean`)**:
  `Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod` and
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod` explicitly require
  `p ≠ 2`, while `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_two`
  records the exact $p = 2$ count.

### Conventions and Minor Typographical Notes

- **Typographical slips in Propositions 2.2 and 2.3 proofs (`main.tex`, lines 232 and 241)**: the
  printed proofs write $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$ where the ambient rings are
  $\mathbb{H}_{\mathbb{Z}_3}(-1,-1)$ (with $81$ elements and $33$ zero divisors) and
  $\mathbb{H}_{\mathbb{Z}_5}(-1,-1)$ (with $625$ elements and $145$ zero divisors). The
  proposition statements themselves are unaffected.
- **Exact rational/integer division in Theorems 2.2(i), 3.1, and 3.2**: Lean's natural-number
  division `/` truncates downward, which would make `((2 * 0 + 1) * z(7) - 1) / 2 - 1 = 2` hold
  spuriously at $p = 7$ even though `fibQuat (ZMod 7) 2` is a unit
  (`Papers.arxiv_1510_00318.fibQuat_zmod_seven_natDiv_hazard` in `Errata.lean`). We formalize
  Theorems 2.2(i), 3.1, and 3.2 using both exact integer multiplication and exact equality in `ℚ`.
- **Base index `n = 0` in Section 3**: Propositions 3.2–3.4 and Theorems 3.1–3.2 are stated in the
  source for positive integers $n \ge 1$; the formalization verifies that all of them remain valid
  for all $n \in \mathbb{N}$ (including $n = 0$).

## Source & Attribution

- **Title**: About special elements in quaternion algebras over finite fields
- **Author**: Diana Savin
- **Copyright**: Copyright © 2015 Diana Savin (retained under the Creative Commons Attribution
  4.0 International license; no separate verbatim copyright notice appears in the compiled LaTeX
  source).
- **Source**: <https://arxiv.org/abs/1510.00318> (`arXiv:1510.00318v2`, submitted 2015-10-01,
  updated 2016-03-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided as-is and without warranties as set
  forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all Lean modules under
  `Papers/arxiv_1510_00318/`, together with `README.md` and `## Formalization Notes`) is an
  AI-generated adapted work translating and formalizing the mathematical statements and proofs of
  `arXiv:1510.00318` in Lean 4, with explicit statement repairs and counterexample witnesses
  documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- **Formalized manuscript**: `arXiv:1510.00318` (all compiled content strictly before
  `\end{document}` in `main.tex`, updated 2016-03-30).
- **Foundational verification**: Every theorem in `Papers.arxiv_1510_00318` is proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms or
  external conjectures are assumed.
- **Discrepancies and repairs**: Two compiled-source statements in `arXiv:1510.00318` admit
  counterexamples and are formalized in amended form alongside explicit counterexamples in
  [Errata.lean](Papers/arxiv_1510_00318/Errata.lean) and `## Formalization Notes`:
  1. **Theorem 2.2(ii) (`p > 5`)**: The claim of `4` zero-divisor and `k(p) - 4` invertible
     Fibonacci quaternions in $\mathbb{H}_{\mathbb{Z}_p}(-1,-1)$ requires `Odd (fibEntryPoint p)`.
     When `Even (fibEntryPoint p)` (beginning at `p = 7`, where `fibEntryPoint 7 = 8` and
     `pisanoPeriod 7 = 16`), there are `0` zero-divisor Fibonacci quaternions and `pisanoPeriod p`
     invertible ones.
  2. **Characteristic `p = 2`**: The Section 2 introduction states that
     $\mathbb{H}_{\mathbb{Z}_p}(-1,-1) \cong M_2(\mathbb{Z}_p)$ for every prime $p$, and the proof
     of Proposition 2.1(ii) applies Theorem 1.2 ($p^3 + p^2 - p$ zero divisors) at $p = 2$ to get
     $10$ zero divisors. For all odd primes `p ≠ 2`, the matrix isomorphism and `p^3 + p^2 - p`
     count hold; at `p = 2`, $\mathbb{H}_{\mathbb{Z}_2}(-1,-1)$ is commutative, not ring-isomorphic
     to $M_2(\mathbb{Z}_2)$, and has `8` zero divisors (`7` nonzero) and `8` units.
- **Exact division and index generality**: Theorems 2.2(i), 3.1, and 3.2 are formalized using
  both exact integer multiplication (`2 * n + 3 = (2 * l + 1) * z(p)` / `2 * n + 1 = ...`) and
  exact rational equality in `ℚ`, avoiding truncated natural-number division. Propositions 3.2–3.4
  and Theorems 3.1–3.2 are proved for all `n : ℕ` (including `n = 0`).

## Module Structure & Source Correspondence

| Module | Paper sections & results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_1510_00318/Defs.lean) | Field zero-divisors/units, `F_n`, `G^{p,q}_n`, Props 1.1–1.5, Prop 1.7, Def 1.1, Remarks 1.1–1.3 | `Papers.arxiv_1510_00318.fibQuat`, `Papers.arxiv_1510_00318.genFibLucasQuat`, `Papers.arxiv_1510_00318.fibEntryPoint`, `Papers.arxiv_1510_00318.pisanoPeriod`, `Papers.arxiv_1510_00318.prime_of_prime_fib`, `Papers.arxiv_1510_00318.fib_dvd_of_dvd`, `Papers.arxiv_1510_00318.prime_dvd_fib_iff`, `Papers.arxiv_1510_00318.pisanoPeriod_of_odd_fibEntryPoint` |
| [QuaternionStructure.lean](Papers/arxiv_1510_00318/QuaternionStructure.lean) | Division vs. split (`ℍ[ℝ]` vs. `ℍ[ZMod p]`), odd-prime splitting `ℍ[ZMod p] ≃ₐ M₂(ZMod p)`, Thm 1.2, Prop 1.6, `fibQuat` range bijection | `Papers.arxiv_1510_00318.isDivision_hamilton_real`, `Papers.arxiv_1510_00318.not_isDivision_hamilton_zmod`, `Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod`, `Papers.arxiv_1510_00318.isEmpty_ringEquiv_matrix_zmod_two`, `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod`, `Papers.arxiv_1510_00318.normSq_fibQuat`, `Papers.arxiv_1510_00318.fibQuatRangeEquiv` |
| [SunCongruence.lean](Papers/arxiv_1510_00318/SunCongruence.lean) | Thm 1.1 (Sun–Sun 1992 congruence mod `p ∉ {2, 5}`) and `p ≡ 13, 17 (mod 20)` specialization | `Papers.arxiv_1510_00318.sunFibIndex`, `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_one`, `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_three`, `Papers.arxiv_1510_00318.fib_sunFibIndex_zmod`, `Papers.arxiv_1510_00318.dvd_fib_add_one_div_two_of_mod_twenty` |
| [FibQuaternions.lean](Papers/arxiv_1510_00318/FibQuaternions.lean) | Sec 2: Props 2.1–2.3 (`p = 2, 3, 5`), Thm 2.1 (`p ≡ 13, 17 mod 20`), Thm 2.2(i)–(ii) (`p > 5` repaired) | `Papers.arxiv_1510_00318.fibQuat_zmod_two_not_mem_nonZeroDivisors_iff`, `Papers.arxiv_1510_00318.natCard_range_fibQuat_three_not_mem_nonZeroDivisors`, `Papers.arxiv_1510_00318.natCard_range_fibQuat_five_not_mem_nonZeroDivisors`, `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_of_mod_twenty`, `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_rat`, `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_gt_five` |
| [GenFibLucasQuaternions.lean](Papers/arxiv_1510_00318/GenFibLucasQuaternions.lean) | Sec 3: Prop 3.1 (norm), Props 3.2–3.4 (`r = 2, 3, 5`), Thm 3.1 (`r = p ≠ q`), Thm 3.2 (`r = q ≠ p`) | `Papers.arxiv_1510_00318.normSq_genFibLucasQuat`, `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_zero_one`, `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_three_not_mem_nonZeroDivisors`, `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_one`, `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_rat`, `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_rat` |
| [Errata.lean](Papers/arxiv_1510_00318/Errata.lean) | Counterexamples for `p = 7` (Thm 2.2(ii)) and `p = 2` (Sec 2 intro & Prop 2.1(ii) proof) | `Papers.arxiv_1510_00318.exists_prime_gt_five_theorem_two_two_ii_counterexample`, `Papers.arxiv_1510_00318.fibQuat_zmod_seven_natDiv_hazard`, `Papers.arxiv_1510_00318.exists_prime_not_ringEquiv_matrix`, `Papers.arxiv_1510_00318.exists_prime_not_card_zeroDivisors_formula` |
