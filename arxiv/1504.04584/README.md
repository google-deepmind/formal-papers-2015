# Diophantine Equations and Congruent Number Equation Solutions (`arXiv:1504.04584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mamuka Meskhishvili, *"Diophantine Equations and Congruent Number Equation Solutions"*, `arXiv:1504.04584v1` (`math.GM`, 2015).

## Formalization Notes

Source paper: Mamuka Meskhishvili, *"Diophantine Equations and Congruent Number Equation Solutions"*, `arXiv:1504.04584v1` (`math.GM`, 2015), https://arxiv.org/abs/1504.04584.

1. **Section 1, unnumbered display on line 123 (ordinate sign of second tangent intersection point)**:
   - *Printed statement*: States that the tangent line to $C_N : y^2 = x^3 - N^2 x$ at a nontrivial rational point $(x, y)$ meets $C_N$ in a second point
     $$\left(\left(\frac{x^2 + N^2}{2 y}\right)^2,\; \frac{(x^2 + N^2)(x^4 + N^4 - 6 x^2 N^2)}{8 y^3}\right).$$
   - *Refinement*: The printed ordinate has the opposite sign: it gives the doubled point $2P$ in the elliptic-curve group law on $C_N$, whereas the collinear second intersection point $-2P$ of the tangent line $Y - y = \frac{3 x^2 - N^2}{2 y}(X - x)$ with $C_N$ has the negated ordinate. For $N = 5$ and $(x, y) = (-4, 6)$ on $C_5$, the tangent slope is $\frac{3(-4)^2 - 5^2}{2 \cdot 6} = \frac{23}{12}$ and $X = 1681/144$, so the tangent line gives $Y = 6 + \frac{23}{12}\left(\frac{1681}{144} - (-4)\right) = 6 + \frac{51911}{1728} = \frac{62279}{1728}$; by contrast, the printed formula evaluates to $(1681/144, -62279/1728)$ ($2P$), for which $Y - 6 = -72647/1728 \neq 51911/1728$.
   - *Formalization*: Verified in `Papers.arxiv_1504_04584.tangent_sign_counterexample_five`, `Papers.arxiv_1504_04584.tangentSecondPoint`, and `Papers.arxiv_1504_04584.tangentSecondPoint_spec` (`CongruentCurve.lean`).

2. **Section 1, Fibonacci solution arithmetic properties (lines 111–118)**:
   - *Printed statement*: States that a Fibonacci solution of Eq. (2) takes the form $x = (L/K)^2$ with $2 \mid K$ and $\gcd(L, N) = 1$.
   - *Refinement*: Both properties require $(L, K)$ to be a reduced fraction ($\gcd(L, K) = 1$) and $N$ to be square-free (matching the standing convention stated in Section 5, line 708). For non-square-free $N = 24$, $x = 25 = (5/1)^2$ satisfies Eq. (2) ($25 = 5^2$, $25 + 24 = 7^2$, $25 - 24 = 1^2$) with odd reduced denominator $K = 1$.
   - *Formalization*: Proved under `Nat.Coprime L K` and `Squarefree N` in `Papers.arxiv_1504_04584.IsFibonacciRational.coprime_representation_props`, with sharpness witness `Papers.arxiv_1504_04584.not_even_den_fibonacci_twentyFour_twentyFive` (`CongruentCurve.lean`).

3. **Theorems 1–4, lines 236, 380, 518, and 747 (domain of scaling parameter $k$)**:
   - *Printed statement*: Theorems 1, 2, 3, and 4 state that all nontrivial integer solutions of systems Eq. (3), Eq. (8), Eq. (13), and Eq. (17) are given by the respective parametric formulas *"where $k$ is integer, $x$ and $z$ are nontrivial different rational solutions of arbitrary congruent number equation."*
   - *Refinement*: In the preceding derivations, $k$ arises as a nonzero rational ratio ($a / (4 N \sqrt{x z})$, or $c / (\sqrt{x z}(x + z)(x z + N^2))$ in Section 3), so $k \in \mathbb{Q} \setminus \{0\}$ rather than $k \in \mathbb{Z}$. Restricting $k$ to $\mathbb{Z}$ omits primitive integer solutions, including all six numerical examples in Sections 2–4: for instance, Section 2 Numerical Example 1 produces $(a, p, q) = (4653, 74, 23)$ for Eq. (3) from $N = 6, x = 18, z = 19602 / 47^2$ with $k = 2209 / 144 \notin \mathbb{Z}$, and any representation of $(4653, 74, 23)$ in Theorem 1 forces $4 k N^2 \in \{2209, 9801\}$, which has no solution with $k \in \mathbb{Z}$ and $N \in \mathbb{N}$.
   - *Formalization*: Rational-scaling necessity is witnessed in `Papers.arxiv_1504_04584.not_int_k_commonLegHypSqDiff_4653_74_23` (`CommonLegHypSqDiff.lean`), `Papers.arxiv_1504_04584.not_int_scale_example_six` (`CommonHypLegSqDiff.lean`), and `Papers.arxiv_1504_04584.not_exists_int_scale_example_five` (`CommonLegOtherLegSqDiff.lean`). Theorems 1–4 are formalized in both directions over $k \in \mathbb{Q} \setminus \{0\}$ alongside forward integer-$k$ corollaries.

4. **Sections 2–5, triangle non-degeneracy conditions (lines 159, 308, 452, and 605)**:
   - *Printed statement*: Restates the Pythagorean non-degeneracy condition $a_1 b_1 c_1 a_2 b_2 c_2 \neq 0$ in system variables as $a p q \neq 0, p \neq q$ (Sections 2 and 4), $c p q \neq 0, p \neq q$ (Section 3), and $a p q r s \neq 0, p \neq q, r \neq s$ (Section 5).
   - *Refinement*: Excluding zero sides in both right triangles also requires $p \neq -q$ (i.e. $p^2 \neq q^2$, and $r^2 \neq s^2$ in Section 5) so that $p^2 - q^2 \neq 0$, as well as $(p^2 - q^2)^2 \neq a^2$ in Theorem 1 (needed for $b_2 \neq 0$; e.g. $(a, p, q) = (3, 2, 1)$ satisfies Eq. (3) with $b_2 = 0$) and $c^2 \neq (p^2 + q^2)^2$ in Theorem 2 (needed for $b_1 \neq 0$; the Euclid family $c = \pm (p^2 + q^2)$ satisfies Eq. (8) with $b_1 = 0$).
   - *Formalization*: Explicit guards are included in the system predicates and converse theorems, with boundary characterizations in `Papers.arxiv_1504_04584.hypotenuse_diff_zero_of_eq_neg`, `Papers.arxiv_1504_04584.degenerate_second_leg_iff_eq_abs` (`CommonLegHypSqDiff.lean`), and `Papers.arxiv_1504_04584.commonHypLegSqDiff_degenerate_euclid_family` (`CommonHypLegSqDiff.lean`).

5. **Section 3, Eq. (9) (line 318) and Eq. (11) (line 348)**:
   - *Printed statement*: Eq. (9) prints $(p^2 - q^2)/a = 2\zeta/(1 + \zeta^2)$ with denominator $a$ in the second fraction; Eq. (11) writes $(\xi, \zeta) = (\sqrt{x z}/N, \sqrt{z/x})$.
   - *Refinement*: Section 3 has common hypotenuse $c$ (not $a$), as confirmed by Eq. (10) on lines 329–330. Furthermore, substituting $(\xi, \zeta) = (\sqrt{x z}/N, \sqrt{z/x})$ literally into Eq. (10) negates $q^2$; swapping $\xi \leftrightarrow \zeta$ (i.e. $\xi = \sqrt{z/x}$, $\zeta = \sqrt{x z}/N$) recovers the positive $q^2$ display on lines 358–360.
   - *Formalization*: Formalized with denominator $c$ and swapped $(\xi, \zeta)$ in `Papers.arxiv_1504_04584.exists_unitCircle_params`, `Papers.arxiv_1504_04584.sq_formulas_of_unitCircle_params`, and `Papers.arxiv_1504_04584.sq_formulas_of_congruent_substitution` (`CommonHypLegSqDiff.lean`).

6. **Section 4, Eq. (16) (line 533), transitional remark (line 540), Numerical Example 2 (lines 557–564), and Section 5 display (line 760)**:
   - *Refinement*: In Eq. (16) (line 533) and the matching display in Section 5 (line 760), subtracting $p^2$ and $q^2$ (resp. $r^2$ and $s^2$) yields $2 k N (z - x)$ rather than the printed $2 k N (x - z)$, affecting only the sign before squaring. In Section 4 Numerical Example 2 (lines 557–564), $x = 833/4^2, z = 153/2^2$ with $k = 64/289$ yields $(p, q) = (9, 17)$ directly and $(17, 9)$ upon swapping $(x, z)$ (`Papers.arxiv_1504_04584.commonLegOtherLegSqDiff_example_thirtyFour`). Additionally, regarding the informal remark on line 540, the Section 2–3 pair $N = 6, x = 18, z = 19602/47^2$ does yield an integer solution of Eq. (13) via Theorem 3 with $k = 47^2/72$, namely $(a, p, q) = (9306, 46, 74)$ ($9306^2 + (46^2 + 74^2)^2 = 12010^2$, $9306^2 + (46^2 - 74^2)^2 = 9894^2$).

7. **Section 5, Theorems 4–5 ordering (`q^2 < p^2`), Eq. (17)–Eq. (27) sign alignment, and Eq. (28) (line 813)**:
   - *Converse ordering ($q^2 < p^2$)*: Any literal Eq. (26) representation has $p^2 - q^2 = 2 k N (x + z) > 0$ (as $x, z > N$ and $k > 0$), so $q^2 < p^2$ is necessary for the converse theorems (`Papers.arxiv_1504_04584.exists_congruentPair_of_simultaneousSqDiff`, `Papers.arxiv_1504_04584.exists_congruentPair_of_biquadratic_with_prod_eq`); swapping $p \leftrightarrow q$ preserves Eqs. (17) and (27) and restores $q^2 < p^2$.
   - *Sign alignment ($p q = \pm r s$)*: System Eq. (17) is algebraically equivalent to $p^4 + q^4 - a^2 = r^4 + s^4$ together with $p q = \pm r s$ (`Papers.arxiv_1504_04584.simultaneousSqDiff_iff_biquadratic_pm`); forward Theorem 5 (`Papers.arxiv_1504_04584.biquadratic_with_prod_eq_of_congruentPair`) therefore includes the sign-alignment guard $0 \le (p q)(r s)$ selecting $p q = +r s$ (negating $s$ preserves Eqs. (17) and (26) while flipping the sign of $r s$).
   - *Printed exponent in Eq. (28)*: Line 813 prints $p^4 + q^4 - a^2 = r^4 + s^2$ instead of $r^4 + s^4$, contradicting Eq. (27) (line 798), the text on line 805 (*"the first equation in system (27)"*), and the examples on lines 836–837. Under the literal exponent $s^2$, $(p, q, r, s, a) = (8, 3, 1, 24, 60)$ satisfies $a p q r s \neq 0$, $p^2 \neq q^2$, $r^2 \neq s^2$, $p q = 24 = r s$, and $8^4 + 3^4 - 60^2 = 577 = 1^4 + 24^2$, whereas Eq. (26) always yields $p^4 + q^4 - a^2 = r^4 + s^4$ ($1^4 + 24^4 = 331777 \neq 577$). Proved in `Papers.arxiv_1504_04584.biquadratic_literal_exponent_counterexample`, with Theorem 5 formalized for $r^4 + s^4$ (`SimultaneousSqDiff.lean`).

## Source & Attribution

- **Title**: *Diophantine Equations and Congruent Number Equation Solutions*
- **Author(s)**: Mamuka Meskhishvili
- **Copyright**: Copyright © 2015 Mamuka Meskhishvili (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1504.04584 (`arXiv:1504.04584v1`); arXiv math.GM (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, Theorems 1–5, and all ten numerical examples from `arXiv:1504.04584v1` are formalized inside `namespace Papers.arxiv_1504_04584` on canonical `Mathlib` and `TauCeti` carriers (`WeierstrassCurve.shortCurve`, `Rat.squarefreePart`, `Squarefree`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Formalization notes and boundary witnesses are recorded in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `CongruentCurve.lean` (`Papers.arxiv_1504_04584.CongruentCurve`) | Section 1 (Eqs. (1)–(2)) | Rational points on $C_N : y^2 = x^3 - N^2 x$, Fibonacci conditions `IsFibonacciRational` and right triangles of area $N$, reduced-fraction parity and coprimality properties, tangent/secant intersections on $C_N$, and square-free curve lift `exists_congruentCurve_pair_of_mul_sub_sq`. |
| `CommonLegHypSqDiff.lean` (`Papers.arxiv_1504_04584.CommonLegHypSqDiff`) | Section 2 (Eqs. (3)–(7), Theorem 1) | System $(p^2 \pm q^2)^2 - a^2 = \square_{1,2}$, unit-hyperbola parametrization, Theorem 1 (both directions over $k \in \mathbb{Q}^\times$, integer-$k$ corollary, and non-integer-$k$ witness at $(4653, 74, 23)$), right-triangle sides, and Numerical Examples 1–2 ($N = 6, 34$). |
| `CommonHypLegSqDiff.lean` (`Papers.arxiv_1504_04584.CommonHypLegSqDiff`) | Section 3 (Eqs. (8)–(12), Theorem 2) | System $c^2 - (p^2 \pm q^2)^2 = \square_{1,2}$, unit-circle parametrization, Theorem 2 (both directions over $k \in \mathbb{Q}^\times$ and integer-$k$ corollary), right-triangle sides, and Numerical Examples 1–2 ($N = 6, 34$). |
| `CommonLegOtherLegSqDiff.lean` (`Papers.arxiv_1504_04584.CommonLegOtherLegSqDiff`) | Section 4 (Eqs. (13)–(16), Theorem 3) | System $a^2 + (p^2 \pm q^2)^2 = \square_{1,2}$, unit-hyperbola parametrization, Theorem 3 (both directions over $k \in \mathbb{Q}^\times$ and integer-$k$ corollary), right-triangle sides, and Numerical Examples 1–2 ($N = 5, 34$). |
| `SimultaneousSqDiff.lean` (`Papers.arxiv_1504_04584.SimultaneousSqDiff`) | Section 5 (Eqs. (17)–(28), Theorems 4–5) | System $(p^2 \pm q^2)^2 - a^2 = (r^2 \pm s^2)^2$, intersection uniqueness ($N_1 = N_2, x_1 = x_2, z_1 = z_2, k_1 = k_2$), Theorem 4, Fibonacci-pair integer construction, equivalence with $p^4 + q^4 - a^2 = r^4 + s^4, pq = rs$, Theorem 5 (with counterexample to literal $s^2$), Dickson's biquadratic sums, and Numerical Examples. |
