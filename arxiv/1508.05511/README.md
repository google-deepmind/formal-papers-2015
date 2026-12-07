# General Néron Desingularization for One-Dimensional Local Domains (`arXiv:1508.05511` `v1`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrian Popescu and Dorin Popescu, *"A method to compute the General Neron Desingularization in the frame of one dimensional local domains"*, `arXiv:1508.05511` (`v1`, submitted 2015-08-22), inside `Papers.arxiv_1508_05511`.

## Formalization Notes

### Statement and Computational Discrepancies in `arXiv:1508.05511` (`v1`)

All entries below reference the compiled source of Adrian Popescu and Dorin Popescu, *"A method to compute the General Neron Desingularization in the frame of one dimensional local domains"*, `arXiv:1508.05511` (`v1`, `main.tex`). Each entry includes a compiling Lean 4 counterexample on genuine intended-domain rings together with a proved amended formulation.

---

### 1. Section 3, Example 19, Geometric Series Bound (`main.tex:495`)

* **Note**: In Example 19 (`main.tex:495`), the text states $\theta_4^{-2} = \sum_{j=1}^e (1 - \theta_4^2)^j$ for some $e \gg 0$ when $1 - \theta_4^2$ is nilpotent in $\bar{A}[a_1, a_2, a_3, a_4]$. Starting the summation at $j = 1$ omits the constant term $j = 0$, so the sum equals $(1 - \theta_4^2) \theta_4^{-2} = \theta_4^{-2} - 1 \neq \theta_4^{-2}$ in any nontrivial commutative ring whenever $(1 - \theta_4^2)^e = 0$ and $\theta_4^2$ is a unit (in particular on $\bar{A}_{16}[a_1, a_2, a_3, a_4]$ with $\theta_4^2 = (1 + a_2 x_2^2)^2$ and $e = 6$). The valid index range is $j = 0, \dots, e - 1$.
* **Compiling counterexamples** (`Papers/arxiv_1508_05511/Section3Ex15Ex16.lean`):
  * `ex16_printed_geom_sum_ne_inv` (general nontrivial ring statement),
  * `ex16_printed_geom_sum_ne_inv_intended` (concrete witness on $\bar{A}_{16}[a_1, a_2, a_3, a_4]$).
* **Amended statement** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `ex16_isUnit_of_isNilpotent_one_sub` (sum over `Fin e`, i.e. $0 \le j < e$).

---

### 2. Section 4, Theorem 20 (`main.tex:558-563`)

* **Note**: Theorem 20 allows any $c, e \in \mathbb{N}$ without assuming $1 \le c$. When $c = 0$, the target quotient $A / m^c = A / m^0$ is the zero ring, so the congruence $v' \equiv v \pmod{m^0}$ imposes no condition while the existence of an $A$-algebra morphism $v : B \to A / m^{2e}$ with $(v(MN)) \supseteq m^e / m^{2e}$ does not imply the existence of a lift $v' : B \to \hat{A}$. Specifically:
  * For $e = 0, c = 0$, $A / m^0 = 0$ admits $v : A[Y]/(Y^2 + 1) \to A/m^0$ trivially, whereas $Y^2 + 1 = 0$ has no root in $\hat{A} = \mathbb{Q}\llbracket X \rrbracket$.
  * For $e = 1, c = 0$, over $A = \mathbb{Q}\llbracket X \rrbracket$, $f = Y^2 + X Y + X^2$ admits $v : A[Y]/(f) \to A / m^2$ ($Y \mapsto 0$) with $(v(\partial f / \partial Y)) = (X) = m / m^2$, yet $Y^2 + X Y + X^2$ has no root in $\hat{A} = \mathbb{Q}\llbracket X \rrbracket$ (in the proof at `main.tex:575-578`, $b \in m^c = m^0 = A$ gives $\beta' : E_{s's''} \to A / m^0 = 0$, to which Hensel lifting does not apply).
* **Compiling counterexamples** (`Papers/arxiv_1508_05511/ErrataWitnesses.lean`):
  * `unrepaired_theorem_gr_false_e1_c0` ($e = 1, c = 0$ on $A = \mathbb{Q}\llbracket X \rrbracket$),
  * `unrepaired_theorem_gr_false_e0_c0` ($e = 0, c = 0$ on $A = \mathbb{Q}\llbracket X \rrbracket$),
  * `unrepaired_theorem_gr_not_valid` (negation of the universally quantified statement).
* **Amended statement** (`Papers/arxiv_1508_05511/Greenberg.lean`):
  * `repaired_theorem_gr`, adding the hypothesis `1 ≤ c`.

---

### 3. Section 4, Corollary 21 (`main.tex:581-582`)

* **Note**: Corollary 21 directly inherits the assumptions of Theorem 20 (with $(A, m)$ additionally excellent and Henselian) and likewise omits $1 \le c$. On the 1-dimensional excellent Henselian Cohen–Macaulay local domain $A = \mathbb{Q}\llbracket X \rrbracket$, both $(e = 1, c = 0)$ with $f = Y^2 + X Y + X^2$ and $(e = 0, c = 0)$ with $f = Y^2 + 1$ satisfy every hypothesis of the corollary yet admit no $A$-algebra morphism $v'' : A[Y]/(f) \to A$.
* **Compiling counterexamples** (`Papers/arxiv_1508_05511/ErrataWitnesses.lean`):
  * `unrepaired_corollary_false_c0`,
  * `unrepaired_corollary_not_valid`.
* **Amended statement** (`Papers/arxiv_1508_05511/Greenberg.lean`):
  * `repaired_corollary_gr`, adding the hypothesis `1 ≤ c`.

---

### 4. Section 4, Theorem 22 (`main.tex:587-593`)

* **Note**: Theorem 22 asserts that under $I(y') \equiv 0 \pmod{m^e}$ and $((NM)(y')) \supseteq m^e$, the existence of $y'' \in A^n$ with $I(y'') \equiv 0 \pmod{m^{3e}}$ and $y'' \equiv y' \pmod{m^e}$ implies the existence of an exact solution $y \in A^n$ with $I(y) = 0$ and $y \equiv y' \pmod{m^e}$. This fails both for $e = 0$ (where $m^{3e} = m^0 = A$ gives no condition on $y''$, as in $f = Y^2 + 1$ over $A = \mathbb{Q}\llbracket X \rrbracket$) and for $e = 1$: taking $A = \mathbb{Q}\llbracket X \rrbracket$, $f = (Y - X)^2 + X^3$, $y' = 0$, and $y'' = X$, one has $I(y') = (X^2 + X^3) \subseteq m$, $(NM)(y') = -2X$ generating $m$, $I(y'') = (X^3) \subseteq m^3$, and $y'' - y' = X \in m$, yet $(Y - X)^2 + X^3 = 0$ has no solution in $\mathbb{Q}\llbracket X \rrbracket$. Moreover, applying Theorem 20 and Corollary 21 in the intended proof requires $c = e + 1 \ge 1$, giving modulus $m^{2e + c} = m^{3e + 1}$ and congruence $y'' \equiv y' \pmod{m^{e + 1}}$ (which preserves $((NM)(y'')) \supseteq m^e$ by Nakayama's lemma).
* **Compiling counterexamples** (`Papers/arxiv_1508_05511/ErrataWitnesses.lean`):
  * `unrepaired_theorem_gr1_false_e1` ($e = 1$ on $A = \mathbb{Q}\llbracket X \rrbracket$),
  * `unrepaired_theorem_gr1_false_e0` ($e = 0$ on $A = \mathbb{Q}\llbracket X \rrbracket$),
  * `unrepaired_theorem_gr1_not_valid` (negation of the universally quantified statement).
* **Amended statement** (`Papers/arxiv_1508_05511/Greenberg.lean`):
  * `repaired_theorem_gr1`, replacing `m ^ (3 * e)` by `m ^ (3 * e + 1)` and `m ^ e` congruence by `m ^ (e + 1)`.

---

### 5. Section 5, Example 24, `h₄`, `f[2]`, and `g₂` (`main.tex:657, 673, 718, 728`)

* **Note**:
  * In `main.tex:657`, the printed equation $h_4 = \dots + \frac{1}{2a_1a_3+a_1}$ yields constant term $y'_4 = -\frac{1}{2a_1a_3+a_1}$ (whereas the `Singular` debug trace at `main.tex:702` prints $-\frac{1}{2a_1a_3+a_1}$ in $h_4$, corresponding to $y'_4 = \frac{1}{2a_1a_3+a_1}$), which evaluates $f_2 = (Y_1 + 2Y_2)Y_4 - x_2$ at $T = 0$ to $-2x_2 \neq 0$.
  * In `main.tex:718`, the debug output prints `f[2] = Y_1 Y_4 + 2 Y_2 Y_4 - x_2^2` instead of `- x_2`, which evaluates at $y'$ (under either sign of $y'_4$) to $\pm x_2 - x_2^2 \neq 0$ in `ex4TargetRing`.
  * In `main.tex:673, 728`, $g_2$ is printed as $Q_2 + T_2$ instead of $Q_2 + T_4$ (since $(\partial f_2 / \partial Y) G = P e_4^T$ selects $T_4$; at $T = (0, 1, 0, 0)$, the polynomial difference $(Q_2 + T_4) - (Q_2 + T_2)$ evaluates to $-1$, while the unscaled polynomial difference $d^2 (g_{2,\mathrm{exact}} - g_{2,\mathrm{printed}})$ evaluates to $-x_2^4 \neq 0$).
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Section5Ex21.lean`):
  * `sec5Ex21_printed_errata`.
* **Amended statement** (`Papers/arxiv_1508_05511/Section5Ex21.lean`):
  * `sec5Ex21YPrime`, `sec5Ex21HPoly`, `sec5Ex21Q1`, `sec5Ex21Q2`, and `sec5Ex21_computation`.

---

### 6. Section 5, Example 25, Matrix `G` (`main.tex:746`)

* **Note**: For the bordered matrix `H` of `main.tex:737-741`, the `(2, 3)` entry (0-indexed `(1, 2)`) of the cofactor matrix `G'` in $G = Y_4^2 \cdot G'$ is printed as $-3 Y_1^2 Y_2^2$, whereas the exact cofactor of `H` at `(1, 2)` is $+9 Y_1^2 Y_2^2$. Consequently, the printed matrix `G'` is not `adj(H)` and `(H * G')_{0,2} = 36 Y_1^2 Y_2^4 \neq 0`.
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `sec5Ex4'3_printed_matrix_ne_adjugate`.
* **Amended statement** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `sec5Ex4'3G'`, `sec5Ex4'3G`, and `sec5Ex4'3_identities`.

---

### 7. Section 5, Example 25, `Q₂` and `g₂` (`main.tex:771-772, 789`)

* **Note**:
  * In `main.tex:771`, $Q_2$ prints $T_1^3$ coefficient $\frac{2 a x_2^9}{27 a_1^9 a_3^9}$ with a spurious factor of $a$ instead of $\frac{2 x_2^9}{27 a_1^9 a_3^9}$ (which disagree since $a = a_3/a_1^2 \neq 1$ in `ex4TargetRing`).
  * In `main.tex:772`, $Q_2$ prints $T_1^2 T_3$ denominator `3a_175a_3^9` (missing `^` and braces, rendering $3 a_1 75 a_3^9$ / exponent `75` instead of $3 a_1^7 a_3^9$).
  * In `main.tex:789`, $g_2$ is printed as $Q_2 + T_2$ instead of $Q_2 + T_4$ (at $T = (0, 1, 0, 0)$, the polynomial difference $(Q_2 + T_4) - (Q_2 + T_2)$ evaluates to $-1$, while the unscaled polynomial difference $d^2 (g_{2,\mathrm{exact}} - g_{2,\mathrm{printed}})$ evaluates to $-x_2^8 \neq 0$).
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Section5Ex4'3.lean`):
  * `sec5Ex4'3_printed_errata`.
* **Amended statement** (`Papers/arxiv_1508_05511/Section5Ex4'3.lean`):
  * `sec5Ex4'3Q2` and `sec5Ex4'3_computation`.

---

### 8. Section 5, Example 26, `h₄`, `f[2]`, and `g₂` (`main.tex:820, 830, 875, 884, 888, 891`)

* **Note**:
  * `main.tex:820` prints $h_4 = Y_4 + (x_1^2 x_3^4) T_4 + 1$ whereas `main.tex:875` prints $h_4 = Y_4 + (-x_1^2 x_3^4) T_4 + 1$; both correspond to $y'_4 = -1$, which evaluates $f_2 = x_1 x_3^2 Y_4 - x_1 x_3^2$ (`main.tex:884`) to $-2 x_1 x_3^2 \neq 0$ (whereas $y'_4 = 1$ gives $f_2(y') = 0$ and $h_4 = Y_4 - x_1^2 x_3^4 T_4 - 1$ under $d_{\mathrm{eff}} = -x_1 x_3^2$).
  * `main.tex:830, 888, 891` print $g_2 = T_2$ and elimination quotient $D[T_3, T_4]$ instead of $g_2 = T_4$ and $D[T_2, T_3]$ (since $(\partial f_2 / \partial Y) G = -P e_4^T$ extracts $T_4$).
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Section5Ex15.lean`):
  * `sec5Ex15_printed_errata`.
* **Amended statement** (`Papers/arxiv_1508_05511/Section5Ex15.lean`):
  * `sec5Ex15YPrime`, `sec5Ex15HPoly`, `sec5Ex15_paper_computation`, and `sec5Ex15_theorem_m_computation`.

---

### 9. Section 5, Example 27, Matrix `G` (`main.tex:908-910`)

* **Note**: For the $5 \times 5$ bordered matrix `H` of `main.tex:896-902`, the printed cofactor matrix `G'` in $G = Y_5^2 \cdot G'$ omits a factor of `4` on the `2`-coefficient terms in four entries (`G[4,3]`, `G[5,2]`, `G[5,3]`, and `G[5,4]`, which are missing `4 \cdot` on `2 x_2 Y_3^3 Y_4`, `x_2 Y_2 Y_3 Y_5 + 2 Y_4^2 Y_5`, `-2 x_2 Y_3^3 Y_5 - 2 x_1^2 Y_1 Y_4^2 Y_5`, and `-2 x_1^2 Y_2 Y_4^2 Y_5`, respectively). Consequently, the printed matrix `G'` does not equal `adj(H)` and `H * G' ≠ det(H) • 1`.
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `sec5Ex16_printed_matrix_ne_adjugate`.
* **Amended statement** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `sec5Ex16G'`, `sec5Ex16G`, and `sec5Ex16_identities`.

---

### 10. Section 5, Example 27, Equation `f₁ = Y₃² - x₁² Y₁ Y₂` (`main.tex:899, 1004`)

* **Note**: In Example 27 (the Section 5 continuation of Example 11 and Example 19), both the second row of the Jacobian matrix `H` (`main.tex:899`: $(x_1^2 Y_2, x_1^2 Y_1, -2 Y_3, 0, 0)$) and the `Singular` input (`main.tex:1004`: `ideal yid = Y3^2-x1^2*Y1*Y2, Y4^2-x2*Y2*Y3`) write $x_1^2$ in place of $x_2^2$ from Example 11 (`main.tex:365`, where $f_1 = Y_3^2 - x_2^2 Y_1 Y_2$ in $K\llbracket x_1, x_2 \rrbracket / (x_1^2 - x_2^3)$). Under the paper's evaluation $y$ (`main.tex:365, 1026-1029`), $y_3^2 - x_2^2 y_1 y_2 = 0$ holds, whereas $y_3^2 - x_1^2 y_1 y_2 \neq 0$ over any field $K$.
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `sec5Ex16_printed_f1_ne_zero`.
* **Amended statement** (`Papers/arxiv_1508_05511/Computations.lean`):
  * `ex10_eval_and_minor` and the first two conjuncts of `sec5Ex16_printed_f1_ne_zero` verify $y_3^2 - x_2^2 y_1 y_2 = 0$ and $y_4^2 - x_2 y_2 y_3 = 0$ on the defining ideal of Example 11.

---

### 11. Section 5, Example 27, `y'₅`, `g₂`, and `g₃` (`main.tex:931, 987-990`)

* **Note**:
  * In `main.tex:931`, $y'_5$ prints $-\frac{a_1^3 + a_1 a_2}{4} x_2^3$ instead of $-\frac{a_1^3 - a_1 a_2}{4} x_2^3$ (causing $(4 t_3 t_4 y'_{5,\mathrm{printed}})^2 \neq s_{\mathrm{tex}}$), and truncating $y'_5$ at degree $4$ fails $4 y'_3 y'_4 y'_5 - x_2^2 \in (x_2^8)$.
  * In `main.tex:987-988`, $g_2$ prints constant term $-a_1^2 + \dots \notin (x_2^4)$ (with residue $-1 \neq 0$ modulo the maximal ideal at $(a_1, a_2) = (1, 1)$), whereas the true remainder $b_2 \in (x_2^4)$ (Lean `sec5Ex16B 1`) reduces to $0$.
  * In `main.tex:990`, $g_3$ pairs $s^3$ with $T_3$ instead of $T_5$, whereas $(\partial f_3 / \partial Y) G$ (for $f_3 = 4 Y_3 Y_4 Y_5 - x_2^2$ from Example 11, Lean 0-indexed `f₂`) vanishes at column $T_3$ and equals $P$ at column $T_5$, causing the printed and exact expressions to differ by $-s^3 \neq 0$ at $T = (0, 0, 1, 0, 0)$.
* **Compiling counterexample** (`Papers/arxiv_1508_05511/Section5Ex16.lean`):
  * `sec5Ex16_printed_errata`.
* **Amended statement** (`Papers/arxiv_1508_05511/Section5Ex16.lean`):
  * `sec5Ex16YPoly`, `sec5Ex16S`, `sec5Ex16B`, `sec5Ex16_computation`, and `sec5Ex16_printed_formula_checks`.

---

### 12. Section 2, Example 11, Minor Image `v(M) = x₂² y₅` (`main.tex:369`)

* **Note**: In Example 11 (`main.tex:369`), for $M = 4 Y_3 Y_4$, $v(Y_3) = x_2 \theta_3$, $v(Y_4) = x_2 \theta_4$, and $y_5 = 1/(4 \theta_3 \theta_4)$, the text states $v(M) = x_2^2 y_5$. In fact $v(M) = 4 \theta_3 \theta_4 x_2^2 = x_2^2 / y_5 \neq x_2^2 y_5$ whenever $((4 \theta_3 \theta_4)^2 - 1) x_2^2 \neq 0$ (in particular on $A' = K\llbracket x_1, x_2 \rrbracket / (x_1^2 - x_2^3)$ for $K = \mathbb{Q}(a_1, a_2)$). The valid relation making $v_1(-x_2^2 + M Y_5) = 0$ is $x_2^2 = v(M) y_5$ (i.e. $4 \theta_3 \theta_4 y_5 = 1$).
* **Compiling counterexamples**:
  * `ex10_printed_vM_ne_x2sq_y5` (`Papers/arxiv_1508_05511/Ex10Kernel.lean`),
  * `ex10_printed_vM_ne_x2sq_y5_intended` (`Papers/arxiv_1508_05511/Ex10Witness.lean`).
* **Amended statement** (`Papers/arxiv_1508_05511/Ex10Kernel.lean`):
  * `ex10V₁_Y5` (`4 * θ₃ * θ₄ * v₁(Y₅) = 1`) and the second clause of `ex10_printed_vM_ne_x2sq_y5` (`x₂² = v(M) y₅`).

## Source & Attribution

- **Title**: *A method to compute the General Neron Desingularization in the frame of one dimensional local domains*
- **Author(s)**: Adrian Popescu, Dorin Popescu
- **Copyright**: Copyright © 2015 Adrian Popescu, Dorin Popescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.05511 (`arXiv:1508.05511` `v1`, submitted/updated 2015-08-22); arXiv math.AC (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem in `Papers.arxiv_1508_05511` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Theoretical results covered**:
  - **Introduction**: General Néron Desingularization (Theorem 1) and its specialization to flat local morphisms of 1-dimensional Noetherian local domains over `ℚ` (`theorem_gnd`, `theorem_gnd_of_dim_one_local_domain`).
  - **Section 1**: Regularity of flat local morphisms of 1-dimensional local domains over `ℚ` (`regularAlgebraMap_of_dim_one_local_domain`), Elkik's non-smoothness ideal `H_{B/A}`, Popescu's standard smoothness predicate `IsPopescuStandardSmooth` (Definition 2), bidirectional equivalences with Mathlib's `Algebra.IsStandardSmooth` and `Algebra.Smooth`, the main algorithmic result Theorem 3 (`theorem_m`), and the characteristic-zero polynomial-morphism factorization remark (`polynomial_morphism_smooth_factorization`).
  - **Section 2**: Reduction to `H_{B/A} ∩ A ≠ 0` via iterated quotienting by `H_{B/A}` (`elkikIdeal_image_ne_bot`, `exists_elkik_quotient_ne_zero`) and adjoining `Z` with `P' Z - d' = 0` (`reduction_to_elkikIdeal_inter_base_ne_zero`).
  - **Section 3**: Artinian quotients `A / (d)` (Remark 12), flat tensor decomposition `k' ⊗[k] Ā ≃+* Ā'` (`tensorResidueRingEquiv`), Lemma 13 (`lemma_D_smooth_factorization`, `lemma_D_bar_factorization`), Remark 14 for completions (`remark_adicCompletion_D_eq_base`), Remark 15 without residue-field sections (`remark_D_without_residue_section`, `remark_D_without_any_residue_section`), bordered Jacobian and scaled Taylor remainder machinery (`JacobianTaylor`), the smooth extension `E_{s s' s''}` (`SmoothExtension`), and the Section 3 factorization `theorem_m_section3`, plus an intended-domain witness instantiating Lemma 13 and Theorem 3 on `ℚ⟦X⟧ → (ℚ(ω))⟦X⟧`.
  - **Section 4**: Repaired Greenberg-type lifting theorems for Theorem 20, Corollary 21, and Theorem 22 (`repaired_theorem_gr`, `repaired_corollary_gr` requiring `1 ≤ c`, and `repaired_theorem_gr1` using `m^(3e+1)` and `m^(e+1)`), an intended-domain witness on `ℚ⟦X⟧`, proofs that `ℚ⟦X⟧` is a 1-dimensional excellent Henselian Cohen–Macaulay local domain, and compiling counterexamples to the unmodified `arXiv:1508.05511v2` statements (see `## Formalization Notes`).
- **Examples & Section 5 computations**:
  - Formalizes Sections 2–3 worked examples: Example 4, Example 5, Remark 7 (Cohen–Macaulay regular elements), Example 8 (full kernel `Ker ex7V` and branch elimination), Remark 9, Example 10, Example 11 (regularity `ex10LocalToPowerSeries_regularAlgebraMap`, injectivity, `4 Y₃ Y₄ ∉ (f₁, f₂)`, `B₁` extension, `v(M) ≠ x₂² y₅` discrepancy, and intended power-series domain witness), and Examples 16–19 (explicit smooth models `C`/`D`, tensor identifications `C ≃ₐ[Ā] Ā ⊗[A] D`, polynomial lifts `y'`, `v̄` factorizations, and the `j = 1..e` disproof in Example 19).
  - Formalizes Section 5 computations for Example 23, Example 24, Example 25, Example 26, and Example 27: bordered matrices `H`, scaled adjugates `G`, determinant/adjugate identities, explicit `s, y', b, h, Q, g` equations, scaled Taylor congruences, full ideal inclusions (including `ex7Ker 0..5` in Example 26), elimination isomorphisms `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)` and localizations (including Theorem 3 scaling on Example 26), Noetherian colon stabilization `(0 :_A d^r) = (0 :_A d^{r+1})` (Remark 28), and disproofs of all Section 5 matrix, equation, `Q`, `g`, `h₄`, and `y'₅` discrepancies (see `## Formalization Notes`). In Examples 4, 8, and 23, `v(Y₃)` uses the exact degree-50 polynomials from the paper's `Singular` scripts (`main.tex:625-631, 843-850`), and in Examples 24–26, `h₃` matches the source's finite Taylor truncations; in Example 27 (`main.tex:935-979`), where the paper prints only `"..."`-abbreviated degree-`≤ 10` coefficient prefixes for `Q₁, Q₂, Q₃` and `g₁, g₂, g₃`, we verify the exact closed-form `h, Q, g` congruences and elimination equivalence together with the printed `s_tex` factorization and leading `T₁²`/`T₂²` terms of `Q₁, Q₂`.

## Module Overview

| Module | Contents & Source Mapping |
|:--- |:--- |
| `Defs.lean` | Elkik ideal `H_{B/A}`, `IsPopescuStandardSmooth` (Definition 2), and bridges to `Algebra.IsStandardSmooth` / `Algebra.Smooth` (Section 1, `main.tex:251-257`) |
| `DimOneDomains.lean` | `regularAlgebraMap_of_dim_one_local_domain`, Artinian local quotients, and `tensorResidueRingEquiv` (`main.tex:248, 377-389`) |
| `JacobianTaylor.lean` | Bordered Jacobian `H`, scaled adjugates `G`, and `taylorScaledQuadRemainder` (`main.tex:530-550, 570-576`) |
| `Reduction.lean` | Iterated `H_{B/A}` quotienting and `Z`-extension reduction to `H_{B/A} ∩ A ≠ 0` (Section 2, `main.tex:267-280`) |
| `SmoothExtension.lean` | Scaled-Taylor smooth extension `E_{s s' s''}` and universal property (`main.tex:530-555, 568-578`) |
| `MainTheorem.lean` | Theorem 1 (`theorem_gnd`), Lemma 13 (`lemma_D_smooth_factorization`), Remark 14, Remark 15, and Theorem 3 (`theorem_m`) (`main.tex:235-236, 260-261, 393-404, 524-555`) |
| `PolynomialCase.lean` | Section 1 characteristic-zero polynomial-morphism smooth factorization (`main.tex:263-264`) |
| `ErrataWitnesses.lean` | Structural properties of `ℚ⟦X⟧` (excellent, Henselian, Cohen–Macaulay, dim 1) and Section 4 counterexamples to Theorem 20, Corollary 21, and Theorem 22 (`main.tex:558-595`) |
| `Greenberg.lean` | Repaired Section 4 results for Theorem 20, Corollary 21, and Theorem 22 (`repaired_theorem_gr`, `repaired_corollary_gr`, `repaired_theorem_gr1`) and `ℚ⟦X⟧` witness (`main.tex:556-595`) |
| `Examples.lean` | Base cusp rings, Example 4, Example 5, Remark 7, Example 8 setup, Remark 9, and Example 10 (`main.tex:283-363`) |
| `ExampleKernels.lean` | Full Example 4 / Example 23 target field, degree-50 series, `ex4V_ker_eq`, `ex4ParamRing` injection, `ex4B₁`, and `ex4V_factors_smoothModel` (`main.tex:283-315, 608-635`) |
| `Ex7Target.lean` | Example 8 target field `K'`, formal power series ring `A'`, degree-50 `v(Y₃)`, and morphism `ex7V` (`main.tex:321-328, 834-852`) |
| `Ex7BranchElim.lean` | Generic branch specialization maps and homogeneous vanishing on both branches for Example 8 (`main.tex:324-339`) |
| `Ex7Kernel.lean` | Exact 6-generator kernel equality `Ker ex7V = (ker[1], ..., ker[6])` for Example 8 (`main.tex:331-339`) |
| `Computations.lean` | Example 11 base rings, Remark 12, Section 3/5 identities (`ex14_ideal_eq`, `ex4'2_ideal_eq`, `ex15_ex16_d_cube_eq`), Section 5 matrices `H`, `G'`, `G`, matrix formalization notes, Remark 28 colon stabilization, and `ℚ⟦X⟧ → (ℚ(ω))⟦X⟧` witness |
| `Ex10Kernel.lean` | Example 11 injectivity, `4 Y₃ Y₄ ∉ (f₁, f₂)`, `B₁` / `v₁` extension with `P ∈ H_{B₁/A}`, and `main.tex:369` discrepancy disproof (`main.tex:365-370`) |
| `Ex10Witness.lean` | Power-series target ring `K⟦x₁, x₂⟧/(x₁² - x₂³)`, regularity of `A ⊂ A'`, algebraic independence of `θ₃, θ₄`, and concrete `main.tex:369` witness for Example 11 (`main.tex:365-370`) |
| `Section3Examples.lean` | General Section 3 base-change factorization helpers and Example 16 / Example 17 smooth models `C`, `D`, and factorizations (`main.tex:395-464`) |
| `Section3Ex15Ex16.lean` | Section 3 smooth models `C`, `D`, polynomial lifts `y'`, `v̄` factorizations for Example 18 / Example 19, and `main.tex:495` disproof (`main.tex:466-519`) |
| `Section5Elim.lean` | General Section 5 elimination equivalence `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)`, localization invariance, and quadratic-remainder helpers (`main.tex:637-1033`) |
| `Section5Ex21.lean` | Section 5 Example 24 explicit `y', h, Q, g`, elimination isomorphism, and formalization notes disproofs (`main.tex:637-733`) |
| `Section5Ex4'3.lean` | Section 5 Example 25 explicit `y', h, Q, g`, elimination isomorphism, and formalization notes disproofs (`main.tex:735-797`) |
| `Section5Ex15.lean` | Section 5 Example 26 explicit `y', h, Q = 0, g`, Theorem 3 scaling, full `ex7Ker 0..5` ideal inclusion, elimination to `D₁₅[T₂, T₃]`, and formalization notes disproofs (`main.tex:799-892`) |
| `Section5Ex16.lean` | Section 5 Example 27 degree-11 `y'`, `s ≡ 1 (mod x₂¹²)`, `b ∈ (x₂⁴)`, `h, Q, g`, elimination over `(A[a₁, a₂])_s`, printed formula checks, and formalization notes disproofs (`main.tex:894-1033`) |
