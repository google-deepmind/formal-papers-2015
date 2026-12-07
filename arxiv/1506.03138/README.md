# Inclusion of Generalized Bessel Functions in the Janowski Class

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saiful R. Mondal** and **Al Dhuain Mohammed**, *Inclusion of generalized Bessel functions in the Janowski class* (`arXiv:1506.03138v1`).

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled preprint `2015-saad-1.tex` (`arXiv:1506.03138v1`), together with explicit counterexamples verified on the paper's generalized Bessel carrier $u_{p,b,c}$ (under all standing and local assumptions) and the corresponding amended theorems in `namespace Papers.arxiv_1506_03138`.

---

### 1. Corollary 2.2 (lines 275–284): Sign in the $c \le 0$ Threshold

- **Compiled source (`arXiv:1506.03138v1`, `2015-saad-1.tex`, lines 275–284)**:
  States that for real $c$ and $\kappa$ satisfying $\kappa \ge 1$ when $c \le 0$ and $\kappa \ge 1 + c / 2$ when $c \ge 0$, one has $\mathrm{Re}\, u_p(z) > 1/2$ in $\mathbb{D}$.
- **Note**:
  In the proof (lines 290–298, Eqs. (17)–(18)), specializing Eqs. (6) and (5) of Theorem 2.1 to $A = 0$ and $B = -1$ yields $4(\kappa - 1)|c| \ge c^2$ and $(\kappa - 1)^2 - \frac{1}{2}(\kappa - 1)|c| \ge 0$, rather than $4(\kappa - 1) - c \ge 0$ and $(\kappa - 1)^2 - \frac{1}{2}(\kappa - 1)c \ge 0$. When $c < -1$ has large magnitude, $\kappa \ge 1$ alone does not keep $\mathrm{Re}\, u_p(z) > 1/2$ on $\mathbb{D}$: for $p = -1/2$, $b = 2$ ($\kappa = 1 \notin \{0, -1, -2, \dots\}$), and $c = -8 \le 0$, evaluating at $z = -1/2 \in \mathbb{D}$ gives $\mathrm{Re}\, u_{-1/2,2,-8}(-1/2) \le 1/4 < 1/2$.
- **Lean counterexample**: `Papers.arxiv_1506_03138.exists_counterexample_cor_janw_cc_3` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`).
- **Formalized statement**: `Papers.arxiv_1506_03138.re_generalizedBesselU_gt_one_half` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`), establishing $\mathrm{Re}\, u_{p,b,c}(z) > 1/2$ on $\mathbb{D}$ whenever $\kappa \ge 1 + |c| / 2$ (that is, $\kappa \ge 1 - c / 2$ for $c \le 0$ and $\kappa \ge 1 + c / 2$ for $c \ge 0$). Note that for $|c| \le 1$ and $\kappa \ge 1$, direct power-series majorization still gives $\mathrm{Re}\, u_{p,b,c}(z) > 1/2$, so the subsequent specialization $\mathrm{Re}\, i_p(z) > 1/2$ for $p \ge -1/2$ (`re_modifiedSphericalBesselNormI_gt_one_half`, line 307) holds as stated.

---

### 2. Corollary 2.3 (lines 308–314, Eq. (20) on display line 311): Numerator Coefficient in the McCarty Lower Bound for $\mathrm{Re}\, i_p(z)$

- **Compiled source (`arXiv:1506.03138v1`, `2015-saad-1.tex`, lines 308–314, Eq. (20) on line 311)**:
  States that for $p \ge -1/2$, the modified spherical Bessel function $i_p(z) = u_{p,2,-1}(z)$ satisfies
  $$\mathrm{Re}(i_p(z)) \ge \frac{p + 6 + |z|}{4p + 6 + 2|z| + 2(2p + 3)|z|^2}.$$
- **Note**:
  By C. P. McCarty (*Functions with real part greater than $\alpha$*, Proc. Amer. Math. Soc. **35** (1972), 211–216, Theorem 1), a holomorphic function $P$ on $\mathbb{D}$ with $P(0) = 1$ and $\mathrm{Re}\, P(z) > 1/2$ satisfies $\mathrm{Re}\, P(z) \ge \frac{1 + |P'(0)||z|}{1 + 2|P'(0)||z| + |z|^2}$. Substituting $i'_p(0) = \frac{1}{4p + 6}$ and clearing denominators multiplies $1$ by $4p + 6$, giving numerator $4p + 6 + |z|$ (matching Eq. (19) on line 310) rather than $p + 6 + |z|$. At $p = -1/2$ and $z = 1/4 \in \mathbb{D} \setminus \{0\}$, $\mathrm{Re}\, i_{-1/2}(1/4) \le \|i_{-1/2}(1/4)\| \le 17/15 < 23/19$, whereas the printed right-hand side evaluates to $23/19$.
- **Lean counterexample**: `Papers.arxiv_1506_03138.exists_counterexample_cor_modifiedSphericalBessel_re` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`).
- **Formalized statement**: `Papers.arxiv_1506_03138.modifiedSphericalBesselNormI_re_ge` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`), proving $\mathrm{Re}\, i_p(z) \ge \frac{4p + 6 + |z|}{4p + 6 + 2|z| + 2(2p + 3)|z|^2}$ for all $p \ge -1/2$ and $z \in \mathbb{D}$.

---

### 3. Theorem 2.3 (lines 395–420): Omitted Factor $c$ in the Second-Branch Inequality

- **Compiled source (`arXiv:1506.03138v1`, `2015-saad-1.tex`, lines 410–413)**:
  In the second branch of Theorem 2.3, the quadratic condition is printed as
  $$\left(\kappa\frac{A + B}{2(A - B)} + \frac{(1 + B)^2(1 + A)}{4(1 - B)(A - B)} c\right)^2 \le \frac{c^2}{4}\left(\kappa^2 + \frac{\kappa(1 + B)}{1 - B} - \frac{(1 - AB)^2}{16(A - B)^2} c^2\right).$$
- **Note**:
  Theorem 2.3 is obtained by applying Theorem 2.1 to $u_{p+1}$ (whose shifted parameter is $\kappa + 1$) together with $(-4\kappa / c) u'_p(z) = u_{p+1}(z)$. Comparing with Eq. (7) (lines 105–109) of Theorem 2.1 shows that the first summand inside the square on the left-hand side requires a factor of $c$, namely $\kappa\frac{A + B}{2(A - B)} c$. Without that factor of $c$, taking $p = 5$, $b = 2$ ($\kappa = 13/2$), $c = 24$, $A = 1/10$, and $B = -1$ satisfies all printed hypotheses of Theorem 2.3 (including $(1 + B) u_p(z) \neq 1 + A$ on $\mathbb{D}$), while at $z = 49/50 \in \mathbb{D}$ one has $\mathrm{Re}((-4\kappa / c) u'_p(49/50)) < 9/20 = (1 - A) / 2$, so $(-4\kappa / c) u'_p \notin \mathcal{P}[A, B]$.
- **Lean counterexample**: `Papers.arxiv_1506_03138.exists_counterexample_thm_janw_cc_3` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`).
- **Formalized statement**: `Papers.arxiv_1506_03138.neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le` (`Papers/arxiv_1506_03138/CloseToConvexity.lean`), restoring the factor $c$ in $\kappa\frac{A + B}{2(A - B)} c$ (and establishing the conclusion without needing $(1 + B) u_p(z) \neq 1 + A$).

---

### 4. Theorem 3.1 (lines 475–507): Sign and Coefficient $2B$ in Eqs. (29)–(30)

- **Compiled source (`arXiv:1506.03138v1`, `2015-saad-1.tex`, lines 482–485, Eqs. (29)–(30))**:
  States the second parameter condition (Eqs. (29)–(30)) as
  $$(1 + A - B + \kappa(1 + B))(1 - A + B + \kappa(1 - B)) \ge \frac{(1 - B^2)^2}{16(A - B)^2} c^2 - \left|\frac{B - (A - B)(1 + B^2) + (1 - B^2) B \kappa}{2(A - B)} c\right|.$$
- **Note**:
  In the proof (lines 579–600, Eq. (36)), upper-bounding $G_2^2$ via $y^2 < 1 - x^2$ and expanding $(1 + 2G_1)(1 - 2G_3) - \frac{(1 - B^2)^2}{16(A - B)^2} c^2 (1 - x^2)$ on $(-1, 1)$ gives $H(x) = h_2(A, B) x + h_3(A, B)$ where the linear coefficient is
  $$h_2(A, B) = \frac{(2B - (A - B)(1 + B^2) + (1 - B^2) B \kappa) c}{2(A - B)}$$
  (with $2B$ rather than $B$ and a leading $+$ sign, correcting the leading $-$ printed on line 591), and ensuring $h_2(A, B) x + h_3(A, B) \ge h_3(A, B) - |h_2(A, B)| \ge 0$ for all $|x| < 1$ requires $+ |h_2(A, B)|$ rather than $- |h_2(A, B)|$ on the right-hand side of Eqs. (29)–(30). With the printed inequality, taking $p = -5/4$, $b = 2$ ($\kappa = 1/4 \notin \{0, -1, -2, \dots\}$), $c = 3$, $A = 1/10$, and $B = -1$ satisfies every standing and local assumption of Theorem 3.1 (including $0 \notin u'_p(\mathbb{D})$, $0 \notin u''_p(\mathbb{D})$, and $(A - B) u'_p(z) \neq (1 + B) z u''_p(z)$ on $\mathbb{D}$), yet at $z = 3/4 \in \mathbb{D}$ the expression $1 + z u''_p(z) / u'_p(z)$ fails to be subordinate to $(1 + Az) / (1 + Bz)$.
- **Lean counterexample**: `Papers.arxiv_1506_03138.exists_counterexample_thm_jan_convex` (`Papers/arxiv_1506_03138/JanowskiStarlikeness.lean`).
- **Amended theorems**: `Papers.arxiv_1506_03138.generalizedBesselU_janowskiConvex`, `Papers.arxiv_1506_03138.generalizedBesselU_subordinate_janowskiMoebius`, `Papers.arxiv_1506_03138.generalizedBesselU_janowskiConvex_general`, and `Papers.arxiv_1506_03138.generalizedBesselU_janowskiConvex_unconditional` (`Papers/arxiv_1506_03138/JanowskiStarlikeness.lean`), replacing $- |\cdots|$ by $+ |\cdots|$ and $B - (A - B)(1 + B^2)$ by $2B - (A - B)(1 + B^2)$ (and removing the unnecessary hypothesis $0 \notin u''_p(\mathbb{D})$).

---

### 5. Theorem 3.2 (lines 622–633): Squared Denominator $16(A - B)^2$ and Numerator Term $B + B^3$

- **Compiled source (`arXiv:1506.03138v1`, `2015-saad-1.tex`, lines 629–631)**:
  States the second parameter inequality for $z u_p(z) \in \mathcal{S}^*[A, B]$ as
  $$(A - 2B + \kappa(1 + B))(2B - A + \kappa(1 - B)) \ge \frac{(1 - B^2)^2}{16(A - B)} c^2 + \left|\frac{B^3 - (A - B)(1 + B^2) + (1 - B^2) B \kappa}{2(A - B)} c\right|.$$
- **Note**:
  Theorem 3.2 is deduced from Theorem 3.1 applied to $u_{p-1}$ (shifting $\kappa \mapsto \kappa - 1$) via $\frac{z(z u_p(z))'}{z u_p(z)} = 1 + \frac{z u''_{p-1}(z)}{u'_{p-1}(z)}$. Under $\kappa \mapsto \kappa - 1$ in the corrected inequality of Theorem 3.1, the denominator of the $c^2$ term is $16(A - B)^2$ (with $(A - B)$ squared), and the numerator inside the absolute value is $2B - (A - B)(1 + B^2) + (1 - B^2) B (\kappa - 1) = B + B^3 - (A - B)(1 + B^2) + (1 - B^2) B \kappa$ (rather than $B^3 - \cdots$, which resulted from shifting the un-doubled $B$ in printed Theorem 3.1). Taking $p = 10$, $b = 2$ ($\kappa = 23/2$), $c = 4$, $A = -9/10$, and $B = -1$ satisfies every standing and local hypothesis of printed Theorem 3.2 (including $(A - B) u'_{p-1}(z) \neq (1 + B) z u''_{p-1}(z)$ on $\mathbb{D}$), yet at $z = 3/4 \in \mathbb{D}$ one has $z u_p(z) \notin \mathcal{S}^*[A, B]$.
- **Lean counterexample**: `Papers.arxiv_1506_03138.exists_counterexample_thm_jan_starlike` (`Papers/arxiv_1506_03138/JanowskiStarlikeness.lean`).
- **Formalized statement**: `Papers.arxiv_1506_03138.id_mul_generalizedBesselU_isJanowskiStarlike` (`Papers/arxiv_1506_03138/JanowskiStarlikeness.lean`), proving $z u_{p,b,c}(z) \in \mathcal{S}^*[A, B]$ on $-1 \le B < A \le 1$ with $16(A - B)^2$ and $B + B^3$ (and discharging nonvanishing unconditionally without requiring $(A - B) u'_{p-1}(z) \neq (1 + B) z u''_{p-1}(z)$).

## Source & Attribution

- **Title**: *Inclusion of generalized Bessel functions in the Janowski class*
- **Author(s)**: Saiful R. Mondal, Al Dhuain Mohammed
- **Copyright**: Copyright © 2015 Saiful R. Mondal, Al Dhuain Mohammed (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.03138 (`arXiv:1506.03138v1`); arXiv math.CV (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled definition, lemma, theorem, and corollary in `2015-saad-1.tex` (`arXiv:1506.03138v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no unproved conjecture hypotheses. In particular, both the first-order and second-order Miller–Mocanu differential subordination lemmas (Lemma 1.1) and the McCarty distortion inequalities for Carathéodory functions with $\mathrm{Re}\, P(z) > 1/2$ are proved from first principles via second-order Jack's lemma and the Schwarz–Pick derivative estimate on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$.

All paper-specific declarations live inside `namespace Papers.arxiv_1506_03138` and model the generalized and normalized Bessel function of the first kind
$$u_{p,b,c}(z) = {}_0F_1\!\left(\kappa, -\frac{c}{4} z\right) = \Gamma(\kappa)\,{}_0\tilde{F}_1\!\left(; \kappa; -\frac{c}{4} z\right), \qquad \kappa = p + \frac{b + 1}{2},$$
directly on complex parameters $p, b \in \mathbb{C}$ whose shifted parameter $\kappa$ lies in $\mathbb{R}$. Five algebraic/typographical statement discrepancies in `arXiv:1506.03138v1` are paired with counterexamples on genuine carriers and sharp amended theorems; see `## Formalization Notes` for details. Routine formalization conventions (such as reading $a \neq 0$ on line 422 as $c \neq 0$ and requiring $c < -1$ on line 448 so the denominator $2(c + 1)$ in $c / (2(c + 1))$ is nonzero) are made explicit in the corresponding signatures.

## Section-to-Module Mapping

| Paper section (`2015-saad-1.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, Janowski classes $\mathcal{P}[A, B]$ and $\mathcal{S}^*[A, B]$, close-to-convexity of order $\beta$, generalized Bessel function $u_{p,b,c}$, and Miller–Mocanu lemmas (Eqs. (1)–(3), Lemma 1.1, lines 35–85) | `Papers/arxiv_1506_03138/Preliminaries.lean` | `janowskiMoebius`, `differentiableOn_janowskiMoebius`, `injOn_janowskiMoebius`, `isNormalizedCaratheodory_janowskiMoebius`, `IsJanowskiCaratheodory`, `isJanowskiCaratheodory_one_sub_two_mul_neg_one_iff`, `IsJanowskiStarlike`, `isJanowskiStarlike_one_sub_two_mul_neg_one_iff`, `isJanowskiStarlike_one_sub_zero_iff_punctured`, `isJanowskiStarlike_symm_iff_mul_deriv_div`, `IsCloseToConvexOfOrderWith`, `IsCloseToConvexOfOrder`, `besselKappa`, `generalizedBesselU`, `hasSum_generalizedBesselU`, `generalizedBesselU_ode`, `four_mul_besselKappa_mul_deriv_generalizedBesselU`, `jacks_lemma_second_order`, `miller_mocanu_first_order`, `miller_mocanu_second_order` |
| Section 2: Janowski Carathéodory inclusion $u_{p,b,c} \in \mathcal{P}[A, B]$ for $-1 \le B \le 3 - 2\sqrt{2}$ and $3 - 2\sqrt{2} \le B < A \le 1$ (Theorems 2.1 and 2.2, lines 90–235 and 316–393) | `Papers/arxiv_1506_03138/JanowskiInclusion.lean` | `generalizedBesselU_mem_janowskiCaratheodory_of_le`, `generalizedBesselU_mem_janowskiCaratheodory_of_le'`, `generalizedBesselU_mem_janowskiCaratheodory_of_ge`, `generalizedBesselU_mem_janowskiCaratheodory_of_ge'`, `witness_thm_janw_cc_branch1`, `witness_thm_janw_cc_branch2`, `witness_thm_janw_cc_2` |
| Section 2: Half-plane corollaries, spherical and modified spherical Bessel functions $j_p, i_p$, McCarty bounds, derivative inclusions $(-4\kappa / c) u'_{p,b,c} \in \mathcal{P}[A, B]$, and close-to-convexity of $(-4\kappa / c)(u_{p,b,c}(z) - 1)$ (Corollaries 2.1–2.5, Theorems 2.3 and 2.4, lines 239–314 and 395–467) | `Papers/arxiv_1506_03138/CloseToConvexity.lean` | `re_generalizedBesselU_gt_div_of_nonpos`, `re_generalizedBesselU_gt_one_half`, `sphericalBesselNormJ`, `modifiedSphericalBesselNormI`, `re_sphericalBesselNormJ_gt_one_half`, `re_modifiedSphericalBesselNormI_gt_one_half`, `modifiedSphericalBesselNormI_norm_le`, `modifiedSphericalBesselNormI_re_ge`, `modifiedSphericalBesselNormI_norm_deriv_le`, `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le`, `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt`, `closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one`, `closeToConvexOfOrder_neg_four_mul_div_sub_one`, `re_neg_four_mul_div_deriv_generalizedBesselU_gt_one_half` |
| Section 3: Janowski convexity of $u_{p,b,c}$ and Janowski starlikeness of $z u_{p,b,c}(z)$ (Theorems 3.1 and 3.2, lines 470–634) | `Papers/arxiv_1506_03138/JanowskiStarlikeness.lean` | `generalizedBesselU_janowskiConvex`, `generalizedBesselU_subordinate_janowskiMoebius`, `generalizedBesselU_janowskiConvex_general`, `generalizedBesselU_janowskiConvex_unconditional`, `id_mul_generalizedBesselU_isJanowskiStarlike`, `exists_intended_witness_thm_jan_convex`, `exists_intended_witness_thm_jan_starlike` |
