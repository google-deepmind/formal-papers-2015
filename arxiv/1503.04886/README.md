# Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential* by
Ting-ting Feng, Gang Wu, and Yimin Wei (`arXiv:1503.04886v1`).

## Source & Attribution

- **Title**: *Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential*
- **Authors**: Ting-ting Feng, Gang Wu, and Yimin Wei
- **Copyright**: Copyright © 2015 Ting-ting Feng, Gang Wu, and Yimin Wei (retained under the
  Creative Commons Attribution 3.0 Unported License)
- **Source**: [https://arxiv.org/abs/1503.04886](https://arxiv.org/abs/1503.04886)
  (`arXiv:1503.04886v1`, dated 2015-03-17)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided "as is", without warranties or
  representations of any kind, as set forth in Sections 5–6 of the CC BY 3.0 legal code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1503_04886/*.lean`)
  and companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1503.04886v1`, translating and proving the preprint's mathematical definitions, lemmas,
  theorems, and corollaries in Lean 4. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Formalization Notes

- **Theorem 3.3 (Eq. (3.32)) — Exact non-asymptotic bounds**: In Section 3.2, Theorem 3.3 writes
  the asymptotic shorthand $\|r^{\mathrm{real}} - r^{\mathrm{comp}}\|_2 \lesssim \mathrm{tol}_{\mathrm{exp}}$
  after omitting higher-order terms in
  $\varepsilon + (\varepsilon + (1 + \varepsilon)\tilde{\varepsilon})(1 + \varepsilon) \le 3\varepsilon + 3\varepsilon^2 + \varepsilon^3$
  when $\tilde{\varepsilon} \le \varepsilon$. The formalization establishes both exact
  non-asymptotic inequalities:

  $$
  \|r^{\mathrm{real}}(t) - r^{\mathrm{comp}}(t)\|_2 \le \left(1 + \varepsilon + \frac{1}{3}\varepsilon^2\right) \mathrm{tol}_{\mathrm{exp}}
  $$

  and

  $$
  \|r^{\mathrm{real}}(t) - r^{\mathrm{comp}}(t)\|_2 \le \mathrm{tol}_{\mathrm{exp}} + M \bigl(3\varepsilon^2 + \varepsilon^3\bigr),
  $$

  where $M = |1/\gamma| \cdot \|I + \gamma A\|_2 \cdot |2/\xi_0| \cdot \|\mathbf{x}\|_1 \|\mathbf{y}\|_1 \sqrt{m} \|\widetilde{H}_m^{-1}\|_2 \|\mathbf{u}_m(t)\|_2$.
- **Theorems 3.1, 3.2, 3.3 & Corollary 3.1 — Generalized side conditions**: The Lean statements
  generalize the preprint's side assumptions $\varepsilon > 0$ and $\widetilde{\xi}_0 \neq 0$:
  nonnegativity $\varepsilon \ge 0$ follows directly from $\xi_0 \neq 0$ and
  $\|\widetilde{\mathbf{x}} - \mathbf{x}\|_1 / \|\mathbf{x}\|_1 \le \varepsilon$, and
  `Matrix.gsfInv` extends cleanly to $\widetilde{\xi}_0 = 0$ under Lean's division convention
  $0^{-1} = 0$. The joint witness
  `Papers.arxiv_1503_04886.exists_nondegenerate_inexact_shift_invert_arnoldi_witness` explicitly
  realizes $\varepsilon > 0$, $\widetilde{\xi}_0 \neq 0$, $t \neq 0$, $\gamma \neq 0$,
  $A^{\top} \neq A$, $F \neq 0$, and $\widetilde{h}_{2,1} \neq 0$ simultaneously.
- **Standing hypotheses made explicit**: Where Section 2 and Section 3.2 treat the shift
  $\gamma \neq 0$, invertibility of $I + \gamma A$ and $\widetilde{H}_m$, nonvanishing
  $\mathbf{u}_m(t) \neq 0$, $m \ge 1$, orthonormal $V_m^{\top} V_m = I_m$, and $\tilde{\varepsilon} \le \varepsilon$ as standing context, the
  corresponding Lean theorems record these hypotheses explicitly.
- **Section 4 numerical experiments**: Section 4 of `arXiv:1503.04886v1` presents floating-point
  MATLAB benchmarks and timing tables illustrating the theoretical bounds of Sections 2–3 and
  contains no additional mathematical theorems.
- **Note on equation numbering:** `arXiv:1503.04886v1` resets the equation counter per section (`\setcounter{equation}{0}`) and uses several multi-line or commented displays, so compiled Section 3 equation numbers run sequentially `(3.1)`–`(3.34)`. All references below match the compiled PDF numbering.

## Mathematical Overview & Section-to-Module Mapping

| Preprint Section & Numbers (`arXiv:1503.04886v1`) | Mathematical Content | Lean 4 Module & Main Declarations |
|:--- |:--- |:--- |
| **Prerequisites & Section 2** (Eqs. (2.3)–(2.4)) | Toeplitz persymmetry ($T^{\mathsf{A}} = T$, $(T^{-1})^{\mathsf{A}} = T^{-1}$), Gohberg–Semencul triangular Toeplitz factors ($L_x, R_y, L_y^0, R_x^0$), exact GSF inversion over commutative rings and fields, induced $\ell^1$/$\ell^\infty$ operator norm algebra, $\kappa_1(T)$, exact GSF factor norms, and general $\ell^1$/$\ell^\infty$/$\ell^2$ GSF perturbation bounds | `PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul`: `Matrix.IsToeplitz.antitranspose_inv_eq`, `Matrix.gsfLower`, `Matrix.gsfUpper`, `Matrix.gsfStrictLower`, `Matrix.gsfStrictUpper`, `Matrix.gsfInv`, `Matrix.IsToeplitz.smul_inv_eq_gsfCore`, `Matrix.IsToeplitz.inv_eq_gsfInv`, `Matrix.l1CondNumber`, `Matrix.maxColL1Norm_gsfInv_sub_gsfInv_le`, `Matrix.maxRowL1Norm_gsfInv_sub_gsfInv_le`, `Matrix.l2_opNorm_gsfInv_sub_gsfInv_le` |
| **Sections 2, 3.1 & 3.2 Definitions** (Eqs. (2.1)–(2.4), Definition 3.1 / Eqs. (3.13)–(3.14), Eqs. (3.24), (3.26)–(3.27), (3.32)–(3.34)) | 1-norm GSF condition number $\kappa_1^{\mathrm{GSF}}(T)$ and effective condition numbers $\kappa_{\mathrm{eff}}^{\mathrm{I}}(T)$, $\kappa_{\mathrm{eff}}^{\mathrm{II}}(T)$; shift-and-invert matrix $I + \gamma A$; projected exponential curve $u_m(t)$, $y_m(t) = V_m u_m(t)$, and ODE residual $r_m(t) = -A y_m(t) - y_m'(t)$; inexact shift-and-invert Arnoldi relation, backward perturbation $G$, computed residual $r^{\mathrm{comp}}(t)$, and stopping tolerances | `Papers.arxiv_1503_04886.Defs`: `Papers.arxiv_1503_04886.gsfCondNumber`, `Papers.arxiv_1503_04886.effCondNumberI`, `Papers.arxiv_1503_04886.effCondNumberII`, `Papers.arxiv_1503_04886.shiftInvertMatrix`, `Papers.arxiv_1503_04886.arnoldiExpCoeff`, `Papers.arxiv_1503_04886.arnoldiExpApprox`, `Papers.arxiv_1503_04886.arnoldiExpResidual`, `Papers.arxiv_1503_04886.IsInexactShiftInvertArnoldi`, `Papers.arxiv_1503_04886.inexactShiftInvertPerturb`, `Papers.arxiv_1503_04886.inexactArnoldiComputedResidual`, `Papers.arxiv_1503_04886.inexactArnoldiTolerance`, `Papers.arxiv_1503_04886.inexactArnoldiToleranceGSF`, `Papers.arxiv_1503_04886.practicalSysTolerance` |
| **Section 3.1** (Theorem 3.1 / Eqs. (3.2)–(3.4), Corollary 3.1 / Eq. (3.12), Definition 3.1 / Eqs. (3.13)–(3.14), Theorem 3.2 / Eqs. (3.15)–(3.16), (3.18)) | Theorem 3.1 (dimension-independent 1-norm absolute and relative GSF stability bounds), Corollary 3.1 (relative 1-norm error via $\kappa_1^{\mathrm{GSF}}(T)$), effective condition-number factorization $\kappa_1(T) = \kappa_{\mathrm{eff}}^{\mathrm{I}}(T)\kappa_{\mathrm{eff}}^{\mathrm{II}}(T)$, $\infty$-norm GSF bound, and Theorem 3.2 (dimension-independent 2-norm absolute bound and $O(\sqrt{n})$ relative bound) | `Papers.arxiv_1503_04886.GSFStability`: `Papers.arxiv_1503_04886.toeplitz_inv_eq_gsfInv`, `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_le`, `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_div_le`, `Papers.arxiv_1503_04886.gsf_stability_l1`, `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_div_le_gsfCondNumber`, `Papers.arxiv_1503_04886.l1CondNumber_eq_effCondNumberI_mul_effCondNumberII`, `Papers.arxiv_1503_04886.maxRowL1Norm_inv_sub_gsfInv_le`, `Papers.arxiv_1503_04886.l2_opNorm_inv_sub_gsfInv_le`, `Papers.arxiv_1503_04886.l2_opNorm_inv_sub_gsfInv_div_le`, `Papers.arxiv_1503_04886.gsf_stability_l2` |
| **Sections 2 & 3.2** (Eq. (2.2), Eq. (3.24), Lemma 3.1 / Eq. (3.25), Eqs. (3.26)–(3.31), Theorem 3.3 / Eq. (3.32), Remark 3.3 / Eq. (3.33)) | Exact ODE differentiation of $u_m(t)$ and $y_m(t)$, exact residual formula and 2-norm identity; Lemma 3.1 rewriting $(A + G) V_m$; computed residual formula and 2-norm identity; real-minus-computed residual identity and operator-norm bound; column-error and Cauchy–Schwarz bounds; Theorem 3.3 stopping criterion and $\kappa_1^{\mathrm{GSF}}(I + \gamma A)$ reformulation; non-symmetric $3 \times 3$ Toeplitz witness | `Papers.arxiv_1503_04886.ShiftInvertArnoldi`: `Papers.arxiv_1503_04886.deriv_arnoldiExpCoeff`, `Papers.arxiv_1503_04886.deriv_arnoldiExpApprox`, `Papers.arxiv_1503_04886.arnoldiExpResidual_eq_exact`, `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_eq_exact`, `Papers.arxiv_1503_04886.shiftInvertMatrix_inv_eq_gsfInv`, `Papers.arxiv_1503_04886.add_inexactShiftInvertPerturb_mul`, `Papers.arxiv_1503_04886.inexactArnoldiComputedResidual_eq`, `Papers.arxiv_1503_04886.norm_inexactArnoldiComputedResidual_eq`, `Papers.arxiv_1503_04886.arnoldiExpResidual_sub_computed_eq`, `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_gsf`, `Papers.arxiv_1503_04886.inexactArnoldiTolerance_eq_gsf`, `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance`, `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_add_higher_order`, `Papers.arxiv_1503_04886.exists_nondegenerate_inexact_shift_invert_arnoldi_witness` |
