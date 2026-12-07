# Convolution and Product Theorem for the Special Affine Fourier Transform

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayush Bhandari and Ahmed Zayed, *Convolution and Product Theorem for the Special Affine Fourier Transform* (`arXiv:1506.07240v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Disclosure**: Two literal equations in `arXiv:1506.07240v1` do not hold as printed and are explicitly refuted by formalized Gaussian counterexamples:
- The inverse SAFT normalization/phase equation (Eq. (7), `ReportFormatCP.tex:216–218`), refuted by `Papers.arxiv_1506_07240.isaft_literal_counterexample` and `Papers.arxiv_1506_07240.isaft_literal_counterexample_inner`, with sharp corrected identities `isaft_eq_self`, `isaft_eq_ae`, and `isaft_eq_self_inner`.
- The SAFT product theorem phase constant (Theorem 1 Part II, `ReportFormatCP.tex:282–284`), refuted by `Papers.arxiv_1506_07240.product_literal_counterexample`, with sharp corrected identity `saft_invSaftPhase_mul`.

All remaining independent results—Theorem 1 Part I, Theorem 2, the zero-offset LCT specialization, and Table 1—are formalized under standard Lean axioms. See `## Formalization Notes` below for details.

## Source & Attribution

- **Title**: *Convolution and Product Theorem for the Special Affine Fourier Transform*
- **Author(s)**: Ayush Bhandari, Ahmed Zayed
- **Copyright**: Copyright © 2015 Ayush Bhandari, Ahmed Zayed (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.07240 (`arXiv:1506.07240v1`); arXiv cs.IT (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Inverse SAFT normalization and phase constant (Eq. (7), `ReportFormatCP.tex:216–218`, `arXiv:1506.07240v1`)**:
   The literal inversion equation
   $$f(t) = C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} \langle \widehat{f}_{\boldsymbol{\Lambda}_S}, \kappa_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(\cdot, t) \rangle, \qquad C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} = \exp\left(\frac{i}{2}(cdp^2 + abq^2 - 2adpq)\right)$$
   does not hold as printed. With the SAFT kernel $\kappa_{\boldsymbol{\Lambda}_S}(t, \omega) = K_b^* \exp\bigl(-\frac{i}{2b}(at^2 + d\omega^2 + 2t(p - \omega) - 2\omega(dp - bq))\bigr)$ and $K_b = (2\pi b)^{-1/2}$ (`ReportFormatCP.tex:161`, omitting the optional phase factor $\exp(i dp^2 / (2b))$ commented out in the TeX source), the $(0, 1)$-entry of $\boldsymbol{\Lambda}_S^{\mathrm{inv}}$ (`ReportFormatCP.tex:203–212`) is $-b$. Under the principal square-root branch $K_{-b} = (-2\pi b)^{-1/2}$, one has $K_{-b} K_b \cdot 2\pi |b| = -i$ for every $b \ne 0$ (`Papers.arxiv_1506_07240.saftConst_neg_mul_saftConst_mul_two_pi_abs`), while the quadratic offset phases already cancel without $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$, yielding $\langle \widehat{f}_{\boldsymbol{\Lambda}_S}, \kappa_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(\cdot, t) \rangle = -i f(t)$. Under integrability of $f$ and $\mathcal{F}(\vec{f}_{\boldsymbol{\Lambda}})$, `Papers.arxiv_1506_07240.isaft_eq_ae` proves the sharp inversion identity $i \, \widehat{(\widehat{f}_{\boldsymbol{\Lambda}_S})}_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t) = f(t)$ a.e. for all $b \ne 0$, `Papers.arxiv_1506_07240.saft_inv_saft_eq`, `Papers.arxiv_1506_07240.isaft_eq_self`, and `Papers.arxiv_1506_07240.isaft_eq_self_inner` prove pointwise recovery at every continuity point $t$ of $f$, and `Papers.arxiv_1506_07240.isaft_literal_counterexample` / `Papers.arxiv_1506_07240.isaft_literal_counterexample_inner` refute the literal equation by exhibiting $\boldsymbol{\Lambda} = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$, $\underline{\lambda} = (0, 0)$, $f(t) = e^{-\pi t^2}$, and $t = 0$ where $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} \langle \widehat{f}_{\boldsymbol{\Lambda}_S}, \kappa_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(\cdot, 0) \rangle = -i \ne 1 = f(0)$.

2. **Phase constant in the SAFT product theorem (Theorem 1 Part II, `ReportFormatCP.tex:282–284`, `arXiv:1506.07240v1`)**:
   The literal product equation
   $$\widehat{h}_{\boldsymbol{\Lambda}_S}(\omega) = C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} (\widehat{f}_{\boldsymbol{\Lambda}_S} *_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} \widehat{g}_{\boldsymbol{\Lambda}_S})(\omega) \qquad \text{for } h(t) = \Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t) f(t) g(t)$$
   does not hold as printed. In the proof of Theorem 1 Part II (`ReportFormatCP.tex:328–352`), substituting $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$ from Eq. (7) into both the inverse transform and the auxiliary factor $I_f(t)$ introduces an extra overall factor of $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$. Because $K_b^* K_b \cdot 2\pi |b| = 1$ (`Papers.arxiv_1506_07240.saftConst_mul_star`), the exact identity holds with unit prefactor:
   $$\widehat{(\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} f g)}_{\boldsymbol{\Lambda}_S}(\omega) = (\widehat{f}_{\boldsymbol{\Lambda}_S} *_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} \widehat{g}_{\boldsymbol{\Lambda}_S})(\omega).$$
   `Papers.arxiv_1506_07240.saft_invSaftPhase_mul` proves this sharp identity for all $b \ne 0$, and `Papers.arxiv_1506_07240.product_literal_counterexample` refutes the literal equation by exhibiting $\boldsymbol{\Lambda} = \bigl[\begin{smallmatrix} 1 & 1 \\ -1 & 0 \end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$, $\underline{\lambda} = (0, 1)$, $f(t) = g(t) = e^{-\pi t^2}$, and $\omega = 0$ where $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} = e^{i/2} \ne 1$ and the two sides differ by $e^{i/2}$.

3. **Convolution normalization convention (`ReportFormatCP.tex:133` vs. `ReportFormatCP.tex:295, 412`)**:
   `ReportFormatCP.tex:133` defines the standard convolution $(f * g)(t) = \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} f(x) g(t - x)\,dx$ with a $1/\sqrt{2\pi}$ factor, whereas the derivations of Theorems 1 and 2 (`ReportFormatCP.tex:295, 412`) expand the inner convolution without $1/\sqrt{2\pi}$ so that the prefactors $K_b^2 \cdot 2\pi |b| = K_b$ (for $b > 0$) match the theorem statements. `Papers/arxiv_1506_07240/Defs.lean` defines both `stdConv` (with $1/\sqrt{2\pi}$, used in `fourierUnitary_stdConv`) and `integralConv` (unnormalized integral convolution, used in `saftConv`, `invSaftConv`, and `phaseFreeSaftConv`).

4. **Variable symbol in the $b = 0$ branch of Eq. (4) (`ReportFormatCP.tex:174`)**:
   In `ReportFormatCP.tex:174`, the $b = 0$ branch of $\widehat{f}_{\boldsymbol{\Lambda}_S}(\omega)$ prints $\sqrt{d} e^{i\frac{cd}{2}(\omega - p)^2 + i\omega q} x(d(\omega - p))$, writing $x$ as a typographical slip for the input signal $f$. `Papers.arxiv_1506_07240.saft` evaluates $f(\Lambda_{1,1}(\omega - p))$.

5. **Complex-parameter matrix entries in Table 1 (`TableTransformNewRTex.tex:40–56`) and `PaperLib` OLCT relation**:
   - **Bilateral Laplace Transform (`TableTransformNewRTex.tex:49`)**: $\bigl[\begin{smallmatrix} 1 & ib \\ i & 1 \end{smallmatrix}\bigr]$ has determinant $1 + b$ (`Papers.arxiv_1506_07240.det_bilateralLaplaceMatrix`), which is not $1$ for any $b \ne 0$ (`Papers.arxiv_1506_07240.bilateralLaplaceMatrix_det_ne_one`).
   - **Bargmann Transform (`TableTransformNewRTex.tex:53–56`)**: $\frac{1}{\sqrt{2}}\bigl[\begin{smallmatrix} 0 & e^{-i\pi/2} \\ -e^{-i\pi/2} & 1 \end{smallmatrix}\bigr]$ has determinant $-1/2 \ne 1$ (`Papers.arxiv_1506_07240.det_bargmannMatrix`, `Papers.arxiv_1506_07240.bargmannMatrix_det_ne_one`).
   - **Analytic kernel, non-unitarity, and `PaperLib` OLCT bridge**: Conjugating $b$ inside $\kappa_{\boldsymbol{\Lambda}_S}^*$ would reverse the sign of the kernel exponent for complex entries; the complex Table 1 entries are recovered via the analytic-parameter extension `Papers.arxiv_1506_07240.saftComplex`, and complex chirp modulation fails unimodularity whenever $a/b \notin \mathbb{R}$ (`Papers.arxiv_1506_07240.chirpModComplex_gaussWeierstrass_norm_sq_ne_one`). On real $\mathrm{SL}_2(\mathbb{R})$ matrices with $b \ne 0$, `Papers.arxiv_1506_07240.saft_eq_olct1D`, `saftConv_eq_olctConv1D`, and `invSaftConv_eq_olctDualConv1D` relate the paper's SAFT operators (with normalization $K_b = (2\pi b)^{-1/2}$ and without the $\exp(i d p^2 / (2b))$ factor commented out at `ReportFormatCP.tex:161`) to `PaperLib`'s `MeasureTheory.olct1D`, `MeasureTheory.olctConv1D`, and `MeasureTheory.olctDualConv1D`.

## Scope

All definitions, intermediate identities, and theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℝ`, `Matrix.SpecialLinearGroup (Fin 2) ℂ`, Bochner integration, and Fourier transform / inversion libraries, together with `PaperLib`'s 1D Offset Linear Canonical Transform library (`PaperLib.Analysis.LinearCanonicalTransform.{Offset,OffsetConvolution}`).

- **Covered results**:
  - Unitary Fourier transform (Eq. (1)) and the classical Fourier convolution theorem (Eq. (2)).
  - Special Affine Fourier Transform (SAFT) kernel (Eq. (3)), forward transform (Eq. (4)), augmented parameter matrix (Eq. (5)), and inverse parameters (Eq. (6)).
  - Chirp modulation (Definition 1, Eqs. (8)–(9)), SAFT convolution (Definition 2, Eq. (10), Figure 1 `SAFTConvolution.pdf`), and phase-free SAFT convolution (Definition 3).
  - Theorem 1 Part I (SAFT convolution theorem) together with the separable integral factorization (Eqs. (11)–(13)).
  - Sharp SAFT inversion identity (Eq. (7)) along with explicit Gaussian counterexamples isolating the normalization/phase discrepancy in the source preprint.
  - Theorem 1 Part II (SAFT product theorem) along with an explicit Gaussian counterexample isolating the spurious phase constant in the source preprint.
  - Theorem 2 (phase-free SAFT convolution theorem), its zero-offset Linear Canonical Transform (LCT) specialization, and concrete Gaussian non-vacuity instantiations.
  - All real $\mathrm{SL}_2(\mathbb{R})$ specializations listed in Table 1.
  - All five complex-parameter transform rows in Table 1 via the analytic-parameter extension `saftComplex`: $\mathrm{SL}_2(\mathbb{C})$ membership and integral reductions for the Laplace, Fractional Laplace, and Gauss--Weierstrass transforms, exact determinant and integral computations for the printed Bilateral Laplace and Bargmann matrices, and non-unitarity of complex chirp modulation.

## Module Map

- `Papers/arxiv_1506_07240.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_1506_07240/Defs.lean`: Core definitions (`fourierUnitary`, `stdConv`, `integralConv`, `saftConst`, `saftKernel`, `saftInner`, `saft`, `invOffset`, `invPhaseConst`, `chirpMod`, `upChirp`, `downChirp`, `saftConv`, `invSaftConv`, `saftPhase`, `invSaftPhase`, `phaseFreeSaftConv`, `halfOffset`), algebraic identities, `saft_eq_fourierTransform`, and `PaperLib` OLCT bridge identities (`star_saftKernel_eq_olctKernel1D`, `saft_eq_olct1D`).
- `Papers/arxiv_1506_07240/Convolution.lean`: Fourier convolution theorem (`fourierUnitary_stdConv`), Figure 1 block-diagram identity (`saftConv_eq_blockDiagram`), separable integral lemmas (`saftSepIntegral`, `saftSepIntegral_eq`, `saft_saftConv_eq_mul_sepIntegral`), Theorem 1 Part I (`saft_saftConv`), and non-vacuity witnesses.
- `Papers/arxiv_1506_07240/Product.lean`: Sharp SAFT inversion theorems (`saft_inv_saft_eq`, `isaft_eq_self`, `isaft_eq_ae`, `isaft_eq_self_inner`), sharp SAFT product theorem (`saft_invSaftPhase_mul`), non-vacuity witnesses, and Gaussian counterexamples (`isaft_literal_counterexample`, `isaft_literal_counterexample_inner`, `product_literal_counterexample`).
- `Papers/arxiv_1506_07240/PhaseFree.lean`: Theorem 2 (`saft_phaseFreeSaftConv`), LCT specialization (`saft_phaseFreeSaftConv_zero_offset`), Table 1 real $\mathrm{SL}_2(\mathbb{R})$ matrices and SAFT specializations, and Gaussian non-vacuity theorems.
- `Papers/arxiv_1506_07240/TableTransforms.lean`: Remaining real $\mathrm{SL}_2(\mathbb{R})$ SAFT specializations (`saft_lct`, `saft_frftMatrix`, `saft_offsetFrftMatrix`, `saft_offsetFtMatrix`, `saft_fresnelMatrix`, `saft_hyperbolicMatrix`, including degenerate $b = 0$ cases), `PaperLib` OLCT convolution bridges (`saftConv_eq_olctConv1D`, `invSaftConv_eq_olctDualConv1D`), complex-parameter analytic SAFT (`saftComplex`), and all five complex Table 1 entries (`laplaceMatrix`, `fractionalLaplaceMatrix`, `bilateralLaplaceMatrix`, `gaussWeierstrassMatrix`, `bargmannMatrix`).
