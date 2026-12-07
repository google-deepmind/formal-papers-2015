# Some Inverse Problems Associated with the Hill Operator (`arXiv:1504.06547v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Alp Arslan Kıraç, *Some inverse problems associated with Hill operator* (`arXiv:1504.06547v1`, `main.tex`).

## Formalization Notes

Two printed formulas in `main.tex` (`arXiv:1504.06547v1`) contain sign discrepancies under the paper's standing assumptions ($q \in L^1([0, 1]; \mathbb{R})$, $1$-periodic on $\mathbb{R}$). Both are amended in the formalization and paired with compiling counterexamples on genuine potentials satisfying all standing hypotheses.

1. **Positive-exponent phase in $R'_2$ (`main.tex:210`, Lemma 2.1(ii), Eq. (2.10))**
   - **Printed expression**: The remainder $R'_2$ in Eq. (2.10) is printed with inner-product factor
     $(q\,\Psi_{m,j}(x),\, e^{i(2(m + m_1 + m_2 + m_3) + 2)\pi x})$.
   - **Note**: Because the second equation Eq. (2.9) iterates the projection onto the negative mode $e^{-i(2m+2)\pi x}$ with indices shifted by $+m_1, +m_2, +m_3$ (`m_1, m_1 + m_2, m_1 + m_2 + m_3 \neq 0, -2m-2`), the iterated Fourier expansion accumulates the negative-phase factor
     $e^{-i(2(m + m_1 + m_2 + m_3) + 2)\pi x}$, not $+i(2(m + m_1 + m_2 + m_3) + 2)\pi x$.
   - **Compiling counterexample**: [`exists_potential_not_lemmaitera_neg_printed_sign`](Papers/arxiv_1504_06547/IterationCounterexample.lean#L623) (and [`not_lemmaitera_neg_printed_sign`](Papers/arxiv_1504_06547/IterationCounterexample.lean#L469)) in [`IterationCounterexample.lean`](Papers/arxiv_1504_06547/IterationCounterexample.lean) prove that for the smooth $1$-periodic mean-zero potential $q(x) = 4\cos(2\pi x) + 2\sin(2\pi x)$, the identity Eq. (2.9) fails for all sufficiently large $m$ if `R'_2` uses the printed $+i(\dots)$ exponent.
   - **Formalization repair**: [`hillRemainderR2Prime`](Papers/arxiv_1504_06547/SpectralDefs.lean#L316) in [`SpectralDefs.lean`](Papers/arxiv_1504_06547/SpectralDefs.lean) and [`lemmaitera_neg`](Papers/arxiv_1504_06547/EigenfunctionFourier.lean#L1104) in [`EigenfunctionFourier.lean`](Papers/arxiv_1504_06547/EigenfunctionFourier.lean) use the negative-phase mode `PaperLib.ODE.hillHalfMode (-((K : ℤ) + 2 * (m₁ + m₂ + m₃)))`.

2. **Sign of the leading $\int_0^1 q^2$ term in `a₁` and second-order eigenvalue asymptotics (`main.tex:374, 391, 417–420, 495–496, 510`, Lemma 2.2, Eqs. (2.32)–(2.33), (2.45)–(2.46))**
   - **Printed expressions**: Lemma 2.2 (Eq. (2.32), `main.tex:374`) writes
     $$a_1(\lambda_{2m+j}) = -\frac{1}{(2\pi(2m+2))^2}\int_0^1 q^2(x)\,dx + o(m^{-2}).$$
     In its proof, the intermediate integration-by-parts display Eq. (2.33) (`main.tex:391`) inherits the opposite sign, so evaluating Eq. (2.33) at `main.tex:417–420` yields the printed $-1$ leading term of Eq. (2.32). Substituting Eq. (2.32) into Eqs. (2.6) and (2.9) in the proof of Theorem 1.2 then produces Eq. (2.45) (`main.tex:495–496`) and Eq. (2.46) (`main.tex:510`) with the opposite sign:
     $$\lambda_{2m+j} = (2m+2)^2\pi^2 - \frac{1}{(2\pi(2m+2))^2}\int_0^1 q^2(x)\,dx + o(m^{-2}).$$
   - **Note**: In the symmetrization step (`main.tex:381, 385, 388`), pairing $m_1$ with $-m_1$ via
     $$\frac{1}{m_1(K - m_1)} + \frac{1}{(-m_1)(K + m_1)} = \frac{2}{K^2 - m_1^2}$$
     and converting to the Parseval convolution $\int_0^1 (G^+ - G^+_0)^2 e^{i 4K\pi x}\,dx$ before integrating by parts in Eq. (2.33) omits an overall minus sign. The exact asymptotic expansions are
     $$a_1(\lambda_K) = +\frac{1}{(2\pi K)^2}\int_0^1 q^2(x)\,dx + o(K^{-2}), \qquad \lambda_K = (K\pi)^2 + \frac{1}{(2\pi K)^2}\int_0^1 q^2(x)\,dx + o(K^{-2}).$$
     (The final conclusion of Theorem 1.2 that $\int_0^1 q^2 = 0$ and $q = 0$ a.e. is unchanged.)
   - **Compiling counterexamples**: On the smooth $1$-periodic mean-zero Mathieu potential $q(x) = 2\cos(2\pi x)$ (which satisfies $l_n = o(n^{-2})$ and $\int_0^1 q^2 = 2$), [`not_lemmaa12_printed_neg_sign`](Papers/arxiv_1504_06547/SeriesAsymptotics.lean#L830) in [`SeriesAsymptotics.lean`](Papers/arxiv_1504_06547/SeriesAsymptotics.lean) refutes the printed `-1` leading term of Eq. (2.32), and [`not_isLittleO_pairEig_printed_neg_sign_sssson`](Papers/arxiv_1504_06547/Ambarzumyan.lean#L715) in [`Ambarzumyan.lean`](Papers/arxiv_1504_06547/Ambarzumyan.lean) refutes the printed `-` leading term of Eq. (2.46).
   - **Formalization repair**: [`isLittleO_tsum_a1_of_ac`](Papers/arxiv_1504_06547/PerturbationIntegrals.lean#L1019), [`lemmaa12_periodic`](Papers/arxiv_1504_06547/SeriesAsymptotics.lean#L761), [`lemmaa12_antiperiodic`](Papers/arxiv_1504_06547/SeriesAsymptotics.lean#L795), and [`isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength`](Papers/arxiv_1504_06547/Ambarzumyan.lean#L457) establish the positive `+ (2π K)⁻² ∫₀¹ q²` coefficient.

## Source & Attribution

- **Title**: *Some inverse problems associated with Hill operator*
- **Author(s)**: Alp Arslan Kıraç
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1504.06547 (`arXiv:1504.06547`, `arXiv:1504.06547v1`); arXiv math.SP (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axiom & Scope Disclosure

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_1504_06547` and in the supporting `PaperLib.Analysis.ODE.Hill.*` modules depends strictly on standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem`s, zero open-conjecture hypotheses, zero custom axioms, and zero `sorry`s.
- **Compiled paper scope**: Covers all compiled lemmas, theorems, and proof arguments of `main.tex` (`arXiv:1504.06547v1`), including Coskun's `O(n⁻²)` inverse Fourier decay bound (Eq. (1.3)), the third-order two-mode iteration identities (Lemma 2.1), Theorem 1.1 (`l_n = o(n⁻²) → c_n = o(n⁻²)`), the sharp `a₁, a₂` asymptotics (Lemma 2.2), and Theorem 1.2 parts `(i)` and `(ii)` (proved for arbitrary threshold `n₀ : ℕ`, strictly generalizing the paper's `n₀(ε)` assumption), together with non-vacuity witnesses (`q = 0` and `q(x) = 2 cos(2π x)`).
- **Formalization notes**: Two sign discrepancies in `arXiv:1504.06547v1` (the phase exponent in Eq. (2.10) and the leading `K⁻² ∫₀¹ q²` sign in Eqs. (2.32)–(2.33), (2.45), and (2.46)) are amended in the main theorems and refuted in the printed forms by compiling counterexamples; see `## Formalization Notes`.

## Module Structure

- Paper module root: `Papers.arxiv_1504_06547.*`, with all paper declarations inside `namespace Papers.arxiv_1504_06547`.
- Reusable Carathéodory Hill spectral theory (`PaperLib.Analysis.ODE.Hill.*`, `namespace PaperLib.ODE`):
  - `PaperLib.Analysis.ODE.Hill.Basic`: Carathéodory Hill solutions, Wronskian, twisted/periodic/antiperiodic eigenpairs, fundamental matrix, Hill discriminant, and variation of constants.
  - `PaperLib.Analysis.ODE.Hill.Discriminant`, `Prufer`, `Dirichlet`, `Periodic`, `Asymptotics`: Prüfer phase, ordered Dirichlet/periodic/antiperiodic spectra, interlacing, gap lengths `PaperLib.ODE.hillGapLength`, high-frequency discriminant and eigenvalue asymptotics, and non-resonant separation.

| Module | Source correspondence (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`PotentialRegularity.lean`](Papers/arxiv_1504_06547/PotentialRegularity.lean) | Fourier & regularity setup (Eq. (1.3), Theorem 1.1) | `hillFourierCoeff`, `tendsto_hillFourierCoeff_cocompact`, `exists_ac_periodic_of_summable_mul_sq`, `isLittleO_inv_hillFourierCoeff_of_ac` |
| [`HarmonicSums.lean`](Papers/arxiv_1504_06547/HarmonicSums.lean) | Harmonic partial-fraction & convolution bounds | `ForbidTwo`, `ForbidPm`, `tsum_inv_abs_mul_sub_le`, `norm_tsum_b1_le`, `norm_tsum_b1_neg_le` |
| [`IterationAlgebra.lean`](Papers/arxiv_1504_06547/IterationAlgebra.lean) | Series reindexing (Eqs. (2.11), (2.38), (2.39)) & dichotomy | `tsum_a1_eq_a1'`, `tsum_a2_partial_fraction_split`, `doubleEigenvalue_coeff_bound`, `simpleEigenvalue_coeff_bound` |
| [`PerturbationIntegrals.lean`](Papers/arxiv_1504_06547/PerturbationIntegrals.lean) | Primitives `Q, G^±` & `b₁, b'₁, a₁` asymptotics (Eqs. (2.20), (2.33)) | `hillPrimQCentered`, `hillPrimGPosCentered`, `isLittleO_tsum_b1_of_ac`, `isLittleO_tsum_a1_of_ac` |
| [`SecondOrderIntegrals.lean`](Papers/arxiv_1504_06547/SecondOrderIntegrals.lean) | Double sums `S₁`–`S₄` & `a₂` decay (Eqs. (2.38), (2.40)) | `integral_hillPrimQCentered_sq_mul_eq_zero`, `tendsto_tsum_S1_atTop`..`S4_atTop`, `isLittleO_tsum_a2_of_ac` |
| [`SpectralDefs.lean`](Papers/arxiv_1504_06547/SpectralDefs.lean) | Inner product, `Λ`, projections & series (Eqs. (2.3), (2.7), (2.8), (2.10)) | `hillInner`, `hillModeShift`, `hillProjPos`, `hillProjNeg`, `hillEigenRemainder`, `hillSeriesA1`..`B2`, `hillRemainderR2`, `hillRemainderR2Prime` |
| [`EigenfunctionFourier.lean`](Papers/arxiv_1504_06547/EigenfunctionFourier.lean) | Expansion, Parseval/sup bounds & Lemma 2.1 (Eqs. (2.3)–(2.15)) | `hillModeShift_mul_hillInner_eq`, `norm_hillEigenRemainder_le`, `abs_norm_sq_hillProj_sub_one_le`, `lemmaitera_pos`, `lemmaitera_neg`, `eventually_lemmaitera_periodic`, `eventually_lemmaitera_antiperiodic` |
| [`SeriesAsymptotics.lean`](Papers/arxiv_1504_06547/SeriesAsymptotics.lean) | Symmetry, Eqs. (2.16), (2.20)–(2.22), Lemma 2.2 | `hillSeriesA1Prime_eq_hillSeriesA1`, `isLittleO_inv_hillModeShift_sub`, `lemmaa12_periodic`, `lemmaa12_antiperiodic`, `not_lemmaa12_printed_neg_sign` |
| [`FourierDecay.lean`](Papers/arxiv_1504_06547/FourierDecay.lean) | Bootstrap, Eq. (1.3), Theorem 1.1, witness `2 cos(2πx)` | `hillPairEigLower`, `hillPairEigUpper`, `isBigO_hillFourierCoeff_of_isBigO_hillGapLength`, `isLittleO_hillFourierCoeff_of_isLittleO_hillGapLength`, `isLittleO_hillGapLength_two_mul_cos` |
| [`IterationCounterexample.lean`](Papers/arxiv_1504_06547/IterationCounterexample.lean) | Counterexample to printed `+i` exponent in Eq. (2.10) | `exists_real_normalized_periodic_eigenpair`, `counterexamplePotential`, `exists_potential_not_lemmaitera_neg_printed_sign` |
| [`Ambarzumyan.lean`](Papers/arxiv_1504_06547/Ambarzumyan.lean) | Localization, `c₀ = 0` (Eq. (2.44)), Eq. (2.46), Theorem 1.2 | `eventually_abs_eig_sub_c0_le_log_div`, `isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength`, `main0_periodic`, `main0_antiperiodic`, `main0`, `main0_nonvacuity_zero`, `not_isLittleO_pairEig_printed_neg_sign_sssson` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_1504_06547
```
