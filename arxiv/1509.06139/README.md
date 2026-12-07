# On the number of lambda terms with prescribed size of their De Bruijn representation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the number of lambda terms with prescribed size of their De Bruijn representation*
- **Author(s)**: Bernhard Gittenberger, Zbigniew Gołębiewski
- **Copyright**: Copyright © 2015 Bernhard Gittenberger, Zbigniew Gołębiewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.06139 (`arXiv:1509.06139v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Axiom Usage

This formalization covers **all** compiled mathematical definitions, combinatorial generating-series specifications, singularity and $\Delta$-domain transfer arguments, main asymptotic theorem, improved nested-radical bounds, certified numerical tables (Table 1), numerical asymptotic bounds (Lemmas 6, 7, and 8), and the disproof of the Grygiel–Lescanne conjecture in `arXiv:1509.06139v1` (`arxiv_ver.tex`), strictly inside `namespace Papers.arxiv_1509_06139`.

- **Axioms**: Every theorem in `Papers.arxiv_1509_06139` depends solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero external megatheorems.
- **Discrepancies & repairs**: Three compiled formula/hypothesis discrepancies (Lemma 5, Corollary 3, and the Section 5 innermost nested-radical display) have been formally disproved via standard-Lean-axioms counterexample theorems on admissible weights and repaired in full; see [Formalization Notes](#formalization-notes).
- **Empirical plots**: Figures 2 (`constant_nat.png`) and 3 (`constant_nat_bounds_improvement.png`) visualize the numerical coefficient ratios and bounds proved in `lemma_6_nat_exact`, `lemma_6_nat`, and `lemma_7_nat`, and introduce no additional mathematical claims.

## Upstream Mathematical Libraries Used

- `PaperLib.Combinatorics.Analytic.GeneratingSeries`: locally finite combinatorial classes (`Combinatorics.IsLocallyFiniteSize`), `countingSeq`, ordinary generating series `ogf`, and equivalence/sum/product combinators.
- `PaperLib.Combinatorics.Analytic.Pringsheim`: `HasNonnegCoeffs`, real/complex disc monotonicity, and strict modulus drop (`norm_evalAt_complex_lt_of_unit_pow_ne`).
- `PaperLib.Combinatorics.Analytic.{DeltaDomain,DeltaTransfer,AlgebraicSingularity,SingularityTransfer}`: rescaled $\Delta$-domains, Flajolet–Odlyzko square-root transfer (`isEquivalent_coeff_of_deltaDomain_real`, `isLittleO_iteratedDeriv_div_factorial_of_deltaDomain`), `Complex.simpleZeroQuotient`, and Hankel polar integral formulas.
- `TauCeti.RingTheory.PowerSeries.{Radius,OpenDisc.Basic,OpenDisc.Eval,Restricted}`: formal power series convergence radii and open-disc analytic evaluation.

## Module Architecture

| Module | Summary & Key Declarations |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_1509_06139/Defs.lean) | `SizeWeights`, `IsAdmissible` (Assumption 1), `natWeights`, `lessNatWeights`, `binWeights`, `zeroAppWeights`, `DeBruijnTerm`, `weightedSize`, `IsMOpen`, `SuccBounded`, `lInfSeries_eq`, `lSeries_eq`, `kSeries_eq`, `lBoundedSeries_eq`. |
| [BoundingSeries.lean](Papers/arxiv_1509_06139/BoundingSeries.lean) | Bounding classes `IsKBounded`, `IsLUpperLower`, generating series `kBoundedSeries`, `lUpperLowerSeries`, `kUpperLowerSeries`, Equations (10) and (13), the recurrence for $K_m^{(h,H)}(z)$, and all Figure 1 coefficientwise comparisons. |
| [Puiseux.lean](Papers/arxiv_1509_06139/Puiseux.lean) | `HasHalfExp` algebra (`add`, `sub`, `const_mul`, `mul`, `inv_sub`, `sqrt`, `hasHalfExp_of_differentiableOn_ball`) and `isEquivalent_coeff`. |
| [CharPoly.lean](Papers/arxiv_1509_06139/CharPoly.lean) | `charPoly`, `charPolyC`, unique root `rho w ∈ (0, 1)`, Daffodil strict positivity `one_sub_evalAt_charRatioSeries_re_pos`, `aInf > 0`, `bInf < 0`. |
| [LInfConvergence.lean](Papers/arxiv_1509_06139/LInfConvergence.lean) | Exact radius `lInfSeries_radius`, `lInfSeries_evalAt_eq`, and `lInfSeries_evalAt_rho`. |
| [Singularity.lean](Papers/arxiv_1509_06139/Singularity.lean) | Glued $\Delta$-domain continuation `lInfFun`, Proposition 1 (`lInfFun_hasHalfExp`), and Corollary 1 (`lInfCount_asymp`). |
| [Radii.lean](Papers/arxiv_1509_06139/Radii.lean) | Bounded-successor root `rhoBounded`, `lBoundedSeries_radius`, Lemma 1 (`kSeries_radius`), Lemma 2 (`lSeries_radius_eq`), and Lemma 3 (`lSeries_radius`). |
| [TailShift.lean](Papers/arxiv_1509_06139/TailShift.lean) | `HasHalfExp.sum`/`prod`, `HasHalfExp.isLittleO_coeff`, boundary $\Delta$-domain positivity `exists_rescaledDeltaDomain_re_pos`, and `tailSeries_succ_eq_of_ge`. |
| [UpperBound.lean](Papers/arxiv_1509_06139/UpperBound.lean) | `kBoundedSeries_tail_eq`, Lemma 4 (`kBoundedFun_hasHalfExp`), `bInf_lt_dBounded`, and Corollary 2 (`lCount_limsup_le_cUpper`). |
| [LowerBound.lean](Papers/arxiv_1509_06139/LowerBound.lean) | `kUpperLowerSeries_tail_eq`, repaired `kUpperLowerFun` / `cUpperLower` / `dUpperLower`, and ball agreement `kUpperLowerFun_eqOn_ball`. |
| [MainTheorem.lean](Papers/arxiv_1509_06139/MainTheorem.lean) | Repaired Lemma 5 (`kUpperLowerFun_hasHalfExp`), counterexample `lemma_5_literal_false`, repaired Corollary 3 (`lCount_liminf_ge_cUnder`), counterexample `corollary_3_literal_false`, and Theorem 1 (`lCount_lower_upper_asymp`). |
| [ImprovedSeries.lean](Papers/arxiv_1509_06139/ImprovedSeries.lean) | Section 5 series `lImpUpperSeries`, `lImpLowerSeries`, Puiseux recurrences `cImpUpper`, `dImpUpper`, `cImpBar`, `cImpLower`, `dImpLower`, `cImpUnder`. |
| [ImprovedBounds.lean](Papers/arxiv_1509_06139/ImprovedBounds.lean) | Backwards Puiseux propagation, `lCount_limsup_le_cImpBar`, `lCount_liminf_ge_cImpUnder`, `impUpper_nested_radical_discriminant`, and `section5_nested_radical_literal_false`. |
| [BinDP.lean](Papers/arxiv_1509_06139/BinDP.lean) | Vanishing below `a + bm` (`coeff_kUpperLowerSeries_eq_zero_of_lt`) and exact `ℕ` DP proving `0 ≤ [z^n](L_∞ - K_{13}^{(13,13)})` for `binWeights` (`n < 65`). |
| [DInt.lean](Papers/arxiv_1509_06139/DInt.lean) | Outward-rounded dyadic interval arithmetic `DInt` (`2 ^ 60`), `fastOptSqrt`, `piDInt`, and backward interval evaluators `evalLBoundedAux`, `impRun`. |
| [KeyholeContour.lean](Papers/arxiv_1509_06139/KeyholeContour.lean) | General Hankel keyhole contour lower bound `hankel_keyhole_re_coeff_ge` via dominated convergence on slit discs. |
| [CDInt.lean](Papers/arxiv_1509_06139/CDInt.lean) | Complex dyadic intervals `CDInt`, algebraic slit-plane square roots, and Horner interval polynomials. |
| [IntervalBounds.lean](Papers/arxiv_1509_06139/IntervalBounds.lean) | Certified `evalModelDInt` evaluator and `evalModelDInt_sound` theorem for arbitrary `(h, H, M)`. |
| [SlitModel.lean](Papers/arxiv_1509_06139/SlitModel.lean) | Rationalized slit-disc model `slitModelFun`, cut limit `slitModelCutFun`, quadtree `checkQuadTree`, and cut verifier `checkCut1D`. |
| [TailAnalytic.lean](Papers/arxiv_1509_06139/TailAnalytic.lean) | Analytic slit-disc holomorphy, Hankel induction `hankelCheck`, and unified tail nonnegativity `slitModel_coeff_nonneg_ge`. |
| [NatModel.lean](Papers/arxiv_1509_06139/NatModel.lean) | `natWeights` root/constants (`rho_natWeights_mem`, `natWeights_aInf_bInf_eq`, `natWeights_rho_aInf_bInf_approx`), Table 1 (`natWeights_table1`), Lemma 6 (`lemma_6_nat_exact`, `lemma_6_nat`), tail positivity `natWeights_tail_coeff_nonneg_13`, and Lemma 7 (`lemma_7_nat`). |
| [BinModel.lean](Papers/arxiv_1509_06139/BinModel.lean) | `binWeights` root (`rho_binWeights_mem`, `binWeights_rho_approx`), tail positivity `binWeights_tail_coeff_nonneg_13`, Lemma 8 (`lemma_8_bin`), and `grygiel_lescanne_conjecture_disproof`. |

## Paper-to-Lean Correspondence

| Source Reference (`arxiv_ver.tex`) | Formalized Declaration(s) in `Papers.arxiv_1509_06139` |
| :--- | :--- |
| Abstract: Grygiel–Lescanne conjecture disproof (`L66-74`) | `grygiel_lescanne_conjecture_disproof` (`BinModel.lean`) |
| Definition 1 (`L93-105`), sizes (`L122-124`), models (`L130-139`) | `DeBruijnTerm`, `weightedSize`, `IsMOpen`, `natWeights`, `lessNatWeights`, `binWeights` (`Defs.lean`) |
| Assumption 1 (`L141-149`) | `SizeWeights`, `IsAdmissible`, `instIsAdmissible{Nat,LessNat,Bin,ZeroApp}` (`Defs.lean`) |
| Equations (1)–(2) (`L189-199`) | `lInfSeries`, `lInfSeries_eq` (`Defs.lean`) |
| Proposition 1 & Equation (3) (`L208-225`) | `rho`, `aInf`, `bInf`, `lInfFun`, `lInfFun_hasHalfExp` (`CharPoly.lean`, `Singularity.lean`) |
| Corollary 1 (`[z^n] L_∞(z)`, `L227-230`) | `lInfCount_asymp` (`Singularity.lean`) |
| Equations (4)–(6) (`L240-254`) | `lSeries`, `kSeries`, `lSeries_eq`, `kSeries_eq` (`Defs.lean`) |
| Theorem 1 & Equation (7) (`L257-266`) | `lCount_lower_upper_asymp` (`MainTheorem.lean`) |
| Bounded successors, Equations (8)–(9) (`L273-315`) | `lBoundedSeries`, `lBoundedSeries_eq`, `rhoBounded`, `tendsto_rhoBounded` (`Defs.lean`, `Radii.lean`) |
| Lemma 1, Lemma 2, Lemma 3 (`L321-372`) | `kSeries_radius`, `lSeries_radius_eq`, `lSeries_radius` (`Radii.lean`) |
| Figure 1 bounding chain (`L381-460`) | `coeff_lBoundedSeries_le_lSeries`, `coeff_kBoundedSeries_le_kSeries`, `coeff_lSeries_le_lUpperLowerSeries`, `coeff_kSeries_le_kUpperLowerSeries` (`BoundingSeries.lean`) |
| Section 3 Upper bound, Equations (10)–(12), Lemma 4 (`L466-605`) | `kBoundedSeries_eq`, `kBoundedFun_hasHalfExp`, `bInf_lt_dBounded` (`BoundingSeries.lean`, `UpperBound.lean`) |
| Corollary 2 (`L612-619`) | `cUpper`, `lCount_limsup_le_cUpper` (`UpperBound.lean`) |
| Section 4 Lower bound, Equations (13)–(15) & (19), Lemma 5 (`L628-689, 890-934`) | `lUpperLowerSeries`, `kUpperLowerSeries_eq`, `kUpperLowerFun_hasHalfExp`, `lemma_5_literal_false` (`BoundingSeries.lean`, `LowerBound.lean`, `MainTheorem.lean`) |
| Corollary 3 (`L695-704`) | `cUnder`, `lCount_liminf_ge_cUnder`, `corollary_3_literal_false` (`MainTheorem.lean`) |
| Section 5 `L_{m,M}^{(h)}, L_{m,M}^{(h,H)}` & nested radicals (`L708-760`) | `lImpUpperSeries`, `lImpLowerSeries`, `lCount_limsup_le_cImpBar`, `lCount_liminf_ge_cImpUnder`, `impUpper_nested_radical_discriminant`, `section5_nested_radical_literal_false` (`ImprovedSeries.lean`, `ImprovedBounds.lean`) |
| Section 6.1, Table 1 (`L793-815, 830-833`) | `natTable1Data`, `natWeights_table1` (`NatModel.lean`) |
| Lemma 6 & Equation (16) (`L768-834`) | `natWeights_aInf_bInf_eq`, `natWeights_rho_aInf_bInf_approx`, `lemma_6_nat_exact`, `lemma_6_nat` (`NatModel.lean`) |
| Lemma 7 & Equation (17) (`L841-851`) | `natWeights_tail_coeff_nonneg_13`, `lemma_7_nat` (`BinDP.lean`, `TailAnalytic.lean`, `NatModel.lean`) |
| Section 6.2, Lemma 8 & Equation (18) (`L867-882`) | `binWeights_rho_approx`, `binWeights_tail_coeff_nonneg_13`, `lemma_8_bin` (`BinDP.lean`, `TailAnalytic.lean`, `BinModel.lean`) |

## Formalization Notes

This section records statement discrepancies and minor typographical notes observed when formalizing Bernhard Gittenberger and Zbigniew Gołębiewski, *"On the number of lambda terms with prescribed size of their De Bruijn representation"* (`arXiv:1509.06139v1`, `arxiv_ver.tex`). All counterexample proofs and sharp repairs below hold in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on admissible weight tuples (`Papers.arxiv_1509_06139.IsAdmissible`, inhabited by `Papers.arxiv_1509_06139.natWeights` and `Papers.arxiv_1509_06139.binWeights`).

### Statement Discrepancies Repaired and Verified with Counterexamples

1. **Remainder factor in Equation (14) and Lemma 5 (`arxiv_ver.tex:653, 661-689, 922-925`)**
   - **Discrepancy**: In the remainder term of the solved functional equation for $K_m^{(h,H)}(z)$ (Equation (14)) and the corresponding formulas for $R_{c_m^{(h,H)}}$ and $R_{d_m^{(h,H)}}$ in Lemma 5, the preprint writes $(1 - z^d)$ and $(1 - \rho^d)$ in the denominator. This comes from the geometric variable sum $z^a \sum_{j=H}^\infty z^{bj} = \frac{z^{a+bH}}{1 - z^b}$, whose factor is $(1 - z^b)$ rather than $(1 - z^d)$. In addition, Lemma 5 states only the $m < H$ formula without separating the $H \le m$ case.
   - **Standing-hypothesis counterexample**: For binary lambda calculus (`Papers.arxiv_1509_06139.binWeights`, where $a = c = d = 2$ and $b = 1$, satisfying `Papers.arxiv_1509_06139.IsAdmissible` via `Papers.arxiv_1509_06139.instIsAdmissibleBin`) with $h = H = 1$ and $m = 0$, the literal constant term `Papers.arxiv_1509_06139.cUpperLowerLit binWeights 1 1 0` is strictly smaller than the true value `Papers.arxiv_1509_06139.cUpperLower binWeights 1 1 0`, so no analytic continuation on a rescaled $\Delta$-domain agreeing with $K_0^{(1,1)}(z)$ on the open convergence disc $|z| < \rho_{bin}$ can have constant term `cUpperLowerLit binWeights 1 1 0`. Proved in `Papers.arxiv_1509_06139.lemma_5_literal_false`.
   - **Repair and full formalization**: `Papers.arxiv_1509_06139.cUpperLower`, `Papers.arxiv_1509_06139.dUpperLower`, `Papers.arxiv_1509_06139.remCUpperLower`, and `Papers.arxiv_1509_06139.remDUpperLower` replace $(1 - \rho^d)$ with $(1 - \rho^b)$ and handle both $m < H$ and $H \le m$; `Papers.arxiv_1509_06139.kUpperLowerFun_hasHalfExp` proves the repaired Puiseux expansion for all admissible weights and all $h, H, m \ge 0$, and all downstream results (Theorem 1, Section 5, and Lemmas 6, 7, and 8) use the repaired formulas.

2. **Positivity hypothesis in Corollary 3 (`arxiv_ver.tex:695-704`)**
   - **Discrepancy**: Corollary 3 asserts without side condition that
     $$\liminf_{n \to \infty} \frac{[z^n] L_m(z)}{\underline{C}\, n^{-3/2} \rho^{-n}} \geq 1, \qquad \underline{C} = \frac{b_\infty - d_m^{(h,H)}}{\Gamma(-1/2)},$$
     for any $h, H, m$. However, $\underline{C} > 0$ holds if and only if $b_\infty < d_m^{(h,H)}$; when $d_m^{(h,H)} < b_\infty$, $\underline{C} < 0$ reverses the inequality so the ratio is $\le 0$. Indeed, Section 6.1 (`arxiv_ver.tex:830-833`) later remarks that for natural counting with $m = 0$ and $1 \le h = H \le 7$ one obtains negative values of $\underline{C}^{(nat)}$.
   - **Standing-hypothesis counterexample**: For natural counting (`Papers.arxiv_1509_06139.natWeights`, $a = b = c = d = 1$, satisfying `IsAdmissible` via `Papers.arxiv_1509_06139.instIsAdmissibleNat`) with $h = H = 1$ and $m = 0$, we have `dUpperLower natWeights 1 1 0 < bInf natWeights`, `cUnder natWeights 1 1 0 < 0`, and the ratio `liminf` is $\le 0 < 1$. Proved in `Papers.arxiv_1509_06139.corollary_3_literal_false`.
   - **Repair and full formalization**: `Papers.arxiv_1509_06139.lCount_liminf_ge_cUnder` proves the lower bound under the sharp hypothesis `bInf w < dUpperLower w h H m` (equivalent to `0 < cUnder w h H m` by `cUnder_pos_iff`). As shown in `MainTheorem.lean`, `dUpperLower w 1 M M → 0` as $M \to \infty$, so sufficiently large $H$ always satisfies `bInf w < dUpperLower w 1 H H`, completing the proof of Theorem 1 (`lCount_lower_upper_asymp`).

3. **Innermost radical in the Section 5 nested-radical display (`arxiv_ver.tex:745, 750-751`)**
   - **Discrepancy**: The Section 5 display formulas for $L_{m,M}^{(h)}(z)$ and $L_{m,M}^{(h,H)}(z)$ write the innermost radical as
     $$\sqrt{1 - 4 z^{a+d} \frac{1 - z^{(M-1)b}}{1 - z^b} - 2 z^c + 2 z^c \sqrt{L_\infty(z) - K_M^{(h)}(z)}}$$
     (and similarly with $K_M^{(h,H)}$). While intermediate layers satisfy $D_k(z) = 1 - 4 z^{a+d}\frac{1-z^{kb}}{1-z^b} - 2 z^c + 2 z^c \sqrt{D_{k+1}(z)}$ because $L_{k+1,M}(z) = \frac{1 - \sqrt{D_{k+1}(z)}}{2 z^d}$, the terminal step $k = M - 1$ directly substitutes $L_{M,M}(z) = L_\infty(z) - K_M(z)$ into $D_{M-1}(z) = 1 - 4 z^{a+d}\frac{1-z^{(M-1)b}}{1-z^b} - 4 z^{c+d} L_{M,M}(z)$, rather than taking $\sqrt{L_\infty(z) - K_M(z)}$ under a completed-square $-2 z^c + 2 z^c \sqrt{\cdot}$ expression.
   - **Standing-hypothesis counterexample**: For `natWeights` with $M = 1, m = 0$, on punctured neighborhoods of $0$ ($z \neq 0$), the literal display formula $\frac{1 - \sqrt{1 - 2z + 2z\sqrt{L_\infty(z) - K_1^{(1)}(z)}}}{2z}$ converges to $1/2 \neq 0$ as $z \to 0$ ($z \neq 0$), whereas $L_{0,1}^{(1)}(z) \to L_{0,1}^{(1)}(0) = 0$; consequently the literal formula cannot equal $L_{0,1}^{(1)}(z)$ on any punctured neighborhood of $0$. Proved in `Papers.arxiv_1509_06139.section5_nested_radical_literal_false`.
   - **Repair and full formalization**: `Papers.arxiv_1509_06139.impUpper_nested_radical_discriminant` states and proves the corrected recursive discriminant relation for $m + 1 = M$ and $m + 1 < M$, and all Section 5 analytic continuations and asymptotic bounds (`Papers.arxiv_1509_06139.lCount_limsup_le_cImpBar`, `Papers.arxiv_1509_06139.lCount_liminf_ge_cImpUnder`) use the exact algebraic recurrence.

### Minor Typographical and Formalization Notes

- **Abstract asymptotic notation (`arxiv_ver.tex:68`)**: The abstract quotes the Grygiel–Lescanne conjecture as $o(n^{-3/2} \tau^{-n})$ with $\tau \approx 1.963448\ldots$. Since $\rho_{bin} \approx 0.509308127\ldots$ and $\rho_{bin}^{-1} \approx 1.963448\ldots$, the intended exponent has $\tau^n = \rho_{bin}^{-n}$. `Papers.arxiv_1509_06139.grygiel_lescanne_conjecture_disproof` refutes $o(n^{-3/2} \rho_{bin}^{-n})$.
- **Binding scope in Definition 1 (`arxiv_ver.tex:93-105`)**: The informal prose states that a variable index $n$ is bound when the prefix up to that variable contains at least $n$ symbols $\lambda$. Functional Equations (4) and (8) and the paper's worked example (`arxiv_ver.tex:113-115`) formalize standard De Bruijn AST abstraction depth (`Papers.arxiv_1509_06139.IsMOpen`).
- **Sign of $b_\infty$ in Section 6.1 (`arxiv_ver.tex:787`)**: The text writes $b_\infty = \frac{1}{\rho-1}\sqrt{\frac{1+\rho+\rho^2-\rho^3}{2\rho}} \approx 2.15093\ldots$, omitting the minus sign in the numerical decimal approximation; the formula itself evaluates to $\approx -2.15093\ldots$ (proved in `Papers.arxiv_1509_06139.natWeights_aInf_bInf_eq` and `natWeights_rho_aInf_bInf_approx`), matching $C = -b_\infty/(2\sqrt{\pi}) \approx 0.606767\ldots$ in `arxiv_ver.tex:790-791`.
- **Numerical constants in Lemma 6 and Lemma 8**:
  - For $h = H = 15$ (`arxiv_ver.tex:776-777, 829`), Lemma 6 gives conservative numerical values $\underline{C}^{(nat)} \approx 0.00404525\ldots$ and $\overline{C}^{(nat)} \approx 0.18086721\ldots$ (verified in `Papers.arxiv_1509_06139.lemma_6_nat`), while the exact formulas evaluated at Table 1's $h = H = 15$ row satisfy $0.00488455 < \underline{C}_{15}^{(nat)} < 0.00488458$ and $0.18032430 < \overline{C}_{15}^{(nat)} < 0.18032433$ (`Papers.arxiv_1509_06139.lemma_6_nat_exact`).
  - In Lemma 8 (`arxiv_ver.tex:876`), the numerical value $\overline{\overline{C}}^{(bin)} \approx 0.01254593001167\ldots$ is printed as `0.01254593...` (truncated rather than rounded up); `Papers.arxiv_1509_06139.lemma_8_bin` certifies $0.01252417 < \underline{\underline{C}}^{(bin)} < 0.01252418$ and $0.01254593 < \overline{\overline{C}}^{(bin)} < 0.01254594$.
- **Proof-body display typos**: Minor indices in intermediate displays (`arxiv_ver.tex:218` writes $a+b$ for $a+d$ in $f'(z)$; `arxiv_ver.tex:369` writes $(1-z)^c$ for $(1-z^c)^2$ in the proof of Lemma 3; `arxiv_ver.tex:578-579` writes $\tilde{c}_{m,i},\tilde{d}_{m,i}$ for $\tilde{c}_{m,j},\tilde{d}_{m,j}$; `arxiv_ver.tex:920` writes $\sum_{j=m}^H$ for $\sum_{j=m}^{H-1}$) do not affect the formal theorem statements or proofs.
