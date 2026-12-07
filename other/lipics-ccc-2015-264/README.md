# Adaptivity Helps for Testing Juntas

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2015.264`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rocco A. Servedio, Li-Yang Tan, and John Wright, *"Adaptivity Helps for Testing Juntas"* (LIPIcs CCC 2015, `doi:10.4230/LIPIcs.CCC.2015.264`).

## Source & Attribution

- **Title**: *Adaptivity Helps for Testing Juntas*
- **Author(s)**: Rocco A. Servedio, Li-Yang Tan, and John Wright
- **Copyright**: Copyright © Rocco A. Servedio, Li-Yang Tan, and John Wright (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2015-264`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2015.264; LIPIcs CCC 2015
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every non-adaptive algorithm testing whether a black-box Boolean function $f : \{0,1\}^n \to \{0,1\}$ is a $k$-junta or $\varepsilon$-far from every $k$-junta (for $0 \le c < 1$ and $k^{-o_k(1)} \le \varepsilon \le o_k(1)$) must make at least
$$\Omega\!\left(\frac{k \log_2 k}{\varepsilon^c \log_2(\log_2 k / \varepsilon^c)}\right)$$
queries (`theorem_1_1`, `theorem_1_1_concrete`). The proof combines Yao's minimax principle over $\varepsilon$-biased random functions (`yao_minimax_junta`, `dNo_far_from_junta_prob`), directional saturation isoperimetry on the Boolean hypercube (`harper_bernstein_lindsey_hart`, `fact_2_5`, `prop_2_6_nat`, `prop_2_6_real_repair`), a low-preceding-degree query ordering (`prop_2_13`), an averaged bounded-differences inequality (`thm_2_9`), and concentration of the likelihood ratio via bucketing (`claim_2_15`, `prop_2_14`, `prop_2_8_eta`, `prop_2_8`).

All declarations in `Papers/lipics_ccc_2015_264/` live strictly inside `namespace Papers.lipics_ccc_2015_264` and build on canonical `Mathlib` and `PaperLib` carriers (`PaperLib.Coding.IsJunta`, `PaperLib.QueryComplexity.NonAdaptiveTester`, `PaperLib.QueryComplexity.relDistToSet`, `SimpleGraph.hypercubeGraph`, `InformationTheory.pmfTVDist`, and `Cslib.Probability.PMF.coin`).

## Modules

| Module | Contents |
| --- | --- |
| `Papers/lipics_ccc_2015_264.lean` | Root re-export of all paper modules |
| `Papers/lipics_ccc_2015_264/Defs.lean` | Core junta-testing definitions (`IsFarFromJunta`, `TestsJuntas`), directional edges, down-shift, distributions `dNo`/`dYesCoord`/`dYes`, `wtEps`, `iBias`, `tildeA` |
| `Papers/lipics_ccc_2015_264/Isoperimetry.lean` | Harper–Bernstein–Lindsey–Hart (`Theorem 2.2`), `Fact 2.5`, `Proposition 2.6` (integer form, real counterexample, and sharp real repair), unsaturated-direction lower bound, good ordering (`Proposition 2.13`) |
| `Papers/lipics_ccc_2015_264/Distributions.lean` | `Lemma 2.1` (`dNo` far-from-junta via finite Chernoff), Yao minimax reduction (`yao_minimax_junta`), mixture bound (`Lemma 2.7`), and likelihood formula (`Lemma 2.10`) |
| `Papers/lipics_ccc_2015_264/BoundedDiffs.lean` | Product coin PMF, suffix expectations, and `Theorem 2.9` (averaged bounded differences with bad event via exponential supermartingale) |
| `Papers/lipics_ccc_2015_264/ValBound.lean` | `Observations 2.11` & `2.12`, edge-product difference bound (`diff_le_valProd`), and `Claim 2.15` (`claim_2_15`, `valProdStrict_tail_le`) |
| `Papers/lipics_ccc_2015_264/Concentration.lean` | Dyadic bucketing, `Proposition 2.14` (`prop_2_14_m`, `prop_2_14`), and `Proposition 2.8` (`prop_2_8_eta`, `prop_2_8`) |
| `Papers/lipics_ccc_2015_264/MainTheorem.lean` | Concrete and asymptotic lower bounds (`theorem_1_1_concrete`, `theorem_1_1`), non-vacuity witness (`nonvacuity_testsJuntas`), and `c < 0` pole counterexample (`theorem_1_1_c_neg_pole`) |

## Statement-to-Formalization Mapping

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| $k$-junta & $(k,\varepsilon)$-tester | `main.tex:13-14` | `PaperLib.Coding.IsJunta`, `IsFarFromJunta`, `TestsJuntas` |
| Theorem 1.1 | `main.tex:16-22` | `theorem_1_1`, `theorem_1_1_concrete`, `theorem_1_1_c_neg_pole` |
| Induced $i$-edges $G_S$, $\mathcal{D}_{no}$, $\mathcal{D}_{yes}$ | `main.tex:26-33` | `dirEdgeFinset`, `dNo`, `dYesCoord`, `dYesMixture`, `dYes` |
| Lemma 2.1 | `main.tex:35-37` | `dNo_far_from_junta_prob` |
| Yao minimax reduction | `main.tex:39-40` | `embedPrefix`, `yao_minimax_junta` |
| Theorem 2.2 (Harper–Bernstein–Lindsey–Hart) | `main.tex:44-46` | `harper_bernstein_lindsey_hart` |
| Definition 2.3 ($m$-saturation) | `main.tex:48-50` | `MSaturates`, `NatMSaturates` |
| Definition 2.4 (down-shift $\kappa_i$) | `main.tex:52-54` | `downShift` |
| Fact 2.5 | `main.tex:56-58` | `downShiftAll`, `fact_2_5`, `card_downShiftAll`, `isDownwardClosed_downShiftAll`, `card_dirEdgeFinset_le_downShiftAll` |
| Proposition 2.6 | `main.tex:60-69` | `prop_2_6_nat`, `prop_2_6_nat_mul`, `prop_2_6_real_counterexample`, `prop_2_6_real_repair`, `unsaturated_card_ge` |
| Conditioning & Lemma 2.7 | `main.tex:75-82` | `dYesMixture`, `lem_2_7` |
| $\mathrm{wt}_\varepsilon$, $A(y)$, $\tilde{A}(y)$ | `main.tex:84` | `wtEps`, `queryResponsePMF`, `tildeA` |
| Proposition 2.8 | `main.tex:86-88` | `prop_2_8`, `prop_2_8_eta` |
| Theorem 2.9 | `main.tex:94-100` | `suffixExpect`, `hybridEval`, `suffixDiff`, `thm_2_9` |
| $\mathrm{diff}$, $\#_i 11$, $\#_i 00$, $i\text{-}\mathrm{bias}_\varepsilon$, $i$-mono | `main.tex:102` | `avgDiffTerm`, `countOneOne`, `countZeroZero`, `iBias`, `isMonoDir` |
| Lemma 2.10 | `main.tex:104-106` | `lem_2_10` |
| Observation 2.11 | `main.tex:108-110` | `obs_2_11` |
| Observation 2.12 | `main.tex:112-114` | `obs_2_12` |
| Proposition 2.13 | `main.tex:118-123` | `prop_2_13` |
| $\mathrm{val}(b, j)$ & difference bound | `main.tex:125-128` | `valProd`, `valMax`, `diff_le_valProd` |
| Buckets & Proposition 2.14 | `main.tex:132-136` | `bucketM`, `bucket`, `bucketEnergy`, `badSet`, `prop_2_14_m`, `prop_2_14` |
| Claim 2.15 | `main.tex:138-140` | `claim_2_15`, `valProdStrict_tail_le` |
| Non-vacuity witness | — | `nonvacuity_testsJuntas` |

## Formalization Notes

1. **Restriction to $0 \le c < 1$ in Theorem 1.1 (`main.tex:16-22`, `doi:10.4230/LIPIcs.CCC.2015.264`)**:
   The statement of Theorem 1.1 writes "where $c$ is any absolute constant $< 1$", omitting the lower bound $0 \le c$. For any $c < 0$ and $k \ge 4$, choosing $\varepsilon = (\log_2 k)^{1/c} \in (0, 1)$ makes $\log_2(\log_2 k / \varepsilon^c) = \log_2 1 = 0$, causing a zero in the denominator of equation `(1)`. This is verified in `theorem_1_1_c_neg_pole`, and `theorem_1_1` / `theorem_1_1_concrete` state and prove the bound under the sharp hypothesis $0 \le c < 1$.

2. **Integer versus real $m$ in Proposition 2.6 (`main.tex:60-69`, `doi:10.4230/LIPIcs.CCC.2015.264`)**:
   In the proof of Proposition 2.6, the deduction $2^{h-1} - 1 < m \implies h \le \lfloor \log_2 m + 1 \rfloor$ uses integrality of $m$: for non-integer real $m$, $2^{h-1} - 1 < m$ allows $2^{h-1} \le \lceil m \rceil$ when $2^{h-1} - 1 < m < 2^{h-1}$. Specifically, at $n = 4, \ell = 4, m = 19/10$, the union of two $2$-dimensional subcubes sharing $0000$ has size $|S| = 7$ and $19/10$-saturates all $4$ directions (having $2$ edges in each direction), yet $7 < \frac{(19/10)\cdot 4}{\lfloor \log_2(19/10)+1 \rfloor} = 7.6$. This finite counterexample is verified in `prop_2_6_real_counterexample`, the exact integer case $m \in \mathbb{N}_{\ge 1}$ is proved in `prop_2_6_nat`, and a sharp real-valued bound $\frac{m\ell}{\log_2 m + 2} \le |S|$ for all real $m \ge 1$ is proved in `prop_2_6_real_repair` and used in `unsaturated_card_ge`.

3. **Concentration slack $\eta = 0.05$ and constant $C$ (`main.tex:75-90`, `doi:10.4230/LIPIcs.CCC.2015.264`)**:
   Section 2.3 invokes `Proposition 2.8` with tolerance $0.1$ ($\tilde{A}(\mathbf{y}) \in [0.9, 1.1]$ with probability $\ge 0.9$, formalized as `prop_2_8`) together with $\delta \le 0.1$, yielding $d_{\mathrm{TV}} \le (1 - 0.9^2) + 0.1 = 0.29$, whereas the Yao minimax step with $(\varepsilon/6)$-farness from Lemma 2.1 requires $d_{\mathrm{TV}} < 1/3 - 1/18 = 5/18 \approx 0.2778$. Formalizing the general version `prop_2_8_eta` for arbitrary $\eta > 0$ (which holds with no change to the proof since $k^{-\Omega(1)} \to 0$) and taking $\eta = 0.05$ alongside $|U| \ge 0.95k$ (by choosing $C = 1/240$ in `unsaturated_card_ge` and `theorem_1_1`) yields $d_{\mathrm{TV}} \le (1 - 0.95^2) + 0.05 = 0.1475 < 5/18$.
