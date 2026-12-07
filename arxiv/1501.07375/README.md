# On the Subinvariance of Uniform Domains in Metric Spaces (`arXiv:1501.07375`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the subinvariance of uniform domains in metric spaces* by Yaxiang Li,
Manzi Huang, Xiantao Wang, and Qingshan Zhou (`arXiv:1501.07375v2`). All definitions, auxiliary
lemmas, intermediate claims, and main theorems live in `namespace Papers.arxiv_1501_07375` and
are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

Source: Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, *On the subinvariance of uniform
domains in metric spaces*, `arXiv:1501.07375v2` (`main.tex`).

None.

## Source & Attribution

- **Title**: *On the subinvariance of uniform domains in metric spaces*
- **Author(s)**: Yaxiang Li, Manzi Huang, Xiantao Wang, Qingshan Zhou
- **Copyright**: Copyright © 2015 Yaxiang Li, Manzi Huang, Xiantao Wang, Qingshan Zhou (retained
  under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1501.07375 (`arXiv:1501.07375v2`); arXiv math.CV (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, claim, and theorem of `main.tex`
  is formalized on canonical shared carriers (`Metric.IsUniformDomain`, `Metric.IsUniformCurve`,
  `Metric.IsJohnDomain`, `Metric.IsRectifiableCurve`, `Metric.IsDistortionFun`,
  `Metric.IsQuasisymmetricWith`, `Metric.IsWeaklyQuasisymmetricWith`, `TauCeti.IsCurveJoining`)
  alongside the paper's frontier-distance formulations (`IsFrontierUniformDomain`,
  `IsLocallyJohnDomain`, `IsFreelyQuasiconformal`, `IsQuasihyperbolicMap`, `IsCoarselyQH`,
  `IsSolidCurve`, `IsShortCurve`).
- Cited background theorems used in the proofs — including Bonk–Heinonen–Koskela's logarithmic
  quasihyperbolic bound (`BHK_lem`), Väisälä's solid-curve diameter bounds (`ll_12`, `ll_13`,
  `ll_001`) and weak-quasisymmetry distortion lemma (`lem_ll_0`), Huang–Liu's solidity theorem for
  weakly quasisymmetric homeomorphisms (`isSolidMap_of_weaklyQuasisymmetric`), Huang–Wang–Zhou's
  coarsely quasihyperbolic and local quasisymmetry theorems (`isFullyCoarselyQH_of_isFreelyQuasiconformal`,
  `isQuasisymmetricWith_ball_of_isFreelyQuasiconformal`), and the local quasihyperbolic Lipschitz
  characterization (`lem5_3`) — are all proved directly under standard Lean axioms.
- Because `isQuasisymmetricWith_ball_of_isFreelyQuasiconformal` establishes local quasisymmetry of
  freely quasiconformal homeomorphisms directly from ambient quasiconvexity (without requiring
  completeness, non-point-cut, or locally John assumptions), `LHWZ_lem2`, `thm1_2`,
  `thm1_2_isUniformDomain`, `cor_1`, `cor_1_isUniformDomain`, and `thmB` hold in strictly stronger
  generality without completeness, non-point-cut, locally John, or dimension `≥ 2` hypotheses
  (with `isNonPointCut_of_one_lt_rank` and `isLocallyJohnDomain_normedSpace` also proved in
  `LocalQhCharacterization.lean`); Section 4.2 internal proof constants (`fqcLambda2`, `fqcLambda1`,
  `zz_02`, `fqcRho`) include the missing `c`, `C + 1`, and numerical factors so `thm1_2` holds as
  stated.

## Module Overview

- `Papers/arxiv_1501_07375.lean` — Root entry point re-exporting all 12 submodules.
- `Papers/arxiv_1501_07375/Defs.lean` — Core definitions, domain and frontier-distance API,
  rectifiable curves, quasihyperbolic metric, solid/short curves, uniform/John/locally John
  domains, Remark 1, mapping classes, and local Lipschitz dilatations.
- `Papers/arxiv_1501_07375/JohnAndLocal.lean` — Lemma C (`lem_J`), Lemma 3 (`lem_LHWZ1`),
  Lemma 4 (`LHWZ_lem1`), Lemma D (`BHK_lem`), and Lemma G (`lem_ll_0`, `lem_ll_0_set`).
- `Papers/arxiv_1501_07375/QuasihyperbolicBasic.lean` — Quasihyperbolic lower bounds, metric
  axioms, Lemma B (`ll_11_le`, `ll_11_lt`), Lemma 2 (`mon_4`), and Lemma 1 (`ll_14`).
- `Papers/arxiv_1501_07375/SolidArcs.lean` — Solid-curve diameter bounds Lemma E (`ll_12`),
  Lemma F (`ll_13`), Lemma 5 (`ll_15`), and short-to-solid preservation Lemma 6 (`ll_001`).
- `Papers/arxiv_1501_07375/QuasisymmetricBridge.lean` — Weak-quasisymmetry-to-FQC and fully CQH
  bridges (`isSolidMap_of_weaklyQuasisymmetric`, `isFullyCoarselyQH_of_isFreelyQuasiconformal`,
  Lemma 7 `ll_000`).
- `Papers/arxiv_1501_07375/FqcToLocalQs.lean` — Local quasisymmetry of freely quasiconformal
  mappings (`isQuasisymmetricWith_ball_of_isFreelyQuasiconformal`) and Section 4.1 auxiliary
  Lemma 8 (`LHWZ_lem2`).
- `Papers/arxiv_1501_07375/CurvePartition.lean` — Frontier–boundary uniformity bridges
  (`IsFrontierUniformDomain.isUniformDomain`), arc-length variation and two-cut partition helpers,
  symmetric cone-curve assembly, and distortion-function inverses (`distortionInv`).
- `Papers/arxiv_1501_07375/SubinvarianceQS.lean` — Section 3 claims (`eq_lwz4`, `eq_lwz1`, `sun_1`,
  `zzz_002`, `eq_l2`, `mon_3`) and Theorem 1 (`thm1_1`, `thm1_1_isUniformDomain`).
- `Papers/arxiv_1501_07375/SubinvarianceFQCCigar.lean` — Section 4.2 constants and cigar-condition
  claims (`z_01`, `zz_01`, `zz_02`).
- `Papers/arxiv_1501_07375/SubinvarianceFQC.lean` — Section 4.2 cigar and turning-condition claims
  (`fqc_cigar_condition`, `thur_1`–`thur_4`, `zzz_003`, `zzz_004`, `fqc_turning_condition`) and
  Theorem 2 (`thm1_2`, `thm1_2_isUniformDomain`).
- `Papers/arxiv_1501_07375/LocalQhCharacterization.lean` — Section 5 local Lipschitz and
  quasihyperbolic characterization lemmas (`lem5_1`, `lem5_3`, `lem5_4`), and real normed-space
  domain primitives (`isQuasiconvexSpace_normedSpace`, `isNonPointCut_of_one_lt_rank`,
  `isLocallyJohnDomain_normedSpace`).
- `Papers/arxiv_1501_07375/SubinvarianceQH.lean` — Theorem 3 (`cor_1`, `cor_1_isUniformDomain`) and
  Väisälä's Banach-space Theorem A (`thmB`).

## Main Results

| Paper Result | Lean Declaration (`Papers.arxiv_1501_07375`) | Module |
| --- | --- | --- |
| Theorem 1 | `thm1_1`, `thm1_1_isUniformDomain` | `SubinvarianceQS.lean` |
| Theorem 2 | `thm1_2`, `thm1_2_isUniformDomain` | `SubinvarianceFQC.lean` |
| Theorem 3 | `cor_1`, `cor_1_isUniformDomain` | `SubinvarianceQH.lean` |
| Theorem A | `thmB` | `SubinvarianceQH.lean` |
| Lemma 8 | `LHWZ_lem2` | `FqcToLocalQs.lean` |
| Section 5 local Lipschitz comparison | `lem5_1` | `LocalQhCharacterization.lean` |
| Section 5 local QH Lipschitz characterization | `lem5_3` | `LocalQhCharacterization.lean` |
| Section 5 M-QH to fully CQH / FQC lemma | `lem5_4`, `lem5_4_isFullyCoarselyQH` | `LocalQhCharacterization.lean` |

## Building

```bash
lake build
```
