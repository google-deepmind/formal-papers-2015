# Formalization of *On super generalized recurrent manifolds* (`arXiv:1504.02535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Absos Ali Shaikh, Indranil Roy, and Haradhan
Kundu, *On super generalized recurrent manifolds* (`arXiv:1504.02535v1`), inside
`namespace Papers.arxiv_1504_02535`.

## Formalization Notes

The notes below record six mathematical discrepancies identified in Absos Ali Shaikh, Indranil Roy,
and Haradhan Kundu, *On super generalized recurrent manifolds* (`arXiv:1504.02535v1`,
`main.tex`), together with Lean 4 counterexample witnesses under the
paper's standing hypotheses and amended statements formalized in `Papers/arxiv_1504_02535/`.

### 1. Theorem 3.1 (`main.tex:227–229`): Non-uniqueness fails globally for `n ≥ 4`

- **Printed claim**: Every `SGK_n` manifold (`n ≥ 3`) admits non-unique associated `1`-forms
  `(Π, Φ, Ψ, Θ)`.
- **Reason it fails**: In the proof (`main.tex:238–251`), taking two metric contractions of the
  second Bianchi sum (`Eq. (3.3)`) yields one linear relation among `(Π, Φ, Ψ, Θ)`. That single
  relation holds identically for every solution `(Π, Φ, Ψ, Θ)` (and reduces trivially to `0 = 0` at
  `(0, 0, 0, 0)`), rather than producing a nonzero kernel direction inside the span of
  `{R, S ∧ S, g ∧ S, g ∧ g}`. Whenever those four `(0, 4)`-tensor fields are pointwise linearly
  independent, the associated `1`-forms satisfying Eq. `(3.1)` are uniquely determined.
- **Counterexample witnesses**:
  1. On the connected 6-dimensional locally symmetric Riemannian product manifold
     `S² × (S³ × ℝ)` (`SixDimCounterexampleM`, `sixDimCounterexampleMetric`), `∇R = 0` and
     `(0, 0, 0, 0)` is the **unique** `4`-tuple of smooth `1`-forms satisfying `IsSGKWith`
     (`EinsteinReduction.lean`: `unique_associated_forms_sixDimCounterexampleMetric`).
  2. Even with Definition 2.3's non-degeneracy locus satisfied everywhere, the connected open
     6-dimensional Riemannian manifold `(0, ∞)^6` equipped with
     `ds² = x²(dx¹)² + x¹(dx²)² + (x³)⁻²((dx³)² + (dx⁴)²) + (x⁵)⁻²((dx⁵)² + (dx⁶)²)`
     (`sixDimPosDomain`, `sixDimPosMetric` in `SixDimProperCounterexample.lean`) is globally
     `SGK_6` (`sixDimPos_isSGKWith`), satisfies `tensorSGKLocus = Set.univ`
     (`sixDimPos_tensorSGKLocus_eq_univ`), is neither `K_6`, `HGK_6`, nor `WGK_6`, and yet admits
     a **unique** `4`-tuple `(0, Φ, 2Φ, Φ)` satisfying `IsSGKWith` (`th31_false_on_proper_sixDimPos`).
- **Sharp characterization and true sufficiency (`BianchiIdentities.lean`)**:
  - `th31_nonuniqueness_iff` characterizes non-uniqueness sharply: `R, S ∧ S, g ∧ S, g ∧ g` must be
    pointwise linearly dependent with non-zero smooth scalar relation `(f₀, f₁, f₂, f₃)`.
  - Unconditional non-uniqueness holds for `n = 3` (`nonunique_associated_forms_of_finrank_eq_three`)
    and on all nonempty Roter-type `RT_n` manifolds (`n ≥ 3`,
    `nonunique_associated_forms_of_isRoterTypeWith`), together with the corresponding `C-`, `W-`,
    and `K-SGK_n` cases (`main.tex:253`). The `P-SGK_n` claim in `main.tex:253` fails in general
    (see Note #5 below).

### 2. Theorem 3.3 (`main.tex:268–275`): Einstein `1`-form identity fails when `∇R = 0`

- **Printed claim**: A super generalized recurrent Einstein manifold becomes recurrent (`K_n`), and
  its associated `1`-forms satisfy `(κ / n)² Φ + (κ / n) Ψ + Θ = 0`.
- **Reason it fails**: From `S = (κ / n) g` and Schur's lemma (`dκ = 0` for `n ≥ 3`),
  `∇R = Π ⊗ R + Λ ⊗ (g ∧ g)` with `Λ = (κ / n)² Φ + (κ / n) Ψ + Θ`. By Theorem 3.2,
  `Λ = -(κ / (2 n (n - 1))) Π`, so `∇R = Π ⊗ W` where `W` is the concircular curvature tensor.
  For locally symmetric Einstein manifolds of constant nonzero sectional curvature (`∇R = 0` and
  `κ ≠ 0`), `R` is proportional to `g ∧ g`, so any `Π ≠ 0` gives a valid `SGK_n` tuple
  `(Π, 0, 0, -(κ / (2 n (n - 1))) Π)` in which `Λ ≠ 0`.
- **Counterexample witness (`EinsteinReduction.lean`)**: On unit `S³` (`Sphere3`, `sphere3Metric`,
  connected, Einstein with `κ = 6`, `n = 3`, `∇R = 0`), there exist associated `1`-forms
  `(η₀, 0, 0, -2⁻¹ • η₀)` (`η₀ ≠ 0`) satisfying `IsSGKWith` for which
  `(κ / n)² Φ + (κ / n) Ψ + Θ = -2⁻¹ • η₀ ≠ 0`
  (`exists_isSGKWith_nonzero_einsteinRelation_sphere3Metric`).
- **Repairs (`EinsteinReduction.lean`)**:
  - `isRecurrentWith_of_isSGKWith_of_isEinsteinManifold`: any connected Einstein `SGK_n` manifold
    (`n ≥ 3`) is recurrent (`K_n`) unconditionally.
  - `sgk_einstein_relation_of_covDerivField_ne_zero` and
    `sgk_einstein_relation_of_concircularCurvature_ne_zero`: when `∇R ≠ 0` or `W ≠ 0` everywhere,
    `(κ / n)² Φ + (κ / n) Ψ + Θ = 0` holds and `(M, g)` is recurrent with `Π`.

### 3. Eq. `(3.5)` (`main.tex:310–311`): Sign discrepancies in the exterior-product formula for `R · R`

- **Printed claim**:
  `R · R = dΠ R - 4 (Φ ∧ Ψ) g ∧ S² + [dΦ - 2 Φ ∧ (Π - 2(n - 2) Ψ)] S ∧ S + [dΨ - 8(n - 1) Φ ∧ Θ] g ∧ S + [dΘ - 2 Θ ∧ (Π + 2(n - 1) Ψ)] g ∧ g`.
- **Reason it fails**: Under the paper's normalization `α ∧ β = (1 / 2)(α ⊗ β - β ⊗ α)`
  (`main.tex:70`), the expanded component expression in the lines immediately preceding `(3.5)`
  (`main.tex:303–306`, verified in `riemann_tensor04Act_riemannField_of_isSGKWith`) gives
  `- 2 Φ ∧ (Π + 2(n - 2) Ψ)` in the `S ∧ S` coefficient and `+ 2 Θ ∧ (Π + 2(n - 1) Ψ)` in the
  `g ∧ g` coefficient.
- **Counterexample witness (`ExampleProperties.lean`)**: On Example 1 (`example1Metric`, `n = 4`)
  with `Θ₁ = dx¹`, the printed Eq. `(3.5)` is false (`eq35_printed_false_on_example1`).
- **Repair (`Semisymmetry.lean`)**: `eq35_repaired` proves the corrected Eq. `(3.5)`. Theorem 3.5
  (`isSemisymmetric_of_isSGKWith_of_isClosed_of_isCodirectional`) still holds verbatim.

### 4. Theorem 3.7(iv) (`main.tex:333`): Denominator `2(n - 2)` in `P-SGK_n`

- **Printed claim**: An `S-GK_n` (`(\overline{Π}, \overline{Φ})`) and `SGK_n` (`(Π, Φ, Ψ, Θ)`)
  manifold with `Π = \overline{Π}` is `P-SGK_n` with `(Π, Φ, Ψ, Θ - \overline{Φ} / (2(n - 2)))`.
- **Reason it fails**: Since `P = R - (1 / (n - 1)) ∧_S` (`main.tex:94`) and
  `∧_g = (1 / 2)(g ∧ g)`, differentiating `P` under `∇S = \overline{Π} ⊗ S + \overline{Φ} ⊗ g`
  subtracts `\overline{Φ} / (2(n - 1))` from `Θ`, not `\overline{Φ} / (2(n - 2))`.
- **Counterexample witness (`ExampleProperties.lean`)**: On Example 1 (`example1Metric`, `n = 4`),
  choosing `Θ₁ = example1ThetaSp` with `example1Pi Θ₁ = example1RicciPi` gives a genuine `S-GK_4` and
  `SGK_4` manifold with `Π = \overline{Π}` where the printed `2(n - 2)` formula fails
  (`th38_iv_printed_false_on_example1`).
- **Repair (`CurvatureRelations.lean`)**:
  `isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith` proves `P-SGK_n` with
  `(Π, Φ, Ψ, Θ - (2(n - 1))⁻¹ • \overline{Φ})`.
- **Note on Corollary 3.1 proof typos**: In the proof of Corollary 3.1, `main.tex:354` prints
  `\frac{2\kappa}{n-1}g` in place of `\frac{\kappa}{2(n-1)}g`, and `main.tex:357` prints
  `\frac{1}{n-2} X \wedge_S Y` in place of `\frac{1}{n-1} X \wedge_S Y`; the stated equivalences
  in Corollary 3.1(i)–(iv) (`main.tex:347–352`) are true as stated and proved in
  `CurvatureRelations.lean`.

### 5. Theorem 3.1 Note (`main.tex:253`): `P-SGK_n` non-uniqueness fails in general

- **Printed claim**: The Theorem 3.1 non-uniqueness note (`main.tex:253`) states that associated
  `1`-form non-uniqueness also holds for `C-SGK_n`, `P-SGK_n`, `W-SGK_n`, and `K-SGK_n`.
- **Reason it fails**: Unlike `R`, `C`, `W`, and `K`, the projective curvature tensor
  `P = R - (1 / (n - 1)) ∧_S` lacks `(2, 3)` skew-symmetry whenever `S` is not proportional to
  `g`. Consequently, `{S ∧ S, g ∧ S, g ∧ g}` only spans curvature-like `(0, 4)`-tensors and need
  not enter into a nontrivial linear relation with `P`; even on proper Roter-type `RT_4`
  manifolds (and generic 3-manifolds with three distinct Ricci eigenvalues), `{P, S ∧ S, g ∧ S,
  g ∧ g}` can be pointwise linearly independent.
- **Counterexample witness (`ExampleCurvatureWitnesses.lean`)**: On Example 1 (`example1Domain`,
  `example1Metric`, connected, `n = 4 ≥ 3`, proper `RT_4`), `(M, g)` is globally `P-SGK_4` with
  `tensorSGKLocus example1Metric (projectiveCurvature example1Metric) = Set.univ`
  (`example1_projective_tensorSGKLocus_eq_univ`), yet admits a **unique** `4`-tuple of associated
  `1`-forms (`example1_isProjectiveSGK_unique_associated_forms`).
- **Conditional repairs (`BianchiIdentities.lean`)**:
  - `nonunique_associated_forms_projective_of_finrank_eq_three` and
    `nonunique_associated_forms_projective_of_isRoterTypeWith`: non-uniqueness holds for `P-SGK_n`
    (`n = 3` or nonempty `RT_n`, `n ≥ 3`) under the additional assumption `IsEinsteinManifold g`
    (where `P = W`).
  - `nonunique_associated_forms_projective_of_kn_dependent`: for any `n ≥ 3`, `P-SGK_n`
    non-uniqueness also holds whenever `{S ∧ S, g ∧ S, g ∧ g}` admits a nontrivial smooth linear
    relation `f₃ (S ∧ S) + f₂ (g ∧ S) + f₁ (g ∧ g) = 0` (covering, e.g., non-Einstein 3-manifolds
    with repeated Ricci eigenvalues such as `S² × ℝ`).

### 6. Section 4, Example 1 (`main.tex:470`): `W-SGK_4` can hold with the same associated `1`-forms

- **Printed claim**: `main.tex:470` states that Example 1 is `C-SGK_4`, `W-SGK_4`, and `K-SGK_4`
  *"but of different 1-forms"*, citing Theorem 3.7 and Corollary 3.1 because `M` is not Ricci
  recurrent.
- **Reason it fails for `W-SGK_4`**: By Corollary 3.1(i),(iv), sharing the same `4`-tuple of
  associated `1`-forms with `SGK_4` is equivalent to Ricci recurrency (`S-K_4`) for `C-SGK_4` and
  `K-SGK_4`, so `example1_not_isConformalSGK_same_forms` and
  `example1_not_isConharmonicSGK_same_forms` hold for every `SGK_4` `4`-tuple. By Corollary
  3.1(iii), however, `W-SGK_4` shares the same `(Π, Φ, Ψ, Θ)` with `SGK_4` if and only if
  `dκ = κ Π` (which does not require `S-K_4`). Because `Θ` is arbitrary on Example 1, choosing
  `Θ_W = (2⁻¹ : ℝ) • example1RicciPhi` yields `Π(Θ_W) = κ⁻¹ dκ`, causing the shift in Theorem
  3.7(ii) to vanish identically.
- **Counterexample witness (`ExampleCurvatureWitnesses.lean`)**:
  - `example1_concircular_same_forms_witness`: for `example1ThetaW = (2⁻¹: ℝ) •
    example1RicciPhi`, `example1Metric` satisfies both `IsSGKWith` and `IsTensorSGKWith
    example1Metric (concircularCurvature example1Metric)` with the **exact same** `4`-tuple
    `(example1Pi example1ThetaW, example1Phi example1ThetaW, example1Psi example1ThetaW,
    example1ThetaW)`.
  - `example1_isConcircularSGK_same_forms_iff`: characterizes exactly when `W-SGK_4` shares the
    `SGK_4` `4`-tuple (`↔ Θ₁ = example1ThetaW`); in particular, for generic `Θ₁` such as `Θ₁ = 0`
    (`example1_not_isConcircularSGK_same_forms_zero`), the `1`-forms are different.

## Source & Attribution

- **Title**: *On super generalized recurrent manifolds*
- **Author(s)**: Absos Ali Shaikh, Indranil Roy, Haradhan Kundu
- **Copyright**: Copyright © 2015 Absos Ali Shaikh, Indranil Roy, Haradhan Kundu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1504.02535 (`arXiv:1504.02535v1`); arXiv math.DG (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

- Verified with **zero `sorry`s** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `PaperLib/` additions.
- All manifolds, semi-Riemannian metrics, Levi-Civita connections, curvature operators, Ricci tensors, scalar curvatures, exterior derivatives, and Kulkarni–Nomizu products are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Sign conventions**:
  - `TauCeti` uses Lee's curvature sign `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` and `S(Y, Z) = tr(X ↦ R(X, Y) Z)`, which agrees with Sections 2–3 of `arXiv:1504.02535v1` (`R(X₁, X₂, X₃, X₄) = g(R(X₁, X₂) X₃, X₄)`).
  - In Section 4 (Example 1), the paper's Mathematica formulas adopt Eisenhart's opposite sign `(R, S, κ) ↦ (-R, -S, -κ)`, flipping `(Φ, Θ, N₁, N₃, \overline{Φ}) ↦ (-Φ, -Θ, -N₁, -N₃, -\overline{Φ})` while preserving `(Π, Ψ, N₂, \overline{Π})` and all geometric identities.
- Six mathematical discrepancies in the printed preprint (`Theorem 3.1`, `Theorem 3.1 Note` for `P-SGK_n`, `Theorem 3.3` on locally symmetric Einstein manifolds, `Eq. (3.5)` signs, `Theorem 3.7(iv)` denominator, and `Example 1` `W-SGK_4` same-form claim) are accompanied by compiling counterexamples and proved repairs; see `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| [`TensorBundle.lean`](Papers/arxiv_1504_02535/TensorBundle.lean) | Smooth `(0, k)`-tensor bundle `CovTensor0`, `TensorField0`, `IsSmoothTensorField0`, evaluation `evalCovTensor0`, and covariant derivative `covTensor0` / `covDerivField` via `TauCeti.CovariantDerivative`. |
| [`Defs.lean`](Papers/arxiv_1504_02535/Defs.lean) | Section 2 `1`-form wedge `oneFormWedge` (`\wedge` half-normalization), `IsCodirectional`, `oneFormTensorProd`, `scalarDiffForm`, `bilinFormOfTensor02`, `wedgeEndo`, `kulkarniNomizuTensor0`, `metricEndo`, `wedgeTensor04`, `secondLevelTensor`, `ricciField`, `scalarCurv`, `ricciSqField`, `ricciSqTrace`, `riemannField`, and curvature tensors `C, P, W, K`. |
| [`Structures.lean`](Papers/arxiv_1504_02535/Structures.lean) | Endomorphism derivations `endoAct`, `tensor04Act` (`R · T`), `tachibanaTensor` (`Q(A, T)`), higher-order `kulkarniNomizuHigher`, `wedgeHigherField`, and Definitions 2.1–2.6 (`IsRecurrentWith`, `IsQGKWith`, `IsQGKLikeWith`, `IsHGKWith`, `IsWGKWith`, `IsSGKWith`, `IsRicciGeneralizedRecurrentWith`, `IsSemisymmetric`, `IsPseudosymmetricWith`, `IsRoterTypeWith`, `IsProperRoterTypeWith`, `IsEinsteinManifold`, `IsEin2With`, `IsProperEin2`, `IsQuasiEinsteinWith`, plus locus predicates). |
| [`PrelimIdentities.lean`](Papers/arxiv_1504_02535/PrelimIdentities.lean) | Algebraic symmetries, smoothness lemmas, Proposition 2.1, `metricTrace` contractions (`contractTensor04_*`), covariant-derivative/contraction commutation, Eq. `(3.2)` (`covDerivField_ricciField_of_isSGKWith`), and Theorem 3.2 (`scalarDiffForm_scalarCurv_of_isSGKWith`). |
| [`DiagMetric.lean`](Papers/arxiv_1504_02535/DiagMetric.lean) | Smooth coordinate frames `coordVec`, `coordDiffForm`, `mkOneFormOfCoords`, and diagonal semi-Riemannian metric framework `diagMetric` with Christoffel and curvature formulas on open subsets `U ⊆ ℝ^n`. |
| [`BlockDiagMetric.lean`](Papers/arxiv_1504_02535/BlockDiagMetric.lean) | Reusable `2 × 2` block-diagonal curvature and `∇R` helpers (`swapProdG` and `hypG` blocks). |
| [`BianchiIdentities.lean`](Papers/arxiv_1504_02535/BianchiIdentities.lean) | Second Bianchi identity (`riemannField_secondBianchi`), contracted Bianchi (`contracted_secondBianchi_ricciField`), Schur's lemma (`schur_lemma_einstein`), Eq. `(3.3)`/`(3.4)` contractions, and Theorem 3.1 sharp non-uniqueness characterization (`th31_nonuniqueness_iff`) plus `n = 3` and Roter-type `RT_n` sufficiency (`C/W/K`-`SGK_n`, and conditional repairs for `P`-`SGK_n`). |
| [`EinsteinReduction.lean`](Papers/arxiv_1504_02535/EinsteinReduction.lean) | Theorem 3.3: unconditional Einstein `SGK_n → K_n` reduction (`isRecurrentWith_of_isSGKWith_of_isEinsteinManifold`), sharp 1-form relations (`sgk_einstein_relation_of_covDerivField_ne_zero`, `_of_concircularCurvature_ne_zero`), Theorem 3.4 (`QGK_n`-like / `QGK_n`), plus Note #1 witness `S² × (S³ × ℝ)` and Note #2 witness `S³`. |
| [`Semisymmetry.lean`](Papers/arxiv_1504_02535/Semisymmetry.lean) | Second covariant derivative commutation (`tensor04Act_riemannField_eq_secondCovariantDerivative_sub`), `R · R` component expansion (`riemann_tensor04Act_riemannField_of_isSGKWith`), repaired Eq. `(3.5)` (`eq35_repaired`), and Theorem 3.5 (`isSemisymmetric_of_isSGKWith_of_isClosed_of_isCodirectional`). |
| [`ProperEin2.lean`](Papers/arxiv_1504_02535/ProperEin2.lean) | Grönwall zero-set clopen theorem (`gronwall_eq_zero_of_isTensorRecurrentWith`), `∇S²` formula (`covDerivField_ricciSqField_of_isRicciGeneralizedRecurrentWith`), and Proposition 3.1 (`isRicciGeneralizedRecurrent_iff_of_isSGKWith`). |
| [`CurvatureRelations.lean`](Papers/arxiv_1504_02535/CurvatureRelations.lean) | Proper Roter-type `Ein(2)` reduction (`isProperEin2_of_isProperRoterTypeWith`), Theorem 3.6 (`isSGK_iff_isRicciGeneralizedRecurrent_of_isProperRoterTypeWith`), Theorem 3.7(i)–(iv) (`isTensorSGKWith_*_of_isRicciGeneralizedRecurrentWith`, with repaired `2(n - 1)` denominator in `(iv)`), Theorem 3.8, and Corollary 3.1(i)–(iv). |
| [`ExampleDomain.lean`](Papers/arxiv_1504_02535/ExampleDomain.lean) | Example 1 open connected 4-manifold `example1Domain` (`PathConnectedSpace`), metric `example1Metric`, Christoffel symbols, `R`, `S`, `κ`, `∇R`, `g ∧ g`, `g ∧ S`, `S ∧ S`, and `∇S` coordinate components. |
| [`ExampleProperties.lean`](Papers/arxiv_1504_02535/ExampleProperties.lean) | Example 1 associated `1`-form family (`example1_isSGKWith`), non-uniqueness, properness (`example1_not_isRecurrent`, `example1_not_isHGK`, `example1_not_isWGK`), proper Roter type, `S-GK_4`, `¬ S-K_4`, semisymmetry `R · R = 0`, and Notes #3/#4 witnesses (`eq35_printed_false_on_example1`, `th38_iv_printed_false_on_example1`). |
| [`ExampleCurvatureWitnesses.lean`](Papers/arxiv_1504_02535/ExampleCurvatureWitnesses.lean) | Example 1 `C`/`W`/`K`/`P`-`SGK_4` witnesses (`example1_conformal_concircular_conharmonic_SGK`, `example1_not_isConformalSGK_same_forms`, `example1_not_isConharmonicSGK_same_forms`), Note #5 witness (`example1_isProjectiveSGK_unique_associated_forms`, `example1_projective_tensorSGKLocus_eq_univ`), and Note #6 witness (`example1_concircular_same_forms_witness`, `example1_isConcircularSGK_same_forms_iff`). |
| [`SixDimProperCounterexample.lean`](Papers/arxiv_1504_02535/SixDimProperCounterexample.lean) | Connected 6D proper `SGK_6` manifold `(0, ∞)^6` (`sixDimPosMetric`) with `tensorSGKLocus = Set.univ`, `¬ K_6`, `¬ HGK_6`, `¬ WGK_6`, and unique associated `1`-forms (`th31_false_on_proper_sixDimPos`). |
