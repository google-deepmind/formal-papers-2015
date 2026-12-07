# A Short Proof of the Converse to a Theorem of Steinhaus (`arXiv:1511.05657v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dang Anh Tuan**, *"A short proof of the converse to a theorem of Steinhaus"*, `arXiv:1511.05657v1` (2015), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms.

## Source & Attribution

- **Title**: *A short proof of the converse to a theorem of Steinhaus*
- **Author(s)**: Dang Anh Tuan
- **Copyright**: Copyright © 2015 Dang Anh Tuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.05657 (`arXiv:1511.05657v1`, `arXiv:1511.05657v1`); arXiv math.FA (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, example, remark, proposition, proof ingredient, and theorem in `arXiv:1511.05657v1` is formalized under standard Lean axioms inside `namespace Papers.arxiv_1511_05657`:

1. **Steinhaus property on `ℝ` (`HasSteinhausProperty`)**: a Borel measure $\mu$ on $\mathbb{R}$ has the Steinhaus property (SP) if for every $\mu$-null-measurable set $A \subseteq \mathbb{R}$ with $\mu(A) > 0$, the difference set $A - A$ contains an open interval $(a, b)$ around $0$ ($a < 0 < b$), together with equivalences via symmetric intervals $(-\varepsilon, \varepsilon)$, neighborhood membership $A - A \in \mathcal{N}(0)$, interior membership $0 \in \mathrm{int}(A - A)$, and Borel measurable sets.
2. **Disjoint-translate characterizations (Remark 1)**: equivalence of $\neg\,\mathrm{SP}(\mu)$ with the existence of a Borel set—or, for any $\sigma$-finite Borel measure $\mu$, a compact set—$A \subseteq \mathbb{R}$ with $\mu(A) > 0$ and a sequence $t_n \to 0$ satisfying $A \cap (A + \{t_n\}) = \emptyset$.
3. **Three-way characterization of non-SP measures and analytical proof ingredients (Proposition 1)**: equivalence of (i) $\neg\,\mathrm{SP}(\mu)$, (ii) existence of a compact Lebesgue-null set $A \subseteq \mathbb{R}$ with $\mu(A) > 0$, and (iii) existence of a compact set $A \subseteq \mathbb{R}$ with $\mu(A) > 0$ and $t_n \to 0$ such that $\mu(A + \{t_n\}) \to 0$ (both in $\mathbb{R}_{\ge 0}^\infty$ for $\sigma$-finite $\mu$ and via real-valued $\mu(A + \{t_n\}) \in \mathbb{R}$ for locally finite Borel measures $\mu$), proved via $L^1$ indicator auto-correlation continuity, Tonelli almost-everywhere vanishing of $t \mapsto \mu(A + \{t\})$, and geometric-decay subsequence extraction.
4. **Converse to Steinhaus's theorem on `ℝ` (Theorem 1)**: a locally finite (or more generally $\sigma$-finite) Borel measure $\mu$ on $\mathbb{R}$ has the Steinhaus property if and only if $\mu \ll \mathrm{volume}$, with sufficiency $\mu \ll \mathrm{volume} \implies \mathrm{SP}(\mu)$ established without finiteness assumptions on $\mu$.
5. **Canonical examples, witnesses, and sharpness (Example 1)**: Lebesgue measure `volume` satisfies SP; Dirac point masses `Measure.dirac x` and the atomless Cantor–Lebesgue probability measure `TauCeti.cantorStieltjesFunction.measure` fail SP; `gaussianDensityMeasure` ($d\mu = e^{-x^2}\,dx$) witnesses a non-translation-invariant finite Borel measure satisfying SP; `mixedLebesgueCantorMeasure` witnesses failure of SP in the presence of a singular component; and `Measure.count` demonstrates that $\sigma$-finiteness cannot be omitted from Proposition 1.
6. **Locally compact group generalization (Remark 2, Simmons's theorem)**: on any locally compact Hausdorff Borel group $G$ equipped with a regular left Haar measure $m$ and an inner regular locally finite Borel measure $\mu$ (with no metrizability, first- or second-countability, $\sigma$-compactness, or commutativity assumption on $G$), $\mu$ has the group Steinhaus property $1 \in \mathrm{int}(A / A)$ if and only if $\mu \ll m$, illustrated on `AddCircle (1 : ℝ)`, `Circle`, and the non-abelian compact Lie group `Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)`.

## Module Organization

| Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_1511_05657`) |
|:--- |:--- |:--- |
| Definition 1 (`lines 65–67`) | `Papers/arxiv_1511_05657/ConverseSteinhaus.lean` | `HasSteinhausProperty`, `hasSteinhausProperty_iff_symm_Ioo`, `hasSteinhausProperty_iff_mem_nhds_zero`, `hasSteinhausProperty_iff_measurableSet` |
| Example 1 (`lines 68–71`) | `Papers/arxiv_1511_05657/ConverseSteinhaus.lean` | `hasSteinhausProperty_volume`, `not_hasSteinhausProperty_dirac`, `not_hasSteinhausProperty_cantorMeasure` |
| Remark 1 (`lines 72–76`) | `Papers/arxiv_1511_05657/ConverseSteinhaus.lean` | `not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate`, `not_hasSteinhausProperty_iff_exists_isCompact_disjoint_translate` |
| Proposition 1 & proof (`lines 78–111`) | `Papers/arxiv_1511_05657/ConverseSteinhaus.lean` | `not_hasSteinhausProperty_tfae`, `not_hasSteinhausProperty_locallyFinite_tfae`, `continuous_volume_real_inter_translate`, `ae_measure_add_singleton_eq_zero_of_volume_eq_zero`, `exists_strictMono_diff_iUnion_translate_disjoint` |
| Theorem 1 (`lines 113–115`) | `Papers/arxiv_1511_05657/ConverseSteinhaus.lean` | `hasSteinhausProperty_of_absolutelyContinuous`, `hasSteinhausProperty_iff_absolutelyContinuous`, `hasSteinhausProperty_iff_absolutelyContinuous_of_sigmaFinite` |
| Remark 2 (`lines 116–118`) | `Papers/arxiv_1511_05657/LocallyCompactGroup.lean` | `HasGroupSteinhausProperty`, `HasAddGroupSteinhausProperty`, `hasGroupSteinhausProperty_iff_absolutelyContinuous`, `hasAddGroupSteinhausProperty_iff_absolutelyContinuous`, `hasAddGroupSteinhausProperty_real_iff` |
