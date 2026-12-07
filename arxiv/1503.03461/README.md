# Skew Polynomial Rings over Idempotent Reflexive and Abelian Rings

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Louzari, *Skew polynomial rings over idempotent reflexive and abelian rings*, `arXiv:1503.03461v3` (2017).

## Source & Attribution

- **Title**: *Skew polynomial rings over idempotent reflexive and abelian rings*
- **Author(s)**: Mohamed Louzari
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1503.03461 (`arXiv:1503.03461v3`); arXiv math.RA (2015, v3 2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

Every definition, proposition, theorem, lemma, corollary, remark, and example in `main.tex` (`arXiv:1503.03461v3`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- All paper-specific declarations are scoped inside `namespace Papers.arxiv_1503_03461`.
- Reusable ring-theoretic foundations are built in `PaperLib.RingTheory.Idempotents.Reflexive` (reflexive and left/right/two-sided idempotent reflexive ideals and semirings, constant-diagonal triangular matrix subrings, and separation witnesses) and `PaperLib.RingTheory.PowerSeries.Skew` (skew formal power series rings $R\llbracket x; \sigma\rrbracket$, unit criterion, and central $\sigma$-fixed idempotent rigidity), alongside `PaperLib.Algebra.SkewPolynomial.Armendariz` (`TauCeti.OreExtension` pure-twist skew polynomial rings $R[x; \sigma]$).

## Module Map

- [`Defs.lean`](Papers/arxiv_1503_03461/Defs.lean): skew polynomial abbreviation `SkewPoly σ`, `σ`-compatibility (`IsSigmaCompatible`), condition `(C_σ)` (`IsConditionC`), `σ`-abelian rings (`IsSigmaAbelian`), Definition 2.4 (`IsRightSigmaIdempotentReflexive`, `IsLeftSigmaIdempotentReflexive`, `IsSigmaIdempotentReflexive`), Lemma 3.3 (`IsConditionC.map_idempotent`), Section 2 inline observations (lines 95 and 128), and two-sided ideal containment (`skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero`, `skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero`).
- [`IdempotentReflexive.lean`](Papers/arxiv_1503_03461/IdempotentReflexive.lean):
  - Proposition 2.1: `proposition_2_1` (left idempotent reflexivity ascent and right idempotent reflexivity descent under $\sigma(Re) \subseteq Re$).
  - Proposition 2.2: `proposition_2_2` (right idempotent reflexivity ascent and left idempotent reflexivity descent under $\sigma$-compatibility).
  - Theorem 2.3: `theorem_2_3` (two-way transfer of right, left, and two-sided idempotent reflexivity to $R[x;\sigma]$ and $R\llbracket x;\sigma\rrbracket$ for $\sigma$-compatible rings), together with Kwak–Lee's polynomial and power-series specialization `isIdempotentReflexive_iff_polynomial_and_powerSeries`.
  - Corollary 2.6: `corollary_2_6` (ascent from left, right, and two-sided $\sigma$-idempotent reflexive rings).
- [`Abelian.lean`](Papers/arxiv_1503_03461/Abelian.lean):
  - Lemma 3.2: `lemma_3_2` ($e C(e_0) = C(e_0)$ and $C(e_0) e = e$ for idempotents in skew extensions over abelian rings with $\sigma(Re) \subseteq Re$).
  - Lemma 3.3: `lemma_3_3` ($\sigma(e) = e$ for all idempotents under condition $(C_\sigma)$).
  - Proposition 3.4: `proposition_3_4` (two-way transfer of abelianity between $R$, $R[x;\sigma]$, and $R\llbracket x;\sigma\rrbracket$ under condition $(C_\sigma)$).
  - Corollary 3.7: `corollary_3_7` (transfer of abelianity under $\sigma$-compatibility).
  - Corollary 3.8: `corollary_3_8` (Kanwar–Leroy–Matczuk equivalence for $R$, $R[x]$, and $R\llbracket x\rrbracket$).
  - Corollary 3.9: `corollary_3_9` (Agayev–Harmanci–Halicioglu transfer from $\sigma$-abelian rings).
  - Remark 3.10: `remark_3_10` and `isIdempotentCentral_skewPoly_of_idempotent_eq_zero_or_one` ($Id(R) = \{0, 1\} \implies Id(R[x;\sigma]) = \{0, 1\}$).
- [`Examples.lean`](Papers/arxiv_1503_03461/Examples.lean):
  - Example 2.5: `example_2_5` ($\sigma$-idempotent reflexivity of $D_2(\mathbb{Z}_4)$ under upper-entry negation).
  - Example 3.1: `example_3_1` (non-constant idempotent in $T_2(F)[x]$).
  - Example 3.5: `example_3_5` (block-diagonal $4 \times 4$ matrix subring `Ex35Ring` with block swap `ex35Sigma`: $R$ is abelian, $(C_\sigma)$ fails, and $R[x;\sigma]$ is not abelian).
  - Example 3.6: `example_3_6` ($\mathbb{Z}_2 \times \mathbb{Z}_2$ with coordinate swap: $R$ is abelian, $R[x;\sigma]$ is not abelian, and condition $(C_\sigma)$ fails).
  - Example 3.11: `example_3_11` ($\mathbb{K}[t]$ with evaluation at $0$).
