# Composition of Roofs in Derived Category (`arXiv:1507.04685v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Selcan Aksoy, *"Composition of Roofs in Derived Category"*
(`arXiv:1507.04685v1`). No external `megatheorem` pillars or open-conjecture hypotheses are
assumed, and all sections, definitions, propositions, corollaries, remarks, and theorems of the
preprint are formalized over canonical categorical and homological carriers.

## Formalization Notes

None.

## Source & Attribution

- **Title**: Composition of Roofs in Derived Category
- **Author**: Selcan Aksoy (Florida State University)
- **Public-Domain Dedication**: Dedicated to the public domain by the author under the CC0 1.0
  Universal (CC0 1.0) Public Domain Dedication (2015-07-13).
- **Source**: https://arxiv.org/abs/1507.04685 (`arXiv:1507.04685v1`, `math.CT`, 2015-07-13)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/; legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties
  or conditions of any kind, express or implied (see Section 4(b) of CC0 1.0,
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1507_04685/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1507.04685v1`, translating the mathematical definitions, statements, and proofs into
  machine-checked Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope & Axiom Footprint

- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero
  `sorry`s, zero `megatheorem`s, and zero unproven conditional hypotheses.
- **Canonical carriers**: Built directly on Mathlib's `CochainComplex A ℤ`, `QuasiIso`,
  `CochainComplex.mappingCone`, `CochainComplex.mappingCocone`, `Homotopy`,
  `HomologicalComplex.homotopyEquivalences`, `HomotopyCategory A (ComplexShape.up ℤ)`,
  `DerivedCategory A`, `CategoryTheory.Pretriangulated`, `CategoryTheory.IsTriangulated`, and
  reusable two-sided localizing classes
  (`PaperLib.CategoryTheory.MorphismProperty.IsLocalizingClass`) and right-fraction localizations
  (`PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization` in
  `PaperLib/CategoryTheory/Localization/LocalizingClass.lean`).

## Section-to-Module Mapping

| Source section (`arXiv:1507.04685v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1 Introduction | *(contextual overview)* | Standing abelian-category setting formalized across §§2–5 |
| §2 Mapping Cone and Homotopy | `Papers/arxiv_1507_04685/MappingConeHomotopy.lean` | Abelian structure and finite (co)products on `CochainComplex A ℤ`; cohomology characterization of `QuasiIso` (Definition 2.0.1); degreewise decomposition $MC(f)^i \cong A^{i+1} \oplus B^i$ with explicit differential $d^i_{MC(f)}(a, b) = (-d^{i+1}_A(a), f^{i+1}(a) + d^i_B(b))$ and $d^{i+1}_{MC(f)} \circ d^i_{MC(f)} = 0$; chain homotopies $k^i : A^i \to B^{i-1}$ (Definition 2.0.2) and homotopy equivalences (Definition 2.0.3); $f \sim g \implies H^\bullet(f) = H^\bullet(g)$ (Proposition 2.0.1) and $H^\bullet(A) \cong H^\bullet(B)$ for homotopy equivalences (Corollary 2.0.1); proof that every homotopy equivalence is a quasi-isomorphism together with an explicit counterexample in $\mathbf{Ab}$ showing the converse fails (`Papers.arxiv_1507_04685.CochainComplex.zModTwoAugmentation`) |
| §3 Triangulated Categories | `Papers/arxiv_1507_04685/TriangulatedLocalization.lean` | Equivalence between Krause's pretriangulated axioms (using $0 \to X \xrightarrow{\mathrm{id}} X \to 0$) and `CategoryTheory.Pretriangulated` (Definition 3.0.4, Clauses (1)–(5)); equivalence between Krause's four-row octahedral diagram axiom and `CategoryTheory.IsTriangulated` (Definition 3.0.4, Clause (6)); additive, pretriangulated, and triangulated structures on $\mathcal{A}^{\mathrm{op}}$ (Remark 3.0.1) |
| §4 The Localization of A Category | `Papers/arxiv_1507_04685/TriangulatedLocalization.lean` | Equivalence between Krause's four localizing-class axioms and `PaperLib.CategoryTheory.MorphismProperty.IsLocalizingClass` (Definition 4.0.5); unconditional existence of strict universal localizations $\mathcal{A}[F^{-1}]$ (Definition 4.0.6); presentation of $\mathcal{A}[F^{-1}]$ for a localizing class $F$ via equivalence classes of regular roofs $A \xleftarrow{f} B' \xrightarrow{g} B$ ($f \in F$, representing $g \circ f^{-1}$, Definition 4.0.7), functor action $f \mapsto (\mathrm{id}_A, f)$ (Remark 4.0.2), and four-triangle common-refinement equivalence (Definition 4.0.8) |
| §5 Composition of Two Roofs | `Papers/arxiv_1507_04685/RoofComposition.lean` | Homotopy category $K(\mathcal{A})$ modulo chain homotopy (Definition 5.0.9), inversion of homotopy equivalences, additive and triangulated structure, non-abelianness of $K(\mathbf{Ab})$, and localizing-class property of quasi-isomorphisms (Remark 5.0.3); explicit shifted iterated mapping cone $K = MC(\gamma)[-1] \cong L^i \oplus M^i \oplus \underline{K}^{i-1}$ with differential $(d^i_L(l), d^i_M(m), -\alpha^i(l) - \beta^i(m) - d^{i-1}_{\underline{K}}(\underline{k}))$, projections $\gamma_2(l, m, \underline{k}) = l$ and $\gamma_1(l, m, \underline{k}) = -m$, homotopy $h^i(l, m, \underline{k}) = -\underline{k}$, acyclicity of $MC(\beta)$, and quasi-isomorphism of $\gamma_2$; Theorem 5.0.2 and Diagram (1) (`Papers.arxiv_1507_04685.HomotopyCategory.exists_regular_roof_of_cospan`); composition $(f \circ f'', g' \circ g'')$ of two regular roofs in both `PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization` and `DerivedCategory A`; concrete non-trivial roof witness over $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$ |
