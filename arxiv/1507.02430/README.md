# On the Non-Existence of Limit $E$-Brody Curves

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tran Duc-Anh, *On the non-existence of limit E-Brody curves*
(`arXiv:1507.02430v4`, 2015). Every definition, lemma, and theorem in the preprint is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or conditional hypotheses.

## Source & Attribution

- **Title**: *On the non-existence of limit E-Brody curves*
- **Author(s)**: Tran Duc-Anh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1507.02430 (`arXiv:1507.02430v4`); arXiv math.CV (submitted 2015-07-09, revised 2015-11-15)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Brody's reparametrization lemma and Zalcman's rescaling principle relate non-normal families of
holomorphic maps $\mathcal{F} \subset \mathrm{Hol}(\Delta, X)$ into compact complex manifolds to
non-constant entire curves $g : \mathbb{C} \to X$ with bounded metric velocity ($E$-Brody curves).
On non-compact manifolds, Do Duc Thai, Mai Anh Duc, and Ninh Van Thu introduced the notion of
*$E$-limit type*: a complex manifold $(X, E)$ is of $E$-limit type if every non-normal holomorphic
family on a domain $\Delta \subset \mathbb{C}$ containing no compactly divergent sequence admits a
Zalcman rescaling $f_j(p_j + \rho_j \xi)$ converging uniformly on compact subsets of $\mathbb{C}$
to a non-constant $E$-Brody curve.

Tran Duc-Anh (`arXiv:1507.02430v4`) gives a direct analytic proof of non-existence of limit
$E$-Brody curves on product manifolds $\mathbb{C} \times X$ and $\mathbb{C}^\ast \times X$ whenever
$X$ admits a non-constant entire holomorphic curve $f : \mathbb{C} \to X$:

1. **Infinite products and entire first-order jet interpolation** (Section 2, Lemmas 8–9):
   Given pairwise distinct nonzero nodes $\{\alpha_j\} \subset \mathbb{C}^\times$ with
   $\sum_j |\alpha_j|^{-1} < \infty$, the genus-$0$ canonical product
   $h(z) = \prod_j (1 - z / \alpha_j)^2$ is entire with double zeros precisely at $\{\alpha_j\}$.
   Combining $h$ with Mittag-Leffler principal-part realization constructs an entire function
   $g : \mathbb{C} \to \mathbb{C}$ matching arbitrary values $g(\alpha_j) = p_j$ and first
   derivatives $g'(\alpha_j) = k_j$ simultaneously for all $j$.
2. **Non-existence on $\mathbb{C} \times X$ and $\mathbb{C}^\ast \times X$** (Section 2, Theorem 7):
   Choosing $\{p_j\}$ with $f'(p_j) \neq 0$ and prescribing rapidly growing slopes $k_j$ along
   $\alpha_j = (j + 1)^2$ makes the entire curve $F(z) = (z, f(g(z)))$ in $\mathbb{C} \times X$ (or
   $F(z) = (e^z, f(g(e^z)))$ in $\mathbb{C}^\ast \times X$) have unbounded derivative at the nodes,
   so no non-constant affine reparametrization $F(A + B\xi)$ can be an $E$-Brody curve. Meanwhile,
   the dilation family $f_n(z) = F((n + 1) z)$ on the unit disc fixes $0$ (ruling out compactly
   divergent subsequences), is non-normal, and forces every Zalcman limit to have the form
   $F(A + B\xi)$. In this formalization, the argument is established first for arbitrary continuous
   positively $\mathbb{C}$-homogeneous Brody length functions (`LengthFunction`) without assuming
   finite dimensionality of $X$, and then specialized to all smooth Hermitian metrics
   (`IsHermitianMetric`).
3. **Consequences for $\mathbb{C}^n$ ($n \ge 2$) and $(\mathbb{C}^\ast)^2$** (Section 1, Theorems
   1–2):
   Splitting $\mathbb{C}^n \simeq \mathbb{C} \times \mathbb{C}^{n-1}$ yields non-existence of
   $E$-limit type on $\mathbb{C}^n$ ($n \ge 2$) for every length function $E$, and pulling back the
   Fubini–Study Kähler metric on $\mathbb{C}\mathbb{P}^2$ along the open torus embedding
   $(\mathbb{C}^\times)^2 \hookrightarrow \mathbb{C}\mathbb{P}^2$, $(w_1, w_2) \mapsto [1: w_1:
   w_2]$, yields non-existence of $ds^2_{\mathrm{FS}}$-limit type on $(\mathbb{C}^\ast)^2$.

## Module Structure

All declarations reside in `namespace Papers.arxiv_1507_02430`:

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_1507_02430/Defs.lean` | Section 1 complex-manifold velocity `curveDeriv`, realified tangent equivalence `toRealTangentEquiv` and complex structure `complexTangentJ`, `IsHermitianMetric`, `hermitianNorm`, `LengthFunction`, `IsBrodyCurve`, `IsLengthBrodyCurve`, compact-open convergence `TendstoOnCompacts` and uniform-convergence equivalences, `IsNormalFamily`, `IsNonNormalFamily`, `IsCompactlyDivergent`, `IsELimitType`, `IsLengthLimitType`, and flat-metric witnesses on $\mathbb{C}$. |
| `Papers/arxiv_1507_02430/Interpolation.lean` | Section 2 positive real infinite-product convergence equivalences (Lemma 8), closedness and discreteness of node ranges, genus-$0$ double-zero entire product `doubleZeroProd`, entire first-order jet interpolation `exists_holomorphic_jet_interpolation` (Lemma 9), and concrete quadratic node sequence `quadNode`. |
| `Papers/arxiv_1507_02430/MainResult.lean` | Length-function slope growth and biholomorphism invariance, holomorphic exponential `expUnit : ℂ → ℂˣ`, general length-function and Hermitian non-existence on $\mathbb{C} \times X$ and $\mathbb{C}^\ast \times X$ (Theorem 7), non-existence on $\mathbb{C}^n$ for $n \ge 2$ (Theorem 1), Fubini–Study Hermitian metric `fubiniStudyMetric` on $\mathbb{C}\mathbb{P}^N$ and torus pullback `torusFubiniStudyMetric` on $(\mathbb{C}^\times)^2$ (Theorem 2), and finite- and infinite-dimensional Hilbert manifold witnesses. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1507_02430`) |
|:--- |:--- |
| Theorem 1 (lines 55–57) | `not_isLengthLimitType_complexSpace`, `not_isELimitType_complexSpace` |
| Theorem 2 (lines 59–60) | `fubiniStudyMetric`, `isHermitianMetric_fubiniStudyMetric`, `torusToProjectivePlane`, `torusFubiniStudyMetric`, `isHermitianMetric_torusFubiniStudyMetric`, `not_isELimitType_unitsComplex_sq_fubiniStudy` |
| Definition 3 ($E$-Brody curve, lines 68–74) | `IsBrodyCurve`, `IsLengthBrodyCurve`, `isLengthBrodyCurve_hermitianToLengthFunction_iff` |
| Definition 4 ($E$-limit type, lines 78–93) | `IsELimitTypeOn`, `IsELimitType`, `IsLengthLimitTypeOn`, `IsLengthLimitType`, `isELimitTypeOn_iff_tendstoUniformlyOn` |
| Definition 5 (Normal / non-normal family, line 97) | `IsNormalFamily`, `IsNonNormalFamily`, `isNormalFamily_iff_tendstoUniformlyOn_of_isOpen` |
| Definition 6 (Compactly divergent sequence, lines 99–103) | `IsCompactlyDivergent`, `not_exists_isCompactlyDivergent_of_fixed_point` |
| Theorem 7 (lines 108–113) | `not_isLengthLimitType_complex_prod`, `not_isLengthLimitType_unitsComplex_prod`, `not_isELimitType_complex_prod`, `not_isELimitType_unitsComplex_prod`, `not_isELimitType_prod_of_exists_entire_curve` |
| Lemma 8 (lines 117–125) | `multipliable_one_add_iff_summable`, `bddAbove_prod_one_add_iff_summable`, `iSup_ennreal_prod_one_add_lt_top_iff_tsum_lt_top`, `multipliable_one_sub`, `tprod_one_sub_pos_iff_summable`, `infinite_prod_one_add_and_one_sub_tfae` |
| Lemma 9 (lines 129–140) | `doubleZeroProd`, `differentiable_doubleZeroProd`, `doubleZeroProd_eq_zero_iff`, `deriv_doubleZeroProd_eq_zero`, `exists_holomorphic_jet_interpolation` |
