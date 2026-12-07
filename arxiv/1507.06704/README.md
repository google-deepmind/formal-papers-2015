# Formalization of `arXiv:1507.06704v1`: Wavefront Sets of Convolutions of Distributions with (Weighted) Line Integral Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Brian Sherson's paper
*Wavefront sets of convolutions of distributions with (weighted) line integral distributions*
(`arXiv:1507.06704v1`), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled source of
Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
distributions* (`arXiv:1507.06704v1`) during Lean 4 formalization, together with their verified
repairs.

### 1. Sign inversion in the shear conjugation defining the extended directional antiderivative

- **Source location**: `dist-directional-antiderivative.tex`,
  lines 513–547 (Definition 1.13, extending the support condition from
  Eq. (1.1) to Eq. (1.7)).
- **Compiled claim**: Given a unit vector $\vec{\mathbf{v}} \in \mathcal{S}^{n-1}$ and a
  distribution $w \in \mathscr{D}'(\mathbb{R}^n)$ satisfying
  $$\mathrm{supp}\,w \subseteq \left\{\vec{\mathbf{u}} + t\vec{\mathbf{v}} \,\middle|\, \vec{\mathbf{u}} \in \vec{\mathbf{v}}^\perp,\ t > t_{\min}(\vec{\mathbf{u}})\right\}$$
  for $t_{\min} \in \mathcal{C}^\infty(\vec{\mathbf{v}}^\perp)$, the preprint defines
  $\chi(\vec{\mathbf{x}}) = \vec{\mathbf{x}} - t_{\min}(\vec{\mathbf{u}})\vec{\mathbf{v}}$ and
  asserts that the distributional pullback $\chi^\star w$ satisfies
  $\inf_{\vec{\mathbf{x}} \in \mathrm{supp}\,\chi^\star w} \vec{\mathbf{x}}\cdot\vec{\mathbf{v}} > 0$,
  thereby defining $\mathcal{I}_{\vec{\mathbf{v}}} w = \chi^{-\star}\mathcal{I}_{\vec{\mathbf{v}}}\chi^\star w$.
- **Why this fails**: On test functions, $(\chi^\star \phi)(\vec{\mathbf{x}}) = \phi(\chi(\vec{\mathbf{x}})) = \phi(\vec{\mathbf{x}} - t_{\min}(\vec{\mathbf{u}})\vec{\mathbf{v}})$, so by duality $(\chi^\star w)(\phi) = w(\vec{\mathbf{y}} \mapsto \phi(\vec{\mathbf{y}} + t_{\min}(\vec{\mathbf{u}})\vec{\mathbf{v}}))$ shifts the support in the *opposite* direction:
  $$\mathrm{supp}(\chi^\star w) = \chi^{-1}(\mathrm{supp}\,w) = \left\{\vec{\mathbf{u}} + s\vec{\mathbf{v}} \,\middle|\, \vec{\mathbf{u}} \in \vec{\mathbf{v}}^\perp,\ s - t_{\min}(\vec{\mathbf{u}}) \in \mathrm{supp}_{\vec{\mathbf{v}}} w\right\} \subseteq \left\{s > 2t_{\min}(\vec{\mathbf{u}})\right\}.$$
  Whenever $\inf_{\vec{\mathbf{u}}} t_{\min}(\vec{\mathbf{u}}) = -\infty$, $2t_{\min}(\vec{\mathbf{u}})$ is unbounded below, so $\chi^\star w$ does **not** satisfy the uniform lower-bound condition Eq. (1.1) needed to apply $\mathcal{I}_{\vec{\mathbf{v}}}$.
- **Counterexample**: In `Papers/arxiv_1507_06704/ShearExtension.lean`,
  `Papers.arxiv_1507_06704.Distribution.exists_smooth_L1_not_hasDirSupportLowerBound_dirShearPullback`
  constructs an explicit smooth integrable function $f \in \mathcal{C}^\infty(\mathbb{R}^2, \mathbb{C}) \cap L^1(\mathbb{R}^2, \mathbb{C})$ with $\vec{\mathbf{v}} = e_2$ and $t_{\min}(u, y) = -u^2 - 1$ such that $\mathrm{supp}(w) \subseteq \{y > t_{\min}(u)\}$, yet $\chi^\star w = \mathrm{dirShearPullback}\ \vec{\mathbf{v}}\ t_{\min}\ w$ fails `HasDirSupportLowerBound v`, whereas $\chi^{-\star} w = \mathrm{dirShearPullback}\ \vec{\mathbf{v}}\ (-t_{\min})\ w$ satisfies `HasDirSupportLowerBound v`.
- **Formalization**: Replace $\chi^\star$ and $\chi^{-\star}$ with each other, defining
  $$\mathcal{I}_{\vec{\mathbf{v}}} w = \chi^\star \mathcal{I}_{\vec{\mathbf{v}}} \chi^{-\star} w,$$
  where $\chi(\vec{\mathbf{x}}) = \vec{\mathbf{x}} - t_{\min}(\vec{\mathbf{u}})\vec{\mathbf{v}}$ maps $\mathrm{supp}\,w$ into $\{\vec{\mathbf{y}} : \vec{\mathbf{y}}\cdot\vec{\mathbf{v}} > 0\}$, so $\mathrm{supp}(\chi^{-\star} w) = \chi(\mathrm{supp}\,w) \subseteq \{\vec{\mathbf{y}} : \vec{\mathbf{y}}\cdot\vec{\mathbf{v}} > 0\}$. Under this amended definition (`Papers.arxiv_1507_06704.Distribution.dirAntiderivExt`), the constant-shift consistency identity (`dirShearPullback_dirAntideriv_dirShearPullback_neg_const`), invariance under the choice of $t_{\min}$ (`dirAntiderivExt_eq_of_smooth_lower_bound`), agreement with $\mathcal{I}_{\vec{\mathbf{v}}} w$ under uniform lower support bounds (`dirAntiderivExt_eq_dirAntideriv`), and the ray propagation bound (`waveFrontSet_dirAntiderivExt_diff_subset`) all hold unconditionally.

### 2. Intermediate Jacobian and orthogonality typos in the proof of Theorem 2.2

- **Source location**: `convolution-curve-integrals.tex`,
  lines 85–87, 99, 155, 161, and 163 (inside the proof of Theorem 2.2).
- **Compiled text**: For $\chi(\vec{\mathbf{x}}, y) = \vec{\mathbf{x}} - \vec{\gamma}(y)$, line 85 displays $\mathcal{D}\chi(\vec{\mathbf{x}}, y) = [I_n \ \gamma'(y)]$ instead of $[I_n \ -\gamma'(y)]$, propagating to $(\vec{\xi}, \gamma'(y)\cdot\vec{\xi})$ instead of $(\vec{\xi}, -\gamma'(y)\cdot\vec{\xi})$ in Eq. (2.3) (line 99); lines 155, 161, and 163 also write $\vec{\xi} \perp \vec{\gamma}(y)$, $\xi \in \vec{\gamma}(y)^\perp$, and $\vec{\xi} \in \vec{\gamma}(t)^\perp$ instead of $\vec{\gamma}'(y)$ / $\vec{\gamma}'(t)$ before recovering $\vec{\xi} \perp \vec{\gamma}'(t)$ in the theorem statement (line 74) and ray specialization (line 177).
- **Resolution**: These intermediate display slips do not affect the statement of Theorem 2.2, which holds as stated and is proved in `Papers/arxiv_1507_06704/CurveIntegral.lean` (`waveFrontSet_curveConvIntegral_diff_subset`) using the exact derivative $\mathcal{D}\chi(\vec{\mathbf{x}}, y)(h_x, h_y) = h_x - h_y \gamma'(y)$ and adjoint $(\mathcal{D}\chi(\vec{\mathbf{x}}, y))^\dagger \vec{\xi} = (\vec{\xi}, -\langle \gamma'(y), \vec{\xi}\rangle)$.

## Source & Attribution

- **Title**: *Wavefront sets of convolutions of distributions with (weighted) line integral distributions*
- **Author(s)**: Brian Sherson
- **Copyright**: Copyright © 2015 Brian Sherson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.06704 (`arXiv:1507.06704v1`); arXiv math.AP (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, propositions, lemmas, theorems, and corollaries of `arXiv:1507.06704v1` are
formalized in Lean 4 on finite-dimensional real inner product spaces `E` using the distribution
and wavefront set infrastructure of `Mathlib`, `TauCeti`, and `PaperLib`:

- **Foundational microlocal prerequisites** (proved under standard Lean axioms in `PaperLib`):
  - `PaperLib.Analysis.Microlocal.VariableElliptic`: microlocal ellipticity and characteristic set inclusion `WF(T) ⊆ WF(P(x, D) T) ∪ Char_m(P, Ω)` for variable-coefficient differential operators (Theorem 1.7 / Hörmander microlocal property).
  - `PaperLib.Analysis.Microlocal.Pullback.{Basic,Hormander,WaveFrontSet}`: Hörmander's distributional pullback `f^* T` under normal-set transversality `Disjoint (normalSet f Ω₁) T.waveFrontSet` and the cotangent wavefront inclusion `WF(f^* T) ⊆ f^* WF(T)`.
- **Paper formalization** (`Papers.arxiv_1507_06704`): every result in Sections 1 and 2 of `arXiv:1507.06704v1` is formalized and proved under standard Lean axioms, including a formal counterexample and repaired conjugation for the sign inversion in Definition 1.13 (documented in `## Formalization Notes`).

## Module Map

- [`Papers/arxiv-1507.06704.lean`](Papers/arxiv_1507_06704/): root module re-exporting all six paper modules.
- [`Papers/arxiv_1507_06704/Antiderivative.lean`](Papers/arxiv_1507_06704/Antiderivative.lean): Definition 1.1 (`HasDirSupportLowerBound`, `TestFunction.dirAntiderivCLM`, `Distribution.dirAntideriv`), cutoff-independence (Proposition 1.2), `L¹` slice formula (Proposition 1.3), directional fundamental theorem of calculus `∂_{v} ℐ_v w = w` and `ℐ_v ∂_{v} w = w` (Proposition 1.4), and locality on `(-v)`-invariant open sets (Proposition 1.5).
- [`Papers/arxiv_1507_06704/Symmetry.lean`](Papers/arxiv_1507_06704/Symmetry.lean): hyperplane reflection `hyperplaneReflectDist`, odd symmetric compactly supported extension `oddSymmExt` across `{⟪x, v⟫ = t₀}` (Proposition 1.6), and vanishing of `WF(u)` along `(ℝ ∙ v)ᗮ` when `∂_{v} u` is odd-symmetric and smooth in `η₀`.
- [`Papers/arxiv_1507_06704/Propagation.lean`](Papers/arxiv_1507_06704/Propagation.lean): global microlocal non-creation `WF(ℐ_v w) ∩ (univ ×ˢ {η₀}) = ∅` (Theorem 1.8), open `(-v)`-invariant propagation (Proposition 1.9), forward-ray propagation `WF(ℐ_v w) \ WF(w) ⊆ {(x + t•v, η₀) | (x, η₀) ∈ WF(w), η₀ ⊥ v, t ≥ 0}` (Corollary 1.10), and bounded-slab propagation (Proposition 1.11).
- [`Papers/arxiv_1507_06704/ShearExtension.lean`](Papers/arxiv_1507_06704/ShearExtension.lean): directional shear pullback `dirShearPullback`, constant-shift conjugation (Proposition 1.12), formal counterexample `exists_smooth_L1_not_hasDirSupportLowerBound_dirShearPullback`, repaired smooth lower-bound extension `dirAntiderivExt` (Definition 1.13), and ray convolution integral `rayConvIntegral` (Definition 1.14).
- [`Papers/arxiv_1507_06704/CurvePullback.lean`](Papers/arxiv_1507_06704/CurvePullback.lean): curve shift pullback `curvePullback` (`χ^* w = w(x - γ(y))`), pairing formula `complexPairing_curvePullback_eq`, section pullback `pullback_curveSection_curvePullback`, and exact cotangent pullback equality `waveFrontSet_curvePullback_eq`.
- [`Papers/arxiv_1507_06704/CurveIntegral.lean`](Papers/arxiv_1507_06704/CurveIntegral.lean): weighted and unweighted curve-integral convolutions `curveConvIntegral` and `unweightedCurveConvIntegral` under locally-in-`x` bounded second-coordinate support (Definition 2.1), curved wavefront propagation `waveFrontSet_curveConvIntegral_diff_subset` (Theorem 2.2), ray specialization `waveFrontSet_curveConvIntegral_ray_diff_subset`, the weighted curve-lift pairing formula `dirAntideriv_curveWeightedLift_apply`, and the non-vacuity witness `exists_nonvacuous_curveConvIntegral_parabola_delta`.
- [Formalization Notes](#formalization-notes): detailed formalization notes and formal counterexample documentation.
