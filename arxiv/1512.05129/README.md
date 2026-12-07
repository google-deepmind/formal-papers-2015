# On entire $f$-maximal graphs in the Lorentzian product $\mathbb{G}^n\times\mathbb{R}_1$

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of H. V. Q. An, D. V. Cuong, N. T. M. Duyen, D. T. Hieu, and T. L. Nam, *On entire $f$-maximal graphs in the Lorentzian product $\mathbb{G}^n\times\mathbb{R}_1$*, `arXiv:1512.05129` (`BP_in_Lorentzian__product_revise2.tex`, updated `2016-12-28`).

## Formalization Notes

All citations refer strictly to the compiled source `BP_in_Lorentzian__product_revise2.tex` (`arXiv:1512.05129`, updated `2016-12-28`).

### 1. Sign of the mean curvature in terms of the shape operator (Section 2, p. 3, lines 103–114)

- **Source statement**: Section 2 defines the shape operator associated to the future-directed unit timelike normal $N$ by $A(X) = -\overline{D}_X N$ (line 103), defines $H = -\frac{1}{n}\mathrm{trace}(A)$ (line 106), and states $nH = -\mathrm{div}\,N$ (line 108) and $H = -\frac{1}{n}\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - |\nabla u|^2})$ (line 113).
- **Note**: With $A(X) = -\overline{D}_X N$, $\mathrm{trace}(A) = -\sum_{i=1}^n \langle \overline{D}_{e_i} N, e_i\rangle = -\mathrm{div}\,N$, so $-\frac{1}{n}\mathrm{div}\,N = +\frac{1}{n}\mathrm{trace}(A)$ rather than $-\frac{1}{n}\mathrm{trace}(A)$. The graphical PDEs $H = -\frac{1}{n}\mathrm{div}_{\mathbb{R}^n}(\nabla u/\sqrt{1-|\nabla u|^2})$ and $H_f = H + \frac{1}{n}\langle \nabla f, N\rangle = 0$ are mutually consistent; only the sign in $H = -\frac{1}{n}\mathrm{trace}(A)$ differs.
- **Lean witness & sharp identity**: `paraboloid_trace_shapeOp_sign_witness` (for every $n > 0$, e.g. $n = 2$, on the smooth spacelike graph $u(x) = \frac{1}{4}\|x\|^2$ over $B^n_2(0)$ at $x = 0$) proves `LinearMap.trace ℝ _ (lorentzGraphShapeOp u 0) = -(n : ℝ) / 2`, `lorentzGraphMeanCurvature u 0 = -1 / 2`, and `-(n : ℝ)⁻¹ * LinearMap.trace ℝ _ (lorentzGraphShapeOp u 0) = 1 / 2 ≠ lorentzGraphMeanCurvature u 0`; `lorentzGraphMeanCurvature_eq_inv_mul_trace_shapeOp` (`Papers/arxiv_1512_05129/FMaximalGraph.lean`) proves the sharp identity `lorentzGraphMeanCurvature u x = (n : ℝ)⁻¹ * LinearMap.trace ℝ _ (lorentzGraphShapeOp u x)`.

### 2. Sign of $\langle N, \mathbf{e}_{n+1}\rangle$ in Lorentz–Minkowski space (Section 3, Remark 3, p. 5, line 200)

- **Source statement**: Remark 3 writes $\langle N, \mathbf{e}_{n+1}\rangle = \frac{1}{\sqrt{1 - |\nabla u|^2}}$.
- **Note**: Because $\langle\cdot,\cdot\rangle = dx_1^2 + \dots + dx_n^2 - dx_{n+1}^2$ has $\langle \mathbf{e}_{n+1}, \mathbf{e}_{n+1}\rangle = -1$ and $N = (1 - |\nabla u|^2)^{-1/2}(\nabla u + \mathbf{e}_{n+1})$, the Lorentzian inner product is $\langle N, \mathbf{e}_{n+1}\rangle = -(1 - |\nabla u|^2)^{-1/2}$, while $\cosh\theta = -\langle N, \mathbf{e}_{n+1}\rangle = (1 - |\nabla u|^2)^{-1/2}$ (Equation in Section 2, line 92). The equivalence in Remark 3 between $|\nabla u|$ being bounded away from $1$ and $\theta$ being bounded holds unchanged.
- **Lean witness & sharp identity**: `lorentzInner_graphTimelikeNormal_timelikeUnit`, `lorentzInner_graphTimelikeNormal_timelikeUnit_ne_inv`, `cosh_graphHyperbolicAngle` (`Papers/arxiv_1512_05129/FMaximalGraph.lean`), and `hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle` (`Papers/arxiv_1512_05129/LorentzianCalibration.lean`).

### 3. Characterization of horizontal vs. general spacelike hyperplanes in Theorem 4 (Section 3, Theorem 4, p. 6, line 239)

- **Source statement**: Theorem 4 states that a graph $\Sigma$ of $u$ over $\mathbb{G}^n$ with $|\nabla u|$ bounded away from $1$ is $f$-maximal "if and only if $u$ is constant, i.e., $\Sigma$ is a spacelike hyperplane."
- **Note**: While every constant function defines a horizontal spacelike hyperplane $\mathbb{G}^n \times \{t_0\}$, not every spacelike hyperplane is constant or $f$-maximal. For any $a \in \mathbb{R}^n$ with $0 < \|a\| < 1$, the tilted affine hyperplane $u(x) = \langle a, x\rangle + c$ is spacelike and has constant gradient $\|a\| < 1$ bounded away from $1$, yet $\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - |\nabla u|^2}) = 0$ while $\langle \nabla^L f, N\rangle = \langle x, a\rangle / \sqrt{1 - \|a\|^2} \neq 0$ away from $a^\perp$, so $u$ is not $f$-maximal. Thus the "i.e., $\Sigma$ is a spacelike hyperplane" paraphrase holds only for horizontal slices $\mathbb{G}^n \times \{t_0\}$.
- **Lean witness & sharp statement**: `tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal` (`Papers/arxiv_1512_05129/HyperboloidGaussian.lean`) constructs for any $n > 0$ the $C^\infty$ tilted hyperplane $u(x) = \frac{1}{2} x_1$ (`ContDiff ℝ ⊤ u`, `IsSpacelikeAffineHyperplane u`, `HasGradBoundedAwayFromOne u`, `¬ IsHorizontalHyperplane u`, `¬ IsFMaximalGraph gaussProductPotential u`), and `isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded` (`Papers/arxiv_1512_05129/CalabiBernstein.lean`) proves the sharp equivalence with `IsHorizontalHyperplane u`.

### 4. Graphical $f$-volume maximization over bounded domains (Section 3, p. 5, line 190)

- **Source statement**: Section 3 (line 190) remarks that by Stokes' theorem, any compact portion of an $f$-maximal graph $\Sigma$ has largest $f$-area among all spacelike hypersurfaces in its homology class.
- **Note**: The formalization proves this $f$-volume maximizing property for $C^1$ spacelike graphical competitors $v$ over arbitrary bounded Lipschitz domains $\Omega \subset \mathbb{R}^n$ with $v|_{\partial\Omega} = u|_{\partial\Omega}$ as well as over Euclidean balls $B^n_R$ in all dimensions $n \ge 0$, without formalizing non-graphical spacelike hypersurfaces or ambient homology classes.
- **Lean declarations**: `calibration_lipschitzDomain_integral_eq`, `fVolumeGraphOn_le_of_eq_on_frontier`, `fVolumeGraphOn_ball_le_of_eq_on_sphere` (`Papers/arxiv_1512_05129/CalabiBernstein.lean`).

## Source & Attribution

- **Title**: *On entire $f$-maximal graphs in the Lorentzian product $\mathbb{G}^n\times\mathbb{R}_1$* (arXiv metadata title: *Entire $f$-maximal graphs in the lorentzian product $\Bbb G^n\times\Bbb R_1$*)
- **Author(s)**: H. V. Q. An, D. V. Cuong, N. T. M. Duyen, D. T. Hieu, T. L. Nam
- **Copyright**: Copyright © 2015 H. V. Q. An, D. V. Cuong, N. T. M. Duyen, D. T. Hieu, T. L. Nam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1512.05129 (`arXiv:1512.05129v5`, updated `2016-12-28`); arXiv math.DG (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external pillars.

Four formalization-level notes apply (see `## Formalization Notes`):

1. **Theorem 4 hyperplane wording**: Theorem 4 concludes "$u$ is constant, i.e., $\Sigma$ is a spacelike hyperplane". In $\mathbb{G}^n \times \mathbb{R}_1$, only horizontal slices $\mathbb{G}^n \times \{t_0\}$ (`IsHorizontalHyperplane u`) are $f$-maximal; tilted spacelike affine hyperplanes $u(x) = \langle a, x\rangle + c$ with $0 < \|a\| < 1$ have gradient bounded away from $1$ and are not $f$-maximal (`tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal`).
2. **Section 2 shape operator sign**: Under $A(X) = -\overline{D}_X N$, $H = -\frac{1}{n}\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - |\nabla u|^2}) = +\frac{1}{n}\mathrm{trace}(A)$ (`lorentzGraphMeanCurvature_eq_inv_mul_trace_shapeOp`, `paraboloid_trace_shapeOp_sign_witness`).
3. **Section 3 Remark 3 sign**: Since $\langle \mathbf{e}_{n+1}, \mathbf{e}_{n+1}\rangle = -1$, $\langle N, \mathbf{e}_{n+1}\rangle = -(1 - |\nabla u|^2)^{-1/2}$ while $\cosh\theta = (1 - |\nabla u|^2)^{-1/2}$ (`lorentzInner_graphTimelikeNormal_timelikeUnit`, `lorentzInner_graphTimelikeNormal_timelikeUnit_ne_inv`, `cosh_graphHyperbolicAngle`).
4. **Section 3 graphical $f$-volume maximization**: The unnumbered remark on $f$-area maximization is proved for $C^1$ spacelike graphical competitors over arbitrary bounded Lipschitz domains $\Omega \subset \mathbb{R}^n$ (`fVolumeGraphOn_le_of_eq_on_frontier`) and Euclidean balls $B^n_R$ (`fVolumeGraphOn_ball_le_of_eq_on_sphere`).

## Source-to-Module Mapping

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2 Lorentz–Minkowski space $\mathbb{R}^{n+1}_1$, reverse Cauchy–Schwarz, hyperbolic angle | `LorentzMinkowski.lean` | `lorentzInner`, `IsSpacelikeVec`, `IsTimelikeVec`, `abs_lorentzInner_ge_of_isTimelikeVec`, `abs_lorentzInner_eq_iff_proportional`, `hyperbolicAngle`, `existsUnique_hyperbolicAngle` |
| §2 Spacelike graphs, shape operator $A$, $H$, $\mathrm{Vol}_f$, $H_f$, Gauss space $\mathbb{G}^n\times\mathbb{R}_1$ | `FMaximalGraph.lean` | `IsSpacelikeGraph`, `graphTimelikeNormal`, `lorentzGraphShapeOp`, `lorentzInner_fderiv_shapeOp_eq_neg_hessian`, `lorentzGraphMeanCurvature`, `fVolumeGraph`, `fMeanCurvature`, `IsFMaximalGraph`, `gaussSpacePotential`, `gaussProductPotential` |
| §2 Non-planar entire $f$-maximal graph $\Sigma_0$ & axis limit $\|\nabla u\| \to 1$ | `FMaximalGraph.lean` | `sigmaZeroFun`, `contDiff_sigmaZeroFun`, `isSpacelikeGraph_sigmaZeroFun`, `isFMaximalGraph_sigmaZeroFun`, `not_isAffineGraphFun_sigmaZeroFun`, `tendsto_norm_grad_sigmaZeroFun_firstAxis` |
| §3 Calibration $w = i_N dV$, Lemma 1, Remark 3 | `LorentzianCalibration.lean` | `minkowskiVolumeForm`, `calibrationForm`, `weightedCalibrationForm`, `extDeriv_weightedCalibrationForm_gaussProduct_eq_zero`, `one_le_abs_calibrationForm_apply`, `abs_calibrationForm_apply_eq_one_iff_tangent`, `hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle` |
| §3 Upper hyperboloid $H_r^+$, $\mathrm{Vol}_f(\mathbb{G}^n)=1$, $\lim_{r\to\infty}\mathrm{Vol}_f(H_r^+)=1$, boundary decay | `HyperboloidGaussian.lean` | `hyperboloidHeight`, `upperHyperboloid`, `fVolumeGraph_gaussSpace_eq_one`, `tendsto_fVolumeGraph_hyperboloid_atTop`, `tendsto_gaussBoundary_decay`, `tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal` |
| §3 Lemma 2, Theorem 4, $f$-volume maximization, non-vacuity & sharpness | `CalabiBernstein.lean` | `calibration_ball_integral_identity`, `fVolumeGraphOn_le_of_eq_on_frontier`, `fVolumeGraphOn_ball_le_of_eq_on_sphere`, `fVolumeGraph_hyperboloid_le_of_isFMaximalGraph`, `isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded`, `calibration_3d_nonvacuous_witness`, `theorem4_sharpness_witnesses` |
