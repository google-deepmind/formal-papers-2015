# Extremal Decomposition Problems in the Euclidean Space (`arXiv:1511.01662v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karina Gulyaeva, Sergei Kalmykov, and Elena Prilepkina, *"Extremal decomposition problems in the Euclidean space"* (`arXiv:1511.01662v1`, 2015).

## Source & Attribution

- **Title**: *Extremal decomposition problems in the Euclidean space*
- **Author(s)**: Karina Gulyaeva, Sergei Kalmykov, Elena Prilepkina
- **Copyright**: Copyright © 2015 Karina Gulyaeva, Sergei Kalmykov, Elena Prilepkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.01662 (`arXiv:1511.01662v1`); arXiv math.CV (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper extends Dubinin and Prilepkina's composition principles for generalized reduced moduli of condensers and domains with mixed Dirichlet–Neumann boundary data from the complex plane to $n$-dimensional Euclidean space $\mathbb{R}^n$ ($n \ge 3$), and deduces higher-dimensional analogues of extremal decomposition theorems of Kufarev, Dubinin, and Kirillova for harmonic and Robin radii.

All definitions, uniqueness theorems, punctured Dirichlet energy asymptotics, composition inequalities (Theorems 2.3 and 2.4), domain-extension monotonicity principles, harmonic-radius decomposition bounds, explicit 3D unit-ball Neumann formulas, concrete non-vacuity and equality witnesses, and sharp hypothesis refinements (with explicit counterexamples to the unrefined formulations) are formalized in `namespace Papers.arxiv_1511_01662` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean 4 Declaration(s) (`Papers.arxiv_1511_01662.*`) |
| :--- | :--- | :--- |
| Section 1 (`main.tex:90–93`) | Sphere area $\omega_{n-1}$ and fundamental constant $\lambda_n = ((n-2)\omega_{n-1})^{-1}$ | `unitSphereArea`, `fundamentalConst`, `euclideanHausdorffMeasure_unitSphere` |
| Section 1, Eqs. (1)–(3) (`main.tex:95–116`) | Weak Sobolev Robin function $g_\Gamma(\cdot, z_0, D)$, regular constant, Robin radius $r(D, z_0, \Gamma)$, and harmonic radius $r(D, x_0)$ | `IsRobinFunction`, `IsWeakRobinPair`, `HasRobinRadius`, `IsAdmissiblePair`, `robinFunction`, `robinRegularConst`, `robinRadius`, `harmonicRadius` |
| Section 1, Eq. (4) (`main.tex:125–158`) | Multipole potential $u(z; Z, D, \Gamma, \Delta)$ and pole expansion constants $a_k$ | `IsValidPoleConfig`, `potentialFun`, `expansionConst` |
| Section 1, Eq. (5) (`main.tex:161–174`) | Admissible functions (Sobolev and locally Lipschitz off finitely many points) and Dirichlet integral $I(f, D)$ | `IsAdmissibleFunc`, `IsLocallyLipOffFiniteAdmissible`, `IsLocallyLipOffFiniteAdmissible.isAdmissibleFunc`, `dirichletIntegral` |
| Section 2, Lemma 2.1 (`main.tex:178–184`) | Asymptotic expansion $I(u, D_r) = \left(\sum_{k=1}^m \delta_k^2\right)\lambda_n r^{2-n} + \sum_{k=1}^m \delta_k a_k + o(1)$ as $r \to 0^+$ | `tendsto_dirichletIntegral_potentialFun`, `tendsto_dirichletIntegral_potentialFunWith` |
| Section 2, Lemma 2.2 (`main.tex:225–232`) | Energy identity $I(v - u, D_r) = I(v, D_r) - I(u, D_r) - 2\sum_{k=1}^m \delta_k(b_k - a_k) + o(1)$ | `tendsto_dirichletIntegral_sub_potentialFun`, `tendsto_dirichletIntegral_sub_potentialFun_of_locallyLip`, `tendsto_setIntegral_norm_w1pGradient_sub_potentialFun` |
| Section 2 (`main.tex:250–257`) | Generalized reduced modulus $M(D, \Gamma, Z, \Delta)$ and limit formula | `reducedModulus`, `tendsto_dirichletIntegral_potentialFun_sub_eq_reducedModulus` |
| Section 2, Theorem 2.3 (`main.tex:259–284`) | Superadditivity of reduced moduli under domain decomposition with sharp closure-boundary matching and energy remainder | `reducedModulus_subdomains_le` (sharp repair); `theorem23_counterexample` (literal slit-domain counterexample) |
| Section 2, Theorem 2.4 (`main.tex:321–337`) | Subadditivity of reduced moduli when $\Gamma_i \subseteq \Gamma$ with explicit Dirichlet energy remainder | `sum_reducedModulus_ge_add_dirichletIntegral` |
| Section 2, Corollary 2.5 (`main.tex:366–376`) | Extremal decomposition inequality for harmonic radii of non-overlapping domains in $\mathbb{R}^n$ ($n \ge 3$) | `harmonicRadius_ineq_of_isWeakRobinPair`, `harmonicRadius_ineq_of_exhaustion` |
| Section 2, Corollary 2.6 (`main.tex:407–428`) | Monotonicity of reduced moduli under domain extension across Dirichlet and Neumann boundaries | `reducedModulus_mono_extend_across_dirichlet`, `reducedModulus_mono_extend_across_dirichlet_of_dense`, `reducedModulus_mono_extend_across_neumann` |
| Section 2, Corollary 2.7, Eq. (8) (`main.tex:448–458`) | Two-subdomain reduced-modulus and Robin-radius inequality in the unit ball $B(0, 1)$ | `reducedModulus_two_subdomains_unitBall`, `harmonicRadius_two_subdomains_unitBall` |
| Section 2 (`main.tex:466–480`) | Explicit 3D unit-ball Neumann function and explicit two-subdomain inequality in $\mathbb{R}^3$ | `unitBallNeumann3D`, `unitBallNeumann3D_eq_paper`, `reducedModulus_unitBall_empty_two`, `corollary3_explicit_three`, `corollary3_explicit_three_ne_zero` |
| Concrete witnesses | Non-vacuity and exact equality for 3D half-balls in $B(0, 1)$ | `halfBall3D_unitBall_hypotheses`, `corollary3_equality_halfBall_witness`, `corollary3_equality_positive_regularConst_witness` |

## Formalization Notes

Two mathematical subtleties in `arXiv:1511.01662v1` required explicit counterexamples and sharp hypothesis refinements so that all composition principles and all three corollaries hold in full generality:

1. **Regular-constant sign and existence of a positive Robin radius (Eq. (3), `main.tex:103–105`, `arXiv:1511.01662v1`)**:
   - *Source statement*: Section 1 (`main.tex:95–106`) writes the expansion of the Robin function $g_\Gamma(z, z_0, D)$ near $z_0 \in D$ in the form
     $$g_\Gamma(z, z_0, D) = \lambda_n \left(|z - z_0|^{2-n} - r(D, z_0, \Gamma)^{2-n} + o(1)\right), \quad z \to z_0,$$
     with a positive Robin radius $r(D, z_0, \Gamma) > 0$, which requires the regular constant $c = g_\Gamma(z_0, z_0, D)$ to satisfy $c < 0$.
   - *Counterexample*: While $c < 0$ holds automatically for pure Dirichlet data $\Gamma = \partial D$ (`Papers.arxiv_1511_01662.IsRobinFunction.neg_of_frontier`), in dimension $n \ge 3$ a mixed boundary configuration $\Gamma \subsetneq \partial D$ with $\Gamma \ne \emptyset$ can have $c \ge 0$. For the 3D upper half-ball $D = B^3_+ = \{x \in B(0, 1) : x_3 > 0\}$ with equatorial Dirichlet disk $\Gamma = \{x \in \overline{B(0, 1)} : x_3 = 0\}$ and Neumann upper hemisphere, reflection across $\{x_3 = 0\}$ gives at $z_0 = (0, 0, t)$ ($0 < t < 1$) the regular constant
     $$c_{\mathrm{mix}}(0, 0, t) = \frac{1}{4\pi}\left(\frac{1}{1 - t^2} - \frac{1}{1 + t^2} - \frac{1}{2t} + \log\frac{1 + t^2}{1 - t^2}\right)$$
     (`Papers.arxiv_1511_01662.halfBallMixedRobin_regularConst_single`). At $z_0 = (0, 0, 4/5) \in B^3_+$, we have $c_{\mathrm{mix}}(0, 0, 4/5) > 0$ (`Papers.arxiv_1511_01662.robinRegularConst_upperHalfBall3D_equator_pos`), so $(B^3_+, \Gamma)$ does not admit a positive Robin radius at every interior point (`Papers.arxiv_1511_01662.not_isAdmissiblePair_upperHalfBall3D_equator`), whereas at $z_0 = (0, 0, 1/5)$ and $(0, 0, 49/100)$ one has $c_{\mathrm{mix}} < 0$ and a positive Robin radius exists (`Papers.arxiv_1511_01662.exists_hasRobinRadius_upperHalfBall3D_equator_one_fifth`, `Papers.arxiv_1511_01662.exists_hasRobinRadius_upperHalfBall3D_equator_49_100`).
   - *Sharp refinement*: We separate `IsWeakRobinPair D Γ` (existence of $g_\Gamma(\cdot, z_0, D)$ with arbitrary regular constant $c \in \mathbb{R}$) from `IsAdmissiblePair D Γ` (where $c = -\lambda_n r^{2-n}$ for some $r > 0$). Defining the diagonal value $g_\Gamma(z_0, z_0, D) = c$ directly makes `expansionConst`, `reducedModulus`, Lemmas 2.1–2.2, Theorems 2.3–2.4, and Corollaries 2.5–2.7 hold unconditionally for every `IsWeakRobinPair`, while recovering the exact $r^{2-n}$ formulas whenever `HasRobinRadius` or `IsAdmissiblePair` holds.

2. **Boundary-matching condition on slit domains (Theorem 2.3, `main.tex:272–273`, and Corollary 2.6, `main.tex:408`, `arXiv:1511.01662v1`)**:
   - *Source statement*: Condition 1) of Theorem 2.3 (`main.tex:272`) assumes $(D \cap \partial D_i) \subseteq \Gamma_i$ for $i = 1, \dots, p$, and the proof (`main.tex:294–296`) extends $u_i$ by $0$ outside $\bigcup_i D_i$, claiming continuity on $\overline{D} \setminus \{z_1, \dots, z_m\}$.
   - *Counterexample*: When $D$ is a slit domain and $D_i \subset D$ abuts the slit from one side, points on the slit lie in $\partial D_i \cap \overline{D \setminus D_i}$ without belonging to $D \cap \partial D_i$, allowing $u_i$ to be nonzero (Neumann) along the slit where the zero-extension jumps across the slit. In $\mathbb{R}^3$, taking the disk-slit ball $D = B(0, 1) \setminus \{x_3 = 0, |x| \le 9/10\}$ with $\Gamma = \partial D$, upper half-ball $D_1 = B^3_+$ with annular Dirichlet boundary $\Gamma_1 = \partial B^3_+ \cap \{|x| \ge 9/10\}$, and lower half-ball $D_2 = B^3_-$ with $\Gamma_2 = \partial B^3_-$, all literal hypotheses of Theorem 2.3 hold, yet at $y_0 = (0, 0, 1/4) \in D_1$ and $z_2 = (0, 0, -1/2) \in D_2$ with weights $\delta = (1, 1/20)$ we obtain
     $$M(D, \Gamma, \{y_0, z_2\}, \{1, 1/20\}) < M(D_1, \Gamma_1, \{y_0\}, \{1\}) + M(D_2, \Gamma_2, \{z_2\}, \{1/20\})$$
     (`Papers.arxiv_1511_01662.theorem23_counterexample`, `Papers.arxiv_1511_01662.theorem23_counterexample_ineq`). The same closure-matching condition applies to the $p = 1$ domain-extension statement in Corollary 2.6 (`main.tex:408`).
   - *Sharp refinement*: Replacing condition 1) by $\partial D_i \cap \overline{D \setminus D_i} \subseteq \Gamma_i$ (and condition 2) by $\Gamma \cap \partial D_i \subseteq \Gamma_i$) eliminates jumps across slits and yields the full composition inequality with energy remainder (`Papers.arxiv_1511_01662.reducedModulus_subdomains_le`) as well as Corollary 2.6 (`Papers.arxiv_1511_01662.reducedModulus_mono_extend_across_dirichlet`). When $D = B(c, \rho)$ is an open ball (as in Corollary 2.7, `main.tex:448–458`), `Papers.arxiv_1511_01662.frontier_inter_closure_sdiff_subset_of_ball` proves that $(\partial D_i) \cap B(c, \rho) \subseteq \Gamma_i$ already implies $\partial D_i \cap \overline{B(c, \rho) \setminus D_i} \subseteq \Gamma_i$, so Corollary 2.7 requires no extra topological hypothesis.

3. **Typographical and pole-normalization notes (`arXiv:1511.01662v1`)**:
   - In `main.tex:256`, `main.tex:300`, and `main.tex:331`, the upper summation/union indices $\sum_{k=1}^n \delta_k^2$, $\sum_{k=1}^p$, and $\bigcup_{i=1}^m Z_i$ are typographical slips for $m$, $m$, and $p$ respectively; in `main.tex:266`, $M_i = M(B_i, \Gamma_i, Z_i, \Delta_i)$ is a typographical slip for $D_i$.
   - Writing the 3D unit-ball Neumann function in the form of `main.tex:468` (and the resulting explicit 3D inequality in `main.tex:475–476`) divides by $|y|$ (respectively $|a_2|$), requiring $a_2 \ne 0$. Both the desingularized algebraic form valid for all $a_1 \ne a_2 \in B(0, 1)$ (`Papers.arxiv_1511_01662.corollary3_explicit_three`) and the literal $|a_2|$-divided form for $a_2 \ne 0$ (`Papers.arxiv_1511_01662.corollary3_explicit_three_ne_zero`) are formalized.

## File Structure

- `Papers/arxiv_1511_01662/Defs.lean`: Dimensional constants, bounded domains, weak Sobolev Robin functions, regular constants, Robin/harmonic radii, multipole potentials, reduced moduli, and admissible function classes.
- `Papers/arxiv_1511_01662/RemovableSingularity.lean`: Fundamental solution harmonicity, removable singularities for bounded harmonic functions in $n \ge 3$, and the weak maximum principle.
- `Papers/arxiv_1511_01662/Uniqueness.lean`: Uniqueness of Robin functions (up to an additive constant when $\Gamma = \emptyset$), uniqueness of multipole potentials and reduced moduli, and strict negativity $c < 0$ for full Dirichlet data $\Gamma = \partial D$.
- `Papers/arxiv_1511_01662/BoundaryFlux.lean`: Spherical flux asymptotics around multipole singularities and Green's identity pairing $\nabla u$ with $W^{1,2}$ test functions.
- `Papers/arxiv_1511_01662/Asymptotics.lean`: Punctured Dirichlet energy asymptotics (Lemmas 2.1 and 2.2), limit characterization of $M(D, \Gamma, Z, \Delta)$, and monotone convergence of punctured Dirichlet integrals.
- `Papers/arxiv_1511_01662/WienerRobin.lean`: Existence of Dirichlet Robin functions via the Wiener boundary regularity criterion, non-negativity, and comparison/monotonicity principles.
- `Papers/arxiv_1511_01662/BallRobin.lean`: Explicit $n$-dimensional ball Dirichlet Green function ($n \ge 3$), its $\rho \to \infty$ Newtonian limit, and the explicit 3D unit-ball Neumann function.
- `Papers/arxiv_1511_01662/HalfBall3D.lean`: Exact mixed Dirichlet–Neumann Robin function on the 3D half-balls with equatorial disk Dirichlet data and positive regular-constant witnesses.
- `Papers/arxiv_1511_01662/SlitDomain3D.lean`: 3D disk-slit and annulus-slit domains, reflection symmetry, and the complete slit-domain counterexample to literal Theorem 2.3 (`theorem23_counterexample`).
- `Papers/arxiv_1511_01662/CompositionPrinciples.lean`: Piecewise $W^{1,2}$ gluing across matching Dirichlet boundaries and proofs of sharp Theorem 2.3 and Theorem 2.4.
- `Papers/arxiv_1511_01662/Corollaries.lean`: Proofs of Corollaries 2.5, 2.6, and 2.7, the explicit 3D unit-ball inequality, and concrete 3D half-ball non-vacuity and equality witnesses.
- `formalization.yaml`: Machine-readable formalization provenance and license metadata (`v0.4`).
