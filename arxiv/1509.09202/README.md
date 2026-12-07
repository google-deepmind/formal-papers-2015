# Periodic Measures Are Dense in Invariant Measures for Residually Finite Amenable Group Actions with Specification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiankun Ren, *"Periodic measures are dense in invariant measures for residually finite amenable group actions with specification"* (`arXiv:1509.09202v2`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Xiankun Ren, *"Periodic measures are dense in invariant measures for residually finite amenable group actions with specification"*, `arXiv:1509.09202v2` (2015-09-30), together with compiling counterexamples on the infinite countable discrete residually finite amenable group `Multiplicative ℤ` and the amended statements proved in Lean 4.

---

### 1. Corollary 4.3 (`main.tex`, Section 4, lines 636–640, `arXiv:1509.09202v2`): $l^{\infty}(\Gamma, \mathbb{R})$ printed for $l^{1}(\Gamma, \mathbb{R})$

- **Source location**: `main.tex`, lines 634–640 (`arXiv:1509.09202v2`).
- **Note**: Line 634 introduces Corollary 4.3 with *"Combined by Theorem 1.1 and Theorem 1.2, we can easily get the following corollary,"* and lines 637–639 state: *"Let $\Gamma$ be a countable discrete residually finite amenable group and $f \in \mathbb{Z}\Gamma$ invertible in $l^{\infty}(\Gamma, \mathbb{R})$. Then for the system $(X_f, \alpha_f)$, $\mathcal{M}_P(X_f)$ is dense in $\mathcal{M}(X_f, \alpha_f)$."* Theorem 1.2 (lines 98–100) requires $f \in \mathbb{Z}\Gamma$ to be invertible in $l^{1}(\Gamma, \mathbb{R})$, so $l^{\infty}(\Gamma, \mathbb{R})$ in line 638 is a typographical slip for $l^{1}(\Gamma, \mathbb{R})$.
- **Lean counterexamples** (`Papers/arxiv_1509_09202/AlgebraicCorollary.lean`):
  1. `Papers.arxiv_1509_09202.not_isUnit_intGroupRingToLpInfty`: under the standard pointwise Banach-algebra multiplication on `lp (fun _ : Γ ↦ ℝ) ∞`, no finitely supported element `f : MonoidAlgebra ℤ Γ` is a unit when `Γ` is infinite.
  2. `Papers.arxiv_1509_09202.not_dense_periodic_of_lpInfty_conv_inverse_int`: on $\Gamma = \mathrm{Multiplicative}\ \mathbb{Z}$ (infinite, countable, discrete, residually finite, and amenable, satisfying every standing and local assumption of `arXiv:1509.09202v2`), the element $f = 1 - s \in \mathbb{Z}[\Gamma]$ admits bounded two-sided convolution inverses $g, h \in \ell^\infty(\Gamma, \mathbb{R})$ with $f * g = \delta_1 = g * f$ and $r_f h = \delta_1$, yet `AlgebraicSubshift f` consists of constant maps fixed by $\Gamma$, so `periodicInvariantProbMeasures Γ (AlgebraicSubshift f)` is not weak-$^*$ dense, `ergodicInvariantProbMeasures Γ (AlgebraicSubshift f)` is not residual, and `(X_f, \alpha_f)` does not satisfy `HasGroupSpecification`.
- **Amended Lean statements**: `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_algebraicSubshift` and `Papers.arxiv_1509_09202.dense_periodicInvariantProbMeasures_algebraicPontryaginDual` (`Papers/arxiv_1509_09202/AlgebraicCorollary.lean`), assuming `IsUnit (intGroupRingToLpOne f)`.

---

### 2. Section 2.1 (`main.tex`, lines 122–133, `arXiv:1509.09202v2`): core disjointness in $\varepsilon$-disjointness and $A_i C_i \cap A_j C_j = \emptyset$ in $\varepsilon$-quasi-tiling

- **Source location**: `main.tex`, lines 122–133 (`arXiv:1509.09202v2`).
- **Note**:
  1. Lines 122–125 define finite subsets $A_1, \dots, A_k$ to be $\varepsilon$-disjoint if there exist $B_i \subset A_i$ with $|B_i|/|A_i| > 1 - \varepsilon$, omitting the Ornstein–Weiss pairwise-disjointness condition $B_i \cap B_j = \emptyset$ for $i \ne j$ (Ornstein and Weiss, *J. Anal. Math.* 48 (1987), 1–141; used directly on line 279).
  2. Line 131 prints condition (2) of $\varepsilon$-quasi-tiling as $A_i C_i \cap A_j C_j \neq \emptyset$ ($1 \le i \ne j \le k$) rather than pairwise disjointness $A_i C_i \cap A_j C_j = \emptyset$ across distinct tiling scales (Ward and Zhang, *Monatsh. Math.* 114 (1992), 317–329; Huang, Ye, and Zhang, *J. Funct. Anal.* 261 (2011), 1028–1082; used in Section 3 lines 279–297 to obtain pairwise disjoint cores across all scales). In addition, line 127 omits cardinality bars around the numerator $A \cap (\bigcup_{i=1}^k A_i)$ in the definition of $\alpha$-covering.
- **Lean counterexample** (`Papers/arxiv_1509_09202/Preliminaries.lean`): `Papers.arxiv_1509_09202.not_pairwise_disjoint_cores_of_literal_nondisjoint_quasiTile` shows on $G = \mathrm{Multiplicative}\ \mathbb{Z}$ with $A_1 = A_2 = A = \{1, s\}$, $C_1 = C_2 = \{1\}$, and $\varepsilon = 1/8$ that all literally printed conditions of lines 122–133 hold while no pairwise disjoint subsets $T_0 \subseteq A_1 C_1$ and $T_1 \subseteq A_2 C_2$ can satisfy $|T_i| > (1 - \varepsilon)|A_i|$.
- **Amended Lean definitions and propositions**: `Papers.arxiv_1509_09202.IsEpsDisjoint`, `Papers.arxiv_1509_09202.AlphaCovers`, and `Papers.arxiv_1509_09202.EpsQuasiTiles` (`Papers/arxiv_1509_09202/Defs.lean`), together with Propositions 2.1 and 2.2 (`exists_epsQuasiTiles_of_monotone_isLeftFolnerSeq` and `exists_epsQuasiTiles_of_isLeftFolnerSeq` in `Papers/arxiv_1509_09202/Preliminaries.lean`).

---

### 3. Lemma 2.3 (`main.tex`, Section 2.1, lines 169–174, `arXiv:1509.09202v2`): finite-measure and probability-measure hypotheses in the $L^1$ Mean Ergodic Theorem

- **Source location**: `main.tex`, lines 169–174 (`arXiv:1509.09202v2`).
- **Note**: Lemma 2.3 states for a measure-preserving action of an amenable group $G$ on *"a measure space $(X, \mathcal{B}, \mu)$"* and $f \in L^1(\mu)$ that $\frac{1}{|F_n|}\sum_{g \in F_n} f(gx)$ converges in $L^1(\mu)$ to a $G$-invariant $\overline{f} \in L^1(\mu)$ with $\int f\,d\mu = \int \overline{f}\,d\mu$, and that when the action is ergodic the averages converge in $L^1(\mu)$ to the constant $\int f\,d\mu$ (citing Lindenstrauss, *Electron. Res. Announc. Amer. Math. Soc.* 5 (1999), Theorem 1.1, which is stated for probability spaces). On infinite measure spaces, $L^1$ Følner averages of an integrable function need not converge in $L^1(\mu)$ to any invariant $\overline{f} \in L^1(\mu)$ (for $f = \mathbf{1}_{\{0\}}$ on $(\mathbb{Z}, \text{counting measure})$, the only invariant $L^1$ function is $0$ while every Følner average has $L^1$-norm $1$); on finite measure spaces with $\mu(X) \ne 1$, ergodic averages of constant functions converge to $\frac{1}{\mu(X)}\int f\,d\mu$ rather than $\int f\,d\mu$. (In Section 3 of the paper, Lemma 2.3 is applied only to $\nu \in \mathcal{M}(X, G)$, which is a probability measure.)
- **Lean counterexamples** (`Papers/arxiv_1509_09202/Preliminaries.lean`):
  1. `Papers.arxiv_1509_09202.not_exists_invariant_L1_limit_int_count`: for $\mathrm{Multiplicative}\ \mathbb{Z}$ acting by translation on $(\mathbb{Z}, \text{counting measure})$ with $f = \mathbf{1}_{\{0\}} \in L^1(\mu)$, the Følner averages along $\{0, \dots, n\}$ have constant $L^1$-norm $1$ and do not converge in $L^1(\mu)$ to any $G$-invariant $\overline{f} \in L^1(\mu)$.
  2. `Papers.arxiv_1509_09202.not_tendsto_L1_integral_zmod_two_count`: for the ergodic translation action of $\mathrm{Multiplicative}\ \mathbb{Z}$ on $(\mathbb{Z}/2\mathbb{Z}, \text{counting measure})$ ($\mu(X) = 2$) with $f \equiv 1 \in L^1(\mu)$, the Følner averages equal $1$ and do not converge in $L^1(\mu)$ to the constant $\int f\,d\mu = 2$.
- **Amended Lean statements**: `Papers.arxiv_1509_09202.mean_ergodic_L1_of_isFiniteMeasure` (assuming `[IsFiniteMeasure μ]`) and `Papers.arxiv_1509_09202.mean_ergodic_L1_of_ergodicSMul` (assuming `[IsProbabilityMeasure μ]`) in `Papers/arxiv_1509_09202/Preliminaries.lean`.

## Source & Attribution

- **Title**: *Periodic measures are dense in invariant measures for residually finite amenable group actions with specification*
- **Author**: Xiankun Ren
- **Copyright**: Copyright © 2015 Xiankun Ren (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1509.09202 (`arXiv:1509.09202v2`, posted 2015-09-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1509_09202/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:1509.09202v2`, translating and formalizing the paper's definitions, theorems, and proofs in Lean 4 (including normalized hypotheses and counterexamples for minor statement discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or licensor is implied.

## Scope & Axioms

Every definition, lemma, proposition, theorem, and corollary of `arXiv:1509.09202v2` is formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture assumptions.

In accordance with the paper's standing convention on line 84 (*"Throughout this paper, $G$ will be a infinite discrete countable residually finite amenable group acting on a compact metric space $X$ with metric $\rho$"*), the infiniteness assumption `[Infinite G]` is made explicit in Theorem 1.1 and Corollary 4.3; its necessity is verified by `not_dense_periodic_and_not_residual_ergodic_punit_unitInterval` (`DensityTheorem.lean`), showing that the trivial group acting on $[0, 1]$ satisfies `HasGroupSpecification` while periodic measures fail to be dense and ergodic measures fail to be residual. Minor statement discrepancies in Section 2.1 and Corollary 4.3 are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure & Section Mapping

All declarations reside in `namespace Papers.arxiv_1509_09202`:

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1509_09202/Defs.lean` | §1, §2.1–2.3, §4 | Invariant, ergodic, and periodic-orbit probability measures (`invariantProbMeasures`, `InvariantProbMeasure`, `ergodicInvariantProbMeasures`, `periodicOrbitProbMeasure`, `periodicInvariantProbMeasures`), left Følner sequences (`IsLeftFolnerSeq`), Ornstein–Weiss $\varepsilon$-quasi-tiling (`IsEpsDisjoint`, `AlphaCovers`, `EpsQuasiTiles`), normal subgroup chains (`TendstoTrivialNormalSeq`), right-coset fundamental domains (`IsRightCosetFundamentalDomain`), specification (`HasGroupSpecification`), expansiveness (`IsExpansiveAction`), and algebraic action carriers (`intGroupRingToLpOne`, `AlgebraicSubshift`, `DiscreteLeftQuotient`, `AlgebraicPontryaginDual`). |
| `Papers/arxiv_1509_09202/Preliminaries.lean` | §2.1, §2.2 | Følner-sequence characterization of countable discrete amenability (`amenable_iff_exists_isLeftFolnerSeq`), Propositions 2.1 and 2.2 on Ornstein–Weiss $\varepsilon$-quasi-tiling (`exists_epsQuasiTiles_of_monotone_isLeftFolnerSeq`, `exists_epsQuasiTiles_of_isLeftFolnerSeq`), Lemma 2.3 on the $L^1(\mu)$ Mean Ergodic Theorem (`mean_ergodic_L1_of_isFiniteMeasure`, `mean_ergodic_L1_of_ergodicSMul`), and Proposition 2.4 on left Følner sequences of right-coset fundamental domains (`exists_folnerSeq_isRightCosetFundamentalDomain`). |
| `Papers/arxiv_1509_09202/DensityTheorem.lean` | §1 (Thm. 1.1), §3 | Fundamental-domain tile separation (`disjoint_specification_tiles_of_fundamentalDomain`), Choquet's $G_\delta$ theorem for extreme points of metrizable compact convex sets (`isGδ_extremePoints_of_isCompact_convex`, `isGδ_ergodicInvariantProbMeasures`), Theorem 1.1 on weak-$^*$ density of periodic measures and Baire residuality of ergodic measures (`dense_periodicInvariantProbMeasures`, `closure_periodicProbMeasures_eq_invariantProbMeasures`, `ergodicInvariantProbMeasures_mem_residual`, `dense_periodic_and_residual_ergodic`), and finite-group specification sharpness (`hasGroupSpecification_iff_of_finite`, `not_dense_periodic_and_not_residual_ergodic_punit_unitInterval`). |
| `Papers/arxiv_1509_09202/AlgebraicActions.lean` | §1 (Thm. 1.2), §4 | Equivariant topological group isomorphism between $X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$ and `AlgebraicSubshift f` (`algebraicPontryaginDualHomeomorph`), right $\ell^1$-convolution on $\ell^\infty(\Gamma, \mathbb{R})$ (`rightConvLpInfty`), Lemma 4.1 on bounded-integer homomorphic coding (`exists_boundedIntSeq_homomorphicCoding_eq`, `homomorphicCoding_surjective`), Lemma 4.2 on cofinite orbit decay (`tendsto_dist_smul_cofinite_of_expansive`), metrizability and expansiveness of $X_f$, homoclinic approximation (`exists_homoclinic_approx_algebraicSubshift`), and Theorem 1.2 (`hasGroupSpecification_algebraicSubshift`, `hasGroupSpecification_algebraicPontryaginDual`). |
| `Papers/arxiv_1509_09202/AlgebraicCorollary.lean` | §4 (Cor. 4.3) | Corollary 4.3 on weak-$^*$ density of periodic measures and residuality of ergodic measures for principal algebraic actions with $f \in \mathbb{Z}\Gamma$ invertible in $\ell^1(\Gamma, \mathbb{R})$ (`dense_periodicInvariantProbMeasures_algebraicSubshift`, `dense_periodicInvariantProbMeasures_algebraicPontryaginDual`, `dense_periodic_and_residual_ergodic_algebraicSubshift`), counterexamples to the literal $\ell^\infty(\Gamma, \mathbb{R})$ wording (`not_isUnit_intGroupRingToLpInfty`, `not_dense_periodic_of_lpInfty_conv_inverse_int`), and joint non-vacuity on the hyperbolic $3$-adic solenoid (`solenoid_joint_nonvacuity_witness`). |
