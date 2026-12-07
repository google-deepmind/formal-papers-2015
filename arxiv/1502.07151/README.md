# Quantum Motion of a Point Particle in the Presence of the Aharonov–Bohm Potential in Curved Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, and R. G. G. Amorin, *Quantum motion of a point particle in the presence of the Aharonov–Bohm potential in curved space*, `arXiv:1502.07151v2` (*Annals of Physics* **362** (2015), 739–751, DOI `10.1016/j.aop.2015.09.011`).

All declarations are packaged inside `namespace Papers.arxiv_1502_07151` and verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in curved space*
- **Author(s)**: Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G. Amorin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1502.07151 (`arXiv:1502.07151v2`, submitted `2015-02-25`, arXiv record metadata updated `2015-10-23` with journal reference; staged LaTeX file `cone-rev2.tex`); DOI: https://doi.org/10.1016/j.aop.2015.09.011; Annals of Physics 362, 739 (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Axiom footprint**: Every theorem in `Papers.arxiv_1502_07151` and its supporting `PaperLib` modules is proved using only the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- **Staged manuscript revision**: Formalized against the staged `arXiv:1502.07151v2` LaTeX source `cone-rev2.tex` (the post-referee *Annals of Physics* `elsarticle` source archived under `latest_version: "v1"` with initial submission `2015-02-25` and arXiv metadata update `2015-10-23` adding the *Annals of Physics* **362**, 739 (2015) reference and DOI without incrementing the arXiv version number).
- **Mathematical scope**: The formalization covers all mathematical definitions, differential operators, coordinate and Riemannian metric constructions, separation of variables, gauge identities, self-adjoint extensions, asymptotic logarithmic-derivative matching, bound-state spectra, wave functions, and Tables 1–2 across Sections 2–5 (Eqs. (1)–(69); Sections 1 and 6 are prose introduction and conclusions, and the paper contains no figures).
- **Source discrepancies**: Sign, factor, branch-cut, limit, formula, and table discrepancies in `cone-rev2.tex` are documented in [Formalization Notes](#formalization-notes), together with proved counterexample theorems and sharp repaired theorems under which the full downstream derivations hold.

## Module Map

- [GeometryAndMotion.lean](Papers/arxiv_1502_07151/GeometryAndMotion.lean): Sections 2–3 thin-layer metric, Coulomb gauge operator, da Costa surface Hamiltonian, genuine Riemannian warped-product cone metric `coneMetric` (`TauCeti.Geometry.Manifold.Riemannian.WarpedProd`) with vanishing off-tip scalar curvature, geometric/Aharonov–Bohm potentials, effective angular momentum `effectiveAngMomSq`, and stationary separated Schrödinger operators.
- [SeparationAndGauge.lean](Papers/arxiv_1502_07151/SeparationAndGauge.lean): Thin-layer normal/surface separation, curvature-coupled velocity commutator `[v̂^i, v̂^j]`, Cartesian/polar Aharonov–Bohm circulation and pullback identities, radial-azimuthal separation of `stationaryConeSchrodingerOp`, and Formalization Notes 2a–2b.
- [CircularPath.lean](Papers/arxiv_1502_07151/CircularPath.lean): Section 4 circular-path reduction (`r = R`, Eqs. (29)–(33)), full periodic eigenspace classification (1-dimensional when `φ ∉ ℤ/2`, 2-dimensional when `φ ∈ ℤ/2`), curvature shift vs. the flat Aharonov–Bohm ring, and degeneracy lifting.
- [AntiConeDynamics.lean](Papers/arxiv_1502_07151/AntiConeDynamics.lean): Section 5 & 5.1 self-adjointness analysis of `radialBesselPreOp`, essential self-adjointness vs. self-adjointness (Note 5a), deficiency subspaces for `α > 1` (`0 < |λ| < 1`), exhaustive von Neumann `U(1)` parametrization `antiConeSelfAdjointExt`, small-`r` asymptotics of `Complex.besselK`, bound-state energy `antiConeBoundEnergy`, and Formalization Notes 5.1a–5.1c.
- [ConeDynamics.lean](Papers/arxiv_1502_07151/ConeDynamics.lean): Section 5.2 self-adjoint extension parametrization `coneSelfAdjointExt` for `0 < α < 1` and `λ² < 0`, `L²` membership and ODE solution for `coneBoundState` via imaginary-order Macdonald functions `Real.besselKImag`, small-`r` asymptotic matching, the infinite bound-state tower `coneBoundEnergy`, and Formalization Notes 5.2a–5.2e.
- [MainResults.lean](Papers/arxiv_1502_07151/MainResults.lean): Zero-energy ODE verification, complete limit of `r Θ_ϱ'(r) / Θ_ϱ(r)` as `r → 0⁺`, Table 1 classification, Table 2 Row 1 counterexample, full Weyl trichotomy (`1 ≤ λ²`, `0 ≤ λ² < 1`, `λ² < 0`), `C²` regularity of bound states, end-to-end 3D thin-layer pipelines, and joint non-vacuity witnesses.

### Reusable `PaperLib` Modules Used

- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/ComplexOrderHankel.lean`: Complex-order Poisson integral representation (`Re ν > -1/2`) and right-half-plane Hankel ray asymptotic (`Re w > 0`) for `Complex.besselI`.
- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/ImaginaryOrderAsymptotics.lean`: Nonvanishing, modulus, and polar factorization of `Complex.Gamma (1 ± i τ)`, Coulomb-type phase shift `Real.besselKImagPhase`, small-argument oscillatory sine asymptotics, and radial derivative error bounds for `Real.besselKImag`.
- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/ImaginaryOrderBasis.lean`: Holomorphic differential equation, Wronskian `-1/z`, `C²` linear-combination basis, weighted `L²((0, ∞), r dr)` threshold for `c I_{i τ} + d K_{i τ}`, and ray nonvanishing for `Complex.besselKComplex (i τ)`.
- `PaperLib/Analysis/UnboundedOperator/RadialBessel.lean`: Weighted `L²((0, ∞), r dr)` measure, Liouville unitary conjugation to `-(d²/dr²) + (σ - 1/4)/r²`, density of test functions, symmetry, and nonnegativity for `σ ≥ 0`.
- `PaperLib/Analysis/UnboundedOperator/RadialBesselDeficiency.lean`: Abstract `(1, 1)` von Neumann self-adjoint extension parametrization, exact deficiency indices `(0, 0)` for `σ ≥ 1` and `(1, 1)` for `σ < 1` (`0 ≤ σ < 1` and `σ < 0`), essential self-adjointness criterion `σ ≥ 1`, and explicit one-parameter extension families.
- `PaperLib/Analysis/UnboundedOperator/RadialBesselRegularity.lean`: `C²` interior regularity (`ContDiffOn ℝ 2` via du Bois–Reymond) for weak deficiency eigenvectors of `radialBesselPreOp`.

## Key Formalized Results

- `Papers.arxiv_1502_07151.thinLayerHamOp_separable_of_A3_eq_zero`: Exact separation of the 3D thin-layer Hamiltonian when `A³ = 0`.
- `Papers.arxiv_1502_07151.velOp_commutator` and `covariantDerivVecAntisym_eq_fieldStrengthUpper`: Exact noncommutativity formula for covariant velocity operators on curved 2D surfaces.
- `Papers.arxiv_1502_07151.paper_end_to_end_circular_path`: Full Section 4 circular-path periodicity, ODE eigenvalue characterization, and curvature potential shift.
- `Papers.arxiv_1502_07151.antiCone_selfAdjointExt_exhaustive` & `cone_selfAdjointExt_exhaustive`: Exhaustive von Neumann classification of self-adjoint extensions on `(0, ∞)` in both anti-cone and cone regimes.
- `Papers.arxiv_1502_07151.table1_angMomSq_classification` & `weyl_trichotomy_radialBessel`: Complete Table 1 sign classification and Weyl limit-point/limit-circle trichotomy across `σ ≥ 1`, `0 ≤ σ < 1`, and `σ < 0`.
- `Papers.arxiv_1502_07151.paper_end_to_end_antiCone_bound_state`: End-to-end 3D-to-spectral theorem for the anti-cone bound state (`α > 1`, `0 < |λ| < (α - 1)/α`).
- `Papers.arxiv_1502_07151.paper_end_to_end_cone_tower`: End-to-end 3D-to-spectral theorem for the infinite discrete cone bound-state tower (`0 < α < 1`, `(m + φ)² < (1 - α²)/4`).
- `Papers.arxiv_1502_07151.paper_hypotheses_nonvacuous`: Simultaneous concrete parameter witnesses covering all four physical regimes.

## Formalization Notes

### Statement Discrepancies and Clarifications (`arXiv:1502.07151v2`)

This section records mathematical, sign, factor, and branch-cut discrepancies identified while formalizing Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, and R. G. G. Amorin, *Quantum motion of a point particle in the presence of the Aharonov–Bohm potential in curved space*, `arXiv:1502.07151v2` (`cone-rev2.tex`; equation numbers below match the compiled LaTeX counters of `cone-rev2.tex`).

Every discrepancy below is witnessed in `namespace Papers.arxiv_1502_07151` by a proved theorem under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), together with a sharp repair used in the downstream formalization.

---

### Section 2: Equations of Motion and Velocity Commutator

#### 2a. Scalar Potential Normalization Factor (Eqs. (5) and (8))
- **Source location**: Eq. (5) (`cone-rev2.tex:242–251`) and Eq. (8) (`cone-rev2.tex:269–275`), `arXiv:1502.07151v2`.
- **Discrepancy**: In both printed equations, `V_s(\mathbf{r}) + Q V(\mathbf{r})` is placed inside the overall `1 / (2M)` bracket, introducing an extra `(2M)⁻¹` factor relative to Eq. (2) (`cone-rev2.tex:202`) and Eq. (22) (`cone-rev2.tex:404–411`).
- **Lean witness**: `Papers.arxiv_1502_07151.surfaceHamOpPrinted_eq_surfaceHamOp_iff` shows equality holds iff `2 * M = 1`, and `Papers.arxiv_1502_07151.erratum_line246_273_potential_factor` gives an explicit counterexample at `M = 1`.
- **Repair**: `surfaceHamOp` (`GeometryAndMotion.lean`) places `V_s + Q V` outside the `(2M)⁻¹` kinetic factor, matching Eq. (22) and giving exact separation in `thinLayerHamOp_separable_of_A3_eq_zero` and `thinLayerHamOp_stationary_eigen`.

#### 2b. Covariant Velocity Commutator (Eq. (9))
- **Source location**: Eq. (9) (`cone-rev2.tex:285–293`), `arXiv:1502.07151v2`.
- **Discrepancy**: Using `M v̂^i = p̂^i - Q A^i` with `p̂^i = -i ∇^i`:
  1. The first line of Eq. (9) (`cone-rev2.tex:287`) omits the purely geometric commutator `[p̂^i, p̂^j] / M²` for the coordinate momentum operator `p̂^i = -i g^{il} ∂_l` (on a curved metric with position-dependent `g^{il}`, `[g^{il} ∂_l, g^{jk} ∂_k]` does not vanish on scalar wave functions even when `A = 0` or `F^{ij} = 0`; whereas for the torsion-free Levi-Civita covariant derivative, `[∇_a, ∇_b] = 0` on scalars so only the double-counting in item 2 breaks the identity when `F^{ij} = 0`).
  2. The remaining lines of Eq. (9) (`cone-rev2.tex:288–292`) expand `∇^i A^j - ∇^j A^i` into `g^{il} ∂_l A^j - g^{jl} ∂_l A^i` plus Christoffel terms, and then replace `g^{il} ∂_l A^j - g^{jl} ∂_l A^i` by the already covariant `F^{ij} = ∇^i A^j - ∇^j A^i`, double-counting the Christoffel symbols in `velCommutatorPrinted`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line286_292_commutator` (`SeparationAndGauge.lean`) proves on `coneCoordMetric α` (`α > 0`, `x 0 > 0`) that: (1) for `ψ(r, θ) = exp(i θ)` and `A = 0`, the true commutator `[v̂⁰, v̂¹] ψ` is nonzero while `F^{01} = 0` and `velCommutatorPrinted = 0`; (2) for `A = abCovariantPotential φ Q` (`φ ≠ 0`), `F^{01} = 0` and `covariantDerivVecAntisym = 0`, whereas `velCommutatorPrinted ≠ 0`.
- **Repair**: `velOp_commutator` and `covariantDerivVecAntisym_eq_fieldStrengthUpper` (`SeparationAndGauge.lean`) establish the exact commutator decomposition.

---

### Section 3: Conical Surface Geometry and Effective Coupling

#### 3a. Sign of `V_s` on the Anti-Cone (Eqs. (14), (18)–(19) vs. Eqs. (22), (27), (32), Table 1, and Section 5.1)
- **Source location**: Eqs. (14), (18), and (19) (`cone-rev2.tex:355–388`) vs. Eqs. (22), (27), (32), Table 1, and Section 5.1 (`cone-rev2.tex:404–411, 432–435, 465–476, 521–524, 596–750`), `arXiv:1502.07151v2`.
- **Discrepancy**: For `α > 1`, the real mean curvature `H_{anti-cone} = √(α² - 1) / (2 α r)` (Eq. (18)) gives via Eq. (14) the strictly negative regular geometric potential `V_s = -H_{anti-cone}² / (2M) = -(α² - 1) / (8 M α² r²) = +(1 - α²) / (8 M α² r²) < 0`, which matches Eq. (19) (`cone-rev2.tex:385–387`) verbatim (proved in `Papers.arxiv_1502_07151.antiConeGeomPotentialPrinted_eq_neg_sq_meanCurvature`). However, Eq. (22) (`cone-rev2.tex:408`), Eq. (27) (`cone-rev2.tex:433`), Eq. (32) (`cone-rev2.tex:522`), Table 1 (`cone-rev2.tex:470`), and Section 5.1 instead revert to the cone sign `-(1 - α²) / (8 M α² r²) > 0`, which makes the regular geometric potential positive for `α > 1` and yields `λ² = (4(m + φ)² - (1 - α²)) / (4 α²) > 0` for all `m + φ`.
- **Lean witnesses**: `Papers.arxiv_1502_07151.antiConeGeomPotentialPrinted_eq_neg_sq_meanCurvature`, `Papers.arxiv_1502_07151.erratum_antiCone_sign_discrepancy`, and `Papers.arxiv_1502_07151.erratum_antiCone_angMom_discrepancy` (`GeometryAndMotion.lean`, contrasting `α = 2, φ = 0, m = 0`, where Eq. (19) gives `antiConeAngMomSqPrinted 2 0 0 < 0` while Eq. (27) and Table 1 give `effectiveAngMomSq 2 0 0 > 0`).
- **Formalization convention**: To stay aligned with the working Hamiltonian Eq. (22) and downstream derivations in Sections 3–5.1, the formalization uses `regularGeomPotential` and `effectiveAngMomSq` while explicitly proving Eq. (19)'s identity `-H_{anti-cone}² / (2M)` and witnessing the sign discrepancy.

#### 3b. Anti-Cone δ-Coupling Sign, Cone Inequality, and Table 2 Row 1
- **Source location**: Section 3 prose (`cone-rev2.tex:453`), Table 2 Row 1 (`cone-rev2.tex:482`), and Section 5.2 prose (`cone-rev2.tex:754`), `arXiv:1502.07151v2`.
- **Discrepancy**:
  1. Section 3 prose (`cone-rev2.tex:453`) prints `(1 - α)/α > 0` for `α > 1`, whereas `(1 - α)/α < 0` (attractive δ-potential, as printed in Table 2 Row 2 at `cone-rev2.tex:483`).
  2. Section 5.2 prose (`cone-rev2.tex:754`) states `λ² < 0` on a cone when `(m + φ)² < 1 - α²`, omitting the denominator `4` (which is present at `cone-rev2.tex:445` and in Table 1 at `cone-rev2.tex:471`).
  3. Table 2 Row 1 (`cone-rev2.tex:482`) classifies `0 < α < 1` solely as `Scattering`, even though the paper establishes in Section 3 (`cone-rev2.tex:449–451`) and Section 5.2 that `0 < α < 1` with `(m + φ)² < (1 - α²)/4` supports an infinite discrete spectrum of negative-energy bound states.
- **Lean witnesses**:
  - `Papers.arxiv_1502_07151.erratum_line453_anticone_delta_sign` (`GeometryAndMotion.lean`),
  - `Papers.arxiv_1502_07151.erratum_line754_missing_quarter` (`GeometryAndMotion.lean`, witnessed at `α = 1/2, φ = 1/2, m = 0`),
  - `Papers.arxiv_1502_07151.erratum_table2_cone_bound_states` (`MainResults.lean`).
- **Repair**: `deltaCoupling_neg_iff`, `effectiveAngMomSq_lt_zero_iff`, and `coneBoundEnergy`.

---

### Section 5: Self-Adjoint Extensions, Anti-Cone, and Cone Spectra

#### 5a. Essential Self-Adjointness vs. Self-Adjointness (Section 5)
- **Source location**: Section 5 prose (`cone-rev2.tex:549–550`), `arXiv:1502.07151v2`.
- **Discrepancy**: An operator `O` is stated to be essentially self-adjoint iff `D(O†) = D(O)` and `O† = O`, which defines self-adjointness (`O† = O`) rather than essential self-adjointness (`closure O` is self-adjoint, equivalently `O† = (closure O)` and vanishing deficiency subspaces).
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line549_essentiallySelfAdjoint_vs_selfAdjoint` (`AntiConeDynamics.lean`) proves `radialBesselPreOp 1` is essentially self-adjoint yet not self-adjoint.

#### 5.1a. Deficiency-Mode Square-Root Branch (Eq. (37))
- **Source location**: Eq. (37) and immediately following branch condition (`cone-rev2.tex:604–607`), `arXiv:1502.07151v2`.
- **Discrepancy**: Eq. (37) and the sentence immediately following it (`cone-rev2.tex:607`) state `f_± = K_{|λ|}(√(∓i) r)` with `Im √(±i) > 0`. For `√(-i)`, choosing `Im β > 0` selects `β = -exp(-i π / 4)` with `Re β = -√2 / 2 < 0`, which diverges exponentially as `r → ∞` and fails `L²((0, ∞), r dr)`. Square-integrability requires `Re √(∓i) > 0`, i.e., `exp(∓i π / 4)`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line607_sqrt_im_pos_non_L2` (`AntiConeDynamics.lean`).

#### 5.1b. Missing Radial Factor `r`, Non-Attainment of Eq. (49) at `r → 0⁺`, and Eq. (53) Typos
- **Source location**: Eqs. (47) (`cone-rev2.tex:677–681`), (48) (`cone-rev2.tex:683–691`), (49) (`cone-rev2.tex:694–697`), and (53) (`cone-rev2.tex:725–731`), `arXiv:1502.07151v2`.
- **Discrepancy**:
  1. Eqs. (47) and (49) omit the leading factor `r` in `(1 / Θ_ϱ(r)) dΘ_ϱ(r)/dr` (where `Θ_ϱ(r)` is defined in Eq. (48)). Without `r`, the ratio diverges (`‖Θ_ϱ'(r)/Θ_ϱ(r)‖ → +∞` as `r → 0⁺`). Moreover, even after restoring the factor `r`, `lim_{r → 0⁺} r Θ_ϱ'(r) / Θ_ϱ(r)` evaluates to `±|λ|`, which never equals `(1 - α)/α` on the anti-cone bound-state domain `1 < α, 0 < |λ| < (α - 1)/α` (nor determines `ϱ`). The valid Kay–Studer matching operates at finite small cutoff radius `a > 0` using the two-term small-`r` asymptotic `besselKLeadApprox`, not in the `r → 0⁺` limit of `Θ_ϱ`.
  2. Eq. (53) (`cone-rev2.tex:726–730`) retains unreplaced `|j|` indices in two exponents (`2^{|j|}`, `a^{2|j|}`) and a spurious `α` multiplying the first denominator term (`α a^{2|λ|} Γ(1 - |λ|) (-ME)^{|λ|}`), which makes Eq. (53) inconsistent with Eq. (54) (`cone-rev2.tex:733–737`).
- **Lean witnesses**:
  - `Papers.arxiv_1502_07151.erratum_line680_695_missing_radius_factor` and `antiConeThetaLeadNegCoeff_zero_re_pos` (`MainResults.lean`),
  - `Papers.arxiv_1502_07151.erratum_line695_saepapprox_limit_mismatch` (`MainResults.lean`),
  - `Papers.arxiv_1502_07151.erratum_line726_derfe_typos` (`AntiConeDynamics.lean`, at `M = 1, a = 1, α = 2, φ = 0, m = 0`).
- **Repair**: Exact limit analysis `antiConeTheta_logDeriv_tendsto` (`MainResults.lean`) and finite-cutoff matching `antiConeLeadLogDeriv` / `antiConeLeadLogDeriv_eq_deltaCoupling_iff` (`AntiConeDynamics.lean`).

#### 5.1c. Positivity Condition for the Anti-Cone Bound-State Radicand (Eq. (55))
- **Source location**: Eq. (55) and following positivity criterion (`cone-rev2.tex:740–746`), `arXiv:1502.07151v2`.
- **Discrepancy**: The condition `|1 - α| ≥ 1 ≥ |λ|` (or `|1 - α| ≥ 1` with `|λ| < 1`) stated after Eq. (55) does not ensure strict positivity of `((1 - α + α|λ|)/(1 - α - α|λ|)) Γ(1 + |λ|)/Γ(1 - |λ|)`; the sharp necessary and sufficient condition for `α > 1, 0 < |λ| < 1` is `|λ| < (α - 1)/α`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line744_anticone_positivity` (`AntiConeDynamics.lean`, counterexamples at `α = 2, φ = 1, m = 0` and `α = 2, φ = 1/2, m = 0`).
- **Repair**: `antiCone_energy_positivity_iff` (`AntiConeDynamics.lean`).

#### 5.2a. Potential Sign in `h̃₀` (Eqs. (56)–(57), (59)–(60)) and Mass Symbol (Eq. (58))
- **Source location**: Eqs. (56)–(60) (`cone-rev2.tex:757–782`), `arXiv:1502.07151v2`.
- **Discrepancy**: When `λ² < 0`, Eqs. (57), (59), and (60) flip `+λ²/r²` in `h_0` (Eq. (26)) to `-λ²/r²`, turning the attractive negative potential `λ²/r² < 0` into a repulsive `+(-λ²)/r² > 0` barrier; also Eq. (58) (`cone-rev2.tex:767`) writes lowercase `m` instead of particle mass `M` inside `√(-2ME)`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line762_tildeH0_sign` (`ConeDynamics.lean`, `α = 1/2, φ = 0, m = 0, M = 1, E = -1`).

#### 5.2b. Missing `a`/`r` Factor in Cone Logarithmic-Derivative Matching (Eqs. (63) and (65))
- **Source location**: Eqs. (63) (`cone-rev2.tex:799–803`) and (65) (`cone-rev2.tex:815–818`), `arXiv:1502.07151v2`.
- **Discrepancy**: Both Eq. (63) and Eq. (65) omit the multiplicative radius factor (`r` / `a`) in `ξ'_{ϱ̃}/ξ_{ϱ̃}`, so at `r = a ≠ 1` the printed ratio evaluates to `(1 - α)/(α a)` rather than `(1 - α)/α`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line801_816_missing_radius_factor` (`ConeDynamics.lean`).

#### 5.2c. Sign Flip on the Coulomb Phase Shift `γ_{|λ|}` (Eqs. (64) and (66)–(68))
- **Source location**: Eqs. (64) (`cone-rev2.tex:805–810`), (66) (`cone-rev2.tex:821–824`), (67) (`cone-rev2.tex:826–829`), and (68) (`cone-rev2.tex:831–834`), compared with Eq. (62) (`cone-rev2.tex:793–797`), `arXiv:1502.07151v2`.
- **Discrepancy**: Although Eq. (62) writes `sin[|λ| ln(x/2) - γ_{|λ|}]`, Eqs. (64) and (66)–(68) flip the phase sign to `+ γ_{|λ|}`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line806_phase_sign_flip` (`ConeDynamics.lean`), proving `∃ α ∈ (0, 1)` where `-π/2 < γ_τ < 0`, `sin(2 γ_τ) < 0`, the repaired `coneLogDerivLHS` matches `(1 - α)/α` at `coneBoundEnergy`, and `coneLogDerivPrintedLHS` fails to match `(1 - α)/α`.

#### 5.2d. Printed Cone Energy Formula (Eq. (69))
- **Source location**: Eq. (69) (`cone-rev2.tex:836–841`), `arXiv:1502.07151v2`.
- **Discrepancy**: Under the cone attractive condition `(m + φ)² < (1 - α²)/4`, Eq. (69) (1) reverses the radicand to `(m + φ)² - (1 - α²)/4 < 0` so no real square root exists, (2) inserts an extra factor of `α` outside `√(...)` (whereas `|λ| = √((1 - α²)/4 - (m + φ)²) / α`), (3) places `- γ_{|λ|}` inside the argument of `cot⁻¹` instead of adding `+ γ_{|λ|}` outside `cot⁻¹((1 - α)/(α|λ|))`, and (4) writes only one branch rather than the full `n ∈ ℤ` cotangent periodicity `+ π n` yielding an infinite Efimov-like bound-state tower.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line837_novel_formula` (`ConeDynamics.lean`) proves without any totalization artifact that: (a) under `(m + φ)² < (1 - α²)/4`, the literal radicand `coneEnergyPrintedRadicand α φ m` is strictly negative (`∀ s : ℝ, s² ≠ coneEnergyPrintedRadicand α φ m`); and (b) even after fixing the radicand sign (`coneEnergyPrintedPosRad`, where every square root and denominator is strictly positive), at `M = 1, a = 1, α = 1/2, m = 0` there is an explicit attractive flux `φ` for which the formula fails `coneLogDerivLHS = deltaCoupling α`, differs from every level `coneBoundEnergy 1 1 (1/2) φ 0 n` (`n ∈ ℤ`), and misses the infinite discrete bound-state tower.
- **Repair**: `coneBoundEnergy M a α φ m n` (`ConeDynamics.lean`).

#### 5.2e. Angular-Momentum Mode and Single-Bound-State Claim (Section 5.2)
- **Source location**: Section 5.2 prose (`cone-rev2.tex:844–848`), `arXiv:1502.07151v2`.
- **Discrepancy**: Section 5.2 (`cone-rev2.tex:844–848`) states that `m + φ = 0` is the unique allowable angular momentum mode and yields a single bound state. In general, `λ² < 0` holds iff `(m + φ)² < (1 - α²)/4` (so `m + φ = 0` is equivalent to `λ² < 0` only when `φ = 0`), and every parameter tuple satisfying `(m + φ)² < (1 - α²)/4` supports a strictly decreasing infinite sequence `{E_n}_{n ∈ ℤ}` of negative-energy `L²` eigenstates in `coneSelfAdjointExt`.
- **Lean witness**: `Papers.arxiv_1502_07151.erratum_line844_nonzero_mode_and_infinite_tower` (`ConeDynamics.lean`, concrete witness `α = 1/2, φ = 1/4, m = 0`).
