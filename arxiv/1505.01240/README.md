# Formalization of `arXiv:1505.01240v2`: Congruence Classes of Points in Quaternionic Hyperbolic Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wensheng Cao, *"Congruence classes of points in quaternionic hyperbolic spaces"* (`arXiv:1505.01240v2`, published as *Geom. Dedicata*, DOI `10.1007/s10711-015-0099-z`), built over `Mathlib`, `TauCeti`, and the reusable quaternionic hyperbolic geometry modules in `PaperLib/Geometry/Hyperbolic/Quaternionic/`, including formal standard-Lean-axiom refutations and sharp repairs of five substantive claims in Theorem 1.1(iii), Theorem 1.2, Theorem 5.2, Proposition 3.8, and Proposition 5.1 (at `A = 0`), as well as repairs of minor printing typos and domain degeneracies in Propositions 3.2(iv), 3.5, and 3.7(i) (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Congruence classes of points in quaternionic hyperbolic spaces*
- **Author(s)**: Wensheng Cao
- **Copyright**: Copyright © 2015 Wensheng Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1505.01240 (`arXiv:1505.01240v2`); DOI: https://doi.org/10.1007/s10711-015-0099-z; Published (math.AG, DOI 10.1007/s10711-015-0099-z)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

(Pinned source version: `arXiv:1505.01240v2` from `main.tex`.)

## Scope

All sections, definitions, invariants, algebraic identities, congruence criteria, normal-form Gram matrices, moduli spaces, and remarks compiled in `main.tex` are formalized across `Papers.arxiv_1505_01240` and `PaperLib.Geometry.Hyperbolic.Quaternionic`. Where literal claims in `arXiv:1505.01240v2` fail on genuine quaternionic hyperbolic configurations (detailed in `## Formalization Notes` below), the formalization provides explicit standard-Lean-axiom counterexamples together with the sharp repaired theorems and non-vacuity witnesses.

## Formalization Notes

Detailed notes comparing the literal statements in `main.tex` (`arXiv:1505.01240v2`) with the proved theorems and standard-Lean-axiom counterexamples in `Papers/arxiv_1505_01240/`:

1. **Proposition 3.2(iv), third norm-product equality (`main.tex:476`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: The middle factor in the third equality is printed as `|𝕏(p₁, p₂, p₃, p₄) 𝕏(p₄, p₂, p₃, p₁) 𝕏(p₄, p₁, p₃, p₂)| = 1`.
   - **Counterexample**: `Papers.arxiv_1505_01240.exists_quadruple_norm_mul_crossRatio_printed_ne_one` (`CrossRatioIdentities.lean`) constructs four pairwise distinct boundary points in `Boundary 2` for which `‖𝕏(p₁, p₂, p₃, p₄) * 𝕏(p₄, p₂, p₃, p₁) * 𝕏(p₄, p₁, p₃, p₂)‖ = 1 / 16 ≠ 1`.
   - **Repair**: Replacing the middle factor by `𝕏(p₂, p₄, p₃, p₁)` (matching the first and second equalities in Proposition 3.2(iv)) yields `1` (`Papers.arxiv_1505_01240.norm_mul_crossRatio_fixed_three_eq_one`).

2. **Proposition 3.5 (`main.tex:550-553`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: Prints `2 Re(η(z, u, v))` in the distance formula for `cosh²(ρ(L_{uv}, z) / 2)`.
   - **Counterexample**: `Papers.arxiv_1505_01240.exists_prop_lem_dist_transposed_eta_false` (`CrossRatioIdentities.lean`) exhibits `u ∈ Boundary 2` and `v, z ∈ Space 2` where the literal formula using `etaLift z u v` evaluates to `5 / 2 ≠ 1 = cosh²(0)`.
   - **Repair**: Using the cyclic lift argument `etaLift u v z` (consistent with `main.tex:510, 561, 737`) gives the true identity (`Papers.arxiv_1505_01240.cosh_half_bergmanInfDist_quatLineInterior_boundary_interior_sq`).

3. **Proposition 3.7(i) (`main.tex:602-606`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: States `tan 𝔸_ℍ(z, w, r) = sinh(ρ(γ_{zw}, Π r))` for arbitrary `r ∈ \overline{\mathbf{H}_{\mathbb{H}}^n}` with `r ≠ z, w`.
   - **Witness on `∂L_{zw}`**: `Papers.arxiv_1505_01240.exists_boundary_mem_quatLine_cartanAngle_eq_pi_div_two` (`CrossRatioIdentities.lean`) shows that for `r ∈ Boundary n` lying on `∂L_{zw}` (`r ≠ z, w`), `lineProjLift` is null (so `Π r ∉ Space n` and `ρ(γ_{zw}, Π r)` is undefined as an interior hyperbolic distance), and `cartanAngle z w r = π / 2`.
   - **Repair**: For interior points `r : Space n`, `Papers.arxiv_1505_01240.tan_cartanAngle_eq_sinh_bergmanInfDist_lineProj` (`BasicInvariants.lean`) proves `tan (cartanAngle z w r) = sinh (bergmanInfDist (geodesicRange z w) (lineProj z w r))`, and for boundary points `r : Boundary n` outside `quatLine`, `Papers.arxiv_1505_01240.tan_cartanAngle_boundary_eq_sinh_bergmanInfDist` (`BasicInvariants.lean`) proves the same identity, matching `main.tex:614-617` where `Re(r₁) ≠ 0` is used.

4. **Proposition 3.8 (`main.tex:629-635`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: States without restriction that `Y = exp(2 𝔸_ℍ(p₂, p₃, p₄) J)` (implying `Re(Y) = cos(2 𝔸_ℍ(p₂, p₃, p₄))`), where `Y = 𝕏(p₁, p₂, p₃, p₄) 𝕏(p₁, p₄, p₂, p₃) 𝕏(p₁, p₃, p₄, p₂)` and `J = Im(Y)` (`Y.im`, `main.tex:634, 637`).
   - **Counterexamples**:
     - `Papers.arxiv_1505_01240.exists_quadruple_re_cyclic_crossRatio_ne_cos_two_cartanAngle` (`CrossRatioIdentities.lean`) exhibits a non-commuting configuration in `Boundary 2` where `Y.re` fails to equal `cos(2 * cartanAngle p₂ p₃ p₄)`.
     - `Papers.arxiv_1505_01240.exists_complexSlice_quadruple_cyclic_crossRatio_ne_exp_unnormalized` shows that even on a complex slice `J = Im(Y)` (`Y.im`) has `‖Y.im‖ = 24 / 25 ≠ 1` and must be unit-normalized to `‖Y.im‖⁻¹ • Y.im` whenever `‖Y.im‖ ≠ 1`.
   - **Repair**: Proved under explicit commutativity / complex-slice hypotheses with the unit-normalized pure imaginary unit `‖Y.im‖⁻¹ • Y.im` for `𝔸_ℍ(p₂, p₃, p₄) ∈ (0, π / 2)` (`Papers.arxiv_1505_01240.cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_comm`, `Papers.arxiv_1505_01240.cyclic_crossRatio_mul_eq_exp_two_cartanAngle_of_complexSlice`).

5. **Theorem 1.1(iii) and Section 4 remarks (`main.tex:147-155, 721, 739-740, 771`, `arXiv:1505.01240v2`)**:
   - **Theorem 1.1(iii)**: When `p₃ ∈ L_{p₁ p₂}` (`R' = 0`), Eq. (43) reduces to `0 = 0`, leaving the sign/orientation of `Re(z₁)` along the geodesic `γ_{p₁ p₂}` unfixed by `ρ(L_{p₁ p₂}, p₃)`, `ρ(L_{p₁ p₃}, p₂)`, and `ρ(p₂, p₃)`. `Papers.arxiv_1505_01240.exists_triple_case_iii_distances_eq_not_congruent` (`TripleCongruence.lean`) exhibits triples in `Boundary n × Space n × Space n` (`1 ≤ n`) with identical distances that are not `Sp n`-congruent. Cao's three conditions hold off `quatLine` (`Papers.arxiv_1505_01240.exists_sp_smul_triple_one_boundary_two_interior_of_not_mem_iff`), and adjoining the `Sp(n, 1)`-invariant cocycle ratio `horosphericalRatio` (defined in `TripleCongruence.lean`) yields an unconditional characterization (`Papers.arxiv_1505_01240.exists_sp_smul_triple_one_boundary_two_interior_iff`).
   - **Case (iv) derivation note (`main.tex:771`, Eq. (50))**: Eq. (50) is not implied by Eq. (49) alone; in Lean, Case (iv) (`Papers.arxiv_1505_01240.exists_sp_smul_triple_interior_iff`) is proved directly from Eq. (46) and Eqs. (47)–(48) via `2 A_r + B_r² + C_r² = (e^t - 1)²`.
   - **Remark 4.1 witness note (`main.tex:721`)**: The printed witness takes `p₃ ∈ H_ℂ²` and `q₃ ∈ ∂H_ℂ²`; `TripleCongruence.lean` formalizes both that exact pair and an all-interior pair (`exists_two_boundary_closedSpace_cartanAngle_eq_not_congruent`, `exists_two_boundary_one_interior_cartanAngle_eq_not_congruent`).

6. **Proposition 5.1 and three-step normalization (`main.tex:799-833`, `arXiv:1505.01240v2`)**:
   - **Entry conjugation convention (`main.tex:800` vs `806`)**: `main.tex:799` computes `G̃_{ij} = (λ_j)^* G_{ij} λ_i` (written as `overline(G̃) = D^* overline(G) D`), whereas `main.tex:806` states `H̃ = D^* H D` directly without conjugation. `Papers.arxiv_1505_01240.exists_hermitian_isGramEquiv_not_conjTranspose_mul_diagonal` (`NormalizedGramMatrix.lean`) shows these two conventions differ (`H̃ ≠ D^* H D` in general), while `isGramEquiv_iff_map_star_eq_conjTranspose_mul_diagonal` establishes the exact equivalence `(G̃.map star) = Dᴴ * (G.map star) * D`.
   - **Sign of `j` in Eq. (11) (`main.tex:201`)**: `Papers.arxiv_1505_01240.exists_stepOne_printed_lambda1_sign_mismatch` demonstrates that omitting the right factor `j` in the printed formula `quatNu w / √‖w‖` conjugates `w = ⟨p₁, p₃ λ₃⟩` to `-expIQuat (-A)` rather than `-expIQuat A` for `A ∈ (0, π / 2)`; `stepOneLambda₁` right-multiplies `quatNu w` by `j` (feeding into `normNu` in `NormalizedGramMatrix.lean`).
   - **Non-uniqueness at `A = 0` (`main.tex:811-833`)**: At `cartanAngle = 0`, `-expIQuat 0 = -1` lies in the center of `ℍ`, so conjugation by real-phase `Sp(1)` leaves the `(1, 3)` entry invariant and `sigmaNormCond` alone does not isolate a unique representative (`Papers.arxiv_1505_01240.exists_boundary_quadruple_cartanAngle_zero_normprocess_not_unique`, `QuadrupleModuli.lean`). Imposing the canonical gauge condition `sharpModuliCond` yields a unique representative across all `A ∈ [0, π/2]` (`Papers.arxiv_1505_01240.existsUnique_normprocess_sharpModuliCond`).

7. **Theorem 1.2 (`main.tex:240-242, 1011-1015`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: Claims the global moduli space `ConfigSpace n` is parametrized homeomorphically by the moduli map `τ` (`configTauSharp`) on `sharpModuliSet n` / `rawModuliSet n`, appealing to Theorem 5.1 (`main.tex:917-995`).
   - **Counterexample (`t → 0⁺`)**: `Papers.arxiv_1505_01240.not_continuous_configTauSharp` (`ConfigSpaceTopology.lean`, via `not_continuous_val_configTauSharp`) proves `¬ Continuous (configTauSharp hn)` on `ConfigSpace n` (`2 ≤ n`): along a convergent family of boundary quadruples with `A = π / 3 > 0` and `c₃ = i / 2` (`c₃.re = 0`), `c₃` is unconstrained by `sigmaNormCond` for `t > 0` (`c₃ = i / 2`), whereas at `t = 0` the secondary `σ`-branch normalization enforces `c₃.im = 0` and `c₃.re ≥ 0`, jumping to `c₃ = 1 / 2 ≥ 0` (`0 ≠ 1 / 2`).
   - **Repairs**: Theorem 5.1 (`main.tex:917-995`) is proved as stated for Gram-matrix realization in `QuadrupleModuli.lean`. Globally, `Papers.arxiv_1505_01240.configTauSharpEquiv` (`ConfigSpaceEquiv.lean`) gives a bijection `ConfigSpace n ≃ sharpModuliSet n`, and `Papers.arxiv_1505_01240.continuous_moduliToConfig` proves global continuity of the realization map `moduliToConfig : rawModuliSet n → ConfigSpace n` across all strata. On the open generic stratum `GenConfigSpace hn` (`0 < t ∧ 0 < A`), `Papers.arxiv_1505_01240.genConfigHomeomorph` gives a true homeomorphism `GenConfigSpace hn ≃ₜ genModuliSet n` (`ConfigSpaceTopology.lean`).

8. **Semi-normalized ambient product misprint (`main.tex:1060`, `arXiv:1505.01240v2`)**:
   - **Printed statement**: Prints `ℂ × ℂ × ℂ` as the ambient space for `(ω₁, ω₂, ω₃)` before quotienting by `Sp(1)`.
   - **Repair**: Formalized over `ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]` in `Papers.arxiv_1505_01240.semiModuliSet` and `Papers.arxiv_1505_01240.semiModuliQuotientHomeomorph` (`QuadrupleCongruence.lean`).

9. **Theorem 5.2 and Eq. (74) (`main.tex:1068-1111, 1097`, `arXiv:1505.01240v2`)**:
   - **Theorem 5.2**: Claims two pairwise distinct boundary quadruples `p, q` are congruent under `Sp(n, 1)` iff the six printed conditions `ThmCongPrintedCond` hold: `𝕏(p₁, p₂, p₃, p₄) ~ 𝕏(q₁, q₂, q₃, q₄)`, `𝕏(p₁, p₄, p₃, p₂) ~ 𝕏(q₁, q₄, q₃, q₂)`, `𝕏(p₂, p₄, p₃, p₁) ~ 𝕏(q₂, q₄, q₃, q₁)`, `𝔸_ℍ(p₁, p₂, p₃) = 𝔸_ℍ(q₁, q₂, q₃)`, `𝔸_ℍ(p₁, p₂, p₄) = 𝔸_ℍ(q₁, q₂, q₄)`, and `𝔸_ℍ(p₂, p₃, p₄) = 𝔸_ℍ(q₂, q₃, q₄)`. In dimension `2 ≤ n`, the conjugation action of `Sp(1)` on `Im(ℍ) ≅ ℝ³` is `SO(3)` rather than `O(3)`. The six printed conditions determine the pairwise inner products and norms of the three non-zero pure imaginary triple vectors, preserving lengths and angles up to `O(3)` rather than `SO(3)` and leaving the sign of the oriented `3 × 3` determinant `quadImDet` (`imDet`) undetermined when the three vectors are non-coplanar. For every `2 ≤ n`, `Papers.arxiv_1505_01240.exists_boundary_quadruples_thmcong_printed_not_congruent` (`GeometricCongruence.lean`) exhibits explicit pairwise distinct quadruples `p, q : Fin 4 → Boundary n` satisfying `ThmCongPrintedCond` with `quadImDet p = -1 ≠ 1 = quadImDet q`, distinct fourth Cartan angle (`cos = 1 / 10` vs `9 / 10`), and no congruence in `Sp n` or `PSp n`. Adjoining the fourth Cartan angular invariant `cartanAngle (cB (p 0)) (cB (p 2)) (cB (p 3)) = cartanAngle (cB (q 0)) (cB (q 2)) (cB (q 3))` (`𝔸_ℍ(p₁, p₃, p₄) = 𝔸_ℍ(q₁, q₃, q₄)`) gives an exact characterization for all `1 ≤ n` (`Papers.arxiv_1505_01240.quadruple_congruent_sp_iff`, `quadruple_congruent_psp_iff`), and the six printed conditions `ThmCongPrintedCond` alone suffice whenever `quadImDet hn p = 0` (`Papers.arxiv_1505_01240.quadruple_congruent_sp_of_imDet_eq_zero_iff`), in quaternionic hyperbolic line `n = 1` (`quadruple_congruent_sp_of_dim_one_iff`), or when all points lie in a complex slice (`quadruple_congruent_sp_of_complexSlice_iff`).
   - **Eq. (74) denominator misprint (`main.tex:1097`)**: Prints `|⟨\hat p₄, \hat p₃⟩|` in the denominator alongside numerator `⟨\hat p₃, \hat p₄⟩` (though their norms are equal, `|⟨\hat p₃, \hat p₄⟩| = |⟨\hat p₄, \hat p₃⟩|`). The Lean formalization handles both via Hermitian conjugate symmetry (`norm_hermForm_comm`).

**Downstream results not formalized**: None — all downstream results hold and are formalized under the sharp repairs above.

## Module Map

### Supporting `PaperLib` Modules (`namespace QuaternionicHyperbolic`)

- `PaperLib/Geometry/Hyperbolic/Quaternionic/Space.lean`: Quaternionic hyperbolic space `Space n`, ideal boundary `Boundary n`, closure `ClosedSpace n`, Siegel/Hermitian form `hermForm`, lifts `stdLift`/`IsLift`, origin/infinity/base points, Bergman distance `bergmanDist` & `bergmanInfDist`.
- `PaperLib/Geometry/Hyperbolic/Quaternionic/Action.lean`: Indefinite unitary group `Sp n`, projective isometry group `PSp n`, actions on `Space n`, `Boundary n`, and `ClosedSpace n`, Siegel generators (`diagSp`, `rotationSp`, `dilationSp`, `siegelJSp`, `heisenbergSp`).
- `PaperLib/Geometry/Hyperbolic/Quaternionic/Projections.lean`: Quaternionic lines `quatLine` / `quatLineInterior`, real circles `IsRCircle`, totally real `2`-planes `IsTotallyReal21Subspace`, line and geodesic projections (`lineProj`, `geodesicProj`, `etaLift`).
- `PaperLib/Geometry/Hyperbolic/Quaternionic/Transitivity.lean`: Double transitivity of `Sp n` on `Boundary n`, transitivity of stabilizer subgroups, and standard gauge positioning on `originPoint` and `inftyPoint`.
- `PaperLib/Geometry/Hyperbolic/Quaternionic/Circles.lean`: Action invariance and classification of geodesics, real circles, and complex slices.

### Paper Modules (`namespace Papers.arxiv_1505_01240`)

- `Papers/arxiv_1505_01240.lean`: Root umbrella importing all 13 paper modules.
- `Papers/arxiv_1505_01240/QuaternionSimilarity.lean`: Quaternion similarity `IsSimilar`, `imDet`, simultaneous `SO(3)` triple conjugation, `Sp(m)` pair alignment (`exists_unitary_mulVec_pair_eq`), polar form (`exists_exp_polar_of_norm_eq_one`).
- `Papers/arxiv_1505_01240/QuaternionNormalizers.lean`: Normalizers `quatNu` ($\nu$) and `quatSigma` ($\sigma$), right complex coordinates `κOfComplex`, `κ₁OfCoord`, phase `expIQuat`.
- `Papers/arxiv_1505_01240/ModuliParameters.lean`: `modelGramMatrix`, `sigmaNormCond`, `sharpModuliCond`, diagonal congruence uniqueness (`eq_of_diag_conj_modelGramMatrix_sharpModuliCond`).
- `Papers/arxiv_1505_01240/GramDiscriminant.lean`: `gramDiscriminantQuat`, `gramDiscriminant`, moduli sets (`rawModuliSet`, `sharpModuliSet`, `genModuliSet`), Cauchy–Schwarz and `(α, β)` solver (`exists_alpha_beta_of_quatModuliCond`).
- `Papers/arxiv_1505_01240/BasicInvariants.lean`: Cartan angular invariant `cartanAngle` (Propositions 1.1–1.2, Definition 1.1), cross-ratios `crossRatio`, `crossRatio₁`–`crossRatio₃` (Definitions 3.1–3.2, Proposition 3.1), `paperEta`, and distance/projection formulas (Propositions 3.4–3.7).
- `Papers/arxiv_1505_01240/CrossRatioIdentities.lean`: Propositions 3.1, 3.2, 3.3, 3.8, and counterexamples/repairs for Propositions 3.2(iv), 3.5, 3.7(i), 3.8.
- `Papers/arxiv_1505_01240/TripleCongruence.lean`: Lemma 4.1, Theorem 1.1 Cases (i)–(iv), `horosphericalRatio` Case (iii) repair and counterexample, Remarks 4.1–4.3.
- `Papers/arxiv_1505_01240/NormalizedGramMatrix.lean`: Gram matrix `gramMatrix`, `IsGramEquiv`, three-step normalization (`normLift`, `tauSharp`, `normalizedGramMatrix`), Propositions 5.1–5.4.
- `Papers/arxiv_1505_01240/QuadrupleModuli.lean`: `polarNormQuadruple`, Gram discriminant boundary realization characterization (Theorem 5.1), right-linear dependence at vanishing discriminant, `A = 0` non-uniqueness, complex Siegel Gram determinant (Remark 5.1).
- `Papers/arxiv_1505_01240/ConfigSpaceEquiv.lean`: `DistinctBoundaryQuadruple`, `ConfigSpace n`, `configTauSharp`, `moduliToConfig`, global continuity `continuous_moduliToConfig`, and global bijection `configTauSharpEquiv` onto `sharpModuliSet n`.
- `Papers/arxiv_1505_01240/ConfigSpaceTopology.lean`: Open generic stratum `GenConfigSpace`, local smooth chart homeomorphism `genConfigHomeomorph` onto `genModuliSet n`, and discontinuity `not_continuous_configTauSharp` at `t = 0`.
- `Papers/arxiv_1505_01240/QuadrupleCongruence.lean`: Semi-normalized Gram matrix (`semiNormLift`, `semiModelGramMatrix`, `semiOmegaTriple`), `semiModuliSet`, and `Sp(1)`-conjugation quotient homeomorphism `semiModuliQuotientHomeomorph` (Section 5.3).
- `Papers/arxiv_1505_01240/GeometricCongruence.lean`: `ThmCongPrintedCond`, oriented imaginary determinant `quadImDet`, sharp geometric congruence theorem `quadruple_congruent_sp_iff` (Theorem 5.2), sufficiency under `quadImDet = 0`, `n = 1`, or complex slices, `O(3) \ SO(3)` counterexample (`exists_boundary_quadruples_thmcong_printed_not_congruent`), and non-vacuity witness (`exists_noncoplanar_congruent_boundary_quadruples`).

## Verification

```bash
lake build \
  PaperLib.Geometry.Hyperbolic.Quaternionic.{Space,Action,Projections,Transitivity,Circles}
lake exe runLinter --no-build \
  PaperLib.Geometry.Hyperbolic.Quaternionic.{Space,Action,Projections,Transitivity,Circles}
lake exe module-system Papers.arxiv_1505_01240 \
  PaperLib.Geometry.Hyperbolic.Quaternionic.{Space,Action,Projections,Transitivity,Circles}
```
