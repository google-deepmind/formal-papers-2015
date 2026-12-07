# Liouville Ergodicity of Linear Multi-Particle Hamiltonian Systems with Velocity Flips (`arXiv:1503.04531v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of A. A. Lykov and V. A. Malyshev, *"Liouville ergodicity of linear
multi-particle hamiltonian system with one marked particle velocity flips"* (`arXiv:1503.04531v1`),
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
additional axioms or `sorry`s. All declarations are scoped inside `namespace Papers.arxiv_1503_04531`.

## Source & Attribution

- **Title**: *Liouville ergodicity of linear multi-particle hamiltonian system with one marked particle velocity flips*
- **Author(s)**: A. A. Lykov, V. A. Malyshev
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1503.04531 (`arXiv:1503.04531v1`, submitted 2015-03-16); Markov Processes and Related Fields, 2015, v. 21, No. 2, pp. 381-412
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Repairs

Every compiled definition, lemma, proposition, theorem, and corollary in
`main.tex` (`arXiv:1503.04531v1`) is formalized under standard Lean axioms. Two literal statement
discrepancies in the preprint are refuted by formal counterexamples and proved in their repaired
forms (see [Formalization Notes](#formalization-notes)):

1. **Frequency non-resonance (Lemma 1 and Lemma 2 (2))**: Literal `Vind` (`main.tex:205-207`)
   assumes $\mathbb{Q}$-linear independence of the eigenvalues $\omega_k^2$ of $V$, which is
   refuted at $N = 3$ by `Papers.arxiv_1503_04531.exists_Vplus_inter_Vind_not_closure_eq_torus`.
   The formalization establishes density and torus orbit-closure
   (`closure_hamFlow_nonneg_eq_invTorus`) under the repaired condition `VindSharp`
   ($\mathbb{Q}$-linear independence of $\omega_k = \sqrt{\lambda_k}$), and carries
   `V ∈ Vplus N ∩ VindSharp N` through the covering and ergodicity theorems.
2. **Energy-surface domain (Theorem 1 and Theorem 3)**: Literal quantification over all
   $\psi \in L$ (`main.tex:275, 328`) is refuted at $\psi = 0$ by `not_literal_th_cover` and
   `not_literal_th_closure`; both theorems are proved cleanly on $\psi \in \mathcal{M}_h$
   ($h > 0$).

## Main Theorems and Module Map

| Module | Key Declarations | Paper Correspondence (`main.tex`) |
| :--- | :--- | :--- |
| `Defs.lean` | `PhaseSpace`, `hamiltonian`, `energySurface`, `hamFlow`, `velFlip`, `jumpMap`, `jumpEval`, `reachableSet`, `mixingSubspace`, `Vplus`, `Vind`, `VindSharp`, `liouvilleMeasure`, `IsInterFlipDensity`, `tauLaw`, `embeddedKernel` | Sections 2–4 & Appendix 5.3 (`main.tex:151-351, 1064-1104, 1581-1597`) |
| `MarkovDoeblin.lean` | `IsSmallSet`, `IsAssumpA1`, `IsAssumpA2`, `minorSetExist`, `minorConst`, `minorCond`, `markov_chain_ergodic`, `markovChain_strongLaw` | Sections 4.1–4.3 (Theorem 6, Definition 7, Lemmas 9–11, Theorem 8, `main.tex:1066-1446`) |
| `MixingSubspace.lean` | `mixingSubspace_eq_span_hamMatrix_pow_g1`, `finrank_invariantNullSubspace_eq_eigenvectorBasis`, `isOpen_Vplus`, `dense_Vplus_in_posDefSet`, `Vplus_subset_closure_Vplus_inter_VindSharp` | Section 2 & Appendix 5.3 (Lemma 1, Lemma 13, Lemma 14, `main.tex:185-217, 1576-1602`) |
| `ActionAngle.lean` | `specBasis`, `freq`, `qTilde`, `pTilde`, `action`, `invTorus`, `isSmoothEmbedding_invTorusEmbed`, `closure_hamFlow_nonneg_eq_invTorus`, `invTorus_subset_energySurface_iff` | Section 3.1 & Appendix 5.1 (Lemma 2, `main.tex:364-428, 1521-1551`) |
| `CounterexampleAndN1.lean` | `exists_Vplus_inter_Vind_not_closure_eq_torus`, `hamFlow_period_N1`, `hamFlow_half_period_N1`, `hamFlow_minimal_period_N1`, `N1_single_particle_controllability` | Non-resonance counterexample + $N=1$ Proposition 1 (`main.tex:432-458, 1554-1573`) |
| `LiouvilleMeasure.lean` | `liouvilleMeasure_eq_map_normalizedToSphere`, `isProbabilityMeasure_liouvilleMeasure`, `isOpenPosMeasure_liouvilleMeasure`, `measurePreserving_hamFlow_onEnergy`, `measurePreserving_velFlip_onEnergy`, `measurePreserving_jumpMap_onEnergy`, `invariant_embeddedKernel_liouvilleMeasure`, `isAssumpA2_embeddedKernel` | Sections 2 & 4.1 (Lemma 8, `main.tex:302-305, 1158-1188`) |
| `ContractionAndClosure.lean` | `contractTheorem`, `contractionWitnessMom_mem_torusMomentumProj`, `torusDelta_contraction_le`, `exists_jumpCount_g1_mem_closure_reachableSet_energySurface`, `closure_reachableSet_eq_energySurface`, `not_literal_th_closure` | Section 3.2 & Appendix 5.4 (Theorem 5, Lemma 3, Corollary 1, Lemma 4, Theorem 3, `main.tex:327-332, 463-805, 1609-1674`) |
| `LocalCovering.lean` | `analyticOnNhd_jumpEval`, `fderiv_jumpEval_apply_single`, `isOpen_and_dense_Ioi_inner_hamFlow_gUnit_ne_zero`, `independendLoc_open_dense`, `local_covering_smoothEmbedding`, `exists_posOrthant_isLocalDiffeomorphAt_jumpEvalSphere` | Section 3.3 (Lemma 5, Lemma 6, Theorem 4, `main.tex:337-351, 808-1009`) |
| `GlobalCovering.lean` | `exists_jumpCount_image_posOrthant_eq_energySurface`, `exists_jumpCount_reachableSet_eq_energySurface`, `not_literal_th_cover`, `volume_zeroSet_eq_zero_of_analyticOnNhd`, `toSphere_eq_zero_iff_isNullSet` | Sections 3.4 & 4.1 (Theorem 1, `main.tex:274-280, 1011-1056, 1116-1142`) |
| `GlobalCoveringAndEmbeddedChain.lean` | `liouvilleMeasure_eq_zero_iff_volume_preimage_eq_zero`, `isAssumpA1_embeddedKernel`, `embeddedKernel_ergodic` | Section 4.1 (Lemma 7, Corollary 2, `main.tex:1101-1154`) |
| `LiouvilleErgodicity.lean` | `pdmpState`, `pdmpStateOnEnergy`, `augKernel`, `invariant_augKernel`, `hasLaw_pdmpEmbed_augKernel`, `tendsto_timeAvg_flipTimes_ae`, `liouville_ergodicity`, `liouville_ergodicity_phaseSpace`, `witnessV2`, `expOneDensity`, `nonvacuity_liouville_ergodicity` | Sections 2 & 4.3 (Lemma 12, Theorem 2, `main.tex:307-315, 1449-1513`) |

## Joint Non-Vacuity Verification

`Papers.arxiv_1503_04531.nonvacuity_liouville_ergodicity` (`LiouvilleErgodicity.lean`)
instantiates the full hypotheses of `liouville_ergodicity` on the concrete $2 \times 2$ potential
`witnessV2` $= \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$ (proving both `witnessV2 ∈ Vplus 2`
and `witnessV2 ∈ VindSharp 2` via irrationality of $\sqrt{5}$), energy $h = 1/2$, the unit-rate
exponential inter-flip density `expOneDensity` (`isInterFlipDensity_expOne`), initial point
$g_1(1/2) \in \mathcal{M}_{1/2}$, and observable $f \equiv 1$.

## Formalization Notes

This section records verified statement discrepancies and proof-text notes encountered while
formalizing A. A. Lykov and V. A. Malyshev, *"Liouville ergodicity of linear multi-particle
hamiltonian system with one marked particle velocity flips"* (`arXiv:1503.04531v1`,
*Markov Processes and Related Fields*, 2015, v. 21, No. 2, pp. 381–412; source file `main.tex`).
All counterexample and repaired theorems below are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies and Repairs

### 1. Non-resonance condition in Lemma 1 and Lemma 2 (2) (`main.tex:205-207, 407-411, 1550`)

- **Compiled statement**: `main.tex:205-207` defines $\mathbf{V}_{ind}$ (`Vind`) as the set of
  positive-definite symmetric matrices whose eigenvalues $\omega_1^2, \dots, \omega_N^2$ are
  $\mathbb{Q}$-linearly independent, and `main.tex:1550` writes the invariant-torus angular
  velocity as $(\omega_1^2, \dots, \omega_N^2)$. Under $V \in \mathbf{V}_{ind}$, Lemma 2 (2)
  (`main.tex:407-411`) states that for every $\psi \in L$,
  $$\overline{\{e^{tA}\psi : t \ge 0\}} = T(r_1(\psi), \dots, r_N(\psi)).$$
- **Discrepancy**: As shown in `main.tex:1532-1544`, the Hamiltonian flow rotates in the
  $(Q_k, P_k)$ eigenplanes with angular frequencies $\omega_k = \sqrt{\lambda_k}$, not with the
  eigenvalues $\lambda_k = \omega_k^2$. Consequently, $\mathbb{Q}$-linear independence of
  $\omega_k^2$ does not imply Kronecker orbit density on every invariant torus $T(r)$.
- **Formal counterexample**: `Papers.arxiv_1503_04531.exists_Vplus_inter_Vind_not_closure_eq_torus`
  (`CounterexampleAndN1.lean`) exhibits a $3 \times 3$ potential
  $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}$ with eigenvalues $1, \sqrt{2}, (1 + 2^{1/4})^2$
  (which are $\mathbb{Q}$-linearly independent, whereas the frequencies $\omega_1 = 1$,
  $\omega_2 = 2^{1/4}$, $\omega_3 = 1 + 2^{1/4}$ satisfy $\omega_1 + \omega_2 - \omega_3 = 0$)
  and a state $\psi \in L$ whose forward orbit closure is strictly smaller than $T(r(\psi))$.
- **Sharp repair**: `Papers.arxiv_1503_04531.VindSharp` (`Defs.lean`) defines $\mathbf{V}_{ind}'$
  via $\mathbb{Q}$-linear independence of the oscillator frequencies $\omega_k = \sqrt{\lambda_k}$.
  Density of $\mathbf{V}^+ \cap \mathbf{V}_{ind}'$ is proved in
  `Papers.arxiv_1503_04531.Vplus_subset_closure_Vplus_inter_VindSharp` and
  `Papers.arxiv_1503_04531.posDefSet_subset_closure_Vplus_inter_VindSharp` (`MixingSubspace.lean`),
  the repaired orbit-closure lemma is proved in
  `Papers.arxiv_1503_04531.closure_hamFlow_nonneg_eq_invTorus` (`ActionAngle.lean`), and all
  downstream covering and ergodicity theorems (`closure_reachableSet_eq_energySurface`,
  `exists_jumpCount_reachableSet_eq_energySurface`, `liouville_ergodicity`) are proved under
  $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$.

### 2. Energy-surface restriction in Theorem 1 and Theorem 3 (`main.tex:274-280, 327-332`)

- **Compiled statements**: Both the covering theorem (Theorem 1, `main.tex:274-280`) and the
  closure theorem (Theorem 3, `main.tex:327-332`) literally state that there exists $m \ge 1$ such
  that *for all $\psi \in L$*, $\mathcal{J}_m(\psi) = \mathcal{M}_h$ and
  $\overline{\mathcal{J}_m(\psi)} = \mathcal{M}_h$, respectively.
- **Discrepancy**: Because $J(t)$ preserves the Hamiltonian $H$ (`main.tex:266`),
  $\mathcal{J}_m(\psi) \subseteq \mathcal{M}_{H(\psi)}$ for every $\psi \in L$. Thus neither
  $\mathcal{J}_m(\psi)$ nor its closure can equal $\mathcal{M}_h$ when $H(\psi) \neq h$ (in
  particular, at $\psi = 0$ whenever $h > 0$).
- **Formal counterexamples**: `Papers.arxiv_1503_04531.not_literal_th_cover` and
  `Papers.arxiv_1503_04531.exists_Vplus_inter_VindSharp_not_literal_th_cover`
  (`GlobalCovering.lean`); `Papers.arxiv_1503_04531.not_literal_th_closure` and
  `Papers.arxiv_1503_04531.exists_Vplus_inter_VindSharp_not_literal_th_closure`
  (`ContractionAndClosure.lean`).
- **Sharp repair**: Restricting the initial state to $\psi \in \mathcal{M}_h$ for $h > 0$ (as used
  in `main.tex:345` and throughout Section 3) yields the repaired theorems
  `Papers.arxiv_1503_04531.closure_reachableSet_eq_energySurface` (`ContractionAndClosure.lean`),
  `Papers.arxiv_1503_04531.exists_jumpCount_image_posOrthant_eq_energySurface`, and
  `Papers.arxiv_1503_04531.exists_jumpCount_reachableSet_eq_energySurface` (`GlobalCovering.lean`).

### Proof-Text Notes (Statements Valid as Written)

### 3. Factor-of-2 algebraic typo in the proof of Lemma 3 (`main.tex:1666-1668`)

- In case 2 ($\gamma_k > 1$) of the appendix proof of Lemma 3, `main.tex:1667` writes
  $c(\gamma_k^2 - 1)/(2 f^-(\gamma_k)) = 2 f^+(\gamma_k)$ with a missing factor of $2$ in the
  subsequent substitution ($f^+(\gamma_k) f^-(\gamma_k) = c(\gamma_k^2 - 1)/4$). The lemma's
  concluding bound $|\tilde{p}'_k| \le r_k$ (`main.tex:647-650`) is valid and proved directly in
  `Papers.arxiv_1503_04531.contractionWitnessMom_mem_torusMomentumProj`
  (`ContractionAndClosure.lean`) via $(y - f^-(\gamma_k))(y - f^+(\gamma_k)) \le 0$.

### 4. Quadric-coordinate step in the proof of Lemma 6 (`main.tex:934-945`)

- In the proof of Lemma 6, `main.tex:934-938` states that $L_1 \subset X = \{u : W(u) = 0\}$
  implies $W(u) = \det[u, Au, w_1, \dots, w_{2N-2}]$ depends only on the $L_1^\perp$-coordinates
  $(u_1, u_2)$ in a basis $w_1, \dots, w_{2N-2}, u_1, u_2$. When $L_1$ is not $A$-invariant, the
  $Au$ column introduces bilinear cross terms between $L_1$ and $L_1^\perp$. Lemma 6
  (`main.tex:901-906`) itself holds as stated and is proved in
  `Papers.arxiv_1503_04531.independendLoc_open_dense` (`LocalCovering.lean`) via real-analyticity
  and a Wronskian/quotient argument.
