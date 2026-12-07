# The Signed Random-to-Top Operator on Tensor Space (`arXiv:1505.01201v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg, *The signed random-to-top operator on tensor space (draft)* (`arXiv:1505.01201v2`, revised August 28, 2016), inside `namespace Papers.arxiv_1505_01201` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

Let $k$ be a commutative ring, $L$ a $k$-module, and $T(L) = \bigoplus_{n \in \mathbb{N}} L^{\otimes n}$ (`TensorAlgebra k L`) its tensor algebra. Every theorem, proposition, lemma, and concrete counterexample proved or asserted in Sections 1–9 of `arXiv:1505.01201v2` is formalized under standard Lean axioms:

- **Sections 2–3 — Signed random-to-top operator $\mathbf{t}$ and interior superderivations $\partial_g$**:
  - `signedRandomToTop k L` ($\mathbf{t}$) moves each $i$-th tensor factor of a pure word $u_1 \otimes \cdots \otimes u_n$ to the front with Koszul sign $(-1)^{i-1}$, preserves homogeneous degrees, has homogeneous kernel, and satisfies the graded product identity $\mathbf{t}(UV) = \mathbf{t}(U)V + (-1)^n \mathbf{i}_U(\mathbf{t}(V))$ (`signedRandomToTop_mul_of_mem`).
  - `signedInteriorDeriv g` ($\partial_g$) for $g \in L^*$ satisfies the graded superderivation rule (`signedInteriorDeriv_mul_of_mem`, `isSuperderivation_signedInteriorDeriv`, Proposition 3.2) and cuts out $\mathrm{Ker}\,\mathbf{t} = \bigcap_{g \in L^*} \mathrm{Ker}\,\partial_g$ whenever $L$ is free over $k$ (`ker_signedRandomToTop_eq_iInf_ker`, Proposition 3.3).
- **Sections 4–6 — Supercommutator algebra and $\mathrm{Ker}\,\mathbf{t} = \mathfrak{h}^\star$**:
  - `scomm` ($\left[\cdot, \cdot\right]_{\mathrm{s}}$) agrees with the parity supercommutator on `tensorParityGrading k L`, satisfies the graded Poisson and Jacobi identities (`scomm_mul_right_of_mem`, `scomm_jacobi_of_mem`, Proposition 4.2), and makes $\mathrm{Ker}\,\mathbf{t}$ a $k$-subalgebra `signedKernelSubalgebra k L` closed under $\left[L, -\right]_{\mathrm{s}}$ and containing $xx$ for all $x \in L$ (Proposition 4.4).
  - Iterated supercommutator components $L_i$ (`signedLieComponent`), $\overline{\mathfrak{g}} = \sum_{i \ge 2} L_i$ (`signedDerivedLieSubmodule`), $P = \mathrm{span}_k \{x \otimes x \mid x \in L\}$ (`signedSquareSubmodule`), and $\mathfrak{h} = \overline{\mathfrak{g}} + P$ (`signedTotalLieSubmodule`) satisfy $P \subseteq L_2$ when $2 \in k^\times$ (Proposition 5.4), $\left[L, \mathfrak{h}\right]_{\mathrm{s}} \subseteq \overline{\mathfrak{g}}$ (Proposition 5.6), and $\left[\mathfrak{h}, \mathfrak{h}\right]_{\mathrm{s}} \subseteq \overline{\mathfrak{g}}$, endowing $\overline{\mathfrak{g}}$, $\mathfrak{h}$, $\overline{\mathfrak{g}} + L$, and $\mathfrak{h} + L$ with Lie subsuperalgebra structures (`signedDerivedLieSuperalgebra`, `signedTotalLieSuperalgebra`, `signedDerivedPlusGenLieSuperalgebra`, `signedTotalPlusGenLieSuperalgebra`, Proposition 5.7).
  - **Theorem 6.6 (`adjoin_signedTotalLieSubmodule_eq_signedKernelSubalgebra`, `adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker`)**: if $L$ is a free $k$-module, then $\mathfrak{h}^\star = \mathrm{Ker}\,\mathbf{t}$.
  - **Remark 6.7 (`exists_pow_two_inf_ker_not_le_adjoin_signedTotalLieSubmodule`)**: explicit formalization of Lundkvist's non-free module over $k = \mathbb{F}_2[x_0, x_1, x_2]/(x_0, x_1, x_2)^2$ (`TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)`) demonstrating that $L^{\otimes 2} \cap \mathrm{Ker}\,\mathbf{t} \not\subseteq \mathfrak{h}^\star$ when freeness of $L$ is dropped.
- **Section 7 — Unsigned random-to-top operator $\mathbf{t}'$ in the torsionfree case**:
  - `unsignedRandomToTop k L` ($\mathbf{t}'$), associative derivations `unsignedInteriorDeriv g` ($\partial'_g$), iterated commutator submodules $L'_i$ (`unsignedLieComponent`) and $\overline{\mathfrak{g}}' = \sum_{i \ge 2} L'_i$ (`unsignedDerivedLieSubmodule`), Lie subalgebras `unsignedDerivedLieSubalgebra` and `unsignedGeneratedLieSubalgebra`, and polynomial-power subalgebra closure (`unsignedStepSubalgebra`, Lemma 7.12).
  - **Theorem 7.15 (`adjoin_unsignedDerivedLieSubmodule_eq_unsignedKernelSubalgebra`, `adjoin_unsignedDerivedLieSubmodule_toSubmodule_eq_ker`)**: if $L$ is free over $k$ and $k$ is additively torsionfree (`[Module.Free k L] [IsAddTorsionFree k]`), then $(\overline{\mathfrak{g}}')^\star = \mathrm{Ker}(\mathbf{t}')$.
- **Section 8 — Unsigned random-to-top operator $\mathbf{t}'$ in prime characteristic**:
  - Over a commutative $\mathbb{F}_p$-algebra $k$ (`[Fact p.Prime] [Algebra (ZMod p) k]`), $P_p = \mathrm{span}_k \{x^p \mid x \in L\}$ (`unsignedPrimePowerSubmodule`) and $\mathfrak{h}'_p = \overline{\mathfrak{g}}' + P_p$ (`unsignedPrimeTotalLieSubmodule`) satisfy $\left[L, \mathfrak{h}'_p\right] \subseteq \overline{\mathfrak{g}}'$ and $\left[\mathfrak{h}'_p, \mathfrak{h}'_p\right] \subseteq \overline{\mathfrak{g}}'$ via $\mathrm{ad}_{a^p} = (\mathrm{ad}_a)^p$ (Propositions 8.5–8.6).
  - **Theorem 8.10 (`adjoin_unsignedPrimeTotalLieSubmodule_eq_unsignedKernelSubalgebra`, `adjoin_unsignedPrimeTotalLieSubmodule_toSubmodule_eq_ker`)**: if $p$ is prime, $k$ is a commutative $\mathbb{F}_p$-algebra, and $L$ is free over $k$, then $(\mathfrak{h}'_p)^\star = \mathrm{Ker}(\mathbf{t}')$.
- **Section 9 — Symmetric-tensor eigenvalues and higher operators $\mathbf{t}'_N$**:
  - **Question / TODO 9.2**: $\mathbf{t}'$ acts as multiplication by $n$ on $(L^{\otimes n})^{\mathrm{sym}} \cdot \mathrm{Ker}(\mathbf{t}')$ over any commutative ring $k$ (`unsignedRandomToTop_eq_nsmul_of_mem_symmetric_mul_ker`), while $T(L) = T(L)^{\mathrm{sym}} \cdot \mathrm{Ker}(\mathbf{t}')$ fails over $k = \mathbb{Z}$, $L = \mathbb{Z}^2$ (`symmetricTensorSubmodule_mul_ker_ne_top_int`).
  - **Question / TODO 9.3**: higher operators $\mathbf{t}'_N$ (`higherUnsignedRandomToTop k L N`) moving $N$ tensorands with increasing indices to the front satisfy $\mathrm{Ker}(\mathbf{t}'_N) = \mathrm{Ker}((\pi_N \otimes \mathrm{id}) \circ \Delta)$ (`ker_higherUnsignedRandomToTop_eq_ker_rTensor_gradeProj_comul`); the joint kernel $K_N = \bigcap_{p=1}^N \mathrm{Ker}(\mathbf{t}'_p)$ forms a $k$-subalgebra (`higherJointKernelSubalgebra`) containing $\sum_{u > N} L'_u$ (`unsignedLieComponent_le_higherJointKernelSubmodule`); over any field $k$, $K_N$ is a Hopf subbialgebra (`isHopfSubbialgebra_higherJointKernelSubbialgebra`); and over any field $k$ of characteristic $0$, $K_N = (\sum_{u > N} L'_u)^\star$ (`higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt`).
  - Open research questions posed in Section 9 (extending free-module theorems to flat modules via Lazard's theorem in `TODO 9.1`, determining what salvage of Pang's decomposition holds over general torsionfree rings in `TODO 9.2`, and removing the field hypothesis from $K_N = (\sum_{u > N} L'_u)^\star$ in `TODO 9.3`) remain open questions rather than theorems proved in the paper.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (grading) & Section 6 (Def. 6.1) | `Papers/arxiv_1505_01201/Grading.lean` | `ℕ`-grading, `ZMod 2` parity coarsening `tensorParityGrading`, `adjoin_toSubmodule_eq_iSup_pow`, finite-basis reduction `exists_finset_mem_adjoin_basis` |
| Sections 2–4 & 7 (operator infrastructure) | `Papers/arxiv_1505_01201/HeadOperators.lean` | Head contraction $\mathbf{c}_g$ (`firstFactorContract`), slot insertion $\mathbf{i}_U$ (`secondSlotInsert`), `tensorHeadLift`, dual separation over free modules |
| Sections 2–3 & Eq. (3) | `Papers/arxiv_1505_01201/SignedOperators.lean` | `signedRandomToTop` ($\mathbf{t}$), `signedInteriorDeriv` ($\partial_g$), Propositions 3.2 and 3.3, graded product rule |
| Sections 4–5 | `Papers/arxiv_1505_01201/SignedLie.lean` | `scomm`, Proposition 4.2, `signedKernelSubalgebra` (Proposition 4.4), $L_i$, $\overline{\mathfrak{g}}$, $P$, $\mathfrak{h}$, Propositions 5.4, 5.6, and 5.7 |
| Section 6 | `Papers/arxiv_1505_01201/SignedKernel.lean` | Proposition 6.2, Lemmas 6.3–6.5, Theorem 6.6, Remark 6.7 Lundkvist counterexample |
| Section 7 (Defs. 7.1–7.2, Props. 7.3–7.4) | `Papers/arxiv_1505_01201/UnsignedOperators.lean` | `unsignedRandomToTop` ($\mathbf{t}'$), `unsignedInteriorDeriv` ($\partial'_g$), `unsignedInteriorDerivation`, joint-kernel characterization |
| Section 7 (Props. 7.5–7.11, Lemmas 7.12–7.13) | `Papers/arxiv_1505_01201/UnsignedLie.lean` | Commutators, `unsignedKernelSubalgebra`, $L'_i$, $\overline{\mathfrak{g}}'$, Lie subalgebras, `unsignedStepSubalgebra` |
| Section 7 (Lemma 7.14, Theorem 7.15) | `Papers/arxiv_1505_01201/UnsignedTorsionFree.lean` | Torsionfree derivation lemma, Theorem 7.15, `ℤ` witness and `ZMod 2` sharpness |
| Section 8 | `Papers/arxiv_1505_01201/UnsignedPositiveChar.lean` | $P_p$, $\mathfrak{h}'_p$, Propositions 8.2 and 8.5–8.7, Lemmas 8.8–8.9, Theorem 8.10, `ZMod 6` sharpness |
| Section 9 (TODO 9.2 & Hopf helpers) | `Papers/arxiv_1505_01201/HigherShuffle/Symmetric.lean` | `gradeProj`, `symmetricTensorComponent`, `symmetricTensorSubmodule`, eigenvalue action of $\mathbf{t}'$, `ℤ` failure counterexample, pure-word comultiplication |
| Section 9 (TODO 9.3) | `Papers/arxiv_1505_01201/HigherShuffle.lean` | `higherUnsignedRandomToTop` ($\mathbf{t}'_N$), $K_N$, Hopf subbialgebra structure over fields, Dynkin operator proof of $K_N = (\sum_{u > N} L'_u)^\star$ in characteristic $0$ |

## Source & Attribution

- **Title**: *The signed random-to-top operator on tensor space (draft)*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1505.01201 (`arXiv:1505.01201v2`); arXiv math.CO (2015, revised August 28, 2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
