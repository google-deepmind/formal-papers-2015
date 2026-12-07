# Hereditarily Rigid Relations (`arXiv:1505.02691v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, theorems, corollaries, examples, and
asymptotic bounds of *Hereditarily rigid relations* (`arXiv:1505.02691v1`, `arXiv:1505.02691v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or unproved assumptions.

## Formalization Notes

Source: Miguel Couceiro, Lucien Haddad, Maurice Pouzet, and Karsten Schölzel, *Hereditarily rigid
relations*, `arXiv:1505.02691v1` (`arXiv:1505.02691v1`, `main.tex`).

All standing conventions of the paper ($k \ge 2$, positive arity $h \ge 1$, $1 \le \ell \le k$, and
non-empty relations $\rho \subseteq \mathbf{k}^h$) are respected in the counterexamples below.

1. **Section 2, Lemma 8, item (1) (`main.tex`, lines 299–301)**
   - **Compiled statement**: For an $h$-ary relation $\rho$ on $\mathbf{k}$, $\ell \ge 1$,
     $Orb_{<\ell}(\rho):= \{x \circ i: i \in \beta_{<\ell}^h(\mathbf{k}) \cap \rho \text{ and }
     x \in \mathrm{Par}^{(1)}(\mathbf{k})\}$, and $\hat{\rho} := \rho \cup Orb_{<\ell}(\rho)$, item
     (1) asserts $\Omega_{<\ell}(\mathbf{k}) \cup \mathrm{pPol}^{(1)}\rho \subseteq
     \mathrm{pPol}^{(1)}\hat{\rho}$.
   - **Note**: The inclusion $\mathrm{pPol}^{(1)}\rho \subseteq \mathrm{pPol}^{(1)}\hat{\rho}$ holds
     unconditionally (`unaryPPol_subset_unaryPPol_hatRel`), and items (2), (3), and (4) of Lemma 8
     hold as stated (`hatRel_eq_self_of_isHereditarilyLRigid`,
     `unaryPPol_subset_omegaLT_of_hatRel_isHereditarilyLRigid`, `unaryPPol_eq_univ_of_lt`). However,
     $\Omega_{<\ell}(\mathbf{k}) \subseteq \mathrm{pPol}^{(1)}\hat{\rho}$ need not hold when $\rho$
     contains tuples of image size at least $\ell$ whose $(<\ell)$-valued unary images lie outside
     $\rho \cup Orb_{<\ell}(\rho)$:
     - For $k = 3$, $h = 2$, $\ell = 2$, and $\rho = \{(0, 1)\}$, $\beta_{<2}^2(\mathbf{3}) \cap
       \rho = \emptyset$, so $\hat{\rho} = \{(0, 1)\}$, while the constant map $x \mapsto 2$ lies in
       $\Omega_{<2}(\mathbf{3})$ and maps $(0, 1)$ to $(2, 2) \notin \hat{\rho}$
       (`not_omegaLT_subset_unaryPPol_hatRel_counterexample`).
     - Even when $\rho$ contains the full constant diagonal, for $k = 3$, $h = 3$, $\ell = 3$, and
       $\rho = \{(0,0,0), (1,1,1), (2,2,2), (0,1,2)\}$, we have $\hat{\rho} = \rho$, while
       $(0 \mapsto 0, 1 \mapsto 0, 2 \mapsto 1) \in \Omega_{<3}(\mathbf{3})$ maps $(0,1,2)$ to
       $(0,0,1) \notin \hat{\rho}$ (`not_omegaLT_subset_unaryPPol_hatRel_diag_counterexample`).
   - **Formalization**: In `OrbitAndPsiReduction.lean`, we prove the unconditional version with
     $\rho \cup \beta_{<\ell}^h(\mathbf{k})$ (`omegaLT_union_unaryPPol_subset_betaLT_union`), the
     exact characterization for $\hat{\rho}$ (`omegaLT_union_unaryPPol_subset_hatRel_iff`), and the
     $\ell = 2$ sufficient condition when $\rho$ meets the diagonal
     (`omegaLT_two_union_unaryPPol_subset_hatRel_of_exists_diag`).

2. **Section 2, Theorem 19 (`main.tex`, lines 441–444)**
   - **Compiled statement**: Asserts that if $\rho$ is hereditarily $\ell$-rigid then
     $\mathcal{T} := \{T_\rho^\ell(\vec{x}) \mid \vec{x} \in \beta_\ell^\ell(\mathbf{k})\}$ is an
     antichain under set inclusion, and that the converse holds provided
     $\Omega_{<\ell}(\mathbf{k}) \subseteq \mathrm{pPol}^{(1)}\rho$.
   - **Note**: As used in the paper's proof (line 444) and in Corollary 20 (lines 455–458),
     hereditary $\ell$-rigidity implies both that $\mathcal{T}$ is an antichain and
     that $\vec{x} \mapsto T_\rho^\ell(\vec{x})$ is injective on $\beta_\ell^\ell(\mathbf{k})$
     (i.e. the indexed family $(T_\rho^\ell(\vec{x}))_{\vec{x} \in \beta_\ell^\ell(\mathbf{k})}$ is
     pairwise incomparable). If $\mathcal{T}$ is read as an unindexed set of subsets without
     injectivity of $T_\rho^\ell$, the converse does not hold: for $k = 2$, $h = 2$, $\ell = 2$, and
     $\rho = \mathbf{2}^2$, $\rho$ is non-empty, $\Omega_{<2}(\mathbf{2}) \subseteq
     \mathrm{pPol}^{(1)}\rho$, and $\mathcal{T} = \{\beta_2^2([2])\}$ is a singleton antichain, yet
     transposition $0 \leftrightarrow 1$ preserves $\rho$, so $\rho$ is not hereditarily $2$-rigid
     (`not_isHereditarilyLRigid_of_unindexed_antichain_counterexample`).
   - **Formalization**: In `AntichainCharacterization.lean`, we prove both the forward
     antichain-plus-injectivity theorem (`traceFinset_antichain_and_injOn_of_isHereditarilyLRigid`)
     and the exact equivalence under $\Omega_{<\ell}(\mathbf{k}) \subseteq \mathrm{pPol}^{(1)}\rho$
     (`isHereditarilyLRigid_iff_traceFinset_antichain_injOn` and
     `isHereditarilyLRigid_iff_forall_traceSet_subset`).

3. **Section 4, Theorem 23 (`main.tex`, lines 516–520)**
   - **Compiled statement**: Defines $r(\ell, h)$ as the maximum cardinality of $h$-ary hereditarily
     $\ell$-rigid relations and writes
     $\binom{s(h, \ell) - \ell!}{(s(h, \ell) - \ell!)/2} \le r(\ell, h) \le
     \binom{s(h, \ell)}{s(h, \ell)/2}$.
   - **Note**: Throughout Sections 2–4 (line 279; Corollary 20, lines 455–458; Theorem 21,
     lines 474–479; and Corollary 22, lines 507–511), the upper and
     lower binomial expressions bound the falling factorial $k^{\underline{\ell}}$ of the domain
     cardinality $k = |\mathbf{k}|$, rather than $k$ itself. For $\ell = 3$ and $h = 4$,
     $s(4, 3) = 36$, $\binom{30}{15} = 155{,}117{,}520$, and $\binom{36}{18} = 9{,}075{,}135{,}300$,
     so any $4$-ary hereditarily $3$-rigid relation on $\mathbf{k}$ satisfies $k(k - 1)(k - 2) \le
     \binom{36}{18}$, giving $k \le 2086 < \binom{30}{15}$
     (`not_lower_le_maxRigidDomainSize_three_four`). (Under the alternative reading of $|{\rho}|$ as
     tuple count in $\mathbf{k}^h$, $|{\rho}|$ can strictly exceed $\binom{s(h, \ell)}{s(h, \ell)/2}$,
     as verified in `exists_rigid_relation_card_gt_upper_bound`.)
   - **Formalization**: In `HigherRigid.lean`, for $2 \le \ell \le h$ and $r(\ell, h)$ defined
     as the maximum domain size $k$ (`maxRigidDomainSize l h`), we prove the exact restored
     falling-factorial inequality
     $\binom{s(h, \ell) - \ell!}{(s(h, \ell) - \ell!)/2} < r(\ell, h)^{\underline{\ell}} \le
     \binom{s(h, \ell)}{s(h, \ell)/2}$ (`maxRigidDomainSize_descFactorial_sandwich`) as well as
     $\binom{s(h, \ell) - \ell!}{(s(h, \ell) - \ell!)/2} < \binom{r(\ell, h) + 1}{\ell}$
     (`maxRigidDomainSize_descFactorial_bounds`), together with the Stirling central-binomial
     asymptotics and the limit ratio $1 / 2^{\ell!}$ of lines 520–525
     (`tendsto_lower_div_upper_centralBinom_surjCount`).

4. **Section 5, Example 28 (`main.tex`, lines 626–629)**
   - **Compiled statement**: Writes $\mathcal{F}^{(2)} = \{\{(0, 0), (1, 1), (1, 0)\}\}$.
   - **Note**: By the preceding definition $v_t^h = (1, \dots, 1, 0, \dots, 0)$,
     $\Delta_t^h = \mathbf{2}^h \setminus \{v_t^h\}$, and $\mathcal{F}^{(h)} = \{\Delta_1^h, \dots,
     \Delta_{h-1}^h\}$ (lines 615–617, and Example 29 at line 643 noting $\mathrm{pPol}(\Delta_1^2) =
     \mathrm{pPol}(\le)$), $v_1^2 = (1, 0)$ so $\Delta_1^2 = \{(0, 0), (0, 1), (1, 1)\}$ and
     $\mathcal{F}^{(2)} = \{\{(0, 0), (0, 1), (1, 1)\}\}$ (`deltaRel_one_two_eq_le`,
     `not_mem_deltaRel_one_two`, `familyF_two_eq`, `printed_set_not_mem_familyF_two`). Both
     complements have identical partial polymorphism clones by coordinate transposition
     (`pPol_deltaRel_one_two_eq`), so no downstream argument is affected.

## Source & Attribution

- **Title**: *Hereditarily rigid relations*
- **Author(s)**: Miguel Couceiro, Lucien Haddad, Maurice Pouzet, Karsten Schölzel
- **Copyright**: Copyright © 2015 Miguel Couceiro, Lucien Haddad, Maurice Pouzet, Karsten Schölzel (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1505.02691 (`arXiv:1505.02691v1`, `arXiv:1505.02691v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All results are formalized under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), building on total and partial clone and relational polymorphism foundations in
`PaperLib.Algebra.Clone.Basic`, `PaperLib.Algebra.Clone.FinitelyRelated`,
`PaperLib.Algebra.Clone.AlgebraicGeometry`, and `PaperLib.Algebra.Universal.PartialClone`,
Sperner's theorem and equality characterization in `PaperLib.Combinatorics.SetFamily.Sperner`,
and Stirling/surjection identities in `PaperLib.Combinatorics.Enumerative.Twelvefold`. Statement
discrepancies in Section 2 (Lemma 8(1), `main.tex` L301; Theorem 19, L441–444), Section 4
(Theorem 23, `main.tex` L516–520), and Section 5 (Example 28, `main.tex` L627) are documented with
counterexamples and sharp repaired statements in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_1505_02691/Defs.lean`: Section 1 definitions (`omegaLT`, `IsHereditarilyLRigid`,
  `IsHereditarilyRigid`, `IsHereditarilyStronglyRigidFamily`, `IsHereditarilyStronglyRigid`, plus
  classical total-function rigidity predicates on `Clone.polRel` and `Clone.constClone`), Remarks
  1–2, non-existence of hereditarily $1$-rigid relations (Proposition 5,
  `not_isHereditarilyLRigid_one`), diagonal containment, Sperner's theorem (Theorem 7), tuple image
  stratification (`betaEq`, `betaLT`), and surjection counts (`surjCount`,
  `surjCount_eq_alternating_sum`).
- `Papers/arxiv_1505_02691/OrbitAndPsiReduction.lean`: Section 2 orbit extension $Orb_{<\ell}(\rho)$
  and $\hat{\rho}$ (`orbLT`, `hatRel`, Lemma 8), arity lower bound $h \ge \ell$ (Corollary 9,
  `le_arity_of_isHereditarilyLRigid`), boundary class $\Psi_\ell(\mathbf{k})$ (`psiClass`), domain
  witness (Lemma 10), $\ell$-element domain reduction (Lemma 11,
  `mem_omegaLT_of_subfunction_card_eq`), and the disjointness characterization (Theorem 12,
  `isHereditarilyLRigid_iff_disjoint_psiClass`).
- `Papers/arxiv_1505_02691/AntichainCharacterization.lean`: Section 2 trace maps $T_\rho^\ell$
  (`traceSet`, `traceFinset`, Definition 13), synthesized relations $\rho_T$ (`rhoFromT`,
  Definitions 14–15), permutation compatibility (Proposition 16, `mem_traceSet_comp_perm_iff`),
  partial bijections $F_{\vec{x} \to \vec{y}}$ (`partialBij`, Definition 17), trace inclusion
  (Lemma 18), the indexed antichain characterization (Theorem 19,
  `isHereditarilyLRigid_iff_traceFinset_antichain_injOn`), trace reconstruction
  (`isHereditarilyLRigid_rhoFromT`), and the Sperner upper bound
  $k^{\underline{\ell}} \le \binom{s(h, \ell)}{\lfloor s(h, \ell)/2 \rfloor}$ (Corollary 20,
  `descFactorial_le_centralBinom_surjCount`).
- `Papers/arxiv_1505_02691/TwoRigid.lean`: Section 3 exact existence criterion for hereditarily
  $2$-rigid relations $k(k - 1) \le \binom{2^h - 2}{2^{h - 1} - 1}$ (Theorem 21,
  `exists_isHereditarilyRigid_iff`), explicit thresholds for $h = 1, 2, 3, 4, 5$
  ($0, 2, 5, 59, 12455$), and Stirling double-exponential asymptotics
  (`tendsto_twoRigid_bound_div_stirling`, `tendsto_sqrt_twoRigid_bound_div_stirling`).
- `Papers/arxiv_1505_02691/HigherRigid.lean`: Section 4 free $\mathfrak{S}_\ell$-orbit construction
  for $\ell \ge 3$ (Corollary 22, `exists_isHereditarilyLRigid_of_descFactorial_le`), maximum
  domain size $r(\ell, h)$ (`maxRigidDomainSize`), sharp falling-factorial bounds (Theorem 23,
  `maxRigidDomainSize_descFactorial_sandwich`, `maxRigidDomainSize_descFactorial_bounds`), and
  Stirling/central-binomial asymptotic ratio $1 / 2^{\ell!}$
  (`tendsto_lower_div_upper_centralBinom_surjCount`).
- `Papers/arxiv_1505_02691/StronglyRigid.lean`: Section 5 witness operations $\phi_n$ (`phiOp`,
  Lemma 24), non-existence of finite hereditarily strongly rigid families (Corollary 25, Theorem 26,
  `not_isHereditarilyStronglyRigidFamily_of_finite`), Boolean threshold relations $\Delta_t^h$
  (`deltaRel`) and families $\mathcal{F}^{(h)}$ (`familyF`, `pPolFamilyF`, Examples 28–29),
  maximality of $\mathrm{pPol}(\Delta_1^2)$ on $\mathbf{2}$, strict descending polymorphism chains
  (Lemma 30, Remark 31, Corollaries 32–33), non-projection separation (Lemma 34), and the infinite
  hereditarily strongly rigid families $\bigcup_{h \ge 2} \mathcal{F}^{(h)}$ (Theorem 35,
  `iInter_pPolFamilyF_eq_generated_const`, `isHereditarilyStronglyRigidFamily_allDelta`) and
  $\{\Delta_n^{2n}\}$ (Remark 36, `iInter_pPol_deltaRel_two_mul_eq_generated_const`,
  `isHereditarilyStronglyRigidFamily_deltaTwoMul`,
  `isHereditarilyStronglyRigidFamily_deltaTwoMul_pos`).
