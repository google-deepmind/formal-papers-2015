# Formalization of `arXiv:1512.03547v2`: *Graph Isomorphism in Quasipolynomial Time*

> This formalization is of [`arXiv:1512.03547v2`](https://arxiv.org/abs/1512.03547) (see [`formalization.yaml`](formalization.yaml)). Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of László Babai's *Graph Isomorphism in Quasipolynomial Time*
(`arXiv:1512.03547v2`), covering both the combinatorial/coherent-configuration foundations and the
core group-theoretic, divide-and-conquer, and quasipolynomial-recurrence results:

- **Twins and symmetrical sets (§2.4).** Weak/strong twin equivalence relations, characterization
  of symmetrical sets via `Sym(Ψ)` and `Alt(Ψ)`, Proposition 2.4.10 (`k + 2` pairwise weak twins
  in a `k`-ary relational structure are pairwise strong twins), Proposition 2.4.12 (independent
  sets in biregular digraphs), and a repaired Corollary 2.4.13 (symmetry defect of biregular
  digraphs for the sharp threshold `n ≥ 4, n ≠ 5`).
- **Classical coherent configurations (§2.5).** Vertex-color and degree awareness (`obs:vx-color`,
  `obs:deg-aware`), induced subconfigurations, homogeneous and bipartite connected components
  (`prop:CChomog`, `prop:CCbipartite`), contracting components (`lem:comp-neighborhood`,
  `lem:comp-otherside`, `lem:comp-otherside2`, `cor:contract`), and strong/weak twin
  characterizations, awareness, and equipartition (`obs:weakstrong`, `st-char`, `cor:st-aware`,
  `cor:st-equi`, `lem:wt-char`, `cor:wt-aware`, `cor:wt-equi`).
- **Hypergraphs (§2.6).** Random hypergraph support bound (Proposition 2.6.3), weak-is-strong
  (Proposition 2.6.4), skeleton existence (Proposition 2.6.6), proportion lemma (Proposition
  2.6.7), and the Skeleton Defect Lemma (Lemma 2.6.8).
- **Luks's framework and Cameron-to-Johnson (§3).** Weak Luks reduction (`prop:weakluks`), Chain
  Rule (`prop:chainrule`), Strong Luks reduction (`thm:strongluks`), Cameron parameter bounds,
  and the Cameron–Maróti structural reduction (`thm:cameron-to-johnson`).
- **Colored partitions (§5.1–5.2).** Colored `α`-partitions and canonical refinement to
  equipartitions (Proposition 5.1.3 and dominant-class observation), the binomial inequalities
  (Claim 5.2.4, Proposition 5.2.3, Corollary 5.2.5), a repaired Lemma 5.2.1 (effect of a coloring
  of `Γ` on `(Γ choose t)`), and Corollary 5.2.2.
- **Design Lemma and Local Guides (§6).** Fisher's inequality for BIBDs, primitivity and
  uniprimitivity of coherent configurations, monotonicity of `DL(α)`, the Design Lemma
  (`thm:design`), and Local Guides (`prop:localguide`).
- **Split-or-Johnson and Local-to-Global Symmetry (§7).** Resilience binomial inequalities and
  intact Johnson subscheme lifting (`lem:intact-subscheme`), bipartite twin equivalence and
  Semiregular Defect (`prop:semiregular-defect`), `Reduce-Part2-by-Color`, `lem:UPCC-to-bipartite`,
  `lem:contracting`, Exchange/augment (`lem:stepsym`), Local-to-Global Symmetry
  (`lem:local-to-global`), `obs:trace`, `cor:johnson-individualize`, UPCC Split-or-Johnson
  reduction (`thm:UPCC`), and the Extended Design Lemma (`thm:extended-design`).
- **Alternating quotients, Unaffected Stabilizer, and Main Structure Theorem (§8).** Simple
  quotient of a subdirect product (`lem:topfactor`), O'Nan–Scott–Aschbacher (`cor:onan`),
  primitive top quotient (`lem:prim-topquotient`), proper stabilizers (`lem:proper`, `lem:proper1`),
  the Unaffected Stabilizer Theorem (`thm:unaffected`), Affected Orbit Lemma (`prop:affected-orbit`,
  `cor:affected`), Observation 8.4.1 (`obs:unique`), and the Main Structure Theorem
  (`thm:altquotient`).
- **Verification of Top Action (§9).** Lifting (`prop:lifting`), TopAction1 (`prop:topaction`),
  TopAction2 (`cor:topaction`), and TopAction3 (`cor:topaction-aut`).
- **Local Certificates and Aggregation (§10).** Fullness and non-fullness certificates via beard
  iteration (`thm:local-certificates`), sideburn minimal-degree bound (`prop:mindeg5`), and
  `AggregateCertificates` (`thm:aggregate`).
- **Quasipolynomial Recurrence and Logical SI/GI/CI Reductions (§1.1, §12).** Master Algorithm
  recurrence (`eq:recurrence0`), quadratic-blowup corollary (`quasipoly_recurrence_quadratic`), and
  logical (`↔`) GI-to-SI and CI-to-SI reductions on `n^2` coordinates.

## Source & Attribution

- **Title**: *Graph Isomorphism in Quasipolynomial Time*
- **Author(s)**: László Babai
- **Copyright**: Copyright © 2015 the author(s) (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1512.03547> (`arXiv:1512.03547v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include
  statement repairs, which are documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Several theorems in this package are conditional on explicit hypotheses rather than proved unconditionally:

- **Group-theoretic / CFSG prerequisites (`Papers/arxiv_1512_03547/CFSGPrerequisites.lean`):**
  `ONanScottHyp`, `SchreierHyp`, `AltInvolvementGLHyp`, `JordanLiebeckHyp`, and `CameronMarotiHyp`
  are parameterized as `: Prop` hypotheses and threaded into `cor_onan`, `lem_prim_topquotient`,
  `thm_unaffected`, the `thm_altquotient_*` family, `lem_intact_subscheme`, `cor_intact`,
  `cor_topaction`, `thm_local_certificates`, `prop_mindeg5`, and `thm_cameron_to_johnson`.
- **Abstract `k`-dimensional WL interface (`Papers/arxiv_1512_03547/DesignLemma.lean`):**
  `thm_design` and `thm_extended_design` are proved over the abstract `KDimWLSystem` structure.
- **Split-or-Johnson reductions (`Papers/arxiv_1512_03547/SplitOrJohnson.lean`):**
  `thm_UPCC_of_bipartite` takes an explicit `hbip` hypothesis for the bipartite case, and
  `thm_extended_design` takes an explicit `hUPCC` hypothesis for the UPCC case.

## Scope

This formalization covers the mathematical core of `arXiv:1512.03547v2` across §§1.1, 2.4–2.6, 3,
5–10, and the logical reductions of §12. The five published CFSG / primitive permutation group
theorems cited by Babai (Liebeck–Praeger–Saxl O'Nan–Scott classification, Schreier's conjecture,
Wagner/Feit–Tits/Kleidman–Liebeck linear involvement bound, Jordan–Liebeck small-index
classification, and Cameron–Maróti primitive group order bound) are parameterized as explicit
`: Prop` hypotheses in `Papers/arxiv_1512_03547/CFSGPrerequisites.lean`, so the entire package is
self-contained against upstream `PaperLib`. Algorithmic runtime/complexity analyses (Turing-machine
models, Weisfeiler–Leman and Schreier–Sims / FHL subroutines, recursive call counts in §§3, 9–10,
`Procedure Align` in §11, the full proof of `thm:bipartite`, and the end-to-end runtime analysis of
§12) are not formalized; `thm:design` is proved over an abstract `Aut`-invariant `KDimWLSystem`
interface, while `thm_UPCC_of_bipartite` and `thm_extended_design` formalize the structural
reductions from `thm:bipartite` to `thm:UPCC` and from `thm:UPCC` to `thm:extended-design`,
respectively.

The formalized mathematical statements are faithful to the paper except for the repairs listed
under Formalization Notes. Two conventions apply:

- For the `ℕ`-valued bounds (§2.4, §5.2 binomial inequalities and Lemma 5.2.1, §8), inequalities
  between ratios are stated over `ℕ` with denominators cleared; for example, `x ≤ (2/3) y` is
  written `3 x ≤ 2 y`. Proposition 2.6.7 (`prop_proportion`) and Corollary 5.2.2
  (`cor_effect_on_tuples2`) are stated over `ℝ`.
- The *symmetry defect* (Definition 2.4.7) is the least `|T|` such that `Ω \ T` is weakly
  symmetrical. Lower bounds on it are stated as bounds on `|T|` for every such `T`
  (`IsDefectSet`).

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Definition 2.4.2 (twins) | `Papers.arxiv_1512_03547.StrongTwins`, `Papers.arxiv_1512_03547.WeakTwins` |
| Observation 2.4.3 (twin relations are equivalences) | `Papers.arxiv_1512_03547.strongTwins_equivalence`, `Papers.arxiv_1512_03547.weakTwins_equivalence` |
| Definition 2.4.5 (symmetrical sets) | `Papers.arxiv_1512_03547.StronglySymmetrical`, `Papers.arxiv_1512_03547.WeaklySymmetrical` |
| Observation 2.4.6 (`obs:weak-alt`) | `Papers.arxiv_1512_03547.stronglySymmetrical_iff`, `Papers.arxiv_1512_03547.weaklySymmetrical_iff` |
| Definition 2.4.7 (symmetry defect) | `Papers.arxiv_1512_03547.IsDefectSet` |
| §2.3 / Definition 2.4.8 (`def:rel-defect`), Definition 2.4.11, §2.6 (automorphisms of structures) | `Papers.arxiv_1512_03547.relAut`, `Papers.arxiv_1512_03547.digraphAut`, `Papers.arxiv_1512_03547.hypAut` |
| Proposition 2.4.10 (`prop:alt-sym`) | `Papers.arxiv_1512_03547.prop_alt_sym` |
| Proposition 2.4.12 (`prop:digraph-indep`) | `Papers.arxiv_1512_03547.prop_digraph_indep` |
| Corollary 2.4.13 (`cor:reg-defect`), repaired | `Papers.arxiv_1512_03547.cor_reg_defect` |
| Corollary 2.4.13, counterexample for `n = 5` | `Papers.arxiv_1512_03547.cor_reg_defect_counterexample` |
| Observations 2.5.2–2.5.3 (vertex color & degree awareness) | `Papers.arxiv_1512_03547.ClassicalCC.obs_vx_color_left`, `obs_vx_color_right`, `obs_deg_aware_out`, `obs_deg_aware_in` |
| Propositions 2.5.5, 2.5.7, 2.5.8 (induced, bipartite, homogeneous CCs) | `Papers.arxiv_1512_03547.ClassicalCC.induce`, `prop_CCbipartite`, `prop_CChomog` |
| Lemmas 2.5.9–2.5.11 & Corollary 2.5.12 (contraction; Corollary 2.5.12 follows from `lem_comp_neighborhood` and `lem_comp_otherside2`) | `Papers.arxiv_1512_03547.ClassicalCC.lem_comp_neighborhood`, `lem_comp_otherside`, `lem_comp_otherside2` |
| Observation 2.5.14, Lemma 2.5.15, Corollaries 2.5.16–2.5.17, Lemma 2.5.18, Corollaries 2.5.19–2.5.20 (twins in CCs) | `Papers.arxiv_1512_03547.ClassicalCC.obs_weakstrong`, `lem_st_char`, `cor_st_aware`, `cor_st_equi`, `lem_wt_char`, `cor_wt_aware`, `cor_wt_equi` |
| Proposition 2.6.3 (`prop:random-hyp`) | `Papers.arxiv_1512_03547.prop_random_hyp` |
| Proposition 2.6.4 (`prop:weak-is-strong`) | `Papers.arxiv_1512_03547.prop_weak_is_strong` |
| Proposition 2.6.6 (`prop:skeleton`) | `Papers.arxiv_1512_03547.prop_skeleton` |
| Proposition 2.6.7 (`prop:proportion`) | `Papers.arxiv_1512_03547.prop_proportion` |
| Lemma 2.6.8 (`lem:skeleton-defect`) | `Papers.arxiv_1512_03547.lem_skeleton_defect` |
| Proposition 5.1.3 (`prop:equipartition1`) & dominant-class observation | `Papers.arxiv_1512_03547.ColoredPartition.prop_equipartition1`, `obs_alpha_partition_of_equipartition` |
| Lemma 5.2.1(a) (`lem:effect-on-tuples`), repaired | `Papers.arxiv_1512_03547.lem_effect_on_tuples_a`, `Papers.arxiv_1512_03547.lem_effect_on_tuples_a_unique` |
| Lemma 5.2.1(a), counterexample without `t ≤ m/2` | `Papers.arxiv_1512_03547.lem_effect_on_tuples_a_counterexample` |
| Lemma 5.2.1(b) | `Papers.arxiv_1512_03547.lem_effect_on_tuples_b` |
| Corollary 5.2.2 (`cor:effect-on-tuples2`), repaired | `Papers.arxiv_1512_03547.cor_effect_on_tuples2` |
| Proposition 5.2.3 (`prop:binom-ineq`) | `Papers.arxiv_1512_03547.prop_binom_ineq` |
| Claim 5.2.4 (`claim:binom`) | `Papers.arxiv_1512_03547.claim_binom` |
| Corollary 5.2.5 (`cor:binom-ineq`) | `Papers.arxiv_1512_03547.cor_binom_ineq` |
| Section 7.1 resilience inequalities, intact subscheme (Lemma 7.1.2, Corollary 7.1.3 `[conditional]`) | `Papers.arxiv_1512_03547.choose_sub_ge_one_sub_mul`, `choose_ge_div_pow`, `lem_intact_subscheme_of_fixer`, `lem_intact_subscheme`, `cor_intact` |
| Proposition 7.2.6 (semiregular defect) & bipartite twin equivalence | `Papers.arxiv_1512_03547.obs_bip_twins_iff`, `prop_semiregular_defect` |
| Section 6.1–6.2 (Design Lemma `[conditional]`, Local Guide, Fisher's inequality) | `Papers.arxiv_1512_03547.fishers_inequality`, `thm_design_mono`, `thm_design`, `prop_localguide` |
| Section 7.3–7.10 (bipartite/UPCC/step-symmetry/local-to-global lemmas; reductions `[conditional]`) | `Papers.arxiv_1512_03547.lem_reduce_part2_by_color`, `lem_UPCC_to_bipartite`, `lem_contracting`, `lem_stepsym`, `lem_local_to_global`, `obs_trace`, `cor_johnson_individualize`, `thm_UPCC_of_bipartite`, `thm_extended_design` |
| Lemma 8.1.1 (top factor) | `Papers.arxiv_1512_03547.lem_topfactor` |
| Section 8.2 (O'Nan–Scott & primitive top quotient `[conditional]`) | `Papers.arxiv_1512_03547.cor_onan`, `lem_prim_topquotient` |
| Section 8.3 (Unaffected Stabilizers Theorem `[conditional]`, affected orbits) | `Papers.arxiv_1512_03547.lem_proper`, `lem_proper1`, `thm_unaffected`, `prop_affected_orbit`, `cor_affected` |
| Sections 8.4–8.5 (Main Structure Theorem (a)–(g) `[conditional]`, (g) repaired) | `Papers.arxiv_1512_03547.obs_unique`, `thm_altquotient_sandwich`, `thm_altquotient_affected_iff`, `thm_altquotient_orbit_card`, `thm_altquotient_unaffected`, `thm_altquotient_exists_affected`, `thm_altquotient_johnson`, `thm_altquotient_block_stabilizer`, `thm_altquotient_other_systems` |
| Section 9 (top-action lifting & characterizations; `cor_topaction` `[conditional]`) | `Papers.arxiv_1512_03547.prop_lifting`, `prop_topaction`, `cor_topaction`, `cor_topaction_aut` |
| Section 10 (Local Certificates, Aggregate Theorem; `thm_local_certificates`, `prop_mindeg5` `[conditional]`) | `Papers.arxiv_1512_03547.thm_local_certificates`, `prop_mindeg5`, `thm_aggregate` |
| Sections 1.1, 3, 12 (Weak/Strong Luks, Cameron–Maróti `[conditional]`, recurrence, GI/CI-to-SI) | `Papers.arxiv_1512_03547.prop_weakluks`, `prop_chainrule`, `thm_strongluks`, `prop_cameron_params`, `thm_cameron_to_johnson`, `quasipoly_recurrence`, `quasipoly_recurrence_quadratic`, `gi_reduces_to_si`, `ci_reduces_to_si` |

Non-vacuity witnesses for the theorems with custom predicates are in
`Papers/arxiv_1512_03547/NonVacuity.lean`.

## Formalization Notes

1. **Corollary 2.4.13 (`cor:reg-defect`) is false for `n = 5`.** The statement says that a
   nontrivial irreflexive biregular digraph with `n ≥ 4` vertices has relative symmetry defect
   `≥ 1/2`. A counterexample on 5 vertices is the disjoint union of the directed triangle
   `0 → 1 → 2 → 0` and the directed 2-cycle `3 ⇄ 4`:
   - all in- and out-degrees are `1`;
   - the digraph is nontrivial;
   - the 3-cycle `(0 1 2)` is an automorphism, so `{0, 1, 2}` is weakly symmetrical.

   Hence the symmetry defect is at most `2`, and `2/5 < 1/2`
   (`cor_reg_defect_counterexample`).

   The proof argues that a weakly symmetrical set `A` with `|A| ≥ 3` is independent in `X` or in
   its irreflexive complement, because `Alt(A) ≤ Aut(X)`. This fails for `|A| = 3`: there
   `Alt(A)` is cyclic of order 3, is not transitive on ordered pairs, and preserves a directed
   triangle. For `|A| ≥ 4` the argument is correct (`edge_transfer`). For `n ≥ 6` the case
   `|A| = 3` is harmless, since `3 ≤ n/2`, and for `n = 4` the case `|A| = 3` forces the unique
   vertex outside `A` to have out-degree `0` or `3`, contradicting nontriviality. We therefore
   prove the corollary for the sharp threshold `n ≥ 4` with `n ≠ 5` (`cor_reg_defect`). The paper
   applies the corollary in Section 10.2 (item 2b2).

2. **Proposition 2.4.10 (`prop:alt-sym`): gap in the proof; the statement is correct.** To show
   that the transposition `τ = (x y)` preserves a relation, the proof takes a tuple
   `x⃗ = (x₁, …, x_k)` and points `u ≠ v` of `Ψ \ {x₁, …, x_k}`, and uses `σ = (x y)(u v)`. If
   `x` or `y` does not occur in `x⃗`, then `u` or `v` may coincide with `x` or `y`, and `σ` is no
   longer a product of two disjoint transpositions. The gap is repaired as follows:
   - if neither `x` nor `y` occurs in `x⃗`, then `τ` fixes `x⃗`;
   - if exactly one of them occurs, say `x`, then the 3-cycle `(x y u)` with
     `u ∈ Ψ \ ({x₁, …, x_k} ∪ {y})` acts on `x⃗` as `τ` does;
   - if both occur, then `u, v ∉ {x, y}` automatically, and
     `(x y)(u v) = (x y u)(y u v)` is a product of two 3-cycles in `G`.

   Throughout, the needed 3-cycles on a weakly symmetrical set are obtained directly by
   conjugation (`WeaklySymmetrical.cyc3_mem`), without appealing to the generation of `Alt(Ψ)`.

3. **Lemma 5.2.1(a) (`lem:effect-on-tuples`) needs the hypothesis `t ≤ m/2`.** The lemma
   states that every color class of `(Γ choose t)` other than one of the sets
   `(Δ_i choose t)` has size at most `(2/3) |Φ|`. It does not assume `t ≤ m/2`, where
   `m = |Γ|`, but its proof goes through Proposition 5.2.3, which does. Without it the claim
   fails. Take `|Δ₁| = 3`, `|Δ₂| = 1` and `t = 3`: the class with color `(2, 1)` contains `3` of
   the `4` triples, and `3 > (2/3) · 4` (`lem_effect_on_tuples_a_counterexample`). We prove (a)
   under `t ≤ m/2` (`lem_effect_on_tuples_a`), together with the uniqueness of the exceptional
   class (`lem_effect_on_tuples_a_unique`).

   Instead of the paper's induction on `k`, the proof merges all color classes except one, using
   `∏ C(m_l, t_l) ≤ C(∑ m_l, ∑ t_l)`, and then applies Proposition 5.2.3 once. Corollary 5.2.2
   (`cor_effect_on_tuples2`) inherits the same `2 * t ≤ #Γ` hypothesis.

4. **Explicit boundary guards.** In Observation 2.4.6 (`obs:weak-alt`), `stronglySymmetrical_iff`
   makes the `|Ψ| ≥ 2` requirement from Definition 2.4.5 explicit. In Proposition 2.6.7
   (`prop:proportion`), `prop_proportion` includes `[Nonempty V]` to guard the division by `|V|`.

5. **Minor proof slip in Corollary 7.1.3 (in the proof of Corollary 7.1.3).** The proof writes
   `C(m - r, t) / C(m, t) ≥ (1 - r / m)^t > 1 - r t / m`. The intermediate inequality
   `C(m - r, t) / C(m, t) ≥ (1 - r / m)^t` is reversed (e.g., for `m = 4, r = 1, t = 2`,
   `C(3, 2) / C(4, 2) = 1/2 < 9/16 = (3/4)^2`, and in fact `C(m - r, t) / C(m, t) ≤ (1 - r / m)^t`
   by Lemma 5.2.1(b)). However, the final bound `C(m - r, t) / C(m, t) ≥ 1 - r t / m` is correct
   and is proved directly via Pascal's identity / union bound (`choose_sub_ge_one_sub_mul`).

6. **Generality.** Proposition 8.3.6 and Corollary 8.3.7 are stated for an arbitrary group action
   of `G` on `Ω`, not only for subgroups `G ≤ Sym(Ω)`. Lemma 8.1.1 describes the subdirect product
   `G ≤ K₁ × ⋯ × K_m` by surjections `G → K_i` with trivial common kernel. Proposition 2.6.4
   holds for arbitrary hypergraphs `H ⊆ 2^V`, as stated.

7. **Theorem 8.5.1(g) (`thm_altquotient_other_systems`) requires primitivity on `Ψ`.**
   Non-maximal block systems (for example, ordered pairs inside ordered triples) can share the
   kernel `ker φ` without having cardinality `C(k, t')`; `thm_altquotient_other_systems` makes
   the primitivity hypothesis `IsCoatom (stabilizer G C)` explicit.

8. **Scope & adjustments in `thm_cameron_to_johnson`, `cor_intact`, and `thm_aggregate`.**
   - `thm_cameron_to_johnson` exposes the `N`-equivariant imprimitivity projection
     `proj : Ω → Set.powersetCard (Fin k) t` and homomorphism `φ : N →* Perm (Fin k)` with
     `alternatingGroup (Fin k) ≤ φ.range` (in addition to `IsAltProductAction` and
     `N.index ≤ s! < |Ω|`), and corrects the source paper's `|G| ≥ 2^{1 + log₂ n}` typo to
     `|G| > n^{1 + log₂ n}`.
   - `cor_intact` states the `r`-parameterized form (`r * t ≤ ε * m`, `4 * (r + 1) ≤ m`,
     `r + t ≤ m`, `G.index < m.choose (r + 1)`) without the primitivity conclusion on `Γ`.
   - `thm_aggregate` (`AggregateOutcome`) formalizes the orbit-structure case split under an
     explicit `8 ≤ |Γ|` guard (excluding `|C| = 5` in Corollary 2.4.13) without Bochert's theorem,
     `prop_localguide` construction, or SI-size reduction.
