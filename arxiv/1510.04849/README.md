# Using Duality in Circuit Complexity (`arXiv:1510.04849`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Using Duality in Circuit Complexity* by Silke Czarnetzki and Andreas Krebs (`arXiv:1510.04849`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All compiled definitions, lemmas, theorems, and corollaries of `paper_long.tex` (Sections 2–8) are formalized under `namespace Papers.arxiv_1510_04849` across 12 Lean 4 modules under `Papers/arxiv_1510_04849/` (with `Papers/arxiv_1510_04849/Completeness.lean` transitively re-exporting the full development). Seven compiled statements require mild side hypotheses or sharpened formulations relative to the literal preprint wording; each is documented in [Formalization Notes](#formalization-notes) with a public compiling counterexample theorem (proved strictly under standard Lean axioms) together with the sharp repaired theorem and all downstream proofs.

## Source & Attribution

- **Title**: *Using Duality in Circuit Complexity*
- **Author(s)**: Silke Czarnetzki, Andreas Krebs
- **Copyright**: © 2015 Silke Czarnetzki and Andreas Krebs
- **Source**: https://arxiv.org/abs/1510.04849 (`arXiv:1510.04849v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1510_04849/StoneDuality.lean` | Stone spaces, GGP equational duality, ultrafilter pullbacks |
| `Papers/arxiv_1510_04849/Varieties.lean` | Finite monoid/language varieties, Eilenberg correspondence, `J₁`, `GCom`, `Com` |
| `Papers/arxiv_1510_04849/ProfiniteMonoid.lean` | Free profinite monoid `Â`, Almeida's theorem, Pippenger `Â ≃ₜ S(Reg)` |
| `Papers/arxiv_1510_04849/ProfiniteIdentities.lean` | Profinite identities, Reiterman's theorem, profinite `ω`-powers |
| `Papers/arxiv_1510_04849/Redei.lean` | Rédei's finite generation theorem for additive congruences on `A →₀ ℕ` |
| `Papers/arxiv_1510_04849/Circuits.lean` | Boolean bases, word circuits (via `Cslib.Computability.Circuit.Basic`), constant-size families |
| `Papers/arxiv_1510_04849/BlockProduct.lean` | Finite partitions of `ℕ²`, `ℕ`-transductions, block product `V ⊡ P_arb` |
| `Papers/arxiv_1510_04849/BlockProductCircuits.lean` | Equivalence between constant-size circuits and `V ⊡ P_arb` |
| `Papers/arxiv_1510_04849/Soundness.lean` | Substitution maps, Stone-dual block-product equations, soundness, `CC⁰`/`AC⁰`/`ACC⁰` separations |
| `Papers/arxiv_1510_04849/SwapRelation.lean` | Position-swapping relation `R_L`, finite-index refinement, permutation invariance |
| `Papers/arxiv_1510_04849/HomEnumeration.lean` | `HomV` enumeration, common-prefix extraction, slice substitution identities |
| `Papers/arxiv_1510_04849/Completeness.lean` | Completeness, Theorem `thm:main`, trivial-variety witness, joint non-vacuity |

Upstream `Cslib` carriers reused directly:
- `Cslib.Computability.Circuit.Basic` (`Circuit.Program`, `Circuit.Line`, `Circuit.Signature`)
- `Cslib.Computability.Languages.RegularLanguage` and `Cslib.Computability.Languages.SyntacticMonoid`

## Source-to-Lean Coverage

| Source (`paper_long.tex`) | Lean declaration(s) in `Papers.arxiv_1510_04849` |
| :--- | :--- |
| §2.1 Eilenberg's theorem (L231–233) | `eilenbergEquiv`, `languagesToMonoids_monoidsToLanguages`, `monoidsToLanguages_languagesToMonoids` |
| §2.2 Circuits over words (L241–271) | `BoolFun`, `BoolFunFamily`, `Base`, `WordCircuit`, `WordCircuitFamily`, `InConstSizeCircuits` |
| §2.3 Compactness & Almeida (L324–346) | `compact_firstCountable_tendsto_subseq`, `FreeProfiniteMonoid`, `isRegular_iff_isClopen_closure` |
| §2.4 `lem:partitionimappendix`, `AhatSReg` (L371–400) | `StoneSpace.exists_mem_of_finite_partition`, `FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg` |
| §2.5 GGP & Reiterman (L461–475) | `mem_booleanSubalgebra_iff_equations`, `mem_regularSubalgebra_iff_profiniteEquations`, `reiterman_languageVariety` |
| §3 Bases & `lem:circuitlemma` (L488–540) | `langToBoolFunFamily`, `LanguageVariety`, `baseOfVariety`, `lem_circuitlemma_iff` |
| §4 Block product & `lem:taucircuit` (L567–582) | `FinPartition`, `natTransduction`, `blockProduct`, `lem_taucircuit_iff` |
| §5 `lem:projection`, `lem:equations` (L600–650) | `StoneSpace`, `SatisfiesEq`, `StoneSpace.proj_eq_iff`, `satisfiesBlockProductEq_iff` |
| §6 `thm:main` & Corollary (L707–747) | `theorem_main`, `mem_blockProduct_iff_satisfiesBlockProductEq`, `mem_constSizeCircuits_iff_satisfiesBlockProductEq`, `corollary_constSize_separations` |
| §7 Soundness (L783–845) | `ValidSubstDomain`, `substWord`, `betaContentPos`, `BlockProductEq`, `blockProduct_soundness` |
| §8 `lemma:pullback`, `lemma:addPullback` (L863–886) | `ultrafilterMap_eq_iff_pullback_subset`, `isFilterBase_pullback_insert` |
| §8 `theorem:contPos` (L892–903) | `theorem_contPos` |
| §8 `lemma:finIndex`, `corollary:finIndex` (L913–960) | `swapRel`, `lemma_finIndex`, `corollary_finIndex` |
| §8 Common hom & `corollary:subSeq` (L969–986) | `exists_common_hom_prefix`, `corollary_subSeq` |
| §8 `lemma:exPhn`, `lemma:exhn` (L998–1066) | `lemma_exPhn`, `lemma_exhn` |
| §8 Completeness (L1091–1093) | `blockProduct_completeness`, `main_theorems_nonvacuity` |

## Formalization Notes

During formalization of `paper_long.tex` (`arXiv:1510.04849`), seven statements needed side conditions or sharpened formulations compared to the literal preprint text. Every note below is accompanied by a public compiling counterexample theorem under standard Lean axioms and a sharp repaired theorem used throughout the formalization.

1. **Sequential compactness (`paper_long.tex:324-326`, `arXiv:1510.04849`)**:
   - The preliminary statement claims that every sequence in any compact topological space has a convergent subsequence.
   - **Counterexample**: `Papers.arxiv_1510_04849.compact_not_seqCompact_counterexample` constructs the compact Hausdorff space `Set ℕ → Bool` and the sequence `n ↦ (S ↦ decide (n ∈ S))`, which admits no convergent subsequence.
   - **Repair**: `Papers.arxiv_1510_04849.compact_firstCountable_tendsto_subseq` adds `[FirstCountableTopology Ω]`, which covers all compact metrizable spaces (including `FreeProfiniteMonoid A`).

2. **Circuit normalization and block-product equivalence (`lem:circuitlemma` at `paper_long.tex:538-540` and `lem:taucircuit` at `paper_long.tex:580-582`, `arXiv:1510.04849`)**:
   - Both lemmas state that for every commutative variety `V`, constant-size circuits over the base generated by `V` coincide with constant-size layered circuits and with `(V ⊡ P_arb)_A`.
   - **Counterexamples**: For the commutative variety `varAb2` of finite elementary abelian 2-groups (`x^2 = 1`), every Boolean function in `baseOfVariety (monoidsToLanguages varAb2)` is affine over `GF(2)`, so constant-size circuits over `varAb2` cannot compute `langFirstTwoTrue = {w | 2 ≤ |w| ∧ w[0] = true ∧ w[1] = true}`, which belongs to `(varAb2 ⊡ P_arb)_Bool`. Formalized in `Papers.arxiv_1510_04849.lem_circuitlemma_counterexample_ab2` and `Papers.arxiv_1510_04849.lem_taucircuit_counterexample_ab2`.
   - **Sharp repair**: `Papers.arxiv_1510_04849.lem_circuitlemma_iff` and `Papers.arxiv_1510_04849.lem_taucircuit_iff` show the equivalence holds whenever `V.HasNonInvolution` (i.e., `V` contains a finite monoid with an element `x` satisfying `x^2 ≠ 1`, yielding binary `AND` and `OR` gates in the base), which covers `varJ1`, `varGCom`, `varJ1JoinGCom`, and `varCom`.

3. **Singleton characterization of `βπ_c(γ)` (`theorem:contPos` at `paper_long.tex:892-903`, `arXiv:1510.04849`)**:
   - The second equivalence asserts that `βπ_c(γ) = {α}` for some `α` iff for every finite partition `D` of `ℕ²`, the set of tuples whose position list is monochromatic under `D` belongs to `γ`.
   - **Counterexample**: `Papers.arxiv_1510_04849.theorem_contPos_counterexample_nil` takes a principal ultrafilter on a tuple with empty position list `[]`: monochromaticity holds vacuously for every `D`, while `betaContentPos γ = ∅` is not a singleton.
   - **Repair**: `Papers.arxiv_1510_04849.theorem_contPos` adds the hypothesis `{t | t.2.2 ≠ []} ∈ γ`, which holds in every application in Sections 7–8.

4. **Position-swapping relation `R_L` and `lemma:finIndex` (`paper_long.tex:859, 913-915`, `arXiv:1510.04849`)**:
   - In `paper_long.tex:859`, `(i, j) R_L (i', j')` quantifies over all words `w` of length `≥ max(i, i') + 1` rather than words of exact length `i + j + 1`.
   - **Counterexample**: `Papers.arxiv_1510_04849.lemma_finIndex_literal_counterexample` exhibits `L = {w ∈ Bool* | ∃ k ≥ 1, |w| = 2k ∧ w[k] = true ∧ ∀ j ≠ k, w[j] = false} ∈ (J₁ ⊡ P_arb)_Bool`: under the literal definition `swapRelLiteral L`, no finite partition of `ℕ²` refines `R_L`.
   - **Repair**: `Papers.arxiv_1510_04849.swapRel` restricts the swap equivalence on `(i, j)` and `(i', j')` (with `i + j = i' + j'`) to words of exact length `i + j + 1`, matching the coordinate encoding `(pos, |w| - 1 - pos)`, yielding `Papers.arxiv_1510_04849.lemma_finIndex` and `Papers.arxiv_1510_04849.corollary_finIndex`.

5. **Index bound in `corollary:subSeq` (`paper_long.tex:982-986`, `arXiv:1510.04849`)**:
   - The literal statement requires `h_i(s_{m_n}) = h_i(t_{m_n})` for all `i ≤ m_n` (bounded by the subsequence value `m_n`) rather than `i ≤ n`.
   - **Counterexample**: `Papers.arxiv_1510_04849.corollary_subSeq_literal_counterexample` constructs for `V = varCom` and any decoding `decode : ℕ → ℕ × HomV varCom Bool` a sequence of cyclic-group homomorphisms `h_k` into `ZMod ((decode k).2.card! + 1)` separating `s_k` and `t_k` at every index `k`, ruling out `i = m_n`.
   - **Repair**: `Papers.arxiv_1510_04849.corollary_subSeq` proves the bound `∀ i ≤ n`, which suffices for the compactness argument.

6. **Slice-size vs. word-length bound in `lemma:exPhn` and `lemma:exhn` (`paper_long.tex:998-1008, 1061-1066`, `arXiv:1510.04849`)**:
   - Both lemmas state that for an infinite class `P` of a finite partition `D ⊆ R_L`, a sufficiently large word-length threshold `|s| = |t| ≥ n` forces a single `V`-morphism on `P` (or on `D`) to determine membership in `L`.
   - **Counterexample**: `Papers.arxiv_1510_04849.lemma_exPhn_and_exhn_literal_counterexample` takes `V = varJ1`, `L = {w ∈ Bool* | |w| ≥ 3 ∧ (w.take 3).count true = 2} ∈ (J₁ ⊡ P_arb)_Bool`, and the infinite class `P = {(i, j) | i < 3 ∧ i + j + 1 ≥ 3}`. For every word length `k ≥ 3`, the slice `P[k]` has size `3`, and `110 · 0^{k-3} ∈ L` vs. `100 · 0^{k-3} ∉ L` cannot be separated by any `J₁`-morphism regardless of how large `k` is.
   - **Repair**: `Papers.arxiv_1510_04849.lemma_exPhn` replaces the word-length bound `n ≤ |s|` by the slice-size bound `K ≤ (posSlice s.length P).length` (proved via Rédei's theorem, Pigeonhole, and ultrafilter compactness), and `Papers.arxiv_1510_04849.lemma_exhn` refines `D` to a finite partition `D'` separating unbounded slices from slices of size `< K` split into singleton positions per length, yielding completeness without loss of generality.

7. **Nontriviality of `V` in `thm:main` and completeness (`paper_long.tex:707-718, 1091-1093`, `arXiv:1510.04849`)**:
   - Completeness states that every language satisfying the block-product equations for `V` lies in `(V ⊡ P_arb)_A`.
   - **Counterexample**: `Papers.arxiv_1510_04849.theorem_main_trivial_variety_counterexample` shows that for the trivial variety `varTriv`, `(varTriv ⊡ P_arb)_Bool` contains only `∅` and `univ`, so `{[]}` does not belong to `(varTriv ⊡ P_arb)_Bool` even though `{[]}` satisfies every equation in `BlockProductEq (monoidsToLanguages varTriv) Bool` (as substitutions preserve word length).
   - **Repair**: `Papers.arxiv_1510_04849.blockProduct_completeness`, `Papers.arxiv_1510_04849.theorem_main`, and `Papers.arxiv_1510_04849.mem_blockProduct_iff_satisfiesBlockProductEq` assume `V.IsNontrivial` (satisfied by every variety containing a monoid with at least two elements, including `varAb2`, `varJ1`, `varGCom`, `varJ1JoinGCom`, and `varCom`). Combined with `lem_taucircuit_iff`, `Papers.arxiv_1510_04849.mem_constSizeCircuits_iff_satisfiesBlockProductEq` characterizes constant-size circuits over `V` whenever `V.HasNonInvolution`.
