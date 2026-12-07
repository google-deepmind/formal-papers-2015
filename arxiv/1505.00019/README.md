# Another Solution to the Thue Problem of Non-Repeating Words (`arXiv:1505.00019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled-source statement discrepancies noted while formalizing Boris Zolotov,
*Another Solution to the Thue Problem of Non-Repeating Words* (`arXiv:1505.00019v1`,
`zolotov-another-solution.tex`), together with compiling Lean 4 counterexamples on canonical
carriers and the corresponding amended theorems.

### 1. Section 6, Lemma (0) (`arXiv:1505.00019v1`, `zolotov-another-solution.tex`, line 285)

- **Compiled statement**: *"A morphism $\varphi$ has a fixed point $\varphi^\infty(u)$ (where $u$
  is a letter) iff there exists a word $V$ such as $\varphi(u) = uV$."*
- **Note**: In Section 3 (lines 130–135), the fixed point $\varphi^\infty(A_1)$ is an
  *infinite* word $A$ extending every iterate $A_n = \varphi^n(A_1)$. Without requiring $|V| \ge 1$
  and unbounded iterate lengths $|\varphi^n(u)| \to \infty$, $\varphi(u) = uV$ is insufficient for
  generating an infinite fixed point via iteration:
  1. When $V$ is empty ($V = \varepsilon$), the $1$-uniform identity morphism `idMorphism1`
     ($0 \mapsto 0, 1 \mapsto 1, 2 \mapsto 2$) satisfies $\varphi(0) = 0 \cdot \varepsilon$, yet
     every iterate $\varphi^n(0)$ has length $1$.
  2. Even when $V$ is nonempty, the erasing morphism `erasingCounterexample`
     ($0 \mapsto 01, 1 \mapsto \varepsilon$) satisfies $\varphi(0) = 0 \cdot 1$, yet
     $|\varphi^n(0)| \le 2$ for every $n \in \mathbb{N}$.
- **Lean counterexamples**:
  - `Papers.arxiv_1505_00019.lemma0_counterexample_id` (`Defs.lean`)
  - `Papers.arxiv_1505_00019.lemma0_counterexample_erasing` (`Defs.lean`)
- **Amended statements**:
  - `Papers.arxiv_1505_00019.lemma0_repaired` (`Defs.lean`) characterizes prolongability of a
    general free-monoid endomorphism $\sigma$ at $u$ (`FreeMonoid.IsProlongableAt σ u`) as the
    existence of an infinite fixed point starting at $u$ together with unbounded iterate lengths.
  - `Papers.arxiv_1505_00019.lemma0_uniform` (`Defs.lean`) proves that for $L$-uniform morphisms
    with $2 \le L$, existence of an infinite fixed point matching all iterates $\varphi^m(u)$ is
    equivalent to $\varphi(u) = uV$ for some word $V$.

### 2. Section 6, Lemma (16) (`arXiv:1505.00019v1`, `zolotov-another-solution.tex`, lines 510–516)

- **Compiled statement**: *"When morphism $\varphi$ [$1 \mapsto 1221, 2 \mapsto 2332, 3 \mapsto
  3113$] is applied to a cubefree word, the image of this word does not contain any overlaps of
  the form $aXaXa$, where $|aX|$ is divisible by $4$."*
- **Note**: Pulling back an overlap of period $4d$ through the cyclic morphism `phi4`
  produces an *overlap* of period $d$ in the preimage word $w$, which need not be a cube. Indeed,
  $w = 12121$ (`[0, 1, 0, 1, 0]`) is cubefree, yet $\varphi(w)$ contains the overlap $aXaXa$ with
  $a = 1$ (`0`), $X = 2212332$ (`[1, 1, 0, 1, 2, 2, 1]`), and $|aX| = 8$ divisible by $4$.
- **Lean counterexample**: `Papers.arxiv_1505_00019.lemma16_counterexample`
  (`NewlyCreatedMorphisms.lean`).
- **Amended statements**:
  - `Papers.arxiv_1505_00019.lemma16_repaired_overlap` (`NewlyCreatedMorphisms.lean`) proves the
    overlap conclusion when $w$ is overlap-free (`w.IsOverlapFreeWord`).
  - `Papers.arxiv_1505_00019.lemma16_repaired_cube` (`NewlyCreatedMorphisms.lean`) proves the
    companion cube statement (lines 516) when $w$ is cubefree (`w.IsCubefreeWord`), which suffices
    for Theorem 4 (`Papers.arxiv_1505_00019.theorem4_phi4`).

### 3. Section 7, Propositions 2 and 3 (`arXiv:1505.00019v1`, `zolotov-another-solution.tex`, lines 665 & 681)

- **Compiled statements**:
  - Proposition 2 (line 665): *"Over the ternary alphabet there are no uniform overlap-free
    morphisms with rank 3."*
  - Proposition 3 (line 681): *"Over the ternary alphabet there are no uniform overlap-free
    morphisms with rank 4."*
- **Note**: Both proofs immediately assume at their first sentence (lines 667 and 683) that
  $\varphi$ is a *weakly squarefree* Thue morphism and invoke Lemma (25) (which requires weak
  squarefreeness). Without weak squarefreeness, both rank $3$ and rank $4$ admit uniform
  overlap-free Thue morphisms on the ternary alphabet:
  - Rank $3$: `cyclicShiftRank3` ($0 \mapsto 012, 1 \mapsto 120, 2 \mapsto 201$) is $3$-uniform,
    overlap-free, cubefree, and prolongable at $0$ (hence a Thue morphism).
  - Rank $4$: `phi4` ($0 \mapsto 0110, 1 \mapsto 1221, 2 \mapsto 2002$, already proved to be a Thue
    morphism in Theorem 4) is $4$-uniform and overlap-free.
- **Lean counterexamples**:
  - `Papers.arxiv_1505_00019.proposition2_counterexample_rank3` (`LowRankNonexistence.lean`)
  - `Papers.arxiv_1505_00019.proposition3_counterexample_rank4` (`LowRankNonexistence.lean`)
- **Amended statements**:
  - `Papers.arxiv_1505_00019.proposition2_repaired_rank3` (`LowRankNonexistence.lean`)
  - `Papers.arxiv_1505_00019.proposition3_repaired_rank4` (`LowRankNonexistence.lean`)
  Both prove that over any three-letter alphabet, no $3$-uniform (resp. $4$-uniform) morphism is
  simultaneously weakly squarefree and overlap-free, which directly yields Theorem 6
  (`theorem6_no_rank_lt_five`).

### 4. Section 9, Theorems 9, 10, and 11 at Rank $L = 1$ (`arXiv:1505.00019v1`, `zolotov-another-solution.tex`, lines 874, 927 & 932)

- **Compiled statements**:
  - Theorem 9 (line 874): *"... there are no uniform squarefree morphisms with a lower rank [than
    11]."*
  - Theorem 10 (line 927): *"Over the ternary alphabet there are no cyclic squarefree morphisms of
    a rank lower than 13."*
  - Theorem 11 (line 932): *"Over the ternary alphabet there are no morphisms of a rank lower than
    13 that are squarefree, cubefree and overlap-free at the same time."*
- **Note**: Section 3 (line 117) defines an $L$-uniform morphism for every positive integer
  $L \ge 1$. At $L = 1$, the identity morphism `idMorphism1` ($0 \mapsto 0, 1 \mapsto 1, 2 \mapsto
  2$) is $1$-uniform, squarefree, cubefree, overlap-free, and cyclic (though not a Thue morphism,
  since its iterate lengths equal $1$).
- **Lean counterexample**: `Papers.arxiv_1505_00019.idMorphism1_counterexample_rank1`
  (`OptimalRanks.lean`).
- **Amended statements**:
  - Imposing $2 \le L$: `theorem9_no_squarefree_lt_11`, `theorem10_no_cyclic_squarefree_lt_13`,
    and `theorem11_no_sf_cf_of_lt_13` (`OptimalRanks.lean`).
  - Imposing `FreeMonoid.IsThueMorphism φ.toEnd` for all positive $L \ge 1$:
    `theorem9_thue_no_squarefree_lt_11`, `theorem10_thue_no_cyclic_squarefree_lt_13`, and
    `theorem11_thue_no_sf_cf_of_lt_13` (`OptimalRanks.lean`).

### 5. Section 10 Examples Following Proposition (`arXiv:1505.00019v1`, `zolotov-another-solution.tex`, lines 998–1024)

- **Compiled text**:
  1. Lines 998–1000 state that the morphism $\varphi: a \mapsto abcab, b \mapsto acabcb, c \mapsto
     acbcacb$ generates an infinite squarefree word avoiding the three-letter combination $cbc$.
  2. Lines 1002–1024 present a $718$-letter ternary word claimed to be squarefree and to avoid both
     $aba$ and $bab$.
- **Discrepancies**:
  1. In $\varphi(c) = acbcacb$, the contiguous factor $cbc$ already appears at index $1$
     ($a\text{-}cbc\text{-}acb$), so any word containing $c$ (including $\varphi^2(a)$) has an
     image containing $cbc$. The Section 10 Proposition itself ("over the ternary alphabet there are
     squarefree words of any length without the three-letter combination $aba$") is valid and is
     proved constructively via the synchronizing $12$-uniform squarefree morphism `psi12`
     (`proposition_avoid_aba`).
  2. The printed $718$-letter word `zolotov718Word` has length $718$, is squarefree, and avoids
     $aba$, but contains $bab$ at $0$-based index $23$ (`...cacbabcbac...`).
- **Lean counterexamples and constructive proof**:
  - `Papers.arxiv_1505_00019.thue1912_c_image_contains_cbc` (`LetterCombinations.lean`)
  - `Papers.arxiv_1505_00019.zolotov718Word_contains_bab` (`LetterCombinations.lean`)
  - `Papers.arxiv_1505_00019.proposition_avoid_aba` (`LetterCombinations.lean`)

## Source & Attribution

- **Title**: *Another Solution to the Thue Problem of Non-Repeating Words*
- **Author(s)**: Boris Zolotov
- **Copyright**: Copyright © 2015 Boris Zolotov (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1505.00019 (`arXiv:1505.00019v1`); arXiv math.CO (2015-04-30)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, intermediate lemmas, propositions,
theorems, corollaries, remarks, and Appendix (B) classification table of Boris Zolotov's paper
*Another Solution to the Thue Problem of Non-Repeating Words* (`arXiv:1505.00019v1`) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorem axioms or unproved hypotheses.

All finite and infinite words, free-monoid endomorphisms, and uniform morphisms are stated on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`List α`, `ℕ → α`,
`Monoid.End (FreeMonoid α)`, `TauCeti.UniformMorphism L α`, `List.IsSquarefreeWord`,
`List.IsCubefreeWord`, `List.IsOverlapFreeWord`, `List.IsWeaklySquarefreeWord`, and their
infinite-word and morphism counterparts in
`PaperLib.Combinatorics.Words.{SquareFree,OverlapFree,WeakSquareFree,BlockSubstitution,SynchronizingMorphism}`),
and all paper-specific declarations reside inside `namespace Papers.arxiv_1505_00019`.

Where literal statements in `arXiv:1505.00019v1` omit edge-case hypotheses (such as `2 ≤ L` vs.
the trivial rank-`1` identity morphism `idMorphism1`, non-erasing growth in Lemma (0),
overlap-freeness vs. cubefreeness in Lemma (16), or weak squarefreeness in Propositions 2 and 3)
or contain concrete factor-avoidance discrepancies in Section 10 examples, both compiling
counterexamples on the canonical carriers and the sharp amended theorems are proved and
documented in `## Formalization Notes`. Section 11 (general historical commentary) and Appendix (A)
(an OCaml listing whose mathematical content is formalized directly in `Rank11Classification.lean`
and `OptimalRanks.lean`) contain no separate mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Results |
|:--- |:--- |:--- |
| Section 3, Section 6 Lemma (0), Section 9 symmetries | [`Defs.lean`](Papers/arxiv_1505_00019/Defs.lean) | Ternary cyclic shifts (`cycAdd1`, `cycSub1`, `wordAddOne`, `wordSubOne`), `IsCyclic` (`unique_letter_at`), `IsIncreasingWord`, `IsDecreasingWord`, `canonicalFragment`, symmetries `permLeft` / `permRight` / `revMorphism`, Lemma (0) counterexamples (`lemma0_counterexample_id`, `lemma0_counterexample_erasing`) & repairs (`lemma0_repaired`, `lemma0_uniform`), and base morphisms `phi5`, `phi4`, `phi3Prime` |
| Section 6 (Newly created morphisms) | [`NewlyCreatedMorphisms.lean`](Papers/arxiv_1505_00019/NewlyCreatedMorphisms.lean) | Lemmas (1)–(12), Theorems 1–3 & Remark for `phi5` (`theorem1_phi5`, `theorem2_phi5`, `theorem3_phi5`); Lemmas (13)–(17) (including `lemma16_counterexample` and `lemma16_repaired_overlap`), Theorem 4 & Remark for `phi4` (`theorem4_phi4`); Lemmas (18)–(22), Theorem 5 & Remark for `phi3Prime` (`theorem5_phi3Prime`) |
| Section 7 (Low-rank morphisms: Lemmas (23)–(25)) | [`LowRankStructure.lean`](Papers/arxiv_1505_00019/LowRankStructure.lean) | First/last-letter bijectivity (`lemma23`, `lemma23_uniform`), distinct initial/final adjacent pairs (`lemma24`, `lemma24_uniform`), and matching first/last letters (`lemma25`, `lemma25_uniform`) |
| Section 7 (Propositions 1–3, Lemma (26), Theorems 6–7) | [`LowRankNonexistence.lean`](Papers/arxiv_1505_00019/LowRankNonexistence.lean) | Rank-`2` overlap-free impossibility (`proposition1_rank2`), counterexamples & repaired weak-squarefree overlap-free impossibility at ranks `3` and `4` (`proposition2_repaired_rank3`, `proposition3_repaired_rank4`), ternary rank `< 5` bound (`theorem6_no_rank_lt_five`), and binary length-`5` & Thue impossibility (`lemma26_binary_bound`, `theorem7_binary_no_weakly_squarefree_thue`) |
| Section 8 (Weak squarefreeness: Lemmas (27)–(30), Theorem 8) | [`WeakSquarefreeness.lean`](Papers/arxiv_1505_00019/WeakSquarefreeness.lean) | `lemma27`–`lemma30` and `theorem8_cyclic_squarefree_isWeaklySquarefree` (every cyclic squarefree uniform ternary morphism is weakly squarefree) |
| Section 8 (Corollary & Remark) | [`LeechAndBinaryMorphisms.lean`](Papers/arxiv_1505_00019/LeechAndBinaryMorphisms.lean) | `corollary_leechMorphism` (Leech's `13`-uniform morphism is cubefree, overlap-free, squarefree, weakly squarefree, cyclic, and a Thue morphism, with repetition-avoiding infinite fixed point) and binary Remark (`isWeaklySquarefree_const01`, `not_isWeaklySquarefree_thueMorseMorphism`) |
| Section 9 Proposition & Appendix (B) | [`Rank11Classification.lean`](Papers/arxiv_1505_00019/Rank11Classification.lean) | Synchronizing squarefreeness of `rank11Gen1` (`(S₁, S₂) = (5, 6)`) and `rank11Gen2` (`(S₁, S₂) = (6, 7)`), `144`-element `appendixBRank11` table, disjoint `72 + 72` symmetry-orbit decomposition (`mem_appendixBRank11_iff_orbits`, `disjoint_orbits_rank11Gen`, `card_orbit_rank11Gen1`, `card_orbit_rank11Gen2`), and `isSquarefree_of_mem_appendixBRank11` |
| Section 9 (Theorems 9–11) | [`OptimalRanks.lean`](Papers/arxiv_1505_00019/OptimalRanks.lean) | Rank-`1` counterexample `idMorphism1_counterexample_rank1`, Theorem 9 (`theorem9_no_squarefree_lt_11`, `theorem9_iff_mem_appendixBRank11`, `theorem9_card_rank11`), Proposition (`proposition_rank11_classification`), Theorem 10 (`theorem10_no_cyclic_squarefree_lt_13`), and Theorem 11 (`theorem11_no_sf_cf_of_lt_13`) |
| Section 10 (Letter combinations in squarefree words) | [`LetterCombinations.lean`](Papers/arxiv_1505_00019/LetterCombinations.lean) | Theorem 12 (`theorem12`, witness `theorem12_witness`), Theorem 13 (`theorem13`, sharpened to `> 29` in `theorem13_sharp` with witness `theorem13_witness`), Proposition (`proposition_avoid_aba` via `psi12`), Remarks for `4 ≤ Fintype.card α`, and Section 10 factor checks (`thue1912_c_image_contains_cbc`, `zolotov718Word_contains_bab`) |
