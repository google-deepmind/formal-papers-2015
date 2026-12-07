# Formalization of *Realizability Toposes from Specifications* (`arXiv:1504.06565v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a Lean 4 formalization of Jonas Frey, *Realizability Toposes from
Specifications* (`arXiv:1504.06565v1`, submitted `2015-04-24`), with all declarations placed inside
`namespace Papers.arxiv_1504_06565`.

## Source & Attribution

- **Title**: *Realizability Toposes from Specifications*
- **Author(s)**: Jonas Frey
- **Copyright**: Copyright © 2015 Jonas Frey
- **Source**: https://arxiv.org/abs/1504.06565 (`arXiv:1504.06565v1`, submitted `2015-04-24`);
  arXiv math.LO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY
  3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including
  [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Axiom Audit

- All formal results in `Papers.arxiv_1504_06565` and its supporting library modules under
  `PaperLib/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s.
- All compiled definitions, lemmas, and theorems across Sections 2–5 of `p00-frey.tex`
  (`arXiv:1504.06565v1`) are formalized faithfully. Literal statement discrepancies (Corollary 7
  item (1), the $\perp\!\!\!\perp_{\mathrm{cp}}$ / $\perp\!\!\!\perp_{\mathrm{cp'}}$ specification
  examples in Section 5.2.1, and Theorem 28 second bullet) are accompanied by formal counterexamples
  and sharp repaired theorems in [Formalization Notes](#formalization-notes).
- Section 5 constructs the strict Boolean realizability triposes `realizabilityTripos` and
  `ioTriposOf` (Theorem 22 and Theorem 25); the general tripos-to-topos construction
  $\mathbf{Set}[\mathcal{P}]$ of Hyland–Johnstone–Pitts (cited in the paper's introduction and
  discussion prose as background motivation) is not stated as a theorem in the paper.

## Module Inventory

### Paper Modules (`Papers.arxiv_1504_06565`)

- [`Syntax.lean`](Papers/arxiv_1504_06565/Syntax.lean): Section 2 parameterized Krivine terms and
  stacks (`RawTerm`, `RawStack`, `ClosedTerm`, `ClosedStack`), weak head reduction `KRed` and
  determinism, extended I/O machine (`IOConst`, `IOProc`, `IOExecStep` and determinism), binary
  encoding `bin` with injectivity, weak/strong function implementation (`Implements`,
  `ImplementsStrong`), and contextual β-reduction.
- [`Bisimulation.lean`](Papers/arxiv_1504_06565/Bisimulation.lean): Section 3 process LTS (`ioLTS`),
  weak bisimilarity `WeakBisimProc` (Lemma 3: bisimulation and equivalence relation via
  `PaperLib.Logic.Bisimulation.Weak`), `γ`-equivalence `GammaEquiv` proved to be a weak bisimulation
  (Lemma 5: `gammaEquiv_isWeakBisimulation`), and `⊤`-equivalence `TopEquiv` (Corollary 7:
  counterexample `topEquiv_of_weakBisimProc_counterexample` and repaired
  `TopEquiv.of_weakBisimProc`, `TopEquiv.of_weakBisimProc_pair`, `TopEquiv.of_ioExecSteps`,
  `TopEquiv.of_top`, and β/`KRed` invariances).
- [`EffectiveSimulation.lean`](Papers/arxiv_1504_06565/EffectiveSimulation.lean): primitive
  recursive binary decoding `decodeBin` and `Primrec bin`, deterministic execution functions,
  primitive recursive Gödel numbering, partial evaluator `procEval` with `nat_partrec_procEval`, and
  computability converses (`exists_partrec_extends_of_implements`, `computable_of_implements_total`,
  `nat_partrec_of_implementsStrong`).
- [`Expressivity.lean`](Papers/arxiv_1504_06565/Expressivity.lean): Section 4 embedding of pure
  untyped λ-terms, non-termination of terms without weak head normal form
  (`not_reaches_top_of_noWhnf`), storage operator `storageOpF`, I/O reader `readOpR` and writer
  `writeOpW` (Lemmas 9–11: `topEquiv_readOpR`, `betaEquivTerm_storageOpF`,
  `topEquiv_storageOpF_stack`, `topEquiv_writeOpW`), and Turing completeness (Theorem 12:
  `turingProc`, `turing_complete_strong`, `turing_complete`, `turing_complete_computable`).
- [`Realizability.lean`](Papers/arxiv_1504_06565/Realizability.lean): Section 5.1 (and general
  Section 5.2) poles, falsity values, connectives, continuation realizer `realizes_k_of_mem`
  (Lemma 14), proof-like terms `PureKProofLike` and `IOProofLike`, entailment `Entails`, admissible
  Table 1 rules (Lemma 17) and classical natural deduction rules (Lemma 18), Boolean prealgebra
  `realizabilityPrealgebra` (Lemma 20), strict Boolean triposes `realizabilityTripos`, `pureKTripos`,
  `ioTripos` (Theorem 22), consistency `IsConsistentPole`, degeneracies, and the thread model
  `threadPole`.
- [`IORealizability.lean`](Papers/arxiv_1504_06565/IORealizability.lean): Section 5.2 I/O poles
  `IsIOPole`, tripos `ioTriposOf` (Theorem 25), consistency criterion
  `isConsistentIOPole_iff_forall_hasIOConst` (Lemma 26), weak-bisimilarity pole criterion (Lemma 27),
  specification poles (`poleCp` with `cpProc_reverses_false_true` and `cp'Proc_not_mem_poleCp`,
  `poleCp'` with `cp'Proc_not_mem_poleCp'` and repaired `poleCp'Bin`, `poleOf`, `poleUnion`), and
  full analysis of Theorem 28 (`isConsistentIOPole_poleOf_iff`,
  `theo_f_com_con_nonempty_counterexample`, `nonempty_poleOf_iff`, `nonempty_poleOf_total_iff`,
  `strongPoleOf`, `nonempty_strongPoleOf_iff`).

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Logic/Bisimulation/Weak.lean`: weak bisimilarity on labelled transition systems,
  weak bisimulation closure, and equivalence-relation properties.
- `PaperLib/Order/BooleanAlgebra/Prealgebra.lean`: Boolean prealgebras, homomorphisms,
  antisymmetrization Boolean algebra, and finite examples.
- `PaperLib/CategoryTheory/Logic/Tripos.lean`: strict Boolean triposes over `Type u` with pullback
  Beck–Chevalley condition and models.
- `PaperLib/Computability/LambdaCalculus/Basic.lean`: de Bruijn untyped λ-calculus,
  β-reduction/equivalence, weak head reduction, combinators, and Church numerals.
- `PaperLib/Computability/LambdaCalculus/PartrecDefinability.lean`: Scott-encoded partial recursive
  and Church-numeral λ-definability of `Nat.Partrec` and `Computable` functions.

## Formalization Notes

Formalization notes for Jonas Frey, *Realizability Toposes from Specifications* (`arXiv:1504.06565v1`,
submitted `2015-04-24`, `p00-frey.tex`). The discrepancies documented below admit faithful
counterexamples and sharp repaired formulations proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Corollary 7, item (1) (`p00-frey.tex:566-567`) and `poleOf` weak-bisimilarity remark (`p00-frey.tex:1296-1310`)

- **Compiled source statement** (`p00-frey.tex:566-567`):
  "1. $p \approx q$ implies $(p, \iota, o) \sim_\top (q, \iota, o)$ for all
  $\iota, o \in \{0,1\}^*$."
- **Related remark** (`p00-frey.tex:1296-1310`): Section 5.2.1 remarks that for any reasonable
  specification, the set of implementing processes is closed under weak bisimilarity and hence is a
  pole by Lemma 27 (`p00-frey.tex:1288-1291`).
- **Mathematical observation**: Under the labeled transition system of Section 3
  (`p00-frey.tex:446-454`), both the terminated process $\top$ (`IOProc.top`) and a stuck
  non-terminating pair such as $q = (\lambda x. x) \star \varepsilon$ have zero outgoing transitions
  ($\tau$ or visible). Hence $\top \approx q$ holds via the symmetric weak bisimulation
  $\{(\top, q), (q, \top)\}$. However, $(\top, \iota, o)$ reaches $(\top, \iota, o)$ in zero
  execution steps, whereas $(q, \iota, o)$ cannot take any execution step and never reaches $\top$.
  Thus $(\top, \iota, o) \not\sim_\top (q, \iota, o)$ for every $\iota, o$.
  Similarly, $\top \in \perp\!\!\!\perp_f$ (`poleOf f`) holds if and only if every pair $(n, y)$ in
  the graph of $f$ satisfies $n = 0$ and $y = 0$ (i.e., either $f$ is totally undefined, or
  $\mathrm{dom}(f) = \{0\}$ with $f(0) = 0$; in particular, $0 \in f(0)$ alone does not suffice, as
  shown by $f = \mathrm{id}$, where $(\top, \mathrm{bin}(1), \varepsilon)$ cannot reach
  $(\top, \varepsilon, \mathrm{bin}(1))$). When $\mathrm{dom}(f) = \{0\}$ and $f(0) = 0$,
  $\top \in \perp\!\!\!\perp_f$ because $(\top, \varepsilon, \varepsilon)$ already terminates with
  output $\varepsilon = \mathrm{bin}(0)$, whereas the weakly bisimilar stuck pair $q$ is not in
  $\perp\!\!\!\perp_f$.
- **Lean formalization**:
  - Disproof / counterexample: `Papers.arxiv_1504_06565.topEquiv_of_weakBisimProc_counterexample`
    in [`Bisimulation.lean`](Papers/arxiv_1504_06565/Bisimulation.lean).
  - Repaired statements:
    - `Papers.arxiv_1504_06565.TopEquiv.of_weakBisimProc` (adding the condition
      `p = .top ↔ q = .top`),
    - `Papers.arxiv_1504_06565.TopEquiv.of_weakBisimProc_ne_top` and
      `Papers.arxiv_1504_06565.TopEquiv.of_weakBisimProc_pair` (for non-`top` / paired
      processes),
    - `Papers.arxiv_1504_06565.poleOf_closed_weakBisim_pair` and
      `Papers.arxiv_1504_06565.isIOPole_poleOf` (via `isIOPole_of_weakBisim_pair_closed`) in
      [`IORealizability.lean`](Papers/arxiv_1504_06565/IORealizability.lean), noting that backward
      saturation under `KRed` only involves `.pair` processes and holds without requiring
      `.top`-mixing closure.

---

### 2. Section 5.2.1 Specification Examples $\perp\!\!\!\perp_{\mathrm{cp}}$ and $\perp\!\!\!\perp_{\mathrm{cp'}}$ (`p00-frey.tex:1301-1308`)

- **Compiled source statements**:
  - `p00-frey.tex:1301-1304`: "$\perp\!\!\!\perp_{\mathrm{cp}}$ is the set of processes that read
    the input, copy every bit immediately to the output, and terminate when the input is empty. We
    have $Y \star (\lambda x.\, \mathsf{r}\,(\mathsf{w0}\,x)\,(\mathsf{w1}\,x)\,\mathsf{end}) \in \perp\!\!\!\perp_{\mathrm{cp}}$."
  - `p00-frey.tex:1305-1308`: "$\perp\!\!\!\perp_{\mathrm{cp'}}$ contains the processes that first
    read the entire input, and *then* write out the same string and terminate. We have
    $R \star F \cdot W \cdot \overline{0} \in \perp\!\!\!\perp_{\mathrm{cp'}}$ with the notations
    of Section 4."
- **Mathematical observations**:
  1. For $\perp\!\!\!\perp_{\mathrm{cp}}$: in the Section 2.2 execution relation
     (`p00-frey.tex:324-335`), $(\mathsf{r0})$ and $(\mathsf{r1})$ consume bits from the head of
     $\iota$ while $(\mathsf{w0})$ and $(\mathsf{w1})$ prepend bits to the head of $o$ ($0o$,
     $1o$). Consequently, reading bit-by-bit and immediately outputting each bit produces
     $\iota^{\mathrm{rev}}$ (`ι.reverse`) rather than $\iota$ (e.g. `[false, true]` yields
     `[true, false]`).
  2. For $\perp\!\!\!\perp_{\mathrm{cp'}}$: the reader $R$ and writer $W$ operate via base-2 Church
     numerals ($\mathrm{bin}(0) = \varepsilon$, $\mathrm{bin}(n)$ MSB-first without leading zeros).
     On non-canonical inputs with leading zeros such as `[false]`, $R$ decodes to $\overline{0}$ and
     $W\,\overline{0}$ writes $\mathrm{bin}(0) = \varepsilon = []$ rather than `[false]`.
- **Lean formalization** (all in
  [`IORealizability.lean`](Papers/arxiv_1504_06565/IORealizability.lean)):
  - Immediate bit-by-bit copying with reversed-prefix invariant:
    `Papers.arxiv_1504_06565.poleCp`, `Papers.arxiv_1504_06565.cpProc_mem_poleCp`,
    output-reversal witness `Papers.arxiv_1504_06565.cpProc_reverses_false_true`, and
    separation from batch copying `Papers.arxiv_1504_06565.cp'Proc_not_mem_poleCp`.
  - Literal arbitrary-string batch pole and counterexample:
    `Papers.arxiv_1504_06565.poleCp'` and
    `Papers.arxiv_1504_06565.cp'Proc_not_mem_poleCp'` (witnessing `[false]`).
  - Repaired canonical-binary batch pole: `Papers.arxiv_1504_06565.poleCp'Bin` and
    `Papers.arxiv_1504_06565.cp'Proc_mem_poleCp'Bin` (restricting inputs to $\mathrm{bin}(n)$ for
    $n \in \mathbb{N}$).

---

### 3. Theorem 28, second bullet (`p00-frey.tex:1329`)

- **Compiled source statement** (`p00-frey.tex:1325-1331`):
  "Let $f : \mathbb{N} \rightharpoonup \mathbb{N}$.
  - $\perp\!\!\!\perp_f$ is consistent if and only if $f$ is not totally undefined.
  - $\perp\!\!\!\perp_f$ is non-empty if and only if $f$ is computable."
- **Mathematical observation**: Under Definition 1 (`p00-frey.tex:359-368`), a process $p$
  implements $f$ if $(p, \mathrm{bin}(n), \varepsilon) \leadsto^* (\top, \varepsilon, \mathrm{bin}(f(n)))$
  for all $n \in \mathrm{dom}(f)$; the behavior on $n \notin \mathrm{dom}(f)$ is unconstrained.
  Consider the process
  $$p_{\mathrm{drain}} = Y \star (\lambda x.\, \mathsf{r}\,x\,x\,\mathsf{end})$$
  (`drainZeroProc`), which reads and discards every input bit and terminates with empty output
  $\varepsilon = \mathrm{bin}(0)$. For every subset $D \subseteq \mathbb{N}$, $p_{\mathrm{drain}}$
  implements the partial function $f_D : \mathbb{N} \rightharpoonup \mathbb{N}$ defined by
  $f_D(n) = 0$ for $n \in D$ and undefined otherwise. Taking $D$ to be the complement of the halting
  set produces a non-partial-recursive function $f$ whose pole $\perp\!\!\!\perp_f$ contains
  $p_{\mathrm{drain}}$ and is therefore nonempty.
- **Lean formalization**:
  - Disproof / counterexample: `Papers.arxiv_1504_06565.theo_f_com_con_nonempty_counterexample`
    (with `Papers.arxiv_1504_06565.drainZeroProc` and
    `Papers.arxiv_1504_06565.ioExecSteps_drainZeroProc`) in
    [`IORealizability.lean`](Papers/arxiv_1504_06565/IORealizability.lean).
  - First bullet (unchanged, proved in full):
    `Papers.arxiv_1504_06565.isConsistentIOPole_poleOf_iff`.
  - Repaired characterizations for the second bullet:
    1. Under weak implementation (`Implements`), `Papers.arxiv_1504_06565.nonempty_poleOf_iff`
       proves that `(poleOf f).Nonempty` holds if and only if `f` extends to a partial recursive
       function `g` (`∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n y, y ∈ f n → y ∈ g n`).
    2. For total functions `f : ℕ → ℕ`, `Papers.arxiv_1504_06565.nonempty_poleOf_total_iff`
       proves `(poleOf (f : ℕ →. ℕ)).Nonempty ↔ Computable f`.
    3. Under the strong implementation condition of the Remark after Definition 1
       (`p00-frey.tex:369-378`; `ImplementsStrong`, `strongPoleOf f`),
       `Papers.arxiv_1504_06565.nonempty_strongPoleOf_iff` proves
       `(strongPoleOf f).Nonempty ↔ Nat.Partrec f`, alongside
       `Papers.arxiv_1504_06565.isIOPole_strongPoleOf` and
       `Papers.arxiv_1504_06565.isConsistentIOPole_strongPoleOf_iff`.
