# Formalization of `arXiv:1503.04209v2` — *Surjectivity of maps induced on matrices by polynomials and entire functions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Shubhodip Mondal's
paper *Surjectivity of maps induced on matrices by polynomials and entire functions*
(`arXiv:1503.04209v2`, dated March 17, 2015). Every definition, lemma, theorem, note, and example
in the compiled preprint is formalized and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms and zero open-conjecture
assumptions.

## Formalization Notes

The notes below record two minor constant-function statement discrepancies encountered while
formalizing Shubhodip Mondal, *Surjectivity of maps induced on matrices by polynomials and entire
functions* (`main.tex`, `arXiv:1503.04209v2`, dated March 17, 2015).
Both occur in auxiliary remarks and examples in the entire-functions section and are resolved by
making the standard non-constancy hypothesis of Picard's and Nevanlinna's theorems explicit. All
main theorems (Theorem 1 and Theorem 2) hold unconditionally as stated, including for constant
polynomials and constant entire functions.

---

### 1. Note after Theorem 2 (`main.tex`, line 196) — Non-Constant vs. Non-Zero Hypothesis in Picard's Little Theorem

- **Source location**: `main.tex`, line 196 (`arXiv:1503.04209v2`), citing R. Remmert, *Classical Topics in Complex Function Theory*, Graduate Texts in Mathematics 172, Springer-Verlag (1998), pp. 233–235.
- **Source phrasing**:
  > "By Picard's little theorem [5], if $f$ is a non-zero entire function then at most one complex number does not belong to the image of $f$. So $D_n(f)$ is either $\mathrm{M}_n(\mathbb{C})$ or the set of all matrices whose eigenvalues does not equal to $p_f$ for some fixed complex number $p_f$."
- **Note**: Picard's little theorem applies to *non-constant* entire functions rather than *non-zero* entire functions. A non-zero constant entire function such as $f(z) = 1$ satisfies $f \ne 0$ and is holomorphic on $\mathbb{C}$, yet its image is $\{1\}$, omitting every $w \in \mathbb{C} \setminus \{1\}$ (for instance both $0$ and $2$). Consequently, for any $n \ge 1$ (and in particular under the standing $n \ge 2$ assumption), $D_n(f) = \{A \in M_n(\mathbb{C}) \mid \text{all eigenvalues of } A \text{ equal } 1\}$ is neither $M_n(\mathbb{C})$ nor $\{A \in M_n(\mathbb{C}) \mid p_f \text{ is not an eigenvalue of } A\}$ for any single $p_f \in \mathbb{C}$.
- **Formal counterexample**: `Papers.arxiv_1503_04209.exists_nonzero_entire_not_target_dichotomy` in `Papers/arxiv_1503_04209/Entire.lean`.
- **Formalized statement**: Replacing "non-zero" by "non-constant" (`∃ z w : ℂ, f z ≠ f w`), Picard's little theorem (`Complex.subsingleton_compl_range_of_differentiable`) implies that $D_n(f)$ is either `Set.univ` or `{A | ¬ Module.End.HasEigenvalue A.mulVecLin p_f}` for some $p_f \in \mathbb{C}$, proved in `Papers.arxiv_1503_04209.entireEigenvalueTarget_eq_univ_or_exists_compl_eigenvalue` (`Papers/arxiv_1503_04209/Entire.lean`).

---

### 2. Example 3: Picard's Theorem for Matrices (`main.tex`, lines 207–209) — Non-Constancy Hypothesis for $|C_f| \le 2$

- **Source location**: `main.tex`, lines 207–209 (`arXiv:1503.04209v2`), citing G. Pólya and G. Szegö, *Problems and Theorems in Analysis*, Vol. II, Springer-Verlag (1976), p. 35, and K. S. Charak, *Value Distribution Theory of Meromorphic Functions*, Mathematics Newsletter, Ramanujan Mathematical Society 18 (March 2009), pp. 13–14.
- **Source phrasing**:
  > "Let $C_f$ denote the set of all critical values of an entire function $f$. As a corrollary to the Second Fundamental Theorem of Nevanlinna, one obtains that $|C_f| \le 2$."
- **Note**: Under the paper's definition of critical (totally ramified) value on line 187 ($t \in \mathbb{C}$ such that $f^{-1}(\{t\}) \subseteq Z(f')$), a constant entire function $f(z) = c$ has $f'(z) = 0$ for all $z \in \mathbb{C}$, so $Z(f') = \mathbb{C}$ and therefore $C_f = \mathbb{C}$, which is infinite rather than of cardinality at most $2$. Nevanlinna's Second Fundamental Theorem requires $f$ to be non-constant.
- **Formal counterexample**: `Papers.arxiv_1503_04209.infinite_totallyRamifiedValues_const_entire` in `Papers/arxiv_1503_04209/Entire.lean` (via `Complex.infinite_totallyRamifiedValues_const`).
- **Formalized statement**: For any non-constant entire function $f : \mathbb{C} \to \mathbb{C}$ (`Differentiable ℂ f` and `∃ z w : ℂ, f z ≠ f w`), the set `Complex.totallyRamifiedValues f` ($C_f$) is finite of cardinality at most $2$ (`Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`, proved unconditionally from Nevanlinna's Second Main Theorem), and for every $n \ge 2$ every matrix avoiding $C_f$ in its spectrum lies in $\mathrm{Im}(M_n(f))$ whereas for each $t \in C_f$ the Jordan block of size $n$ with eigenvalue $t$ lies outside $\mathrm{Im}(M_n(f))$, proved in `Papers.arxiv_1503_04209.picard_theorem_for_matrices` (`Papers/arxiv_1503_04209/Entire.lean`).

## Source & Attribution

- **Title**: *Surjectivity of maps induced on matrices by polynomials and entire functions*
- **Author**: Shubhodip Mondal
- **Copyright**: Copyright © 2015 Shubhodip Mondal (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1503.04209 (`arXiv:1503.04209v2`, dated March 17, 2015; initial submission March 13, 2015; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_1503_04209/*.lean`) and accompanying documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source preprint in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Highlights

- **Axiom & Verification Status**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only — zero `.megatheoremAx` axioms, zero open-conjecture hypotheses, and zero omitted sections).
- **Jordan Normal Form over Algebraically Closed Fields (`PaperLib.LinearAlgebra.JordanNormalForm`)**:
  Constructs ring-polymorphic upper Jordan blocks `Matrix.upperJordanBlock`, matrix similarity `Matrix.IsSimilar`, and flattened block-diagonal Jordan matrices `Matrix.jordanNormalMatrix`, proving existence of Jordan normal form over arbitrary algebraically closed fields of any characteristic, uniqueness of Jordan block multisets up to block permutation, exact kernel-dimension and eigenvalue block-count formulas, and polynomial Hasse-derivative and superdiagonal Jordan-block evaluations.
- **Polynomial Matrix Surjectivity (`Papers/arxiv_1503_04209/Polynomial.lean`)**:
  Formalizes $M_n(f) : M_n(k) \to M_n(k)$ (`Papers.arxiv_1503_04209.matrixMap`), Lemmas 1–5, Theorem 1 (`Papers.arxiv_1503_04209.not_surjective_matrixMap_iff_exists_isCriticalValue`: for $n \ge 2$ over an algebraically closed field $k$, $M_n(f)$ is non-surjective iff $\exists t \in k,\ f^{-1}(\{t\}) \subseteq Z(f')$), dimension independence across all $n \ge 2$, universal degree-$1$ surjectivity, the quadratic dichotomy (`ringChar k = 2 ∧ b ≠ 0`), and explicit degree-$d$ surjective polynomials for every $d > 2$ in arbitrary characteristic ($z^d + z$, $z^d + z^{d-1}$, and $z^d - d z$).
- **Entire Matrix Functional Calculus & Value Distribution (`PaperLib.Analysis.Matrix.EntireCalculus`, `PaperLib.Analysis.Nevanlinna.SecondMainTheorem`)**:
  Formalizes norm-convergent Maclaurin power-series evaluation `Matrix.entireEval` on $M_n(\mathbb{C})$ for arbitrary entire functions $f : \mathbb{C} \to \mathbb{C}$, proving conjugation and block-diagonal equivariance, the spectral mapping theorem, exact iterated-derivative entries on Jordan blocks, Nevanlinna's Second Main Theorem for entire functions, Picard's little theorem (`Complex.subsingleton_compl_range_of_differentiable`), and Nevanlinna's totally ramified values bound $|C_f| \le 2$ (`Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`).
- **Entire Matrix Surjectivity & Applications (`Papers/arxiv_1503_04209/Entire.lean`)**:
  Formalizes $D_n(f)$ (`Papers.arxiv_1503_04209.entireEigenvalueTarget`), the entire-function extensions of Lemmas 1–5, Theorem 2 (`Papers.arxiv_1503_04209.range_entireEval_ne_entireEigenvalueTarget_iff`: for $n \ge 2$, $\mathrm{Im}(M_n(f)) \ne D_n(f)$ iff $\exists t \in f(\mathbb{C}),\ f^{-1}(\{t\}) \subseteq Z(f')$), the Picard dichotomy for $D_n(f)$, surjectivity of $\exp : M_n(\mathbb{C}) \to \mathrm{GL}_n(\mathbb{C})$ (`Papers.arxiv_1503_04209.range_exp_eq_isUnit`), non-surjectivity of matrix $\sin$ and $\cos$ for $n \ge 2$, and Pólya–Szegö's Picard theorem for matrices (`Papers.arxiv_1503_04209.picard_theorem_for_matrices`).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Definitions of $M_n(f)$, $Z(f')$, critical value (lines 40–44) | `Polynomial.lean` | `Papers.arxiv_1503_04209.matrixMap`, `Papers.arxiv_1503_04209.derivZeroSet`, `Papers.arxiv_1503_04209.IsCriticalValue` |
| Theorem 1 (lines 46–47) | `Polynomial.lean` | `Papers.arxiv_1503_04209.not_surjective_matrixMap_iff_exists_isCriticalValue`, `Papers.arxiv_1503_04209.surjective_matrixMap_iff_forall_not_isCriticalValue` |
| Note on independence of $n \ge 2$ (line 48) | `Polynomial.lean` | `Papers.arxiv_1503_04209.forall_surjective_matrixMap_or_forall_not_surjective`, `Papers.arxiv_1503_04209.surjective_matrixMap_iff_of_two_le` |
| Example 1: degree-$1$ polynomials (lines 52–53) | `Polynomial.lean` | `Papers.arxiv_1503_04209.surjective_matrixMap_of_natDegree_eq_one`, `Papers.arxiv_1503_04209.not_isCriticalValue_of_natDegree_eq_one` |
| Example 2: quadratic polynomials in $\mathrm{char}\,k \ne 2$ and $\mathrm{char}\,k = 2$ (lines 54–55) | `Polynomial.lean` | `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_ne_two`, `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_eq_two`, `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_surjective_of_ringChar_eq_two`, `Papers.arxiv_1503_04209.surjective_matrixMap_quadratic_iff` |
| Example 3: surjective polynomials of every degree $d > 2$ in $\mathrm{char}\,k = p$ (line 56) | `Polynomial.lean` | `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_X_of_ringChar_dvd`, `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_pow_sub_one_of_ringChar_dvd`, `Papers.arxiv_1503_04209.surjective_matrixMap_pow_sub_mul_X_of_coprime_ringChar`, `Papers.arxiv_1503_04209.exists_natDegree_eq_and_surjective_matrixMap` |
| Recalled Jordan normal form facts 1–3 (lines 60–91) | `PaperLib/LinearAlgebra/JordanNormalForm/` | `Matrix.upperJordanBlock`, `Matrix.jordanNormalMatrix`, `Matrix.exists_isSimilar_jordanNormalMatrix`, `Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv`, `Matrix.hasEigenvalue_jordanNormalMatrix_iff`, `Matrix.finrank_ker_jordanNormalMatrix_sub` |
| Lemma 1 & Note on superdiagonal / $\mathrm{char}\,k = 0$ (lines 98–120) | `Polynomial.lean` | `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_gt`, `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_le`, `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_superdiag`, `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_charZero_apply` |
| Lemma 2 (lines 123–126) | `Polynomial.lean` | `Papers.arxiv_1503_04209.two_le_jordanBlocks_matrixMap_upperJordanBlock_iff`, `Papers.arxiv_1503_04209.exists_jordanNormalMatrix_two_le_matrixMap_upperJordanBlock_iff`, `Papers.arxiv_1503_04209.isSimilar_matrixMap_upperJordanBlock_iff` |
| Lemma 3 (lines 158–160) | `Polynomial.lean` | `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_matrixMap` |
| Lemma 4 (line 168) | `Polynomial.lean` | `Papers.arxiv_1503_04209.mem_range_matrixMap_of_eigenvalues_not_isCriticalValue` |
| Lemma 5 (lines 145–154, 178) | `Polynomial.lean` | `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_matrixMap_of_isCriticalValue` |
| Entire matrix evaluation $M_n(f)$, $D_n(f)$, and Lemmas 1–5 extensions (lines 185–190) | `Entire.lean` | `Matrix.entireEval`, `Papers.arxiv_1503_04209.entireEigenvalueTarget`, `Papers.arxiv_1503_04209.range_entireEval_subset_entireEigenvalueTarget`, `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_apply_le`, `Papers.arxiv_1503_04209.two_le_jordanBlocks_entireEval_upperJordanBlock_iff`, `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_entireEval`, `Papers.arxiv_1503_04209.mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue`, `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue` |
| Theorem 2 (lines 191–193) | `Entire.lean` | `Papers.arxiv_1503_04209.range_entireEval_ne_entireEigenvalueTarget_iff`, `Papers.arxiv_1503_04209.range_entireEval_eq_entireEigenvalueTarget_iff` |
| Note after Theorem 2: Picard dichotomy for $D_n(f)$ (line 196) | `Entire.lean` | `Papers.arxiv_1503_04209.exists_nonzero_entire_not_target_dichotomy`, `Papers.arxiv_1503_04209.entireEigenvalueTarget_eq_univ_or_exists_compl_eigenvalue` |
| Entire Example 1: $\exp : M_n(\mathbb{C}) \to \mathrm{GL}_n(\mathbb{C})$ (lines 203–204) | `Entire.lean` | `Papers.arxiv_1503_04209.entireEigenvalueTarget_exp`, `Papers.arxiv_1503_04209.range_entireEval_exp_eq_isUnit`, `Papers.arxiv_1503_04209.range_exp_eq_isUnit`, `Papers.arxiv_1503_04209.exists_exp_eq_generalLinearGroup` |
| Entire Example 2: matrix $\sin$ and $\cos$ (line 206) | `Entire.lean` | `Papers.arxiv_1503_04209.upperJordanBlock_one_notMem_range_entireEval_sin`, `Papers.arxiv_1503_04209.upperJordanBlock_neg_one_notMem_range_entireEval_sin`, `Papers.arxiv_1503_04209.surjective_sin_and_not_surjective_entireEval_sin`, `Papers.arxiv_1503_04209.surjective_cos_and_not_surjective_entireEval_cos` |
| Entire Example 3: Picard's theorem for matrices (lines 207–209) | `Entire.lean` | `Papers.arxiv_1503_04209.infinite_totallyRamifiedValues_const_entire`, `Papers.arxiv_1503_04209.picard_theorem_for_matrices`, `Papers.arxiv_1503_04209.picard_matrix_sin_fin_three_witness` |

## Module Structure

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_1503_04209/Polynomial.lean` | Polynomial matrix maps, Jordan block formulas, Lemmas 1–5, Theorem 1, and Examples 1–3 |
| `Papers/arxiv_1503_04209/Entire.lean` | Entire matrix maps, $D_n(f)$, Theorem 2, Picard dichotomy, $\exp$/$\sin$/$\cos$, and Picard's theorem for matrices |
