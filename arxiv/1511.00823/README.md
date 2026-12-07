# Genus-Expanded Cut-and-Join Operators and Generalized Hurwitz Numbers

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quan Zheng's paper *"Genus expanded cut-and-join operators and generalized Hurwtiz numbers"* (`arXiv:1511.00823v5`).

## Formalization Notes

The notes below record minor typographical repairs and implicit domain/parameter conventions encountered while formalizing Quan Zheng, *"Genus expanded cut-and-join operators and generalized Hurwtiz numbers"*, `arXiv:1511.00823v5` (`main.tex`), along with Lean 4 witnesses and sharp formulations in `namespace Papers.arxiv_1511_00823`.

---

### 1. Commutator Sum vs. Commutator Product in Eq. (7) (Section 2, `main.tex:196–199`)

- **Compiled source statement (`arXiv:1511.00823v5`, Section 2, Eq. (7), `main.tex:196–199`)**:
  $$\mu_g^{h, d}(\Delta_1, \dots, \Delta_k) = \frac{1}{d!}[1] \prod_{j=1}^g \prod_{a_j, b_j \in S_d} [a_j, b_j] C_{\Delta_1} \cdots C_{\Delta_k}.$$
- **Note**:
  In the group algebra $\mathbb{C}[S_d]$, counting surface-group monodromy homomorphisms $(a_1, b_1, \dots, a_g, b_g, \sigma_1, \dots, \sigma_k) \in S_d^{2g} \times C_{\Delta_1} \times \cdots \times C_{\Delta_k}$ satisfying $\prod_{j=1}^g [a_j, b_j] \sigma_1 \cdots \sigma_k = 1$ requires summing over all commutator pairs $\sum_{a_j, b_j \in S_d} [a_j, b_j]$ in each handle factor $j = 1, \dots, g$, rather than taking the product $\prod_{a_j, b_j \in S_d} [a_j, b_j]$. At $d = 2, g = 1, k = 0$, $S_2$ is abelian so $[a, b] = 1$ for every $(a, b) \in S_2 \times S_2$; under every ordering of $S_2 \times S_2$, $\frac{1}{2!}[1] \prod_{a, b \in S_2} [a, b] = \frac{1}{2}$, whereas the Burnside–Frobenius–Mednykh character formula (Eq. (8), `main.tex:204–207`) gives $\sum_{\lambda \vdash 2} (\dim \lambda / 2!)^{2 - 2(1)} = 1 + 1 = 2$, matching $\frac{1}{2!}[1] \sum_{a, b \in S_2} [a, b] = \frac{4}{2} = 2$.
- **Lean witness and sharp statement (`Papers/arxiv_1511_00823/GeneralizedHurwitz.lean`)**:
  - Discrepancy witness: `Papers.arxiv_1511_00823.commutatorProd_discrepancy_d2_g1`
  - Sharp definition and theorems: `Papers.arxiv_1511_00823.commutatorSum`, `Papers.arxiv_1511_00823.genHurwitzNumber`, `Papers.arxiv_1511_00823.genHurwitzNumber_eq_card_monodromyTuples`, and `Papers.arxiv_1511_00823.genHurwitzNumber_eq_sum_normalizedChar`.

---

### 2. Restriction to Weighted-Homogeneous Degree $d$ in Theorem A, Theorem 3.5, and Corollary 3.6 (`main.tex:126–138, 357–411`)

- **Compiled source statements (`arXiv:1511.00823v5`, Theorem A / Eq. (2)–(3) at `main.tex:126–138`, Theorem 3.5 / Eq. (21)–(23) at `main.tex:357–386`, and Corollary 3.6 / Eq. (24)–(27) at `main.tex:388–411`)**:
  For a fixed degree $d$, as operators on functions of the time variables $p = (p_1, p_2, \dots)$,
  $$W(\Delta_1, z) W(\Delta_2, z) = \sum_{\Delta_3 \vdash d} z^{d - \ell(\Delta_1) - \ell(\Delta_2) + \ell(\Delta_3)} C_{\Delta_1 \Delta_2}^{\Delta_3} W(\Delta_3, z), \qquad \hat{W}(\Delta_1, z) \hat{W}(\Delta_2, z) = \sum_{\Delta_3 \vdash d} C_{\Delta_1 \Delta_2}^{\Delta_3} \hat{W}(\Delta_3, z),$$
  yielding an algebra isomorphism $\mathcal{W}_d \cong Z(\mathbb{C}[S_d])$ via $\hat{W}(\Delta, z) \mapsto C_\Delta$.
- **Note**:
  Each operator $W(\Delta, z)$ ($\Delta \vdash d$) is defined in Eq. (15) (`main.tex:289–294`; see also Eq. (1), `main.tex:114–119`) as a finite differential operator summed over $\Gamma, \Gamma' \vdash d$, and the proof of Theorem 3.5 (`main.tex:370–386`; cf. Remark 3.2, `main.tex:307–310`, *"keep the degree $d$ invariant"*) checks equality on the basis $\{p_{\Gamma'} : \Gamma' \vdash d\}$ of the weighted-homogeneous subspace $\Lambda^{(d)}$ of degree $d$ (where $\deg p_r = r$). On polynomials of higher weighted degree, Leibniz cross-terms prevent the finite degree-$d$ operators from closing with structure constants $C_{\Delta_1 \Delta_2}^{\Delta_3}$: at $d = 2$ and $\Delta_1 = \Delta_2 = (2)$ (Example 3.4(1), `main.tex:342–347`, $W((2), z) = \frac{1}{2} z^2 p_2 \partial_{p_1}^2 + p_1^2 \partial_{p_2}$), acting on $f = p_2^2$ (weighted degree $4$) gives
  $$W((2), z)(W((2), z)(p_2^2)) = W((2), z)(2 p_1^2 p_2) = 2 z^2 p_2^2 + 2 p_1^4,$$
  whereas $\sum_{\Delta_3 \vdash 2} z^{2 - 1 - 1 + \ell(\Delta_3)} C_{(2),(2)}^{\Delta_3} W(\Delta_3, z)(p_2^2) = z^2 W((1, 1), z)(p_2^2) = 2 z^2 p_2^2$, differing by $2 p_1^4 \ne 0$ (both over $\mathbb{C}[z, z^{-1}]$ and specialized at $z = 1$). Restricted to the invariant weighted-degree-$d$ subspace $\Lambda^{(d)}$ (`WeightedTimePoly`, which contains every $p_\Gamma$, $S_\lambda\{p, z\}$, and $u^l$-coefficient of $\Phi_g$), both operator product formulas and the $\mathbb{C}$-algebra isomorphism $\mathcal{W}_d \simeq_{\mathbb{C}} Z(\mathbb{C}[S_d])$ hold unconditionally.
- **Lean witnesses and sharp statements (`Papers/arxiv_1511_00823/CutAndJoin.lean`)**:
  - Unrestricted-domain witnesses: `Papers.arxiv_1511_00823.cutAndJoinOp_mul_discrepancy_d2` and `Papers.arxiv_1511_00823.normalizedCutAndJoinOp_mul_discrepancy_d2`
  - Sharp theorems and algebra equivalences: `Papers.arxiv_1511_00823.cutAndJoinOp_comp_apply_of_mem_weightedTimePoly`, `Papers.arxiv_1511_00823.cutAndJoinDegOp_mul`, `Papers.arxiv_1511_00823.normalizedCutAndJoinDegOp_mul`, `Papers.arxiv_1511_00823.cutAndJoinCenterAlgEquiv`, and `Papers.arxiv_1511_00823.cutAndJoinScalarCenterAlgEquiv`.

---

### 3. Omitted Outer Summation $\sum_{\lambda \vdash d}$ in the Character Expansion of $\Phi_g$ (Eq. (4) & Eq. (28), `main.tex:144–151, 416–423`)

- **Compiled source statements (`arXiv:1511.00823v5`, Section 1, Eq. (4) at `main.tex:144–151`, and Section 4, Eq. (28) at `main.tex:416–423`)**:
  The character-expansion line for $\Phi_g\{z \mid (u_1, \Delta_1), \dots, (u_n, \Delta_n) \mid p^{(1)}, \dots, p^{(k)}, p\}$ displays $\sum_{l_1, \dots, l_n \ge 0} \sum_{\Gamma, \Gamma_1, \dots, \Gamma_k} z^{2h - 2} (\dim \lambda / d!)^{2 - 2g} \cdots$ without printing the summation symbol $\sum_{\lambda \vdash d}$.
- **Note**:
  Substituting the Burnside–Frobenius–Mednykh character sum of Eq. (8) (`main.tex:204–207`) into the Hurwitz coefficient of $\Phi_g$ introduces an outer sum $\sum_{\lambda \vdash d}$ (which appears explicitly in Eq. (30)–(31) at `main.tex:431–440`). The omission of $\sum_{\lambda}$ in Eq. (4) and Eq. (28) is a minor typographical slip; Lean restores the explicit sum over $\lambda \vdash d$.
- **Lean statement (`Papers/arxiv_1511_00823/GeneratingFunction.lean`)**:
  - `Papers.arxiv_1511_00823.coeff_hurwitzGenFun_eq_sum_normalizedChar`.

---

### 4. Implicit $d \ge 2$ Convention for Simple Branching in Corollary 4.4 (Eq. (37)–(38), `main.tex:519–528`)

- **Compiled source statements (`arXiv:1511.00823v5`, Section 4, Corollary 4.4, Eq. (37)–(38), `main.tex:519–528`)**:
  Taking $\Delta = (2, 1, \dots, 1) \vdash d$ yields the generating functions for classical almost simple single and double Hurwitz numbers,
  $$\Phi_0\{z \mid (u, \Delta) \mid p\} = \exp(u W((2, 1, \dots, 1), z))\!\left(z^{-2d} \frac{p_1^d}{d!}\right), \qquad \Phi_0\{z \mid (u, \Delta) \mid q, p\} = \exp(u W((2, 1, \dots, 1), z))\!\left(\sum_\Gamma z^{-2\ell(\Gamma)} \frac{|C_\Gamma|}{d!} q_\Gamma p_\Gamma\right).$$
- **Note**:
  The simple-transposition partition $(2, 1^{d - 2}) \vdash d$ requires $d \ge 2$ so that a part of size $2$ exists (and in the double-Hurwitz case Eq. (38), the auxiliary time-variable family $q$ corresponds to $p^{(1)}$). Lean makes this standing convention explicit via the hypothesis `2 ≤ d` and `simpleBranchPartition`.
- **Lean statements (`Papers/arxiv_1511_00823/GeneratingFunction.lean`)**:
  - `Papers.arxiv_1511_00823.simpleBranchPartition`, `Papers.arxiv_1511_00823.hurwitzGenFun_simple_single`, and `Papers.arxiv_1511_00823.hurwitzGenFun_simple_double`.

## Source & Attribution

- **Title**: *Genus Expanded Cut-and-Join operators and generalized Hurwtiz numbers*
- **Author(s)**: Quan Zheng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1511.00823 (`arXiv:1511.00823v5`, submitted November 3, 2015; updated November 21, 2022); arXiv math.SG (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, and worked example of `arXiv:1511.00823v5` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom assumptions or unformalized sections, inside `namespace Papers.arxiv_1511_00823`:

- **Generalized Hurwitz numbers and symmetric-group characters (Section 2)**:
  - Central class sums $C_\Delta \in Z(\mathbb{C}[S_d])$ (`centralClassSum`), conjugacy class sizes $|C_\Delta|$ (`conjClassCard`), complex Specht module dimensions $\dim \lambda$ (`irrepDim`), and normalized irreducible characters $\phi_\lambda(\Delta) = |C_\Delta| \chi_\lambda(\Delta) / \dim \lambda$ (`normalizedChar`, Eq. (9)).
  - Monodromy Hurwitz numbers $\mu_g^{h, d}(\Delta_1, \dots, \Delta_k)$ defined via the central commutator sum $\Omega_d = \sum_{a, b \in S_d} [a, b]$ (`genHurwitzNumber`, `hurwitzNumber`, Eq. (7)), proved equal both to the surface-group monodromy tuple count divided by $d!$ (`genHurwitzNumber_eq_card_monodromyTuples`) and to the Burnside–Frobenius–Mednykh character sum $\sum_{\lambda \vdash d} (\dim \lambda / d!)^{2 - 2g} \prod_{i=1}^k \phi_\lambda(\Delta_i)$ (`genHurwitzNumber_eq_sum_normalizedChar`, Eq. (8)).
  - Riemann–Hurwitz relation $(2 - 2g)d - (2 - 2h) = \sum_{i=1}^k (d - \ell(\Delta_i))$ (`hurwitzFormula`, `hurwitzGenus`, Eq. (6)), parity integrality of the source genus $h \in \mathbb{Z}$ whenever $\mu_g^{h, d}(\Delta) \ne 0$ (`exists_int_eq_of_hurwitzNumber_ne_zero`), power-sum expansion of stable Schur functions (`sum_normalizedChar_stablePsumPart_eq_stableSchur`, Eq. (10)), and Lemma 2.1's fixed-split gluing/associativity identity (`hurwitzNumber_gluing`, Eq. (11)).
- **Genus-expanded cut-and-join operators and central group-algebra isomorphism (Theorem A and Section 3)**:
  - Time-variable monomials $p_\Delta$, normalized higher partial derivatives $\frac{\partial}{\partial p_\Delta} = \frac{1}{\Delta!} \prod_i \frac{\partial}{\partial p_{\delta_i}}$, and monomial duality $\frac{\partial}{\partial p_\Delta} p_{\Delta'} = \delta_{\Delta, \Delta'}$ for $\Delta, \Delta' \vdash d$ (`timePDeriv_timeMonomial`, Eq. (18)).
  - Genus-expanded cut-and-join operators $W(\Delta, z)$ (`cutAndJoinOp`, Eq. (1) & Eq. (15)), normalized operators $\hat{W}(\Delta, z) = z^{-d + \ell(\Delta)} W(\Delta, z)$ (`normalizedCutAndJoinOp`, Eq. (24)), and genus-expanded Schur functions $S_\lambda\{p, z\}$ (`genusExpandedSchur`, Eq. (17)), together with Lemma 3.3 (`cutAndJoinOp_timeMonomial`, `cutAndJoinOp_genusExpandedSchur`, Eq. (19)–(20)) and the explicit differential operators of Example 3.4 at $d = 2, \Delta = (2)$ (`cutAndJoinOp_two_indiscrete`) and $d = 3, \Delta = (2, 1)$ (`cutAndJoinOp_three_singletonSecondRow`).
  - Identification of $C_{\Delta_1 \Delta_2}^{\Delta_3} = \frac{d!}{|C_{\Delta_3}|} \mu_0^{h, d}(\Delta_1, \Delta_2, \Delta_3)$ with the class-algebra structure constants of $Z(\mathbb{C}[S_d])$ (`centerStructureConst_eq_structureConstant`, Eq. (3) & Eq. (22)), Theorem A / Theorem 3.5 on the weighted-degree-$d$ polynomial space (`cutAndJoinOp_comp_apply_of_mem_weightedTimePoly`, `cutAndJoinDegOp_mul`, Eq. (2) & Eq. (21)), and Corollary 3.6 establishing the $\mathbb{C}$-algebra isomorphism $\mathcal{W}_d \simeq_{\mathbb{C}} Z(\mathbb{C}[S_d])$ both over $\mathbb{C}[z, z^{-1}]$ (`cutAndJoinCenterAlgEquiv`, Eq. (25)–(26)) and at any $z \in \mathbb{C}^\times$ (`cutAndJoinScalarCenterAlgEquiv`).
- **Hurwitz generating functions and differential equations (Theorem B and Section 4)**:
  - Multivariate formal power series $\Phi_g\{z \mid (u_1, \Delta_1), \dots, (u_n, \Delta_n) \mid p^{(1)}, \dots, p^{(k)}, p\}$ (`hurwitzGenFun`, Eq. (4) & Eq. (28)–(29)), its character expansion (`coeff_hurwitzGenFun_eq_sum_normalizedChar`), and the $g = 0$ hook (`hurwitzInitialVal_zero_zero_eq_monomial`, Eq. (30)) and Cauchy–Littlewood (`hurwitzInitialVal_zero_one_eq_cauchyLittlewood`, Eq. (31)) initial values.
  - Symplectic-cutting genus-loss formulas (`hurwitzGenus_step_eq`, `hurwitzEulerDefect_step_sub`, Remark 4.3 / Eq. (35)), Theorem B / Theorem 4.2 ($\frac{\partial \Phi_g}{\partial u_i} = W(\Delta_i, z) \Phi_g$, `pderiv_hurwitzGenFun`, Eq. (5) & Eq. (32)), Corollary 4.4 expressing $\Phi_g$ via $\prod_{i=1}^n \exp(u_i W(\Delta_i, z))$ (`hurwitzGenFun_eq_prod_expSeriesOp`, `hurwitzGenFun_simple_single`, `hurwitzGenFun_simple_double`, Eq. (36)–(38)), and Example 4.5 computing the degree-$3$, $\Delta = (2, 1)$ series through $u^3$ (`trunc_four_hurwitzGenFun_three_singletonSecondRow`).

Minor typographical repairs and domain/parameter conventions for `arXiv:1511.00823v5` (together with witnesses and sharp formulations) are documented in `## Formalization Notes`.

## Module Mapping

| Paper section (`arXiv:1511.00823v5`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 2 (`main.tex:164–283`) | `Papers/arxiv_1511_00823/GeneralizedHurwitz.lean` | Conjugacy class sizes, central class sums, normalized characters $\phi_\lambda(\Delta)$, commutator sum, monodromy and character Hurwitz formulas, Riemann–Hurwitz parity integrality, Schur expansion, Lemma 2.1 gluing, and Eq. (7) / antidiagonal-gluing witnesses |
| Sections 2–4 polynomial/series algebra (`main.tex:214–221, 322–325, 507–528`) | `Papers/arxiv_1511_00823/TimePolynomial.lean` | Multiplicity factorials $\Delta!$, Laurent powers of $z$, time monomials $p_\Delta$ and weighted-degree-$d$ basis, differential operators $\partial / \partial p_\Delta$ and duality, and formal power series operator exponentials $\exp(u_i L)$ |
| Section 1 (Theorem A) & Section 3 (`main.tex:114–140, 286–411`) | `Papers/arxiv_1511_00823/CutAndJoin.lean` | $W(\Delta, z)$, $\hat{W}(\Delta, z)$, $S_\lambda\{p, z\}$, Lemma 3.3, Example 3.4, structure constants, Theorem 3.5 / Theorem A, Corollary 3.6 ($\mathcal{W}_d \simeq_{\mathbb{C}} Z(\mathbb{C}[S_d])$), and ungraded degree-$4$ witnesses |
| Section 1 (Theorem B) & Section 4 (`main.tex:142–160, 413–543`) | `Papers/arxiv_1511_00823/GeneratingFunction.lean` | Generating series $\Phi_g$, character expansion, hook and Cauchy–Littlewood initial values, Theorem 4.2 / Theorem B, Remark 4.3, Corollary 4.4, and Example 4.5 |
