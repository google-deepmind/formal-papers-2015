module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, Chithra Sudev,
   "On the Curling Number of Certain Graphs", arXiv:1506.00813 (v2),
   https://arxiv.org/abs/1506.00813. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Hyperfactorial
public import Papers.arxiv_1506_00813.Basic

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Curling Number and Compound Curling Number of Set-Graphs

This module formalizes Section 4 of Johan Kok, Naduvath Sudev, and Chithra Sudev,
*On the Curling Number of Certain Graphs* (`arXiv:1506.00813v2`), studying the vertex degrees,
curling numbers, compound curling numbers, hyperfactorial representations, and perfect-square
criteria for set-graphs $G_{A^{(n)}}$ associated with finite sets, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1506_00813.SetGraphVertex`, `Papers.arxiv_1506_00813.instFintypeSetGraphVertex`,
  and `Papers.arxiv_1506_00813.setGraph`: the vertex type of non-empty subsets $B \subseteq A$
  and the set-graph $G_A$ joining distinct subsets with non-empty intersection, defined without
  decidable equality assumptions on the ambient element type, together with isomorphism invariance
  `Papers.arxiv_1506_00813.setGraphIsoOfCardEq` across finite sets of equal cardinality.
* `Papers.arxiv_1506_00813.card_setGraphVertex`,
  `Papers.arxiv_1506_00813.odd_card_setGraphVertex`, and
  `Papers.arxiv_1506_00813.setGraph_connected`: exact vertex count $|V(G_A)| = 2^{|A|} - 1$, odd
  order for every non-empty $A$, and connectedness via the universal apex vertex $A$.
* `Papers.arxiv_1506_00813.vertexDeg_setGraph`,
  `Papers.arxiv_1506_00813.vertexDeg_setGraph_eq_iff_card_eq`, and
  `Papers.arxiv_1506_00813.vertexDeg_setGraph_eq_of_card_eq`: exact vertex degree formula
  $d_{G_A}(B) = 2^{|A|} - 2^{|A| - |B|} - 1$ and the characterization that two vertices of $G_A$
  have equal degree if and only if their underlying subsets have equal cardinality.
* `Papers.arxiv_1506_00813.presentDegrees_setGraph`,
  `Papers.arxiv_1506_00813.degMult_setGraph`,
  `Papers.arxiv_1506_00813.curlingNumber_setGraph`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph`,
  `Papers.arxiv_1506_00813.identityCurlingCount_setGraph`, and
  `Papers.arxiv_1506_00813.curlingIndex_setGraph`: exact degree spectrum, binomial degree
  multiplicities $\binom{|A|}{s}$, curling number
  $\mathrm{cn}(G_A) = \binom{|A|}{\lfloor |A|/2 \rfloor}$, compound curling number
  $\mathrm{cn}^c(G_A) = \prod_{i=1}^{|A|} \binom{|A|}{i}$, identity curling count, and curling
  index of $G_A$.
* `Papers.arxiv_1506_00813.factorial_pow_mul_prod_choose`,
  `Papers.arxiv_1506_00813.factorial_pow_mul_compoundCurlingNumber_setGraph`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_eq_hyperfactorial_div`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_eq_prod_pow_div`, and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_ne_hyperfactorial_div_sub_one`:
  using `Nat.hyperfactorial` ($H(n) = \prod_{i=1}^n i^i$), the exact identity
  $(n!)^{n+1} \prod_{i=1}^n \binom{n}{i} = H(n)^2$, the quotient formulas
  $\mathrm{cn}^c(G_A) = H(|A|)^2 / (|A|!)^{|A|+1} = (\prod_{i=1}^{|A|} i^i)^2 / (|A|!)^{|A|+1}$,
  and disproof of the literal $- 1$ offset together with the concrete connected $3$-vertex witness
  at $|A| = 2$.
* `Papers.arxiv_1506_00813.prod_Icc_choose_odd`,
  `Papers.arxiv_1506_00813.prod_Icc_choose_even`,
  `Papers.arxiv_1506_00813.not_isSquare_centralBinom`, and
  `Papers.arxiv_1506_00813.isSquare_compoundCurlingNumber_setGraph_iff`: symmetric binomial
  product factorizations, non-squareness of central binomial coefficients $\binom{2k}{k}$
  ($k \ge 1$) via Bertrand's postulate, and the theorem that $\mathrm{cn}^c(G_A)$ is a perfect
  square if and only if $|A|$ is odd.

## Source correspondence

* Section 4 (`main.tex` lines 483–489, Definition 4.1 / `D-SG` and Proposition 4.2):
  `SetGraphVertex`, `setGraph`, `setGraph_adj`, `setGraph_adj_iff_inter_nonempty`,
  `card_setGraphVertex`, `setGraph_connected`, `setGraphIsoOfCardEq`, and
  `odd_card_setGraphVertex`.
* Section 4 (`main.tex` lines 493–495, Theorem 4.3 / `T-SGDV`): `vertexDeg_setGraph`,
  `vertexDeg_setGraph_lt_iff_card_lt`, `vertexDeg_setGraph_eq_iff_card_eq`, and
  `vertexDeg_setGraph_eq_of_card_eq`.
* Section 4 (`main.tex` lines 499–506, Theorem 4.4 / `T-CNSG`): `presentDegrees_setGraph`,
  `degMult_setGraph`, `curlingNumber_setGraph`, `compoundCurlingNumber_setGraph`,
  `identityCurlingCount_setGraph`, and `curlingIndex_setGraph`.
* Section 4 (`main.tex` lines 510–515, Proposition 4.5): `factorial_pow_mul_prod_choose`,
  `factorial_pow_mul_compoundCurlingNumber_setGraph`, `factorial_pow_dvd_hyperfactorial_sq`,
  `compoundCurlingNumber_setGraph_eq_hyperfactorial_div`,
  `compoundCurlingNumber_setGraph_eq_prod_pow_div`,
  `compoundCurlingNumber_setGraph_ne_hyperfactorial_div_sub_one`,
  `compoundCurlingNumber_setGraph_int_ne_sub_one`, and
  `compoundCurlingNumber_setGraph_fin2_ne_sub_one`.
* Section 4 (`main.tex` lines 517–524, Theorem 4.6): `prod_Icc_choose_odd`,
  `prod_Icc_choose_even`, `not_isSquare_sq_mul_centralBinom`, `not_isSquare_centralBinom`, and
  `isSquare_compoundCurlingNumber_setGraph_iff`.

## Formalization Notes

* In Proposition 4.5 (`main.tex` lines 510–515), the statement and proof write
  $\mathrm{cn}^c(G_{A^{(n)}}) = \frac{1}{(n!)^{n+1}} (\prod_{i=1}^n i^i)^2 - 1$ (with a reciprocal
  denominator typo $\frac{H^2(n)}{1/(n!)^{n+1}}$ in the intermediate step on line 514). Dropping
  the $i = 0$ factor $\binom{n}{0} = 1$ from the full Pascal row product
  $\prod_{i=0}^n \binom{n}{i} = \frac{H(n)^2}{(n!)^{n+1}}$ divides by $1$ rather than subtracting
  $1$, so the exact value is $\mathrm{cn}^c(G_{A^{(n)}}) = \frac{H(n)^2}{(n!)^{n+1}}$
  (`compoundCurlingNumber_setGraph_eq_hyperfactorial_div`). Because $\mathrm{cn}^c(G_A) \ge 1$, the
  literal $- 1$ formula never holds (`compoundCurlingNumber_setGraph_ne_hyperfactorial_div_sub_one`
  and `compoundCurlingNumber_setGraph_int_ne_sub_one`); in particular, for $n = 2$ the connected
  $3$-vertex set-graph on `Fin 2` has $\mathrm{cn}^c = 2$ whereas $H(2)^2 / (2!)^3 - 1 = 16 / 8 - 1
  = 1$ (`compoundCurlingNumber_setGraph_fin2_ne_sub_one`).
* In the proof of Theorem 4.6 (`main.tex` lines 521 and 523), the displayed squared factors write
  $(\prod_{i=1}^n \binom{n}{(n-1)/2})^2$ and $(\prod_{i=1}^n \binom{n}{n/2 - 1})^2$ with constant
  summand and upper limit $n$; the intended paired products clarified by the preceding ellipses are
  $(\prod_{i=1}^{(n-1)/2} \binom{n}{i})^2$ (`prod_Icc_choose_odd`) and
  $(\prod_{i=1}^{n/2 - 1} \binom{n}{i})^2 \binom{n}{n/2}$ (`prod_Icc_choose_even`), and the theorem
  statement itself holds for every non-empty finite set $A$.
-/

public section

namespace Papers.arxiv_1506_00813

/-! ### Definition of set-graphs, vertex count, connectedness, and isomorphism invariance -/

/-- A vertex of the set-graph $G_A$ associated with `A : Finset α`, namely a non-empty subset
$B \subseteq A$. -/
@[expose] def SetGraphVertex {α : Type*} (A : Finset α) : Type _ :=
  { B : Finset α // B ⊆ A ∧ B.Nonempty }

/-- Explicit constructor for `SetGraphVertex A` from a finite subset `B ⊆ A` and a non-emptiness
witness. -/
@[expose] def SetGraphVertex.mkOfSubset {α : Type*} {A : Finset α} (B : Finset α)
    (hsub : B ⊆ A) (hne : B.Nonempty) : SetGraphVertex A := ⟨B, hsub, hne⟩

@[simp] theorem SetGraphVertex.val_mkOfSubset {α : Type*} {A : Finset α} (B : Finset α)
    (hsub : B ⊆ A) (hne : B.Nonempty) : (SetGraphVertex.mkOfSubset B hsub hne).1 = B := rfl

/-- Two set-graph vertices are equal if and only if their underlying finite subsets coincide. -/
@[ext] theorem SetGraphVertex.ext {α : Type*} {A : Finset α} {B C : SetGraphVertex A}
    (h : B.1 = C.1) : B = C := Subtype.ext h

/-- The underlying finite subset of a vertex in `SetGraphVertex A` is contained in `A`. -/
theorem SetGraphVertex.subset {α : Type*} {A : Finset α} (B : SetGraphVertex A) : B.1 ⊆ A := B.2.1

/-- The underlying finite subset of a vertex in `SetGraphVertex A` is non-empty. -/
theorem SetGraphVertex.nonempty {α : Type*} {A : Finset α} (B : SetGraphVertex A) :
    B.1.Nonempty := B.2.2

/-- Every vertex in `SetGraphVertex A` represents a subset of cardinality at least $1$. -/
theorem SetGraphVertex.one_le_card {α : Type*} {A : Finset α} (B : SetGraphVertex A) :
    1 ≤ B.1.card := Finset.card_pos.mpr B.2.2

/-- Every vertex in `SetGraphVertex A` represents a subset of cardinality at most `A.card`. -/
theorem SetGraphVertex.card_le {α : Type*} {A : Finset α} (B : SetGraphVertex A) :
    B.1.card ≤ A.card := Finset.card_le_card B.2.1

/-- The subset cardinality of any `B : SetGraphVertex A` lies in `Finset.Icc 1 A.card`. -/
theorem SetGraphVertex.mem_Icc_card {α : Type*} {A : Finset α} (B : SetGraphVertex A) :
    B.1.card ∈ Finset.Icc 1 A.card :=
  Finset.mem_Icc.mpr ⟨SetGraphVertex.one_le_card B, SetGraphVertex.card_le B⟩

/-- Finite-type structure on `SetGraphVertex A`, constructed without decidable equality assumptions
on `α` from the non-empty subsets in `A.powerset`. -/
noncomputable instance instFintypeSetGraphVertex {α : Type*} (A : Finset α) :
    Fintype (SetGraphVertex A) := by
  classical
  refine Fintype.ofEquiv { B : Finset α // B ∈ A.powerset.filter Finset.Nonempty }
    { toFun := fun B ↦ ⟨B.1, Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1,
        (Finset.mem_filter.mp B.2).2⟩
      invFun := fun B ↦ ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr B.2.1, B.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The universal apex vertex of `SetGraphVertex A` given by the full set `A` itself when `A` is
non-empty. -/
@[expose] def topSetGraphVertex {α : Type*} {A : Finset α} (hA : A.Nonempty) : SetGraphVertex A :=
  SetGraphVertex.mkOfSubset A Finset.Subset.rfl hA

@[simp] theorem val_topSetGraphVertex {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    (topSetGraphVertex hA).1 = A := rfl

/-- `SetGraphVertex A` is non-empty if and only if `A` is non-empty. -/
theorem nonempty_setGraphVertex_iff {α : Type*} (A : Finset α) :
    Nonempty (SetGraphVertex A) ↔ A.Nonempty := by
  refine ⟨fun ⟨B⟩ ↦ ?_, fun hA ↦ ⟨topSetGraphVertex hA⟩⟩
  obtain ⟨x, hx⟩ := B.2.2; exact ⟨x, B.2.1 hx⟩

/-- The vertex count of `SetGraphVertex A` is $2^{|A|} - 1$. -/
@[simp] theorem card_setGraphVertex {α : Type*} (A : Finset α) :
    Fintype.card (SetGraphVertex A) = 2 ^ A.card - 1 := by
  classical
  have hequiv : SetGraphVertex A ≃ { B : Finset α // B ∈ A.powerset.erase ∅ } :=
    { toFun := fun B ↦ ⟨B.1, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp B.2.2,
        Finset.mem_powerset.mpr B.2.1⟩⟩
      invFun := fun B ↦ ⟨B.1, Finset.mem_powerset.mp (Finset.mem_erase.mp B.2).2,
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp B.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]

/-- Every set-graph on a non-empty finite set `A` has an odd number of vertices ($2^{|A|} - 1$). -/
theorem odd_card_setGraphVertex {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    Odd (Fintype.card (SetGraphVertex A)) := by
  rw [card_setGraphVertex]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hA).ne'
  rw [hk, Nat.pow_succ']
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact ⟨2 ^ k - 1, by omega⟩

/-- The set-graph $G_A$ associated with `A : Finset α`: distinct non-empty subsets
$B, C \subseteq A$ are adjacent if and only if they share at least one element. -/
def setGraph {α : Type*} (A : Finset α) : SimpleGraph (SetGraphVertex A) where
  Adj B C := B ≠ C ∧ ∃ x ∈ B.1, x ∈ C.1
  symm := ⟨fun _ _ ⟨hne, x, hxB, hxC⟩ ↦ ⟨hne.symm, x, hxC, hxB⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem setGraph_adj {α : Type*} {A : Finset α} (B C : SetGraphVertex A) :
    (setGraph A).Adj B C ↔ B ≠ C ∧ ∃ x ∈ B.1, x ∈ C.1 := Iff.rfl

/-- Intersection-form characterization of adjacency in `setGraph A` under `[DecidableEq α]`:
`B` and `C` are adjacent if and only if `B ≠ C` and `(B.1 ∩ C.1).Nonempty`. -/
theorem setGraph_adj_iff_inter_nonempty {α : Type*} [DecidableEq α] {A : Finset α}
    (B C : SetGraphVertex A) :
    (setGraph A).Adj B C ↔ B ≠ C ∧ (B.1 ∩ C.1).Nonempty := by
  simp only [setGraph_adj, Finset.Nonempty, Finset.mem_inter]

/-- Disjointness characterization of adjacency in `setGraph A`: `B` and `C` are adjacent if and
only if `B ≠ C` and `B.1` is not disjoint from `C.1`. -/
theorem setGraph_adj_iff_not_disjoint {α : Type*} {A : Finset α} (B C : SetGraphVertex A) :
    (setGraph A).Adj B C ↔ B ≠ C ∧ ¬ Disjoint B.1 C.1 := by
  rw [setGraph_adj, Finset.not_disjoint_iff]

/-- The full subset vertex `topSetGraphVertex hA` is adjacent in `setGraph A` to every other
vertex. -/
theorem setGraph_adj_topSetGraphVertex {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {B : SetGraphVertex A} (hB : B ≠ topSetGraphVertex hA) :
    (setGraph A).Adj (topSetGraphVertex hA) B := by
  obtain ⟨x, hx⟩ := B.2.2; exact ⟨hB.symm, x, B.2.1 hx, hx⟩

/-- For every non-empty finite set `A`, the set-graph `setGraph A` is connected. -/
theorem setGraph_connected {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    (setGraph A).Connected := by
  let top := topSetGraphVertex hA
  have : Nonempty (SetGraphVertex A) := ⟨top⟩
  refine SimpleGraph.Connected.mk fun B C ↦ ?_
  have hreach : ∀ D : SetGraphVertex A, (setGraph A).Reachable top D := fun D ↦ by
    rcases eq_or_ne D top with rfl | hne
    · exact SimpleGraph.Reachable.refl top
    · exact (setGraph_adj_topSetGraphVertex hA hne).reachable
  exact (hreach B).symm.trans (hreach C)

/-- Set-graphs depend up to graph isomorphism only on the cardinality of the underlying finite set:
whenever `A.card = B.card`, `setGraph A` and `setGraph B` are isomorphic simple graphs. -/
noncomputable def setGraphIsoOfCardEq {α β : Type*} {A : Finset α} {B : Finset β}
    (h : A.card = B.card) : setGraph A ≃g setGraph B := by
  classical
  have hcard : Fintype.card { x // x ∈ A } = Fintype.card { y // y ∈ B } := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  let e : { x // x ∈ A } ≃ { y // y ∈ B } := Fintype.equivOfCardEq hcard
  let fwdSet (S : Finset α) : Finset β :=
    (B.attach.filter fun v ↦ (e.symm v).1 ∈ S).map ⟨Subtype.val, Subtype.val_injective⟩
  let bwdSet (T : Finset β) : Finset α :=
    (A.attach.filter fun u ↦ (e u).1 ∈ T).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_fwd (S : Finset α) (y : β) :
      y ∈ fwdSet S ↔ ∃ hy : y ∈ B, (e.symm ⟨y, hy⟩).1 ∈ S := by
    simp only [fwdSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨y', hy'⟩, hS, hEq⟩ ↦ by subst hEq; exact ⟨hy', hS⟩,
      fun ⟨hy, hS⟩ ↦ ⟨⟨y, hy⟩, hS, rfl⟩⟩
  have hmem_bwd (T : Finset β) (x : α) :
      x ∈ bwdSet T ↔ ∃ hx : x ∈ A, (e ⟨x, hx⟩).1 ∈ T := by
    simp only [bwdSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨x', hx'⟩, hT, hEq⟩ ↦ by subst hEq; exact ⟨hx', hT⟩,
      fun ⟨hx, hT⟩ ↦ ⟨⟨x, hx⟩, hT, rfl⟩⟩
  have hfwd_sub (S : Finset α) : fwdSet S ⊆ B := fun y hy ↦ ((hmem_fwd S y).mp hy).1
  have hbwd_sub (T : Finset β) : bwdSet T ⊆ A := fun x hx ↦ ((hmem_bwd T x).mp hx).1
  have hfwd_ne (S : SetGraphVertex A) : (fwdSet S.1).Nonempty := by
    obtain ⟨x, hxS⟩ := S.2.2
    let u : { z // z ∈ A } := ⟨x, S.2.1 hxS⟩
    exact ⟨(e u).1, (hmem_fwd S.1 (e u).1).mpr ⟨(e u).2, by simpa [u] using hxS⟩⟩
  have hbwd_ne (T : SetGraphVertex B) : (bwdSet T.1).Nonempty := by
    obtain ⟨y, hyT⟩ := T.2.2
    let v : { z // z ∈ B } := ⟨y, T.2.1 hyT⟩
    exact ⟨(e.symm v).1, (hmem_bwd T.1 (e.symm v).1).mpr ⟨(e.symm v).2, by simpa [v] using hyT⟩⟩
  have hleft (S : SetGraphVertex A) : bwdSet (fwdSet S.1) = S.1 := by
    ext x; rw [hmem_bwd]
    refine ⟨fun ⟨hx, hmem⟩ ↦ ?_, fun hxS ↦ ⟨S.2.1 hxS, ?_⟩⟩
    · obtain ⟨_, hS⟩ := (hmem_fwd S.1 (e ⟨x, hx⟩).1).mp hmem; simpa using hS
    · exact (hmem_fwd S.1 (e ⟨x, S.2.1 hxS⟩).1).mpr ⟨(e ⟨x, S.2.1 hxS⟩).2, by simpa using hxS⟩
  have hright (T : SetGraphVertex B) : fwdSet (bwdSet T.1) = T.1 := by
    ext y; rw [hmem_fwd]
    refine ⟨fun ⟨hy, hmem⟩ ↦ ?_, fun hyT ↦ ⟨T.2.1 hyT, ?_⟩⟩
    · obtain ⟨_, hT⟩ := (hmem_bwd T.1 (e.symm ⟨y, hy⟩).1).mp hmem; simpa using hT
    · exact (hmem_bwd T.1 (e.symm ⟨y, T.2.1 hyT⟩).1).mpr
        ⟨(e.symm ⟨y, T.2.1 hyT⟩).2, by simpa using hyT⟩
  refine
    { toFun := fun S ↦ SetGraphVertex.mkOfSubset (fwdSet S.1) (hfwd_sub S.1) (hfwd_ne S)
      invFun := fun T ↦ SetGraphVertex.mkOfSubset (bwdSet T.1) (hbwd_sub T.1) (hbwd_ne T)
      left_inv := fun S ↦ SetGraphVertex.ext (hleft S)
      right_inv := fun T ↦ SetGraphVertex.ext (hright T)
      map_rel_iff' := fun {S₁ S₂} ↦ ?_ }
  simp only [setGraph_adj]
  constructor
  · rintro ⟨hne, y, hy₁, hy₂⟩
    obtain ⟨hyB, hx₁⟩ := (hmem_fwd S₁.1 y).mp hy₁
    obtain ⟨_, hx₂⟩ := (hmem_fwd S₂.1 y).mp hy₂
    exact ⟨fun hEq ↦ hne (congrArg _ hEq), (e.symm ⟨y, hyB⟩).1, hx₁, hx₂⟩
  · rintro ⟨hne, x, hx₁, hx₂⟩
    let u : { z // z ∈ A } := ⟨x, S₁.2.1 hx₁⟩
    refine ⟨fun hEq ↦ hne ?_, (e u).1,
      (hmem_fwd S₁.1 (e u).1).mpr ⟨(e u).2, by simpa [u] using hx₁⟩,
      (hmem_fwd S₂.1 (e u).1).mpr ⟨(e u).2, by simpa [u] using hx₂⟩⟩
    have hfEq : fwdSet S₁.1 = fwdSet S₂.1 := congrArg (fun X : SetGraphVertex B ↦ X.1) hEq
    exact SetGraphVertex.ext (by rw [← hleft S₁, hfEq, hleft S₂])

/-! ### Exact vertex degree formula and subset-cardinality correspondence -/

/-- Exact vertex degree formula in a set-graph: a non-empty subset $B \subseteq A$ has degree
$2^{|A|} - 2^{|A| - |B|} - 1$ in `setGraph A`. -/
theorem vertexDeg_setGraph {α : Type*} {A : Finset α} (B : SetGraphVertex A) :
    vertexDeg (setGraph A) B = 2 ^ A.card - 2 ^ (A.card - B.1.card) - 1 := by
  classical
  rw [vertexDeg_eq_degree, SimpleGraph.degree]
  let nonAdj : Finset (SetGraphVertex A) :=
    Finset.univ.filter fun C : SetGraphVertex A ↦ ¬ (setGraph A).Adj B C
  have huniv :
      (Finset.univ : Finset (SetGraphVertex A)) = (setGraph A).neighborFinset B ∪ nonAdj := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_union, SimpleGraph.mem_neighborFinset, nonAdj,
      Finset.mem_filter, true_and]
    exact iff_of_true trivial (em ((setGraph A).Adj B C))
  have hdisj : Disjoint ((setGraph A).neighborFinset B) nonAdj := by
    refine Finset.disjoint_left.mpr fun C h₁ h₂ ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at h₁; exact (Finset.mem_filter.mp h₂).2 h₁
  have htot :
      ((setGraph A).neighborFinset B).card + nonAdj.card = Fintype.card (SetGraphVertex A) := by
    rw [← Finset.card_union_of_disjoint hdisj, ← huniv, Finset.card_univ]
  let complSubsets : Finset (SetGraphVertex A) :=
    Finset.univ.filter fun C : SetGraphVertex A ↦ C.1 ⊆ A \ B.1
  have hB_not_mem : B ∉ complSubsets := by
    simp only [complSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hsub; obtain ⟨x, hxB⟩ := B.2.2; exact (Finset.mem_sdiff.mp (hsub hxB)).2 hxB
  have hnonAdj_eq : nonAdj = insert B complSubsets := by
    ext C
    simp only [nonAdj, complSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, setGraph_adj]
    constructor
    · intro hnot
      rcases eq_or_ne C B with rfl | hne
      · exact Or.inl rfl
      · right; intro y hyC; rw [Finset.mem_sdiff]
        exact ⟨C.2.1 hyC, fun hyB ↦ hnot ⟨hne.symm, y, hyB, hyC⟩⟩
    · rintro (rfl | hsub)
      · exact fun ⟨hne, _⟩ ↦ hne rfl
      · rintro ⟨_, x, hxB, hxC⟩; exact (Finset.mem_sdiff.mp (hsub hxC)).2 hxB
  have hcompl_card : complSubsets.card = 2 ^ (A.card - B.1.card) - 1 := by
    rw [← Finset.card_sdiff_of_subset B.2.1, ← card_setGraphVertex (A \ B.1), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (C : SetGraphVertex A) (hC : C ∈ complSubsets) ↦
        SetGraphVertex.mkOfSubset C.1 (Finset.mem_filter.mp hC).2 C.2.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦
        SetGraphVertex.ext (congrArg (fun X : SetGraphVertex (A \ B.1) ↦ X.1) hEq)) ?_
    intro K _
    refine ⟨SetGraphVertex.mkOfSubset K.1 (K.2.1.trans Finset.sdiff_subset) K.2.2, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.2.1⟩
    · exact SetGraphVertex.ext rfl
  rw [hnonAdj_eq, Finset.card_insert_of_notMem hB_not_mem, hcompl_card, card_setGraphVertex] at htot
  have hB1 : 1 ≤ B.1.card := B.one_le_card
  have hBA : B.1.card ≤ A.card := B.card_le
  have hpow_le : 2 ^ (A.card - B.1.card) < 2 ^ A.card :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr (by omega)
  have hpow_pos : 1 ≤ 2 ^ (A.card - B.1.card) := Nat.one_le_two_pow
  omega

/-- The apex vertex `topSetGraphVertex hA` has maximum possible degree $2^{|A|} - 2$ in
`setGraph A`. -/
@[simp] theorem vertexDeg_topSetGraphVertex {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    vertexDeg (setGraph A) (topSetGraphVertex hA) = 2 ^ A.card - 2 := by
  rw [vertexDeg_setGraph, val_topSetGraphVertex, Nat.sub_self, pow_zero]; omega

private theorem setGraphDeg_strictMonoOn (n : ℕ) :
    StrictMonoOn (fun s ↦ 2 ^ n - 2 ^ (n - s) - 1) (Set.Icc 1 n) := by
  rintro s ⟨hs1, hsn⟩ t ⟨_, htn⟩ hst
  dsimp only
  have hpow_lt : 2 ^ (n - t) < 2 ^ (n - s) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr (by omega)
  have hpow_top : 2 ^ (n - s) < 2 ^ n :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr (by omega)
  have hpow_pos : 1 ≤ 2 ^ (n - t) := Nat.one_le_two_pow
  omega

/-- Vertex degree in `setGraph A` is strictly increasing with respect to subset cardinality. -/
theorem vertexDeg_setGraph_lt_iff_card_lt {α : Type*} {A : Finset α}
    {B C : SetGraphVertex A} :
    vertexDeg (setGraph A) B < vertexDeg (setGraph A) C ↔ B.1.card < C.1.card := by
  rw [vertexDeg_setGraph, vertexDeg_setGraph]
  exact (setGraphDeg_strictMonoOn A.card).lt_iff_lt
    ⟨B.one_le_card, B.card_le⟩ ⟨C.one_le_card, C.card_le⟩

/-- Vertex degree in `setGraph A` is monotone with respect to subset cardinality. -/
theorem vertexDeg_setGraph_le_iff_card_le {α : Type*} {A : Finset α}
    {B C : SetGraphVertex A} :
    vertexDeg (setGraph A) B ≤ vertexDeg (setGraph A) C ↔ B.1.card ≤ C.1.card := by
  rw [vertexDeg_setGraph, vertexDeg_setGraph]
  exact (setGraphDeg_strictMonoOn A.card).le_iff_le
    ⟨B.one_le_card, B.card_le⟩ ⟨C.one_le_card, C.card_le⟩

/-- Two vertices of `setGraph A` have the same degree if and only if their underlying subsets have
the same cardinality. -/
theorem vertexDeg_setGraph_eq_iff_card_eq {α : Type*} {A : Finset α}
    {B C : SetGraphVertex A} :
    vertexDeg (setGraph A) B = vertexDeg (setGraph A) C ↔ B.1.card = C.1.card := by
  rw [vertexDeg_setGraph, vertexDeg_setGraph]
  exact (setGraphDeg_strictMonoOn A.card).injOn.eq_iff
    ⟨B.one_le_card, B.card_le⟩ ⟨C.one_le_card, C.card_le⟩

/-- Vertices of `setGraph A` corresponding to non-empty subsets of `A` of equal cardinality have
equal vertex degree in `setGraph A`. -/
theorem vertexDeg_setGraph_eq_of_card_eq {α : Type*} {A : Finset α}
    {B C : SetGraphVertex A} (h : B.1.card = C.1.card) :
    vertexDeg (setGraph A) B = vertexDeg (setGraph A) C :=
  vertexDeg_setGraph_eq_iff_card_eq.mpr h

/-! ### Degree spectrum, curling number, compound curling number, and curling index of set-graphs -/

/-- The distinct vertex degrees occurring in `setGraph A` are precisely
$2^{|A|} - 2^{|A| - s} - 1$ for $1 \le s \le |A|$. -/
theorem presentDegrees_setGraph {α : Type*} (A : Finset α) :
    presentDegrees (setGraph A) =
      (Finset.Icc 1 A.card).image (fun s ↦ 2 ^ A.card - 2 ^ (A.card - s) - 1) := by
  ext d
  rw [mem_presentDegrees_iff_exists, Finset.mem_image]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B.1.card, B.mem_Icc_card, (vertexDeg_setGraph B).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
    have hpos : 0 < (A.powersetCard s).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hsn
    obtain ⟨K, hK⟩ := Finset.card_pos.mp hpos
    obtain ⟨hKA, hKs⟩ := Finset.mem_powersetCard.mp hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨SetGraphVertex.mkOfSubset K hKA hKne, ?_⟩
    rw [vertexDeg_setGraph, SetGraphVertex.val_mkOfSubset, hKs]

/-- The number of distinct vertex degrees present in `setGraph A` equals `A.card`. -/
@[simp]
theorem card_presentDegrees_setGraph {α : Type*} (A : Finset α) :
    (presentDegrees (setGraph A)).card = A.card := by
  rw [presentDegrees_setGraph, Finset.card_image_of_injOn]
  · simp
  · intro s hs t ht hEq
    exact (setGraphDeg_strictMonoOn A.card).injOn
      (Finset.mem_Icc.mp (Finset.mem_coe.mp hs))
      (Finset.mem_Icc.mp (Finset.mem_coe.mp ht)) hEq

/-- For every subset size $1 \le s \le |A|$, the degree $2^{|A|} - 2^{|A| - s} - 1$ has
multiplicity $\binom{|A|}{s}$ in `setGraph A`. -/
theorem degMult_setGraph {α : Type*} (A : Finset α) {s : ℕ} (hs : s ∈ Finset.Icc 1 A.card) :
    degMult (setGraph A) (2 ^ A.card - 2 ^ (A.card - s) - 1) = A.card.choose s := by
  classical
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  rw [degMult_def, ← Finset.card_powersetCard s A]
  refine Finset.card_bij (fun (B : SetGraphVertex A) _ ↦ B.1) ?_
    (fun _ _ _ _ hEq ↦ SetGraphVertex.ext hEq) ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rw [vertexDeg_setGraph] at hB
    have hcard : B.1.card = s :=
      (setGraphDeg_strictMonoOn A.card).injOn ⟨B.one_le_card, B.card_le⟩ ⟨hs1, hsn⟩ hB
    exact Finset.mem_powersetCard.mpr ⟨B.2.1, hcard⟩
  · intro K hK
    obtain ⟨hKA, hKs⟩ := Finset.mem_powersetCard.mp hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨SetGraphVertex.mkOfSubset K hKA hKne, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [vertexDeg_setGraph, SetGraphVertex.val_mkOfSubset, hKs]

/-- The curling number of the set-graph `setGraph A` on a non-empty finite set `A` is the middle
binomial coefficient $\binom{|A|}{\lfloor |A| / 2 \rfloor}$. -/
theorem curlingNumber_setGraph {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    curlingNumber (setGraph A) = A.card.choose (A.card / 2) := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_setGraph, Finset.sup_image]
  have hcongr :
      (Finset.Icc 1 A.card).sup
          ((degMult (setGraph A)) ∘ fun s ↦ 2 ^ A.card - 2 ^ (A.card - s) - 1) =
        (Finset.Icc 1 A.card).sup (fun s ↦ A.card.choose s) :=
    Finset.sup_congr rfl fun s hs ↦ degMult_setGraph A hs
  rw [hcongr]
  have hn1 : 1 ≤ A.card := Finset.card_pos.mpr hA
  apply le_antisymm
  · exact Finset.sup_le fun s _ ↦ Nat.choose_le_middle s A.card
  · rcases eq_or_lt_of_le hn1 with hEq1 | hgt1
    · rw [← hEq1]
      decide
    · exact Finset.le_sup (f := fun s ↦ A.card.choose s) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- The compound curling number of the set-graph `setGraph A` equals the product
$\prod_{i=1}^{|A|} \binom{|A|}{i}$. -/
theorem compoundCurlingNumber_setGraph {α : Type*} (A : Finset α) :
    compoundCurlingNumber (setGraph A) = ∏ i ∈ Finset.Icc 1 A.card, A.card.choose i := by
  rw [compoundCurlingNumber_def, presentDegrees_setGraph, Finset.prod_image]
  · exact Finset.prod_congr rfl fun i hi ↦ degMult_setGraph A hi
  · intro s hs t ht hEq
    exact (setGraphDeg_strictMonoOn A.card).injOn
      (Finset.mem_Icc.mp (Finset.mem_coe.mp hs))
      (Finset.mem_Icc.mp (Finset.mem_coe.mp ht)) hEq

private theorem choose_strictMono_half (n : ℕ) :
    StrictMonoOn (fun s ↦ n.choose s) (Set.Iic (n / 2)) := by
  intro a _ b hb hab
  have hstep : ∀ r, r < n / 2 → n.choose r < n.choose (r + 1) := by
    intro r hr
    have hmul := Nat.choose_succ_right_eq n r
    have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
    have hlt_mul : n.choose r * (r + 1) < n.choose (r + 1) * (r + 1) := by
      rw [hmul]
      exact (Nat.mul_lt_mul_left hpos).mpr (by omega)
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  induction b with
  | zero => omega
  | succ b ih =>
    have hb_lt : b < n / 2 := by
      have : b + 1 ≤ n / 2 := hb
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih (Nat.le_of_lt hb_lt) hlt).trans (hstep b hb_lt)
    · exact hstep a hb_lt

private theorem choose_eq_middle_iff {n s : ℕ} (hs : s ≤ n) :
    n.choose s = n.choose (n / 2) ↔ s = n / 2 ∨ s = n - n / 2 := by
  constructor
  · intro hEq
    rcases le_or_gt s (n / 2) with hle | hgt
    · left; rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exact absurd hEq
          ((choose_strictMono_half n (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hlt).ne)
    · right
      have hsymm : n.choose (n - s) = n.choose (n / 2) := by rw [Nat.choose_symm hs, hEq]
      have hsub_le : n - s ≤ n / 2 := by omega
      rcases eq_or_lt_of_le hsub_le with hsub_eq | hsub_lt
      · omega
      · exact absurd hsymm ((choose_strictMono_half n
          (Set.mem_Iic.mpr hsub_le) (Set.mem_Iic.mpr le_rfl) hsub_lt).ne)
  · rintro (rfl | rfl)
    · rfl
    · exact Nat.choose_symm (Nat.div_le_self n 2)

/-- Exact number of identity curling subsequences of `setGraph A` for a non-empty finite set `A`:
$\mathrm{ic}(G_A) = 2$ when $|A| \ge 3$ is odd (attained by the two middle subset sizes
$\lfloor |A|/2 \rfloor$ and $\lceil |A|/2 \rceil$), and $\mathrm{ic}(G_A) = 1$ when $|A| = 1$ or
$|A|$ is even. -/
theorem identityCurlingCount_setGraph {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    identityCurlingCount (setGraph A) = if Odd A.card ∧ 3 ≤ A.card then 2 else 1 := by
  have : Nonempty (SetGraphVertex A) := (nonempty_setGraphVertex_iff A).mpr hA
  rw [identityCurlingCount_eq_card_filter, curlingNumber_setGraph hA, presentDegrees_setGraph]
  let f : ℕ → ℕ := fun s ↦ 2 ^ A.card - 2 ^ (A.card - s) - 1
  have hinj : Set.InjOn f (Finset.Icc 1 A.card : Set ℕ) :=
    fun s hs t ht hEq ↦ (setGraphDeg_strictMonoOn A.card).injOn
      (Finset.mem_Icc.mp (Finset.mem_coe.mp hs)) (Finset.mem_Icc.mp (Finset.mem_coe.mp ht)) hEq
  have hsub :
      (((Finset.Icc 1 A.card).filter
        fun s ↦ degMult (setGraph A) (f s) = A.card.choose (A.card / 2) : Finset ℕ) : Set ℕ) ⊆
        (Finset.Icc 1 A.card : Set ℕ) :=
    fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_filter s (Finset.mem_coe.mp hs))
  rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono hsub)]
  have hfilt :
      ((Finset.Icc 1 A.card).filter
          (fun s ↦ degMult (setGraph A) (f s) = A.card.choose (A.card / 2))) =
        (Finset.Icc 1 A.card).filter (fun s ↦ A.card.choose s = A.card.choose (A.card / 2)) :=
    Finset.filter_congr fun s hs ↦ by rw [degMult_setGraph A hs]
  rw [hfilt]
  have hn1 : 1 ≤ A.card := Finset.card_pos.mpr hA
  split_ifs with hcond
  · rcases hcond with ⟨⟨k, hk⟩, h3⟩
    have hset :
        (Finset.Icc 1 A.card).filter (fun s ↦ A.card.choose s = A.card.choose (A.card / 2)) =
          {k, k + 1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hsn⟩, hEq⟩ ↦ ?_, fun hs ↦ ?_⟩
      · rcases (choose_eq_middle_iff hsn).mp hEq with rfl | rfl <;> omega
      · have hsn : s ≤ A.card := by omega
        refine ⟨⟨by omega, hsn⟩, (choose_eq_middle_iff hsn).mpr ?_⟩
        rcases hs with rfl | rfl <;> omega
    rw [hset, Finset.card_pair (by omega)]
  · rcases eq_or_lt_of_le hn1 with hEq1 | hgt1
    · have hset :
          (Finset.Icc 1 A.card).filter (fun s ↦ A.card.choose s = A.card.choose (A.card / 2)) =
            {1} := by rw [← hEq1]; decide
      rw [hset, Finset.card_singleton]
    · have heven : Even A.card := by
        by_contra hne; obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hne
        exact hcond ⟨⟨m, hm⟩, by omega⟩
      rcases heven with ⟨k, hk⟩
      have hset :
          (Finset.Icc 1 A.card).filter (fun s ↦ A.card.choose s = A.card.choose (A.card / 2)) =
            {k} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, hsn⟩, hEq⟩ ↦ ?_, fun hsk ↦ ?_⟩
        · rcases (choose_eq_middle_iff hsn).mp hEq with rfl | rfl <;> omega
        · subst hsk; have hsn : s ≤ A.card := by omega
          exact ⟨⟨by omega, hsn⟩, (choose_eq_middle_iff hsn).mpr (Or.inl (by omega))⟩
      rw [hset, Finset.card_singleton]

/-- Exact curling index of `setGraph A` for a non-empty finite set `A`: $\vartheta(G_A) = 4$ when
$|A| \ge 3$ is odd, and $\vartheta(G_A) = 1$ when $|A| = 1$ or $|A|$ is even. -/
theorem curlingIndex_setGraph {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    curlingIndex (setGraph A) = if Odd A.card ∧ 3 ≤ A.card then 4 else 1 := by
  have : Nonempty (SetGraphVertex A) := (nonempty_setGraphVertex_iff A).mpr hA
  have hic := identityCurlingCount_setGraph hA
  split_ifs at hic ⊢
  · rw [curlingIndex_eq_ic_add_factorial_of_ic_eq_two (setGraph A) hic, hic]; decide
  · exact curlingIndex_eq_one_of_ic_eq_one (setGraph A) hic

/-! ### Hyperfactorial identity and disproof of the `- 1` offset in Proposition 4.5 -/

/-- Exact multiplicative Pascal-row / hyperfactorial identity:
$(n!)^{n+1} \prod_{i=1}^n \binom{n}{i} = H(n)^2$, where $H(n)$ is `Nat.hyperfactorial n`. -/
theorem factorial_pow_mul_prod_choose (n : ℕ) :
    (n.factorial) ^ (n + 1) * (∏ i ∈ Finset.Icc 1 n, n.choose i) = (Nat.hyperfactorial n) ^ 2 := by
  have hrange : ∏ k ∈ Finset.range (n + 1), n.choose k = ∏ i ∈ Finset.Icc 1 n, n.choose i := by
    have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.prod_insert (by simp), Nat.choose_zero_right, one_mul]
  calc
    (n.factorial) ^ (n + 1) * (∏ i ∈ Finset.Icc 1 n, n.choose i)
      = (n.superFactorial * n.hyperfactorial) * (∏ k ∈ Finset.range (n + 1), n.choose k) := by
          rw [Nat.superFactorial_mul_hyperfactorial, hrange]
    _ = ((∏ k ∈ Finset.range (n + 1), n.choose k) * n.superFactorial) * n.hyperfactorial := by
          ring
    _ = n.hyperfactorial * n.hyperfactorial := by rw [Nat.prod_choose_mul_superFactorial]
    _ = (Nat.hyperfactorial n) ^ 2 := (sq _).symm

/-- For every finite set `A`, $(|A|!)^{|A|+1} \, \mathrm{cn}^c(G_A) = H(|A|)^2$. -/
theorem factorial_pow_mul_compoundCurlingNumber_setGraph {α : Type*} (A : Finset α) :
    (A.card.factorial) ^ (A.card + 1) * compoundCurlingNumber (setGraph A) =
      (Nat.hyperfactorial A.card) ^ 2 := by
  rw [compoundCurlingNumber_setGraph, factorial_pow_mul_prod_choose]

/-- For every $n \in \mathbb{N}$, $(n!)^{n+1}$ divides $H(n)^2$. -/
theorem factorial_pow_dvd_hyperfactorial_sq (n : ℕ) :
    (n.factorial) ^ (n + 1) ∣ (Nat.hyperfactorial n) ^ 2 :=
  ⟨∏ i ∈ Finset.Icc 1 n, n.choose i, (factorial_pow_mul_prod_choose n).symm⟩

/-- Exact hyperfactorial quotient formula for the compound curling number of `setGraph A` (without
the extraneous $- 1$ term): $\mathrm{cn}^c(G_A) = H(|A|)^2 / (|A|!)^{|A|+1}$. -/
theorem compoundCurlingNumber_setGraph_eq_hyperfactorial_div {α : Type*} (A : Finset α) :
    compoundCurlingNumber (setGraph A) =
      (Nat.hyperfactorial A.card) ^ 2 / (A.card.factorial) ^ (A.card + 1) := by
  have hpos : 0 < (A.card.factorial) ^ (A.card + 1) := Nat.pow_pos (Nat.factorial_pos A.card)
  rw [← factorial_pow_mul_compoundCurlingNumber_setGraph A, Nat.mul_div_right _ hpos]

/-- Direct inline-product form of the hyperfactorial quotient formula for `setGraph A`:
$\mathrm{cn}^c(G_A) = (\prod_{i=1}^{|A|} i^i)^2 / (|A|!)^{|A|+1}$. -/
theorem compoundCurlingNumber_setGraph_eq_prod_pow_div {α : Type*} (A : Finset α) :
    compoundCurlingNumber (setGraph A) =
      (∏ i ∈ Finset.Icc 1 A.card, i ^ i) ^ 2 / (A.card.factorial) ^ (A.card + 1) := by
  rw [Nat.prod_Icc_pow_self, compoundCurlingNumber_setGraph_eq_hyperfactorial_div]

/-- For every finite set `A`, the literal $- 1$ formula
$H(|A|)^2 / (|A|!)^{|A|+1} - 1$ never equals $\mathrm{cn}^c(G_A)$. -/
theorem compoundCurlingNumber_setGraph_ne_hyperfactorial_div_sub_one {α : Type*} (A : Finset α) :
    compoundCurlingNumber (setGraph A) ≠
      (Nat.hyperfactorial A.card) ^ 2 / (A.card.factorial) ^ (A.card + 1) - 1 := by
  have hpos : 0 < compoundCurlingNumber (setGraph A) := compoundCurlingNumber_pos (setGraph A)
  rw [← compoundCurlingNumber_setGraph_eq_hyperfactorial_div A]
  omega

/-- Over $\mathbb{Z}$ (avoiding any natural-number truncated subtraction), the compound curling
number of `setGraph A` differs by $1$ from $H(|A|)^2 / (|A|!)^{|A|+1} - 1$. -/
theorem compoundCurlingNumber_setGraph_int_ne_sub_one {α : Type*} (A : Finset α) :
    (compoundCurlingNumber (setGraph A) : ℤ) ≠
      (((Nat.hyperfactorial A.card) ^ 2 / (A.card.factorial) ^ (A.card + 1) : ℕ) : ℤ) - 1 := by
  rw [← compoundCurlingNumber_setGraph_eq_hyperfactorial_div A]
  omega

/-! ### Perfect-square characterization of $\mathrm{cn}^c(G_A)$ via Bertrand's postulate -/

/-- For every $k \in \mathbb{N}$, the row-$(2k+1)$ binomial product over $1 \le i \le 2k+1$ equals
the square $(\prod_{i=1}^k \binom{2k+1}{i})^2$. -/
theorem prod_Icc_choose_odd (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 (2 * k + 1), (2 * k + 1).choose i =
      (∏ i ∈ Finset.Icc 1 k, (2 * k + 1).choose i) ^ 2 := by
  have htop : Finset.Icc 1 (2 * k + 1) = insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_top : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp only [Finset.mem_Icc]; omega
  have hsplit : Finset.Icc 1 (2 * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (2 * k)) := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rw [Finset.mem_Icc] at hi₁ hi₂; omega
  have hbij :
      ∏ j ∈ Finset.Icc (k + 1) (2 * k), (2 * k + 1).choose j =
        ∏ i ∈ Finset.Icc 1 k, (2 * k + 1).choose i := by
    refine Finset.prod_bij (fun j _ ↦ 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ hEq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨2 * k + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k + 1)).symm
  rw [htop, Finset.prod_insert hnot_top, Nat.choose_self, one_mul, hsplit,
    Finset.prod_union hdisj, hbij, sq]

/-- For every $k \ge 1$, the row-$2k$ binomial product over $1 \le i \le 2k$ factors into a squared
half-row product times the central binomial coefficient $\binom{2k}{k}$. -/
theorem prod_Icc_choose_even {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 1 (2 * k), (2 * k).choose i =
      (∏ i ∈ Finset.Icc 1 (k - 1), (2 * k).choose i) ^ 2 * (2 * k).choose k := by
  have htop : Finset.Icc 1 (2 * k) = insert (2 * k) (Finset.Icc 1 (2 * k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_top : 2 * k ∉ Finset.Icc 1 (2 * k - 1) := by simp only [Finset.mem_Icc]; omega
  have hmid :
      Finset.Icc 1 (2 * k - 1) =
        insert k (Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) (2 * k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hnot_mid : k ∉ Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) (2 * k - 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc (k + 1) (2 * k - 1)) := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rw [Finset.mem_Icc] at hi₁ hi₂; omega
  have hbij :
      ∏ j ∈ Finset.Icc (k + 1) (2 * k - 1), (2 * k).choose j =
        ∏ i ∈ Finset.Icc 1 (k - 1), (2 * k).choose i := by
    refine Finset.prod_bij (fun j _ ↦ 2 * k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ hEq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨2 * k - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k)).symm
  rw [htop, Finset.prod_insert hnot_top, Nat.choose_self, one_mul, hmid,
    Finset.prod_insert hnot_mid, Finset.prod_union hdisj, hbij]
  ring

private theorem factorization_centralBinom_eq_one_of_lt_of_le_two_mul {k p : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hgt : k < p) (hle : p ≤ 2 * k) :
    (Nat.centralBinom k).factorization p = 1 := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  apply le_antisymm
  · refine Nat.factorization_choose_le_one ?_
    calc
      2 * k < 2 * (k + 1) := by omega
      _ ≤ p * p := Nat.mul_le_mul hp.two_le (by omega)
      _ = p ^ 2 := (sq p).symm
  · have hfact := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at hfact
    have hcb_ne : (2 * k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hkf_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
    have hfact_p := congrArg (fun x : ℕ ↦ x.factorization p) hfact
    rw [Nat.factorization_mul (mul_ne_zero hcb_ne hkf_ne) hkf_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_mul hcb_ne hkf_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_factorial_eq_zero_of_lt hgt] at hfact_p
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hp.pos hle
    have h2kf_pos : 0 < (2 * k).factorial := Nat.factorial_pos (2 * k)
    have hm_ne : m ≠ 0 := by rintro rfl; omega
    rw [hm, Nat.factorization_mul hp.ne_zero hm_ne, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_self] at hfact_p
    omega

/-- For every $k \ge 1$ and non-zero $m \in \mathbb{N}$, $m^2 \binom{2k}{k}$ is not a perfect
square because a Bertrand prime $k < p \le 2k$ divides $m^2 \binom{2k}{k}$ to an odd power. -/
theorem not_isSquare_sq_mul_centralBinom {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    ¬ IsSquare (m ^ 2 * Nat.centralBinom k) := by
  rintro ⟨y, hy⟩
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hcb_ne : Nat.centralBinom k ≠ 0 := Nat.centralBinom_ne_zero k
  have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hy_ne : y ≠ 0 := by rintro rfl; exact mul_ne_zero hm2_ne hcb_ne hy
  have hlhs :
      (m ^ 2 * Nat.centralBinom k).factorization p = 2 * m.factorization p + 1 := by
    rw [Nat.factorization_mul hm2_ne hcb_ne, Finsupp.coe_add, Pi.add_apply, sq,
      Nat.factorization_mul hm hm, Finsupp.coe_add, Pi.add_apply,
      factorization_centralBinom_eq_one_of_lt_of_le_two_mul hk hp hgt hle]
    omega
  have hrhs : (y * y).factorization p = 2 * y.factorization p := by
    rw [Nat.factorization_mul hy_ne hy_ne, Finsupp.coe_add, Pi.add_apply]
    omega
  rw [hy, hrhs] at hlhs
  omega

/-- No central binomial coefficient $\binom{2k}{k}$ with $k \ge 1$ is a perfect square. -/
theorem not_isSquare_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSquare (Nat.centralBinom k) := by
  simpa using not_isSquare_sq_mul_centralBinom hk one_ne_zero

/-- The compound curling number $\mathrm{cn}^c(G_A)$ of the set-graph on a non-empty finite set
`A` is a perfect square if and only if `A.card` is odd. -/
theorem isSquare_compoundCurlingNumber_setGraph_iff {α : Type*} {A : Finset α}
    (hA : A.Nonempty) :
    IsSquare (compoundCurlingNumber (setGraph A)) ↔ Odd A.card := by
  constructor
  · intro hsq
    by_contra hnot_odd
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have hn1 : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hk1 : 1 ≤ k := by omega
    have hk2 : A.card = 2 * k := by omega
    rw [compoundCurlingNumber_setGraph, hk2, prod_Icc_choose_even hk1,
      ← Nat.centralBinom_eq_two_mul_choose] at hsq
    have hm_pos : 0 < ∏ i ∈ Finset.Icc 1 (k - 1), (2 * k).choose i :=
      Finset.prod_pos fun i hi ↦ Nat.choose_pos (by have := Finset.mem_Icc.mp hi; omega)
    exact not_isSquare_sq_mul_centralBinom hk1 hm_pos.ne' hsq
  · rintro ⟨k, hk⟩
    rw [compoundCurlingNumber_setGraph, hk, prod_Icc_choose_odd]
    exact ⟨∏ i ∈ Finset.Icc 1 k, (2 * k + 1).choose i, sq _⟩

/-! ### Concrete finite set-graph benchmarks ($n = 2, 3, 4$) -/

/-- Connectedness of the $3$-vertex set-graph on `Fin 2`. -/
theorem setGraph_fin2_connected :
    (setGraph (Finset.univ : Finset (Fin 2))).Connected :=
  setGraph_connected Finset.univ_nonempty

/-- The set-graph on `Fin 2` has $3$ vertices, curling number $2$, and compound curling number
$2$. -/
theorem invariants_setGraph_fin2 :
    Fintype.card (SetGraphVertex (Finset.univ : Finset (Fin 2))) = 3 ∧
      curlingNumber (setGraph (Finset.univ : Finset (Fin 2))) = 2 ∧
      compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 2))) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_setGraphVertex, Finset.card_univ, Fintype.card_fin]; decide
  · rw [curlingNumber_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]; decide
  · rw [compoundCurlingNumber_setGraph, Finset.card_univ, Fintype.card_fin]; decide

/-- Concrete connected $3$-vertex counterexample (`Fin 2`, $n = 2$) showing that
$\mathrm{cn}^c(G_{A^{(2)}}) = 2 \ne H(2)^2 / (2!)^3 - 1 = 16 / 8 - 1 = 1$, where the division
$16 / 8 = 2$ and subtraction $2 - 1 = 1$ are both exact. -/
theorem compoundCurlingNumber_setGraph_fin2_ne_sub_one :
    compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 2))) = 2 ∧
      (Nat.hyperfactorial 2) ^ 2 / (Nat.factorial 2) ^ (2 + 1) - 1 = 1 ∧
      compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 2))) ≠
        (Nat.hyperfactorial 2) ^ 2 / (Nat.factorial 2) ^ (2 + 1) - 1 := by
  refine ⟨invariants_setGraph_fin2.2.2, by rw [Nat.hyperfactorial_two]; decide, ?_⟩
  rw [invariants_setGraph_fin2.2.2, Nat.hyperfactorial_two]
  decide

/-- Concrete $7$-vertex odd-$n$ benchmark (`Fin 3`, $n = 3$): `setGraph` has curling number $3$,
identity curling count $2$, curling index $4$, and perfect-square compound curling number
$9 = 3^2$. -/
theorem invariants_setGraph_fin3 :
    Fintype.card (SetGraphVertex (Finset.univ : Finset (Fin 3))) = 7 ∧
      curlingNumber (setGraph (Finset.univ : Finset (Fin 3))) = 3 ∧
      identityCurlingCount (setGraph (Finset.univ : Finset (Fin 3))) = 2 ∧
      curlingIndex (setGraph (Finset.univ : Finset (Fin 3))) = 4 ∧
      compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 3))) = 9 ∧
      IsSquare (compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_setGraphVertex, Finset.card_univ, Fintype.card_fin]; decide
  · rw [curlingNumber_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]; decide
  · rw [identityCurlingCount_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]
    decide
  · rw [curlingIndex_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]; decide
  · rw [compoundCurlingNumber_setGraph, Finset.card_univ, Fintype.card_fin]; decide
  · rw [isSquare_compoundCurlingNumber_setGraph_iff Finset.univ_nonempty, Finset.card_univ,
      Fintype.card_fin]
    exact ⟨1, rfl⟩

/-- Concrete $15$-vertex even-$n$ benchmark (`Fin 4`, $n = 4$): `setGraph` has curling number $6$,
identity curling count $1$, curling index $1$, and non-square compound curling number $96$. -/
theorem invariants_setGraph_fin4 :
    Fintype.card (SetGraphVertex (Finset.univ : Finset (Fin 4))) = 15 ∧
      curlingNumber (setGraph (Finset.univ : Finset (Fin 4))) = 6 ∧
      identityCurlingCount (setGraph (Finset.univ : Finset (Fin 4))) = 1 ∧
      curlingIndex (setGraph (Finset.univ : Finset (Fin 4))) = 1 ∧
      compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 4))) = 96 ∧
      ¬ IsSquare (compoundCurlingNumber (setGraph (Finset.univ : Finset (Fin 4)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_setGraphVertex, Finset.card_univ, Fintype.card_fin]; decide
  · rw [curlingNumber_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]; decide
  · rw [identityCurlingCount_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]
    decide
  · rw [curlingIndex_setGraph Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]; decide
  · rw [compoundCurlingNumber_setGraph, Finset.card_univ, Fintype.card_fin]; decide
  · rw [isSquare_compoundCurlingNumber_setGraph_iff Finset.univ_nonempty, Finset.card_univ,
      Fintype.card_fin]
    decide

end Papers.arxiv_1506_00813
