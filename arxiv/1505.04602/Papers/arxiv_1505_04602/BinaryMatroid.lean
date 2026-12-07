module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen,
"An introduction to coding sequences of graphs", arXiv:1505.04602 (2015-05-18),
https://arxiv.org/abs/1505.04602v4. Copyright © 2015 Shamik Ghosh, Raibatak Sen Gupta, and M. K.
Sen.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.LinearAlgebra.Basis.SubspaceComplement

/-!
# Simple Binary Matroids, Linear Isomorphisms, and Elementary Row Operations

This module formalizes the binary matroid foundations from Section 3 of Shamik Ghosh,
Raibatak Sen Gupta, and M. K. Sen, *An introduction to coding sequences of graphs*
(`arXiv:1505.04602v4`), in Lean 4 under standard Lean axioms:

1. **Column and set binary matroids**: the column binary matroid $M[A]$ (`columnMatroid`) of an
   $n \times m$ matrix $A$ over $\mathbb{Z}_2$ and the set binary matroid $M[S]$
   (`setBinaryMatroid`) of a set $S \subseteq \mathbb{Z}_2^d$, together with their simplicity
   criteria, canonical isomorphisms, and zero-sum circuit characterizations.
2. **Linear operator characterization of simple binary matroid isomorphisms**: two simple binary
   matroids of equal ambient dimension are isomorphic if and only if a linear automorphism of
   $\mathbb{Z}_2^n$ maps the column set of one bijectively onto the column set of the other.
3. **Matrix congruence $P A Q = A_1$**: two $n \times m$ simple binary column matroids $M[A]$ and
   $M[A_1]$ are isomorphic if and only if $P A Q = A_1$ for a nonsingular matrix $P$ and a
   permutation matrix $Q$.
4. **Elementary row operations over $\mathbb{Z}_2$**: reachability under finite sequences of row
   swaps and row additions (`RowOpReachable`) coincides with left multiplication by nonsingular
   matrices over $\mathbb{Z}_2$.

## Main declarations

- `Papers.arxiv_1505_04602.columnMatroid`, `Papers.arxiv_1505_04602.setBinaryMatroid`,
  `Papers.arxiv_1505_04602.matrixOfFinset`: column binary matroid $M[A]$, set binary matroid
  $M[S]$, and canonical matrix realization of a finite subset $S \subseteq \mathbb{Z}_2^d$.
- `Papers.arxiv_1505_04602.columnMatroid_simple_iff`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_simple_iff`,
  `Papers.arxiv_1505_04602.columnMatroidIsoSetBinaryMatroid`,
  `Papers.arxiv_1505_04602.setBinaryMatroidIsoColumnMatroid`,
  `Papers.arxiv_1505_04602.columnMatroid_isCircuit_iff`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_isCircuit_iff`: simplicity criteria, canonical
  matroid isomorphisms between $M[A]$ and $M[S]$, and minimal zero-sum circuit characterizations.
- `Papers.arxiv_1505_04602.setBinaryMatroid_isIso_iff_exists_linearEquiv`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_isIso_iff_exists_linearEquiv_bijOn`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_linearEquiv`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_linearEquiv_image`: linear
  automorphism characterizations of isomorphisms between simple binary matroids.
- `Papers.arxiv_1505_04602.IsPermutationMatrix`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_nonsingular_and_perm`: permutation
  matrices and the $P A Q = A_1$ characterization of simple binary column matroid isomorphism.
- `Papers.arxiv_1505_04602.ElementaryRowOp`, `Papers.arxiv_1505_04602.RowOpReachable`,
  `Papers.arxiv_1505_04602.rowOpReachable_iff_exists_nonsingular_mul`: elementary row operations
  over $\mathbb{Z}_2$ and equivalence with nonsingular left multiplication.

## Source correspondence

- Section 3, column and set binary matroids (`code_sg_lncs.tex`, lines 348–356):
  `Papers.arxiv_1505_04602.columnMatroid`, `Papers.arxiv_1505_04602.columnMatroid_simple_iff`,
  `Papers.arxiv_1505_04602.setBinaryMatroid`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_simple_iff`,
  `Papers.arxiv_1505_04602.columnMatroidIsoSetBinaryMatroid`,
  `Papers.arxiv_1505_04602.matrixOfFinset`,
  `Papers.arxiv_1505_04602.setBinaryMatroidIsoColumnMatroid`,
  `Papers.arxiv_1505_04602.columnMatroid_isCircuit_iff`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_isCircuit_iff`.
- Section 3, Theorem 2 (`code_sg_lncs.tex`, lines 361–378):
  `Papers.arxiv_1505_04602.setBinaryMatroid_isIso_iff_exists_linearEquiv`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_isIso_iff_exists_linearEquiv_bijOn`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_linearEquiv`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_linearEquiv_image`.
- Section 3, Corollary 7 (`code_sg_lncs.tex`, lines 380–389):
  `Papers.arxiv_1505_04602.IsPermutationMatrix`,
  `Papers.arxiv_1505_04602.columnMatroid_isIso_iff_exists_nonsingular_and_perm`.
- Section 3, Remark 3 (elementary row operations, `code_sg_lncs.tex`, lines 421–423):
  `Papers.arxiv_1505_04602.ElementaryRowOp`,
  `Papers.arxiv_1505_04602.RowOpReachable`,
  `Papers.arxiv_1505_04602.rowOpReachable_iff_exists_nonsingular_mul`.
-/

public section

namespace Papers.arxiv_1505_04602

open scoped Papers.arxiv_1505_04602
open Set Function Matrix

/-! ### 1. Column Binary Matroids $M[A]$ and Set Binary Matroids $M[S]$ -/

section ZModTwoLinearHelpers

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma zmod_two_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  calc
    v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
    _ = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_smul]

private lemma zmod_two_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    -v = v := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod_two_add_self v

private lemma zmod_two_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (h : u + v = 0) : u = v := by
  rw [add_eq_zero_iff_eq_neg, zmod_two_neg_eq_self] at h
  exact h

private lemma linearIndependent_zmod_two_finset_iff {ι V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {f : ι → V} {s : Finset ι} :
    LinearIndependent (ZMod 2) (fun x : (s : Set ι) ↦ f x) ↔
      ∀ t ⊆ s, t.Nonempty → ∑ x ∈ t, f x ≠ 0 := by
  classical
  rw [linearIndependent_iff']
  constructor
  · intro hli t hts ⟨x₀, hx₀t⟩ hsum
    let u : Finset (s : Set ι) := s.attach.filter fun y ↦ y.1 ∈ t
    have hsum' : ∑ y ∈ u, (1 : ZMod 2) • f y.1 = 0 := by
      simp only [one_smul]
      rw [← hsum]
      refine Finset.sum_bij (fun (y : (s : Set ι)) _ ↦ y.1)
        (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, hts ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have h10 := hli u (fun _ ↦ 1) hsum' ⟨x₀, hts hx₀t⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₀t⟩)
    exact one_ne_zero h10
  · intro hno u g hsum y hyu
    by_contra hgy
    let t : Finset ι := (u.filter fun z ↦ g z ≠ 0).image Subtype.val
    have hts : t ⊆ s := by
      intro a ha
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
      exact z.2
    have hne : t.Nonempty := ⟨y.1, Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨hyu, hgy⟩, rfl⟩⟩
    have hsum_t : ∑ a ∈ t, f a = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not u (fun z ↦ g z ≠ 0)]
      have hzero : ∑ z ∈ u.filter (fun z ↦ ¬ g z ≠ 0), g z • f z.1 = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          rw [not_not.mp (Finset.mem_filter.mp hz).2, zero_smul]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun z hz ↦ by
        rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hz).2, one_smul]
    exact hno t hts hne hsum_t

private lemma linearIndependent_zmod_two_pair_iff {α V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {f : α → V} {a b : α} (hab : a ≠ b) :
    LinearIndependent (ZMod 2) (fun x : ({a, b} : Set α) ↦ f x) ↔
      f a ≠ 0 ∧ f b ≠ 0 ∧ f a ≠ f b := by
  classical
  have hcoe : (({a, b} : Finset α) : Set α) = ({a, b} : Set α) := by simp
  rw [← hcoe, linearIndependent_zmod_two_finset_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h {a} (by simp) (by simp)
    · simpa using h {b} (by simp) (by simp)
    · intro heq
      apply h {a, b} Subset.rfl (by simp)
      rw [Finset.sum_pair hab, heq, zmod_two_add_self]
  · rintro ⟨ha, hb, hne⟩ t hts htne
    have hsub : ∀ x ∈ t, x = a ∨ x = b := by
      intro x hx
      simpa using hts hx
    by_cases hta : a ∈ t
    · by_cases htb : b ∈ t
      · have hteq : t = {a, b} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hsub x, by rintro (rfl | rfl) <;> assumption⟩
        rw [hteq, Finset.sum_pair hab]
        exact fun h0 ↦ hne (zmod_two_eq_of_add_eq_zero h0)
      · have hteq : t = {a} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ (hsub x hx).resolve_right (fun hxb ↦ htb (hxb ▸ hx)),
            fun hxa ↦ hxa ▸ hta⟩
        rw [hteq, Finset.sum_singleton]
        exact ha
    · obtain ⟨x, hxt⟩ := htne
      have hxb : x = b := (hsub x hxt).resolve_left (fun hxa ↦ hta (hxa ▸ hxt))
      have htb : b ∈ t := hxb ▸ hxt
      have hteq : t = {b} := by
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ (hsub y hy).resolve_left (fun hya ↦ hta (hya ▸ hy)),
          fun hyb ↦ hyb ▸ htb⟩
      rw [hteq, Finset.sum_singleton]
      exact hb

private lemma vectorMatroid_zmod_two_simple_iff {α V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : α → V} {E : Set α} :
    (Matroid.vectorMatroid (ZMod 2) v E).Simple ↔
      (∀ e ∈ E, v e ≠ 0) ∧ Set.InjOn v E := by
  rw [Matroid.simple_iff_loopless_and_forall_pair_indep, Matroid.loopless_iff_forall_isNonloop]
  have hnl : (∀ e ∈ (Matroid.vectorMatroid (ZMod 2) v E).E,
      (Matroid.vectorMatroid (ZMod 2) v E).IsNonloop e) ↔ ∀ e ∈ E, v e ≠ 0 := by
    simp only [Matroid.vectorMatroid_ground, ← Matroid.indep_singleton,
      Matroid.vectorMatroid_indep_iff, singleton_subset_iff]
    refine forall₂_congr fun e he ↦ ?_
    rw [and_iff_right he, linearIndependent_unique_iff (ι := ({e} : Set α))]
    rfl
  rw [hnl, Matroid.vectorMatroid_ground]
  refine and_congr_right fun hnz ↦ ⟨fun hpair a ha b hb hab ↦ ?_, fun hinj a b ha hb ↦ ?_⟩
  · by_contra hne
    have hind := (Matroid.vectorMatroid_indep_iff.mp (hpair ha hb)).2
    exact ((linearIndependent_zmod_two_pair_iff hne).mp hind).2.2 hab
  · obtain rfl | hne := eq_or_ne a b
    · rw [pair_eq_singleton, Matroid.vectorMatroid_indep_iff, singleton_subset_iff,
        and_iff_right ha, linearIndependent_unique_iff (ι := ({a} : Set α))]
      exact hnz a ha
    · rw [Matroid.vectorMatroid_indep_iff, and_iff_right (pair_subset ha hb),
        linearIndependent_zmod_two_pair_iff hne]
      exact ⟨hnz a ha, hnz b hb, fun h ↦ hne (hinj ha hb h)⟩

private lemma vectorMatroid_zmod_two_isCircuit_finset_iff {α V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : α → V} {E : Set α} {C : Finset α} :
    (Matroid.vectorMatroid (ZMod 2) v E).IsCircuit (C : Set α) ↔
      (C : Set α) ⊆ E ∧ C.Nonempty ∧ ∑ x ∈ C, v x = 0 ∧
        ∀ D ⊂ C, D.Nonempty → ∑ x ∈ D, v x ≠ 0 := by
  classical
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep, Matroid.dep_iff,
    Matroid.vectorMatroid_ground, Matroid.vectorMatroid_indep_iff]
  constructor
  · rintro ⟨⟨hnotind, hCE⟩, hmin⟩
    have hnotli : ¬ LinearIndependent (ZMod 2) (fun x : (C : Set α) ↦ v x) :=
      fun hli ↦ hnotind ⟨hCE, hli⟩
    rw [linearIndependent_zmod_two_finset_iff] at hnotli
    push Not at hnotli
    obtain ⟨t, hts, htne, htsum⟩ := hnotli
    have hsub_ind : ∀ D ⊂ C, D.Nonempty → ∑ x ∈ D, v x ≠ 0 := by
      intro D hDC hDne
      obtain ⟨y, hyC, hyD⟩ := Finset.exists_of_ssubset hDC
      have hind_y := (Matroid.vectorMatroid_indep_iff.mp (hmin y hyC)).2
      have hcoe_sdiff : ((C.erase y : Finset α) : Set α) = (C : Set α) \ {y} := by
        ext z; simp [and_comm]
      rw [← hcoe_sdiff, linearIndependent_zmod_two_finset_iff] at hind_y
      have hD_sub : D ⊆ C.erase y := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzy ↦ hyD (hzy ▸ hz), hDC.subset hz⟩
      exact hind_y D hD_sub hDne
    have ht_eq : t = C := by
      by_contra hne
      exact hsub_ind t (ssubset_of_subset_of_ne hts hne) htne htsum
    subst ht_eq
    exact ⟨hCE, htne, htsum, hsub_ind⟩
  · rintro ⟨hCE, hCne, hCsum, hmin⟩
    refine ⟨⟨fun ⟨_, hli⟩ ↦ ?_, hCE⟩, fun e heC ↦ ?_⟩
    · rw [linearIndependent_zmod_two_finset_iff] at hli
      exact hli C Subset.rfl hCne hCsum
    · have hcoe_sdiff : ((C.erase e : Finset α) : Set α) = (C : Set α) \ {e} := by
        ext z; simp [and_comm]
      have herase_sub : ((C.erase e : Finset α) : Set α) ⊆ E :=
        (Finset.coe_subset.mpr (Finset.erase_subset e C)).trans hCE
      rw [← hcoe_sdiff, Matroid.vectorMatroid_indep_iff, and_iff_right herase_sub,
        linearIndependent_zmod_two_finset_iff]
      intro D hDe hDne
      exact hmin D (lt_of_le_of_lt hDe (Finset.erase_ssubset heC)) hDne

end ZModTwoLinearHelpers

/-- The column binary matroid $M[A]$ of an $n \times m$ matrix $A$ over $\mathbb{Z}_2$, whose
ground set is `Set.univ : Set (Fin m)` and whose independent sets are subsets of column indices
with $\mathbb{Z}_2$-linearly independent columns in `Fin n → ZMod 2`. -/
@[expose]
def columnMatroid {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) : Matroid (Fin m) :=
  Matroid.vectorMatroid (ZMod 2) A.col Set.univ

/-- Unfolded definition of `columnMatroid`. -/
theorem columnMatroid_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    columnMatroid A = Matroid.vectorMatroid (ZMod 2) A.transpose Set.univ := rfl

/-- The ground set of `columnMatroid A` is `Set.univ : Set (Fin m)`. -/
@[simp, grind =]
theorem columnMatroid_ground {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (columnMatroid A).E = Set.univ := rfl

/-- A subset `I : Set (Fin m)` is independent in `columnMatroid A` if and only if the indexed
columns `fun j : I ↦ A.transpose j` are $\mathbb{Z}_2$-linearly independent. -/
@[simp, grind =]
theorem columnMatroid_indep_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    {I : Set (Fin m)} :
    (columnMatroid A).Indep I ↔ LinearIndependent (ZMod 2) (fun j : I ↦ A.transpose j) := by
  simp only [columnMatroid, Matroid.vectorMatroid_indep_iff, subset_univ, true_and]
  rfl

/-- Every column matroid `columnMatroid A` over $\mathbb{Z}_2$ is a binary matroid. -/
theorem columnMatroid_isBinary {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (columnMatroid A).IsBinary :=
  Matroid.vectorMatroid_isRepresentableOver (ZMod 2) A.col Set.univ

/-- Every column matroid `columnMatroid A` on `Fin m` is finite. -/
scoped instance columnMatroid_finite {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (columnMatroid A).Finite := inferInstance

/-- The matroid rank of `columnMatroid A` for an $n \times m$ matrix $A$ is at most $n$. -/
theorem columnMatroid_rank_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (columnMatroid A).rank ≤ n := by
  rw [columnMatroid, Matroid.vectorMatroid_rank_eq_finrank]
  exact (Submodule.finrank_le _).trans (by simp)

/-- Simplicity criterion for $M[A]$: `columnMatroid A` is simple if and only if all columns of $A$
are nonzero and pairwise distinct (`Function.Injective A.transpose`). -/
theorem columnMatroid_simple_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)} :
    (columnMatroid A).Simple ↔
      (∀ j : Fin m, A.transpose j ≠ 0) ∧ Function.Injective A.transpose := by
  change (Matroid.vectorMatroid (ZMod 2) A.col Set.univ).Simple ↔
    (∀ j : Fin m, A.col j ≠ 0) ∧ Function.Injective A.col
  rw [vectorMatroid_zmod_two_simple_iff]
  simp [Set.injOn_univ]

/-- Minimal zero-sum characterization of circuits in a column binary matroid $M[A]$: a finite set
$C \subseteq \mathrm{Fin}\,m$ of column indices is a circuit of `columnMatroid A` if and only if
$C$ is nonempty, its columns sum to $0$, and no nonempty proper subset of $C$ has columns summing
to $0$. -/
theorem columnMatroid_isCircuit_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    {C : Finset (Fin m)} :
    (columnMatroid A).IsCircuit (C : Set (Fin m)) ↔
      C.Nonempty ∧ ∑ j ∈ C, A.transpose j = 0 ∧
        ∀ D ⊂ C, D.Nonempty → ∑ j ∈ D, A.transpose j ≠ 0 := by
  change (Matroid.vectorMatroid (ZMod 2) A.col Set.univ).IsCircuit (C : Set (Fin m)) ↔
    C.Nonempty ∧ ∑ j ∈ C, A.col j = 0 ∧ ∀ D ⊂ C, D.Nonempty → ∑ j ∈ D, A.col j ≠ 0
  rw [vectorMatroid_zmod_two_isCircuit_finset_iff]
  simp

/-- The set binary matroid $M[S]$ on a subset $S \subseteq \mathbb{Z}_2^d$, defined as the vector
matroid of the identity map on ground set $S$. -/
@[expose]
def setBinaryMatroid {d : ℕ} (S : Set (Fin d → ZMod 2)) : Matroid (Fin d → ZMod 2) :=
  Matroid.vectorMatroid (ZMod 2) id S

/-- Unfolded definition of `setBinaryMatroid`. -/
theorem setBinaryMatroid_def {d : ℕ} (S : Set (Fin d → ZMod 2)) :
    setBinaryMatroid S = Matroid.vectorMatroid (ZMod 2) id S := rfl

/-- The ground set of `setBinaryMatroid S` is `S`. -/
@[simp, grind =]
theorem setBinaryMatroid_ground {d : ℕ} (S : Set (Fin d → ZMod 2)) :
    (setBinaryMatroid S).E = S := rfl

/-- A subset `I : Set (Fin d → ZMod 2)` is independent in `setBinaryMatroid S` if and only if
`I ⊆ S` and `I` is $\mathbb{Z}_2$-linearly independent. -/
@[grind =]
theorem setBinaryMatroid_indep_iff {d : ℕ} {S I : Set (Fin d → ZMod 2)} :
    (setBinaryMatroid S).Indep I ↔
      I ⊆ S ∧ LinearIndependent (ZMod 2) (fun v : I ↦ (v : Fin d → ZMod 2)) :=
  Iff.rfl

/-- Every set binary matroid `setBinaryMatroid S` is binary. -/
theorem setBinaryMatroid_isBinary {d : ℕ} (S : Set (Fin d → ZMod 2)) :
    (setBinaryMatroid S).IsBinary :=
  Matroid.vectorMatroid_isRepresentableOver (ZMod 2) id S

/-- Every set binary matroid `setBinaryMatroid S` in `Fin d → ZMod 2` is finite. -/
scoped instance setBinaryMatroid_finite {d : ℕ} (S : Set (Fin d → ZMod 2)) :
    (setBinaryMatroid S).Finite := inferInstance

/-- The matroid rank of `setBinaryMatroid S` for $S \subseteq \mathbb{Z}_2^d$ is at most $d$. -/
theorem setBinaryMatroid_rank_le {d : ℕ} (S : Set (Fin d → ZMod 2)) :
    (setBinaryMatroid S).rank ≤ d := by
  rw [setBinaryMatroid_def, Matroid.vectorMatroid_rank_eq_finrank]
  exact (Submodule.finrank_le _).trans (by simp)

/-- Simplicity criterion for $M[S]$: `setBinaryMatroid S` is simple if and only if the zero vector
does not belong to $S$. -/
@[simp, grind =]
theorem setBinaryMatroid_simple_iff {d : ℕ} {S : Set (Fin d → ZMod 2)} :
    (setBinaryMatroid S).Simple ↔ (0 : Fin d → ZMod 2) ∉ S := by
  rw [setBinaryMatroid_def, vectorMatroid_zmod_two_simple_iff]
  simp only [id_eq, Set.injOn_id, and_true]
  exact ⟨fun h h0 ↦ h 0 h0 rfl, fun h v hv hv0 ↦ h (hv0 ▸ hv)⟩

/-- Minimal zero-sum characterization of circuits in a set binary matroid $M[S]$: a finite set
$C \subseteq \mathbb{Z}_2^d$ is a circuit of `setBinaryMatroid S` if and only if $C \subseteq S$,
$C$ is nonempty, $\sum_{v \in C} v = 0$, and no nonempty proper subset of $C$ sums to $0$. -/
theorem setBinaryMatroid_isCircuit_iff {d : ℕ} {S : Set (Fin d → ZMod 2)}
    {C : Finset (Fin d → ZMod 2)} :
    (setBinaryMatroid S).IsCircuit (C : Set (Fin d → ZMod 2)) ↔
      (C : Set (Fin d → ZMod 2)) ⊆ S ∧ C.Nonempty ∧ ∑ v ∈ C, v = 0 ∧
        ∀ D ⊂ C, D.Nonempty → ∑ v ∈ D, v ≠ 0 := by
  rw [setBinaryMatroid_def, vectorMatroid_zmod_two_isCircuit_finset_iff]
  simp

/-- Canonical bundled matroid isomorphism $M[A] \cong M[\mathrm{range}(A^{\mathsf{T}})]$ for any
simple column binary matroid `columnMatroid A`, mapping each column index `j : Fin m` to the
corresponding column vector `A.transpose j`. -/
noncomputable def columnMatroidIsoSetBinaryMatroid {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) :
    (columnMatroid A).Iso (setBinaryMatroid (Set.range A.transpose)) :=
  let f : (columnMatroid A).E ≃ (setBinaryMatroid (Set.range A.transpose)).E :=
    { toFun := fun j ↦ ⟨A.col j.1, j.1, rfl⟩
      invFun := fun v ↦
        ⟨(Equiv.ofInjective A.col (columnMatroid_simple_iff.mp hA).2).symm ⟨v.1, v.2⟩, mem_univ _⟩
      left_inv := fun j ↦ Subtype.ext <|
        (Equiv.ofInjective A.col (columnMatroid_simple_iff.mp hA).2).symm_apply_apply j.1
      right_inv := fun v ↦ Subtype.ext <| congr_arg Subtype.val
        ((Equiv.ofInjective A.col (columnMatroid_simple_iff.mp hA).2).apply_symm_apply ⟨v.1, v.2⟩) }
  Matroid.Iso.ofForallIndep f fun I ↦ by
    have hinj : Function.Injective A.col := (columnMatroid_simple_iff.mp hA).2
    have hsub : ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) ⊆ Set.range A.transpose := by
      rintro _ ⟨y, _, rfl⟩; exact y.2
    have hcol : (columnMatroid A).Indep ((↑) '' I) ↔
        LinearIndependent (ZMod 2) (fun x : ((↑) '' I : Set (Fin m)) ↦ A.col x.1) := by
      simp only [columnMatroid, Matroid.vectorMatroid_indep_iff, subset_univ, true_and]
    rw [hcol, setBinaryMatroid_indep_iff, and_iff_right hsub]
    let g : ((↑) '' I : Set (Fin m)) ≃ ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) :=
      { toFun := fun x ↦ ⟨A.col x.1,
          ⟨f ⟨x.1, mem_univ _⟩, ⟨⟨x.1, mem_univ _⟩, by
            obtain ⟨⟨a, _⟩, haI, rfl⟩ := x.2; exact haI, rfl⟩, rfl⟩⟩
        invFun := fun y ↦ ⟨(Equiv.ofInjective A.col hinj).symm ⟨y.1, hsub y.2⟩, by
          obtain ⟨_, ⟨⟨a, haU⟩, haI, rfl⟩, hval⟩ := y.2
          have h1 : (⟨y.1, hsub y.2⟩ : Set.range A.col) =
              Equiv.ofInjective A.col hinj a := Subtype.ext hval.symm
          rw [h1, Equiv.symm_apply_apply]
          exact ⟨⟨a, haU⟩, haI, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <|
          (Equiv.ofInjective A.col hinj).symm_apply_apply x.1
        right_inv := fun y ↦ Subtype.ext <| by
          change A.col ((Equiv.ofInjective A.col hinj).symm ⟨y.1, hsub y.2⟩) = y.1
          exact congr_arg Subtype.val
            ((Equiv.ofInjective A.col hinj).apply_symm_apply ⟨y.1, hsub y.2⟩) }
    have hcomp : (fun x : ((↑) '' I : Set (Fin m)) ↦ A.col x.1) =
        (fun y : ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) ↦ y.1) ∘ g := rfl
    rw [hcomp, linearIndependent_equiv g]

/-- `columnMatroidIsoSetBinaryMatroid` sends each column index `j` to `A.transpose j.1`. -/
@[grind =]
theorem columnMatroidIsoSetBinaryMatroid_apply {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) (j : (columnMatroid A).E) :
    ((columnMatroidIsoSetBinaryMatroid hA).toEquiv j : Fin n → ZMod 2) = A.transpose j.1 := by
  rfl

/-- Every simple column binary matroid `columnMatroid A` is isomorphic (`Matroid.IsIso`) to the
set binary matroid `setBinaryMatroid (Set.range A.transpose)` of its column vectors. -/
theorem columnMatroid_isIso_setBinaryMatroid {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) :
    (columnMatroid A).IsIso (setBinaryMatroid (Set.range A.transpose)) :=
  ⟨columnMatroidIsoSetBinaryMatroid hA⟩

/-- Canonical $d \times |S|$ matrix over $\mathbb{Z}_2$ whose columns enumerate the elements of a
finite subset `S : Finset (Fin d → ZMod 2)`. -/
noncomputable def matrixOfFinset {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    Matrix (Fin d) (Fin S.card) (ZMod 2) :=
  Matrix.of fun i j ↦ (S.equivFin.symm j : Fin d → ZMod 2) i

/-- Unfolded definition of `matrixOfFinset`. -/
theorem matrixOfFinset_def {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    matrixOfFinset S = Matrix.of fun i j ↦ (S.equivFin.symm j : Fin d → ZMod 2) i := by rfl

/-- The `j`-th column `(matrixOfFinset S).transpose j` equals
`(S.equivFin.symm j : Fin d → ZMod 2)`. -/
@[simp, grind =]
theorem transpose_matrixOfFinset_apply {d : ℕ} (S : Finset (Fin d → ZMod 2)) (j : Fin S.card) :
    (matrixOfFinset S).transpose j = (S.equivFin.symm j : Fin d → ZMod 2) := by
  ext i; rfl

/-- The columns of `matrixOfFinset S` are pairwise distinct. -/
theorem injective_transpose_matrixOfFinset {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    Function.Injective (matrixOfFinset S).transpose := by
  intro j₁ j₂ h
  apply S.equivFin.symm.injective
  ext i
  exact congr_fun h i

/-- The set of column vectors of `matrixOfFinset S` equals `(S : Set (Fin d → ZMod 2))`. -/
@[simp, grind =]
theorem range_transpose_matrixOfFinset {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    Set.range (matrixOfFinset S).transpose = (S : Set (Fin d → ZMod 2)) := by
  ext v
  change (∃ j : Fin S.card, (matrixOfFinset S).transpose j = v) ↔ v ∈ (S : Set (Fin d → ZMod 2))
  simp only [transpose_matrixOfFinset_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (S.equivFin.symm j).2,
    fun hv ↦ ⟨S.equivFin ⟨v, hv⟩, by simp⟩⟩

/-- For a finite subset `S : Finset (Fin d → ZMod 2)`, `columnMatroid (matrixOfFinset S)` is simple
if and only if `0 ∉ S`. -/
@[simp, grind =]
theorem columnMatroid_matrixOfFinset_simple_iff {d : ℕ} {S : Finset (Fin d → ZMod 2)} :
    (columnMatroid (matrixOfFinset S)).Simple ↔ (0 : Fin d → ZMod 2) ∉ S := by
  rw [columnMatroid_simple_iff, and_iff_left (injective_transpose_matrixOfFinset S)]
  simp only [transpose_matrixOfFinset_apply]
  exact ⟨fun h h0 ↦ h (S.equivFin ⟨0, h0⟩) (by simp),
    fun h j hj ↦ h (hj ▸ (S.equivFin.symm j).2)⟩

/-- Canonical bundled matroid isomorphism between `setBinaryMatroid (S : Set (Fin d → ZMod 2))` and
`columnMatroid (matrixOfFinset S)` for any finite subset `S : Finset (Fin d → ZMod 2)`. -/
noncomputable def setBinaryMatroidIsoColumnMatroid {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    (setBinaryMatroid (S : Set (Fin d → ZMod 2))).Iso (columnMatroid (matrixOfFinset S)) :=
  let f : (setBinaryMatroid (S : Set (Fin d → ZMod 2))).E ≃
      (columnMatroid (matrixOfFinset S)).E :=
    { toFun := fun v ↦ ⟨S.equivFin ⟨v.1, v.2⟩, mem_univ _⟩
      invFun := fun j ↦ ⟨(S.equivFin.symm j.1).1, (S.equivFin.symm j.1).2⟩
      left_inv := fun v ↦ Subtype.ext <|
        congr_arg Subtype.val (S.equivFin.symm_apply_apply ⟨v.1, v.2⟩)
      right_inv := fun j ↦ Subtype.ext <| S.equivFin.apply_symm_apply j.1 }
  Matroid.Iso.ofForallIndep f fun I ↦ by
    have hsub : ((↑) '' I : Set (Fin d → ZMod 2)) ⊆ (S : Set (Fin d → ZMod 2)) := by
      rintro _ ⟨v, _, rfl⟩; exact v.2
    have hcol : (columnMatroid (matrixOfFinset S)).Indep ((↑) '' (f '' I)) ↔
        LinearIndependent (ZMod 2)
          (fun x : ((↑) '' (f '' I) : Set (Fin S.card)) ↦ (matrixOfFinset S).col x.1) := by
      simp only [columnMatroid, Matroid.vectorMatroid_indep_iff, subset_univ, true_and]
    rw [setBinaryMatroid_indep_iff, and_iff_right hsub, hcol]
    let g₁ : I ≃ ((↑) '' I : Set (Fin d → ZMod 2)) :=
      Equiv.Set.image Subtype.val I Subtype.val_injective
    let g₂ : I ≃ (f '' I) := Equiv.Set.image f I f.injective
    let g₃ : (f '' I) ≃ ((↑) '' (f '' I) : Set (Fin S.card)) :=
      Equiv.Set.image Subtype.val (f '' I) Subtype.val_injective
    let g : ((↑) '' I : Set (Fin d → ZMod 2)) ≃ ((↑) '' (f '' I) : Set (Fin S.card)) :=
      g₁.symm.trans (g₂.trans g₃)
    have hcomp : (fun x : ((↑) '' I : Set (Fin d → ZMod 2)) ↦ x.1) =
        (fun y : ((↑) '' (f '' I) : Set (Fin S.card)) ↦ (matrixOfFinset S).col y.1) ∘ g := by
      ext x i
      obtain ⟨u, huI, hux⟩ := x.2
      have hg₁ : g₁ ⟨u, huI⟩ = x := Subtype.ext hux
      have hgx : (g x).1 = S.equivFin ⟨u.1, u.2⟩ := by
        rw [← hg₁]
        change (g₃ (g₂ (g₁.symm (g₁ ⟨u, huI⟩)))).1 = S.equivFin ⟨u.1, u.2⟩
        rw [g₁.symm_apply_apply]
        rfl
      change x.1 i = (matrixOfFinset S).transpose (g x).1 i
      rw [hgx, transpose_matrixOfFinset_apply, S.equivFin.symm_apply_apply, ← hux]
    rw [hcomp, linearIndependent_equiv g]

/-- `setBinaryMatroidIsoColumnMatroid` sends each `v ∈ S` to its index `S.equivFin ⟨v.1, v.2⟩`. -/
@[grind =]
theorem setBinaryMatroidIsoColumnMatroid_apply {d : ℕ} (S : Finset (Fin d → ZMod 2))
    (v : (setBinaryMatroid (S : Set (Fin d → ZMod 2))).E) :
    ((setBinaryMatroidIsoColumnMatroid S).toEquiv v : Fin S.card) =
      S.equivFin ⟨v.1, v.2⟩ := by rfl

/-- For every finite subset `S : Finset (Fin d → ZMod 2)`, the set binary matroid
`setBinaryMatroid (S : Set _)` is isomorphic (`Matroid.IsIso`) to
`columnMatroid (matrixOfFinset S)`. -/
theorem setBinaryMatroid_isIso_columnMatroid {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    (setBinaryMatroid (S : Set (Fin d → ZMod 2))).IsIso (columnMatroid (matrixOfFinset S)) :=
  ⟨setBinaryMatroidIsoColumnMatroid S⟩

/-! ### 2. Linear Operator Characterization of Simple Binary Matroid Isomorphisms -/

section LinearIsoCharacterization

private lemma iso_of_linearEquiv_bijOn {n : ℕ} {S₁ S₂ : Set (Fin n → ZMod 2)}
    (T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (hbij : Set.BijOn T S₁ S₂) :
    (setBinaryMatroid S₁).IsIso (setBinaryMatroid S₂) := by
  let f : (setBinaryMatroid S₁).E ≃ (setBinaryMatroid S₂).E :=
    { toFun := fun v ↦ ⟨T v.1, hbij.mapsTo v.2⟩
      invFun := fun w ↦ ⟨T.symm w.1, by
        obtain ⟨u, huS₁, huw⟩ := hbij.surjOn w.2
        change T.symm w.1 ∈ S₁
        rw [← huw, T.symm_apply_apply]
        exact huS₁⟩
      left_inv := fun v ↦ Subtype.ext (T.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (T.apply_symm_apply w.1) }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub₁ : ((↑) '' I : Set (Fin n → ZMod 2)) ⊆ S₁ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hsub₂ : ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) ⊆ S₂ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  rw [setBinaryMatroid_indep_iff, setBinaryMatroid_indep_iff,
    and_iff_right hsub₁, and_iff_right hsub₂]
  let g₁ : I ≃ ((↑) '' I : Set (Fin n → ZMod 2)) :=
    Equiv.Set.image Subtype.val I Subtype.val_injective
  let g₂ : I ≃ (f '' I) := Equiv.Set.image f I f.injective
  let g₃ : (f '' I) ≃ ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) :=
    Equiv.Set.image Subtype.val (f '' I) Subtype.val_injective
  let g : ((↑) '' I : Set (Fin n → ZMod 2)) ≃ ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) :=
    g₁.symm.trans (g₂.trans g₃)
  have hcomp : (fun y : ((↑) '' (f '' I) : Set (Fin n → ZMod 2)) ↦ y.1) ∘ g =
      T.toLinearMap ∘ (fun x : ((↑) '' I : Set (Fin n → ZMod 2)) ↦ x.1) := by
    ext x i
    obtain ⟨u, huI, hux⟩ := x.2
    have hg₁ : g₁ ⟨u, huI⟩ = x := Subtype.ext hux
    have hgx : (g x).1 = T u.1 := by
      rw [← hg₁]
      change (g₃ (g₂ (g₁.symm (g₁ ⟨u, huI⟩)))).1 = T u.1
      rw [g₁.symm_apply_apply]
      rfl
    change (g x).1 i = T x.1 i
    rw [hgx, hux]
  rw [← linearIndependent_equiv g, hcomp,
    LinearMap.linearIndependent_iff T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective)]

private lemma exists_linearEquiv_of_setBinaryMatroid_iso {n : ℕ}
    {S₁ S₂ : Set (Fin n → ZMod 2)} (e : (setBinaryMatroid S₁).Iso (setBinaryMatroid S₂)) :
    ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), T '' S₁ = S₂ := by
  classical
  obtain ⟨B, hB⟩ := (setBinaryMatroid S₁).exists_isBase
  have hBE₁ : B ⊆ (setBinaryMatroid S₁).E := hB.subset_ground
  have hB_li : LinearIndependent (ZMod 2) (fun x : B ↦ (x : Fin n → ZMod 2)) :=
    (setBinaryMatroid_indep_iff.mp hB.indep).2
  let B' : Set (Fin n → ZMod 2) := e.image B
  have hB'_base : (setBinaryMatroid S₂).IsBase B' := (e.isBase_image_iff hBE₁).mpr hB
  have hB'E₂ : B' ⊆ (setBinaryMatroid S₂).E := hB'_base.subset_ground
  have hB'_li : LinearIndependent (ZMod 2) (fun y : B' ↦ (y : Fin n → ZMod 2)) :=
    (setBinaryMatroid_indep_iff.mp hB'_base.indep).2
  let eB : B ≃ B' :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.1, hBE₁ x.2⟩).1,
        ⟨e.toEquiv ⟨x.1, hBE₁ x.2⟩, ⟨⟨x.1, hBE₁ x.2⟩, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.1, hB'E₂ y.2⟩).1, by
        obtain ⟨_, ⟨⟨a, haE₁⟩, haB, rfl⟩, hval⟩ := y.2
        have hsub : (⟨y.1, hB'E₂ y.2⟩ : (setBinaryMatroid S₂).E) = e.toEquiv ⟨a, haE₁⟩ :=
          Subtype.ext hval.symm
        rw [hsub, Equiv.symm_apply_apply]
        exact haB⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change (e.toEquiv.symm (e.toEquiv ⟨x.1, hBE₁ x.2⟩)).1 = x.1
        exact congr_arg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1, hBE₁ x.2⟩)
      right_inv := fun y ↦ Subtype.ext <| by
        change (e.toEquiv (e.toEquiv.symm ⟨y.1, hB'E₂ y.2⟩)).1 = y.1
        exact congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1, hB'E₂ y.2⟩) }
  let k := Fintype.card B
  let φ₁ : Fin k ≃ B := (Fintype.equivFin B).symm
  let φ₂ : Fin k ≃ B' := φ₁.trans eB
  let W₁ : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun x : B ↦ (x : Fin n → ZMod 2))
  let W₂ : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun y : B' ↦ (y : Fin n → ZMod 2))
  let bW₁ : Module.Basis (Fin k) (ZMod 2) W₁ := (Module.Basis.span hB_li).reindex φ₁.symm
  let bW₂ : Module.Basis (Fin k) (ZMod 2) W₂ := (Module.Basis.span hB'_li).reindex φ₂.symm
  let b₁ : Module.Basis (Fin (Module.finrank (ZMod 2) (Fin n → ZMod 2))) (ZMod 2)
      (Fin n → ZMod 2) := W₁.extendBasis bW₁
  let b₂ : Module.Basis (Fin (Module.finrank (ZMod 2) (Fin n → ZMod 2))) (ZMod 2)
      (Fin n → ZMod 2) := W₂.extendBasis bW₂
  let T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := b₁.equiv b₂ (Equiv.refl _)
  have hk_le : k ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    have h := W₁.add_finrank_complement_of_basis bW₁
    omega
  have hT_on_B (x : B) : T x.1 = (e.toEquiv ⟨x.1, hBE₁ x.2⟩).1 := by
    let idx : Fin k := φ₁.symm x
    have hφ₁ : φ₁ idx = x := φ₁.apply_symm_apply x
    have hφ₂ : φ₂ idx = eB x := by simp [φ₂, idx, hφ₁]
    have hb₁ : b₁ (Fin.castLE hk_le idx) = x.1 := by
      rw [W₁.extendBasis_castLE bW₁ hk_le idx]
      simp [bW₁, hφ₁]
    have hb₂ : b₂ (Fin.castLE hk_le idx) = (eB x).1 := by
      rw [W₂.extendBasis_castLE bW₂ hk_le idx]
      simp [bW₂, hφ₂]
    calc
      T x.1 = T (b₁ (Fin.castLE hk_le idx)) := congr_arg T hb₁.symm
      _ = b₂ (Fin.castLE hk_le idx) := by
        change (b₁.equiv b₂ (Equiv.refl _)) (b₁ (Fin.castLE hk_le idx)) = _
        rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      _ = (eB x).1 := hb₂
      _ = (e.toEquiv ⟨x.1, hBE₁ x.2⟩).1 := rfl
  have hT_all (v : Fin n → ZMod 2) (hv : v ∈ (setBinaryMatroid S₁).E) :
      T v = (e.toEquiv ⟨v, hv⟩).1 := by
    by_cases hvB : v ∈ B
    · exact hT_on_B ⟨v, hvB⟩
    · let Cset : Set (Fin n → ZMod 2) := (setBinaryMatroid S₁).fundCircuit v B
      have hC_circ : (setBinaryMatroid S₁).IsCircuit Cset :=
        hB.fundCircuit_isCircuit hv hvB
      have hC_sub_E₁ : Cset ⊆ (setBinaryMatroid S₁).E := hC_circ.subset_ground
      have hv_mem_C : v ∈ Cset := (setBinaryMatroid S₁).mem_fundCircuit v B
      have hC_sub_ins : Cset ⊆ insert v B := (setBinaryMatroid S₁).fundCircuit_subset_insert v B
      let C : Finset (Fin n → ZMod 2) := Cset.toFinset
      have hC_coe : (C : Set (Fin n → ZMod 2)) = Cset := Set.coe_toFinset Cset
      have hC_sum : ∑ u ∈ C, u = 0 := by
        have hc := hC_circ
        rw [← hC_coe, setBinaryMatroid_isCircuit_iff] at hc
        exact hc.2.2.1
      have hv_mem_Cfin : v ∈ C := Set.mem_toFinset.mpr hv_mem_C
      have hv_eq_erase : v = ∑ u ∈ C.erase v, u := by
        have hsplit := Finset.add_sum_erase C id hv_mem_Cfin
        change v + ∑ u ∈ C.erase v, u = ∑ u ∈ C, u at hsplit
        rw [hC_sum] at hsplit
        exact zmod_two_eq_of_add_eq_zero hsplit
      let C'set : Set (Fin n → ZMod 2) := e.image Cset
      have hC'_circ : (setBinaryMatroid S₂).IsCircuit C'set :=
        (e.isCircuit_image_iff hC_sub_E₁).mpr hC_circ
      let C' : Finset (Fin n → ZMod 2) := C'set.toFinset
      have hC'_coe : (C' : Set (Fin n → ZMod 2)) = C'set := Set.coe_toFinset C'set
      have hC'_sum : ∑ w ∈ C', w = 0 := by
        have hc' := hC'_circ
        rw [← hC'_coe, setBinaryMatroid_isCircuit_iff] at hc'
        exact hc'.2.2.1
      let w₀ : Fin n → ZMod 2 := (e.toEquiv ⟨v, hv⟩).1
      have hw₀_mem_C'set : w₀ ∈ C'set :=
        ⟨e.toEquiv ⟨v, hv⟩, ⟨⟨v, hv⟩, hv_mem_C, rfl⟩, rfl⟩
      have hw₀_mem_C' : w₀ ∈ C' := Set.mem_toFinset.mpr hw₀_mem_C'set
      have hw₀_eq_erase : w₀ = ∑ w ∈ C'.erase w₀, w := by
        have hsplit := Finset.add_sum_erase C' id hw₀_mem_C'
        change w₀ + ∑ w ∈ C'.erase w₀, w = ∑ w ∈ C', w at hsplit
        rw [hC'_sum] at hsplit
        exact zmod_two_eq_of_add_eq_zero hsplit
      calc
        T v = T (∑ u ∈ C.erase v, u) := congr_arg T hv_eq_erase
        _ = ∑ u ∈ C.erase v, T u := map_sum T _ _
        _ = ∑ w ∈ C'.erase w₀, w := by
          refine Finset.sum_bij (fun u hu ↦ (e.toEquiv ⟨u, hC_sub_E₁ (Set.mem_toFinset.mp
              (Finset.mem_of_mem_erase hu))⟩).1)
            (fun u hu ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_) (fun w hw ↦ ?_) (fun u hu ↦ ?_)
          · obtain ⟨hu_ne, huC⟩ := Finset.mem_erase.mp hu
            have huCset : u ∈ Cset := Set.mem_toFinset.mp huC
            refine Finset.mem_erase.mpr ⟨fun hEq ↦ hu_ne ?_, Set.mem_toFinset.mpr
              ⟨e.toEquiv ⟨u, hC_sub_E₁ huCset⟩, ⟨⟨u, hC_sub_E₁ huCset⟩, huCset, rfl⟩, rfl⟩⟩
            exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hEq))
          · exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext heq))
          · obtain ⟨hw_ne, hwC'⟩ := Finset.mem_erase.mp hw
            obtain ⟨_, ⟨⟨u, huE₁⟩, huCset, rfl⟩, rfl⟩ := Set.mem_toFinset.mp hwC'
            refine ⟨u, Finset.mem_erase.mpr ⟨fun huv ↦ hw_ne ?_, Set.mem_toFinset.mpr huCset⟩, rfl⟩
            subst huv
            rfl
          · obtain ⟨hu_ne, huC⟩ := Finset.mem_erase.mp hu
            have huB : u ∈ B := (hC_sub_ins (Set.mem_toFinset.mp huC)).resolve_left hu_ne
            exact hT_on_B ⟨u, huB⟩
        _ = w₀ := hw₀_eq_erase.symm
  refine ⟨T, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hvE₁ : v ∈ (setBinaryMatroid S₁).E := hv
    rw [hT_all v hvE₁]
    exact (e.toEquiv ⟨v, hvE₁⟩).2
  · intro w hw
    have hwE₂ : w ∈ (setBinaryMatroid S₂).E := hw
    obtain ⟨⟨v, hvE₁⟩, hvw⟩ := e.toEquiv.surjective ⟨w, hwE₂⟩
    refine ⟨v, hvE₁, ?_⟩
    rw [hT_all v hvE₁]
    exact congr_arg Subtype.val hvw

/-- Linear operator characterization of isomorphism between simple set binary matroids
$M[S_1]$ and $M[S_2]$ in $\mathbb{Z}_2^n$: `setBinaryMatroid S₁` and `setBinaryMatroid S₂` are
isomorphic if and only if there exists a $\mathbb{Z}_2$-linear automorphism $T$ of
$\mathbb{Z}_2^n$ with $T(S_1) = S_2$. -/
theorem setBinaryMatroid_isIso_iff_exists_linearEquiv {n : ℕ}
    {S₁ S₂ : Set (Fin n → ZMod 2)} :
    (setBinaryMatroid S₁).IsIso (setBinaryMatroid S₂) ↔
      ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), T '' S₁ = S₂ where
  mp := fun ⟨e⟩ ↦ exists_linearEquiv_of_setBinaryMatroid_iso e
  mpr := fun ⟨T, hT⟩ ↦ iso_of_linearEquiv_bijOn T
    ⟨hT ▸ Set.mapsTo_image T S₁, T.injective.injOn, hT.symm.subset⟩

/-- `Set.BijOn` formulation of `setBinaryMatroid_isIso_iff_exists_linearEquiv`: two set binary
matroids `setBinaryMatroid S₁` and `setBinaryMatroid S₂` in $\mathbb{Z}_2^n$ are isomorphic if and
only if there exists a $\mathbb{Z}_2$-linear automorphism $T$ of $\mathbb{Z}_2^n$ mapping $S_1$
bijectively onto $S_2$. -/
theorem setBinaryMatroid_isIso_iff_exists_linearEquiv_bijOn {n : ℕ}
    {S₁ S₂ : Set (Fin n → ZMod 2)} :
    (setBinaryMatroid S₁).IsIso (setBinaryMatroid S₂) ↔
      ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), Set.BijOn T S₁ S₂ := by
  rw [setBinaryMatroid_isIso_iff_exists_linearEquiv]
  refine exists_congr fun T ↦ ⟨fun h ↦ ⟨h ▸ Set.mapsTo_image T S₁, T.injective.injOn,
    h.symm.subset⟩, fun h ↦ h.image_eq⟩

/-- **Linear Operator Characterization of Simple Binary Matroid Isomorphisms**: for $n \times m$
matrices $A$ and $A_1$ over $\mathbb{Z}_2$ whose column matroids $M[A]$ and $M[A_1]$ are simple,
$M[A] \cong M[A_1]$ if and only if there exists a bijective $\mathbb{Z}_2$-linear operator $T$ on
$\mathbb{Z}_2^n$ mapping the column set of $A$ bijectively onto the column set of $A_1$. -/
theorem columnMatroid_isIso_iff_exists_linearEquiv {n m : ℕ}
    {A A₁ : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) (hA₁ : (columnMatroid A₁).Simple) :
    (columnMatroid A).IsIso (columnMatroid A₁) ↔
      ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
        Set.BijOn T (Set.range A.transpose) (Set.range A₁.transpose) := by
  have h1 := columnMatroid_isIso_setBinaryMatroid hA
  have h2 := columnMatroid_isIso_setBinaryMatroid hA₁
  rw [← setBinaryMatroid_isIso_iff_exists_linearEquiv_bijOn]
  exact ⟨fun h ↦ (h1.symm.trans h).trans h2, fun h ↦ (h1.trans h).trans h2.symm⟩

/-- Image-equality formulation of `columnMatroid_isIso_iff_exists_linearEquiv`: for simple binary
column matroids $M[A]$ and $M[A_1]$ of order $n \times m$, $M[A] \cong M[A_1]$ if and only if
$T(\mathrm{range}(A^{\mathsf{T}})) = \mathrm{range}(A_1^{\mathsf{T}})$ for some
$\mathbb{Z}_2$-linear automorphism $T$ of $\mathbb{Z}_2^n$. -/
theorem columnMatroid_isIso_iff_exists_linearEquiv_image {n m : ℕ}
    {A A₁ : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) (hA₁ : (columnMatroid A₁).Simple) :
    (columnMatroid A).IsIso (columnMatroid A₁) ↔
      ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
        T '' Set.range A.transpose = Set.range A₁.transpose := by
  rw [columnMatroid_isIso_iff_exists_linearEquiv hA hA₁]
  refine exists_congr fun T ↦ ⟨fun h ↦ h.image_eq,
    fun h ↦ ⟨h ▸ Set.mapsTo_image T _, T.injective.injOn, h.symm.subset⟩⟩

end LinearIsoCharacterization

/-! ### 3. Matrix Congruence $P A Q = A_1$ and Permutation Matrices -/

section MatrixCongruence

/-- A square matrix $Q \in M_m(\mathbb{Z}_2)$ is a *permutation matrix* if $Q$ is the partial
equivalence matrix `σ.toPEquiv.toMatrix` of some permutation `σ : Equiv.Perm (Fin m)`. -/
@[expose]
def IsPermutationMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), Q = σ.toPEquiv.toMatrix

/-- Unfolded definition of `IsPermutationMatrix`. -/
theorem isPermutationMatrix_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsPermutationMatrix Q ↔ ∃ σ : Equiv.Perm (Fin m), Q = σ.toPEquiv.toMatrix := Iff.rfl

/-- The $m \times m$ identity matrix over $\mathbb{Z}_2$ is a permutation matrix. -/
@[simp]
theorem isPermutationMatrix_one {m : ℕ} :
    IsPermutationMatrix (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
  ⟨1, Matrix.permMatrix_one.symm⟩

/-- Every permutation matrix over $\mathbb{Z}_2$ has unit determinant. -/
theorem IsPermutationMatrix.isUnit_det {m : ℕ} {Q : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hQ : IsPermutationMatrix Q) : IsUnit Q.det := by
  obtain ⟨σ, rfl⟩ := hQ
  change IsUnit (Matrix.det (σ.permMatrix (ZMod 2)))
  rw [Matrix.det_permutation]
  exact Units.isUnit (Units.map (Int.castRingHom (ZMod 2)).toMonoidHom (Equiv.Perm.sign σ))

/-- Every permutation matrix over $\mathbb{Z}_2$ has a two-sided inverse that is again a
permutation matrix. -/
theorem IsPermutationMatrix.inv {m : ℕ} {Q : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hQ : IsPermutationMatrix Q) :
    ∃ Q' : Matrix (Fin m) (Fin m) (ZMod 2),
      IsPermutationMatrix Q' ∧ Q * Q' = 1 ∧ Q' * Q = 1 := by
  obtain ⟨σ, rfl⟩ := hQ
  refine ⟨σ⁻¹.toPEquiv.toMatrix, ⟨σ⁻¹, rfl⟩, ?_, ?_⟩
  · change σ.permMatrix (ZMod 2) * σ⁻¹.permMatrix (ZMod 2) = 1
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  · change σ⁻¹.permMatrix (ZMod 2) * σ.permMatrix (ZMod 2) = 1
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Left multiplication of $A$ by $P$ acts on each column `A.transpose j` via `P.mulVec`. -/
@[simp, grind =]
theorem transpose_mul_apply {n r m : ℕ} (P : Matrix (Fin r) (Fin n) (ZMod 2))
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (j : Fin m) :
    (P * A).transpose j = P.mulVec (A.transpose j) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Right multiplication of $A$ by `σ.toPEquiv.toMatrix` permutes the columns of $A$ by `σ.symm`. -/
@[grind =]
theorem transpose_mul_toPEquiv_toMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    (A * σ.toPEquiv.toMatrix).transpose j = A.transpose (σ.symm j) := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  ext i
  rfl

/-- **Matrix $P A Q = A_1$ Characterization of Simple Binary Matroid Isomorphism**: for $n \times m$
matrices $A$ and $A_1$ over $\mathbb{Z}_2$ whose column matroids $M[A]$ and $M[A_1]$ are simple,
$M[A] \cong M[A_1]$ if and only if there exist a nonsingular $n \times n$ matrix $P$ and an
$m \times m$ permutation matrix $Q$ such that $P A Q = A_1$. -/
theorem columnMatroid_isIso_iff_exists_nonsingular_and_perm {n m : ℕ}
    {A A₁ : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : (columnMatroid A).Simple) (hA₁ : (columnMatroid A₁).Simple) :
    (columnMatroid A).IsIso (columnMatroid A₁) ↔
      ∃ (P : Matrix (Fin n) (Fin n) (ZMod 2)) (Q : Matrix (Fin m) (Fin m) (ZMod 2)),
        IsUnit P.det ∧ IsPermutationMatrix Q ∧ P * A * Q = A₁ := by
  rw [columnMatroid_isIso_iff_exists_linearEquiv hA hA₁]
  have hinjA : Function.Injective A.col := (columnMatroid_simple_iff.mp hA).2
  have hinjA₁ : Function.Injective A₁.col := (columnMatroid_simple_iff.mp hA₁).2
  constructor
  · rintro ⟨T, hbij⟩
    let P : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' T.toLinearMap
    let Pinv : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' T.symm.toLinearMap
    have hPPinv : P * Pinv = 1 := by
      dsimp [P, Pinv]
      rw [← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id]
    have hPdet : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPPinv
    let eA : Fin m ≃ Set.range A.col := Equiv.ofInjective A.col hinjA
    let eA₁ : Fin m ≃ Set.range A₁.col := Equiv.ofInjective A₁.col hinjA₁
    let eBij : Set.range A.col ≃ Set.range A₁.col := hbij.equiv
    let σ : Equiv.Perm (Fin m) := (eA.trans eBij).trans eA₁.symm
    refine ⟨P, σ.toPEquiv.toMatrix, hPdet, ⟨σ, rfl⟩, ?_⟩
    ext i j
    have hcol : (P * A * σ.toPEquiv.toMatrix).transpose j i = A₁.transpose j i := by
      rw [transpose_mul_toPEquiv_toMatrix_apply, transpose_mul_apply]
      have hPm : P.mulVec (A.transpose (σ.symm j)) = T (A.col (σ.symm j)) := by
        dsimp [P]
        rw [LinearMap.toMatrix'_mulVec]
        rfl
      have heval : eBij (eA (σ.symm j)) = eA₁ j := by
        have hσ : σ (σ.symm j) = j := σ.apply_symm_apply j
        dsimp [σ] at hσ
        calc
          eBij (eA (σ.symm j)) = eA₁ (eA₁.symm (eBij (eA (σ.symm j)))) :=
            (eA₁.apply_symm_apply _).symm
          _ = eA₁ j := congr_arg eA₁ hσ
      have hTcol : T (A.col (σ.symm j)) = A₁.col j :=
        congr_arg Subtype.val heval
      rw [hPm]
      exact congr_fun hTcol i
    exact hcol
  · rintro ⟨P, Q, hPdet, ⟨σ, rfl⟩, hPAQ⟩
    let bStd := Pi.basisFun (ZMod 2) (Fin n)
    let T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := P.toLinearEquiv bStd hPdet
    have hT_apply (v : Fin n → ZMod 2) : T v = P.mulVec v := by
      change Matrix.toLin bStd bStd P v = P.mulVec v
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
    refine ⟨T, ⟨?_, T.injective.injOn, ?_⟩⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨σ j, ?_⟩
      rw [← hPAQ, hT_apply]
      have hcol := transpose_mul_toPEquiv_toMatrix_apply (P * A) σ (σ j)
      rw [Equiv.symm_apply_apply, transpose_mul_apply] at hcol
      exact hcol
    · rintro _ ⟨j, rfl⟩
      refine ⟨A.transpose (σ.symm j), ⟨σ.symm j, rfl⟩, ?_⟩
      rw [← hPAQ, hT_apply, transpose_mul_toPEquiv_toMatrix_apply, transpose_mul_apply]

end MatrixCongruence

/-! ### 4. Elementary Row Operations over $\mathbb{Z}_2$ -/

section ElementaryRowOperations

/-- Single elementary row operation on an $r \times m$ matrix over $\mathbb{Z}_2$: either swapping
two rows `i₁, i₂ : Fin r` or adding row `i₂` to a distinct row `i₁` (`i₁ ≠ i₂`, represented by left
multiplication by `Matrix.transvection i₁ i₂ 1`). -/
inductive ElementaryRowOp {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) :
    Matrix (Fin r) (Fin m) (ZMod 2) → Prop
  /-- Swapping rows `i₁` and `i₂` of `A`. -/
  | swap (i₁ i₂ : Fin r) :
      ElementaryRowOp A (A.submatrix (Equiv.swap i₁ i₂) id)
  /-- Adding row `i₂` to a distinct row `i₁` (`i₁ ≠ i₂`) of `A`. -/
  | add {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂) :
      ElementaryRowOp A (Matrix.transvection i₁ i₂ (1 : ZMod 2) * A)

/-- Reachability between $r \times m$ matrices over $\mathbb{Z}_2$ by a finite sequence of
elementary row operations (`Relation.ReflTransGen ElementaryRowOp`). -/
def RowOpReachable {r m : ℕ} (A B : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  Relation.ReflTransGen ElementaryRowOp A B

/-- Unfolded definition of `RowOpReachable`. -/
theorem rowOpReachable_def {r m : ℕ} (A B : Matrix (Fin r) (Fin m) (ZMod 2)) :
    RowOpReachable A B ↔ Relation.ReflTransGen ElementaryRowOp A B := Iff.rfl

/-- Reflexivity of `RowOpReachable`. -/
@[refl, simp]
theorem RowOpReachable.refl {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) :
    RowOpReachable A A :=
  Relation.ReflTransGen.refl

/-- Transitivity of `RowOpReachable`. -/
@[trans]
theorem RowOpReachable.trans {r m : ℕ} {A B C : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hAB : RowOpReachable A B) (hBC : RowOpReachable B C) : RowOpReachable A C :=
  Relation.ReflTransGen.trans hAB hBC

private lemma elementaryRowOp_exists_nonsingular {r m : ℕ}
    {A B : Matrix (Fin r) (Fin m) (ZMod 2)} (h : ElementaryRowOp A B) :
    ∃ E : Matrix (Fin r) (Fin r) (ZMod 2), IsUnit E.det ∧ E * A = B := by
  cases h with
  | swap i₁ i₂ =>
    refine ⟨(Equiv.swap i₁ i₂).toPEquiv.toMatrix, ?_, PEquiv.toMatrix_toPEquiv_mul _ A⟩
    exact IsPermutationMatrix.isUnit_det ⟨Equiv.swap i₁ i₂, rfl⟩
  | @add i₁ i₂ hne =>
    refine ⟨Matrix.transvection i₁ i₂ 1, ?_, rfl⟩
    rw [Matrix.det_transvection_of_ne i₁ i₂ hne 1]
    exact isUnit_one

private lemma rowOpReachable_mul_transvection {r m : ℕ}
    (t : Matrix.TransvectionStruct (Fin r) (ZMod 2))
    (A : Matrix (Fin r) (Fin m) (ZMod 2)) :
    RowOpReachable A (t.toMatrix * A) := by
  obtain ⟨i₁, i₂, hne, c⟩ := t
  fin_cases c
  · change RowOpReachable A (Matrix.transvection i₁ i₂ 0 * A)
    rw [Matrix.transvection_zero, Matrix.one_mul]
  · exact Relation.ReflTransGen.single (ElementaryRowOp.add hne)

/-- Symmetry of `RowOpReachable` over $\mathbb{Z}_2$ (each elementary row swap or row addition is
involutive). -/
@[symm]
theorem RowOpReachable.symm {r m : ℕ} {A B : Matrix (Fin r) (Fin m) (ZMod 2)}
    (h : RowOpReachable A B) : RowOpReachable B A := by
  induction h with
  | refl => exact RowOpReachable.refl _
  | @tail B C _ hBC ih =>
    refine RowOpReachable.trans ?_ ih
    cases hBC with
    | swap i₁ i₂ =>
      have hinv : (B.submatrix (Equiv.swap i₁ i₂) id).submatrix (Equiv.swap i₁ i₂) id = B := by
        ext a b
        simp
      rw [rowOpReachable_def]
      simpa [hinv] using Relation.ReflTransGen.single
        (ElementaryRowOp.swap (A := B.submatrix (Equiv.swap i₁ i₂) id) i₁ i₂)
    | @add i₁ i₂ hne =>
      have hinv : Matrix.transvection i₁ i₂ (1 : ZMod 2) *
          (Matrix.transvection i₁ i₂ (1 : ZMod 2) * B) = B := by
        rw [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same i₁ i₂ hne]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, Matrix.transvection_zero, Matrix.one_mul]
      rw [rowOpReachable_def]
      simpa [hinv] using Relation.ReflTransGen.single
        (ElementaryRowOp.add (A := Matrix.transvection i₁ i₂ (1 : ZMod 2) * B) hne)

/-- **Elementary Row Operations vs. Nonsingular Left Multiplication over $\mathbb{Z}_2$**: an
$r \times m$ matrix $B$ over $\mathbb{Z}_2$ is reachable from $A$ by a finite sequence of
elementary row operations if and only if $P A = B$ for some nonsingular $r \times r$ matrix $P$
over $\mathbb{Z}_2$. -/
theorem rowOpReachable_iff_exists_nonsingular_mul {r m : ℕ}
    {A B : Matrix (Fin r) (Fin m) (ZMod 2)} :
    RowOpReachable A B ↔
      ∃ P : Matrix (Fin r) (Fin r) (ZMod 2), IsUnit P.det ∧ P * A = B := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, by simp, Matrix.one_mul A⟩
    | @tail C D _ hCD ih =>
      obtain ⟨P, hP, hPA⟩ := ih
      obtain ⟨E, hE, hEC⟩ := elementaryRowOp_exists_nonsingular hCD
      refine ⟨E * P, ?_, by rw [Matrix.mul_assoc, hPA, hEC]⟩
      rw [Matrix.det_mul]
      exact hE.mul hP
  · rintro ⟨P, hPdet, rfl⟩
    have hdet_ne : P.det ≠ 0 := hPdet.ne_zero
    let Motive : Matrix (Fin r) (Fin r) (ZMod 2) → Prop :=
      fun M ↦ ∀ X : Matrix (Fin r) (Fin m) (ZMod 2), RowOpReachable X (M * X)
    suffices hM : Motive P from hM A
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero Motive P hdet_ne ?_ ?_ ?_
    · intro D hD X
      have hD_one : Matrix.diagonal D = 1 := by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        have hDi : D = fun _ ↦ 1 := funext fun i ↦
          zmod_two_eq_one_of_ne_zero (hD i (Finset.mem_univ i))
        rw [hDi, Matrix.diagonal_one]
      rw [hD_one, Matrix.one_mul]
    · intro t X
      exact rowOpReachable_mul_transvection t X
    · intro M₁ M₂ _ _ h₁ h₂ X
      rw [Matrix.mul_assoc]
      exact (h₂ X).trans (h₁ (M₂ * X))

end ElementaryRowOperations

end Papers.arxiv_1505_04602

