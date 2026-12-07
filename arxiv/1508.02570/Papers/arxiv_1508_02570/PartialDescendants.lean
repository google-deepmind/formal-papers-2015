module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M.
   Martin, "A Combinatorial Model of Interference in Frequency Hopping Schemes",
   arXiv:1508.02570 (v1), https://arxiv.org/abs/1508.02570v1. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_02570.CoverFreeEquivalence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial Descendants, Mitigation Strategies M4 and M5, and Reed-Solomon Identification

This module formalizes the multi-user sequential eavesdropping model from Section 4.2 of
`arXiv:1508.02570v1` (`main.tex:869-1003`): descendants and parent sets (`main.tex:902-911`),
partial descendants and `t₁`-partial parent sets (Definition 4.10, `main.tex:918-928`), jamming
mitigation properties `M4` and `M5` (`main.tex:935-951`), unconditional non-vacuity witnesses over
`ZMod v`, and the sharp identification threshold for Reed-Solomon frequency hopping schemes
(Theorem 4.11, `main.tex:958-993`) together with a `ZMod 7` counterexample to the un-squared
`δ * (w + 1) + 1` claim.

## Main declarations

* `Papers.arxiv_1508_02570.IsDescendant`, `Papers.arxiv_1508_02570.IsParentSet`,
  `Papers.arxiv_1508_02570.IsPartialDescendant`, `Papers.arxiv_1508_02570.IsPartialParentSet`:
  full and `(i₀, ..., i_{t₁-1})`-partial descendants and parent sets (Definition 4.10,
  `main.tex:902-928`), plus exact-cardinality parent-set extension.
* `Papers.arxiv_1508_02570.MitigationM4`,
  `Papers.arxiv_1508_02570.mitigationM4_iff_iInter_eq_empty`,
  `Papers.arxiv_1508_02570.expurgateInactive`, `Papers.arxiv_1508_02570.MitigationM5`,
  `Papers.arxiv_1508_02570.exists_mitigationM4_M5_witness`:
  empty-intersection partial-parent property `M4` (`main.tex:935-941`), expurgation by inactive
  channels and preservation property `M5` (`main.tex:946-951`), and unconditional non-vacuity
  witnesses on the full scheme `(Finset.univ : Finset (Fin v → ZMod v))` whenever `2 ≤ v` and
  `t₁ + t₂ < v`.
* `Papers.arxiv_1508_02570.reedSolomonFHS_identifies_active_of_ge`,
  `Papers.arxiv_1508_02570.reedSolomonFHS_identifies_active_special_cases`,
  `Papers.arxiv_1508_02570.counterexample_theorem3_rs_delta_mul_succ_add_one`:
  sharp repaired identification threshold `(δ - 1) * (w + 1) ^ 2 + 1` for Reed-Solomon schemes
  (Theorem 4.11, `main.tex:958-970`), positive special cases at `δ * (w + 1) + 1` (`w = 0`,
  `δ = 1`, or `δ = 2 ∧ w = 1`), and explicit `ZMod 7` counterexample at `δ = 2, w = 2`
  (`δ(w+1)+1 = 7`).

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 869–1003, Section 4.2):
  * Lines 902–928 (`main.tex:902-928`, Definition 4.10): descendants, parent sets,
    `(i₀, ..., i_{t₁-1})`-partial descendants, and `t₁`-partial parent sets.
  * Lines 935–951 (`main.tex:935-951`): jamming mitigation properties `M4` and `M5`.
  * Lines 958–993 (`main.tex:958-993`, Theorem 4.11): Reed-Solomon active-sequence identification
    from lucky eavesdropped slots.

## Formalization notes

* **Threshold in Theorem 4.11 (`main.tex:958-993`)**: Theorem 4.11 states that in a
  `(v, m ^ δ, m)` Reed-Solomon FHS with `w + 1` active sequences, `δ * (w + 1) + 1` lucky
  eavesdropped slots suffice to determine an active sequence. While by pigeonhole some active
  sequence `X*` agrees with the eavesdropped sequence `D` on `δ + 1` of those slots, distinct
  `(w + 1)`-partial parent sets `P` can cover those slots using `w + 1` alternative degree-`< δ`
  codewords each agreeing with `X*` on `δ - 1` slots whenever `(w + 1) * (δ - 1) ≥ δ + 1`
  (`δ ≥ 2` and `w ≥ 2`, or `δ ≥ 3` and `w = 1`).
  `counterexample_theorem3_rs_delta_mul_succ_add_one` constructs an explicit counterexample over
  `ZMod 7` (`v = 7, m = 7, δ = 2, w = 2`) with `δ * (w + 1) + 1 = 7` where two disjoint
  `3`-element partial parent sets `A` and `P` explain the entire length-`7` eavesdropped vector
  `D`. The sharp repaired threshold `(δ - 1) * (w + 1) ^ 2 + 1` is proved in
  `reedSolomonFHS_identifies_active_of_ge`, and the positive special cases where `δ * (w + 1) + 1`
  does suffice (`w = 0`, `δ = 1`, or `δ = 2 ∧ w = 1`) are proved in
  `reedSolomonFHS_identifies_active_special_cases`.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Descendants, Partial Descendants, and Partial Parent Sets -/

/-- Full descendant relation (`main.tex:904-907`): `D` is a descendant of `P` if at every time
slot `i : Fin v`, `D i` appears in `{X i | X ∈ P}`. -/
def IsDescendant {v : ℕ} {F : Type*} (D : Fin v → F) (P : Finset (Fin v → F)) : Prop :=
  ∀ i : Fin v, ∃ X ∈ P, X i = D i

theorem isDescendant_def {v : ℕ} {F : Type*} (D : Fin v → F) (P : Finset (Fin v → F)) :
    IsDescendant D P = (∀ i : Fin v, ∃ X ∈ P, X i = D i) := by rfl

@[simp]
theorem isDescendant_iff {v : ℕ} {F : Type*} {D : Fin v → F} {P : Finset (Fin v → F)} :
    IsDescendant D P ↔ ∀ i : Fin v, ∃ X ∈ P, X i = D i := by rfl

/-- Parent set relation (`main.tex:904-907`): `P ⊆ S` is a parent set of `D` (for `w + 1`
active sequences) if `P.card ≤ w + 1` and `D` is a descendant of `P`. -/
def IsParentSet {v : ℕ} {F : Type*} (S : Finset (Fin v → F)) (w : ℕ)
    (D : Fin v → F) (P : Finset (Fin v → F)) : Prop :=
  P ⊆ S ∧ P.card ≤ w + 1 ∧ IsDescendant D P

theorem isParentSet_iff {v : ℕ} {F : Type*} {S : Finset (Fin v → F)} {w : ℕ}
    {D : Fin v → F} {P : Finset (Fin v → F)} :
    IsParentSet S w D P ↔ P ⊆ S ∧ P.card ≤ w + 1 ∧ IsDescendant D P := by rfl

/-- Definition 4.10 (`main.tex:918-928`): `D` is an `I`-partial descendant of `P` if at every
observed time slot `i ∈ I`, `D i` equals `X i` for some `X ∈ P`, ignoring all other positions. -/
def IsPartialDescendant {v : ℕ} {F : Type*} (D : Fin v → F) (I : Finset (Fin v))
    (P : Finset (Fin v → F)) : Prop :=
  ∀ i ∈ I, ∃ X ∈ P, X i = D i

theorem isPartialDescendant_def {v : ℕ} {F : Type*} (D : Fin v → F) (I : Finset (Fin v))
    (P : Finset (Fin v → F)) :
    IsPartialDescendant D I P = (∀ i ∈ I, ∃ X ∈ P, X i = D i) := by rfl

@[simp]
theorem isPartialDescendant_iff {v : ℕ} {F : Type*} {D : Fin v → F} {I : Finset (Fin v)}
    {P : Finset (Fin v → F)} :
    IsPartialDescendant D I P ↔ ∀ i ∈ I, ∃ X ∈ P, X i = D i := by rfl

/-- Full-session partial descendants (`I = Finset.univ`) coincide with full descendants. -/
theorem isPartialDescendant_univ_iff_isDescendant {v : ℕ} {F : Type*} (D : Fin v → F)
    (P : Finset (Fin v → F)) :
    IsPartialDescendant D Finset.univ P ↔ IsDescendant D P := by
  simp [IsPartialDescendant, IsDescendant]

/-- Monotonicity of `IsPartialDescendant` with respect to set inclusion of `P`. -/
theorem isPartialDescendant_mono {v : ℕ} {F : Type*} {D : Fin v → F} {I : Finset (Fin v)}
    {P Q : Finset (Fin v → F)} (hPQ : P ⊆ Q) (hP : IsPartialDescendant D I P) :
    IsPartialDescendant D I Q :=
  fun i hi ↦ let ⟨X, hXP, hXi⟩ := hP i hi; ⟨X, hPQ hXP, hXi⟩

/-- Definition 4.10 (`main.tex:918-928`): `P ⊆ S` is a `t₁`-partial parent set of `D` on observed
slots `I` (`I.card = t₁`) with up to `w + 1` parents if `P ⊆ S`, `P.card ≤ w + 1`, and
`IsPartialDescendant D I P`. -/
def IsPartialParentSet {v : ℕ} {F : Type*} (S : Finset (Fin v → F)) (w : ℕ)
    (D : Fin v → F) (I : Finset (Fin v)) (P : Finset (Fin v → F)) : Prop :=
  P ⊆ S ∧ P.card ≤ w + 1 ∧ IsPartialDescendant D I P

theorem isPartialParentSet_iff {v : ℕ} {F : Type*} {S : Finset (Fin v → F)} {w : ℕ}
    {D : Fin v → F} {I : Finset (Fin v)} {P : Finset (Fin v → F)} :
    IsPartialParentSet S w D I P ↔ P ⊆ S ∧ P.card ≤ w + 1 ∧ IsPartialDescendant D I P := by rfl

/-- Any `IsPartialParentSet` `P ⊆ S` extends to an `IsPartialParentSet` `P' ⊆ S` of exact
cardinality `w + 1` whenever `w + 1 ≤ S.card`. -/
theorem exists_card_eq_succ_of_isPartialParentSet {v : ℕ} {F : Type*}
    {S : Finset (Fin v → F)} {w : ℕ} {D : Fin v → F} {I : Finset (Fin v)}
    {P : Finset (Fin v → F)} (hP : IsPartialParentSet S w D I P) (hwS : w + 1 ≤ S.card) :
    ∃ P' : Finset (Fin v → F),
      P ⊆ P' ∧ P' ⊆ S ∧ P'.card = w + 1 ∧ IsPartialDescendant D I P' := by
  classical
  have hle : w + 1 - P.card ≤ (S \ P).card := by
    rw [Finset.card_sdiff_of_subset hP.1]
    omega
  obtain ⟨Q, hQsdiff, hQcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint P Q :=
    Finset.disjoint_left.mpr fun X hXP hXQ ↦ (Finset.mem_sdiff.mp (hQsdiff hXQ)).2 hXP
  refine ⟨P ∪ Q, Finset.subset_union_left,
    Finset.union_subset hP.1 (le_trans hQsdiff Finset.sdiff_subset), ?_,
    isPartialDescendant_mono Finset.subset_union_left hP.2.2⟩
  rw [Finset.card_union_of_disjoint hdisj, hQcard]
  have hPcard : P.card ≤ w + 1 := hP.2.1
  omega

/-! ### Jamming Mitigation Properties M4 and M5 -/

/-- Mitigation `M4` (`main.tex:935-941`): for every `t₁`-element observed slot set `I` and every
observed vector `D` admitting a partial parent set in `S`, no single sequence `X` belongs to the
intersection of all `I`-partial parent sets of `D` in `S`. -/
def MitigationM4 {v : ℕ} {F : Type*} (S : Finset (Fin v → F)) (w t₁ : ℕ) : Prop :=
  ∀ (I : Finset (Fin v)) (D : Fin v → F), I.card = t₁ →
    (∃ P, IsPartialParentSet S w D I P) →
    ∀ X : Fin v → F, ∃ P, IsPartialParentSet S w D I P ∧ X ∉ P

theorem mitigationM4_iff {v : ℕ} {F : Type*} {S : Finset (Fin v → F)} {w t₁ : ℕ} :
    MitigationM4 S w t₁ ↔
      ∀ (I : Finset (Fin v)) (D : Fin v → F), I.card = t₁ →
        (∃ P, IsPartialParentSet S w D I P) →
        ∀ X : Fin v → F, ∃ P, IsPartialParentSet S w D I P ∧ X ∉ P := by
  rfl

/-- Set-intersection reformulation of `MitigationM4` (`main.tex:936-938`): `MitigationM4 S w t₁`
holds if and only if for every `t₁`-slot observation `(I, D)` admitting a partial parent set, the
intersection of all `I`-partial parent sets of `D` in `S` is empty. -/
theorem mitigationM4_iff_iInter_eq_empty {v : ℕ} {F : Type*} (S : Finset (Fin v → F)) (w t₁ : ℕ) :
    MitigationM4 S w t₁ ↔
      ∀ (I : Finset (Fin v)) (D : Fin v → F), I.card = t₁ →
        (∃ P, IsPartialParentSet S w D I P) →
        (⋂ P ∈ {P : Finset (Fin v → F) | IsPartialParentSet S w D I P}, (P : Set (Fin v → F))) =
          ∅ := by
  refine forall₄_congr fun I D _ _ ↦ ?_
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_coe]
  push Not
  rfl

/-- Codewords surviving after expurgating every sequence agreeing with an observed inactive
channel `e j` at any unlucky slot `j ∈ J` (`main.tex:946-951`). -/
def expurgateInactive {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (J : Finset (Fin v)) (e : Fin v → F) :
    Finset (Fin v → F) :=
  S.filter fun X ↦ ∀ j ∈ J, X j ≠ e j

@[simp]
theorem mem_expurgateInactive {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {J : Finset (Fin v)} {e X : Fin v → F} :
    X ∈ expurgateInactive S J e ↔ X ∈ S ∧ ∀ j ∈ J, X j ≠ e j :=
  Finset.mem_filter

/-- Mitigation `M5` (`main.tex:946-951`): after discarding codewords inconsistent with inactive
channels observed on any `t₂` unlucky slots `J` (disjoint from the `t₁` lucky slots `I`),
property `M4` on `I` is preserved in the expurgated scheme `expurgateInactive S J e`. -/
def MitigationM5 {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (w t₁ t₂ : ℕ) : Prop :=
  ∀ (I J : Finset (Fin v)) (e : Fin v → F) (D : Fin v → F),
    Disjoint I J → I.card = t₁ → J.card = t₂ →
    (∃ P, IsPartialParentSet (expurgateInactive S J e) w D I P) →
    ∀ X : Fin v → F, ∃ P, IsPartialParentSet (expurgateInactive S J e) w D I P ∧ X ∉ P

theorem mitigationM5_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {w t₁ t₂ : ℕ} :
    MitigationM5 S w t₁ t₂ ↔
      ∀ (I J : Finset (Fin v)) (e : Fin v → F) (D : Fin v → F),
        Disjoint I J → I.card = t₁ → J.card = t₂ →
        (∃ P, IsPartialParentSet (expurgateInactive S J e) w D I P) →
        ∀ X : Fin v → F,
          ∃ P, IsPartialParentSet (expurgateInactive S J e) w D I P ∧ X ∉ P := by
  rfl

private lemma ambient_mitigationM5 {v w t₁ t₂ : ℕ} [NeZero v] (hv : 2 ≤ v)
    (ht : t₁ + t₂ < v) :
    MitigationM5 (Finset.univ : Finset (Fin v → ZMod v)) w t₁ t₂ := by
  intro I J e D hdisj hI hJ ⟨P, hPS, hPcard, hPD⟩ X
  by_cases hXP : X ∈ P
  · have hIJ_card : (I ∪ J).card < v := by
      rw [Finset.card_union_of_disjoint hdisj, hI, hJ]
      exact ht
    have hne_univ : I ∪ J ≠ Finset.univ := by
      intro hEq
      rw [hEq, Finset.card_univ, Fintype.card_fin] at hIJ_card
      exact lt_irrefl v hIJ_card
    have hssub : I ∪ J ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩
    obtain ⟨s, _, hsIJ⟩ := Finset.exists_of_ssubset hssub
    have hsI : s ∉ I := fun h ↦ hsIJ (Finset.mem_union_left J h)
    have hsJ : s ∉ J := fun h ↦ hsIJ (Finset.mem_union_right I h)
    have hcardZ : 1 < Fintype.card (ZMod v) := by
      rw [ZMod.card]
      omega
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hcardZ (X s)
    let X' : Fin v → ZMod v := Function.update X s a
    have hX'X : X' ≠ X := by
      intro hEq
      exact ha (by simpa [X'] using congr_fun hEq s)
    have hX'S : X' ∈ expurgateInactive (Finset.univ : Finset (Fin v → ZMod v)) J e := by
      rw [mem_expurgateInactive]
      refine ⟨Finset.mem_univ X', fun j hjJ ↦ ?_⟩
      have hjs : j ≠ s := fun hEq ↦ hsJ (hEq ▸ hjJ)
      have hXexp : X ∈ expurgateInactive (Finset.univ : Finset (Fin v → ZMod v)) J e := hPS hXP
      rw [mem_expurgateInactive] at hXexp
      simpa [X', Function.update_of_ne hjs] using hXexp.2 j hjJ
    let P' : Finset (Fin v → ZMod v) := insert X' (P.erase X)
    refine ⟨P', ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset hX'S (le_trans (Finset.erase_subset X P) hPS)
    · have hle_erase : (P.erase X).card + 1 ≤ P.card := by
        rw [Finset.card_erase_of_mem hXP]
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨X, hXP⟩
        omega
      exact le_trans (Finset.card_insert_le X' (P.erase X)) (le_trans hle_erase hPcard)
    · intro i hiI
      obtain ⟨Y, hYP, hYi⟩ := hPD i hiI
      by_cases hYX : Y = X
      · subst hYX
        have his : i ≠ s := fun hEq ↦ hsI (hEq ▸ hiI)
        refine ⟨X', Finset.mem_insert_self X' _, ?_⟩
        simpa [X', Function.update_of_ne his] using hYi
      · exact ⟨Y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hYX, hYP⟩), hYi⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨hX'X.symm, Finset.notMem_erase X P⟩
  · exact ⟨P, ⟨hPS, hPcard, hPD⟩, hXP⟩

/-- Unconditional non-vacuity witness for `MitigationM4` and `MitigationM5` (`main.tex:935-951`):
the full ambient scheme `S = Finset.univ : Finset (Fin v → ZMod v)` (`2 ≤ v`) satisfies both
`MitigationM4 S w t₁` and `MitigationM5 S w t₁ t₂` whenever `t₁ + t₂ < v`. -/
theorem exists_mitigationM4_M5_witness {v w t₁ t₂ : ℕ} (hv : 2 ≤ v) (ht : t₁ + t₂ < v) :
    have : NeZero v := ⟨by omega⟩
    let S : Finset (Fin v → ZMod v) := Finset.univ
    MitigationM4 S w t₁ ∧ MitigationM5 S w t₁ t₂ := by
  have : NeZero v := ⟨by omega⟩
  refine ⟨?_, ambient_mitigationM5 hv ht⟩
  intro I D hI ⟨P, hPS, hPcard, hPD⟩ X
  have hexp_eq : expurgateInactive (Finset.univ : Finset (Fin v → ZMod v)) ∅ (fun _ ↦ 0) =
      Finset.univ := by
    ext Y
    simp
  have hP' :
      IsPartialParentSet
        (expurgateInactive (Finset.univ : Finset (Fin v → ZMod v)) ∅ (fun _ ↦ 0)) w D I P := by
    simpa [hexp_eq] using show IsPartialParentSet (Finset.univ : Finset (Fin v → ZMod v)) w D I P
      from ⟨hPS, hPcard, hPD⟩
  obtain ⟨P', hP'sub, hXP'⟩ := ambient_mitigationM5 (t₂ := 0) hv (by omega)
    I ∅ (fun _ ↦ 0) D (Finset.disjoint_empty_right I) hI rfl ⟨P, hP'⟩ X
  refine ⟨P', ?_, hXP'⟩
  simpa [hexp_eq] using hP'sub

/-! ### Reed-Solomon Partial-Parent Identification (Theorem 4.11) -/

private lemma card_filter_eq_le_sub_one_of_reedSolomonFHS
    {v m δ : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α)
    (hδ1 : 1 ≤ δ) (hδv : δ ≤ v) (I : Finset (Fin v))
    {X Y : Fin v → F} (hX : X ∈ reedSolomonFHS α δ) (hY : Y ∈ reedSolomonFHS α δ)
    (hXY : X ≠ Y) :
    (I.filter fun i ↦ X i = Y i).card ≤ δ - 1 := by
  have hCode : IsFHSCode v (m ^ δ) m (v - δ + 1) (reedSolomonFHS α δ) :=
    isFHSCode_reedSolomonFHS hF hα hδ1 hδv
  have hd_le : v - δ + 1 ≤ hammingDist X Y := by
    have hmin := Set.hammingMinDist_le (C := (reedSolomonFHS α δ : Set (Fin v → F))) hX hY hXY
    rwa [hCode.hammingMinDist_eq] at hmin
  have hsum :
      (Finset.univ.filter fun i : Fin v ↦ X i = Y i).card + hammingDist X Y = v := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin v))) (fun i ↦ X i = Y i)
    simpa [hammingDist, Finset.card_univ, Fintype.card_fin] using hpart
  have huniv_le : (Finset.univ.filter fun i : Fin v ↦ X i = Y i).card ≤ δ - 1 := by
    omega
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I)))
    huniv_le

/-- **Sharp repaired Reed-Solomon partial-descendant identification threshold**
(Theorem 4.11, `main.tex:958-970`): in a `(v, m ^ δ, m)` Reed-Solomon FHS with `1 ≤ δ ≤ v`, if
`active ⊆ reedSolomonFHS α δ` has `active.card ≤ w + 1` and the jammer observes lucky channels
`D` at `I : Finset (Fin v)` with `(δ - 1) * (w + 1) ^ 2 + 1 ≤ I.card`, then some active sequence
`X* ∈ active` belongs to every `I`-partial parent set `P` of `D` (of cardinality `≤ w + 1`) and is
therefore uniquely identified. -/
theorem reedSolomonFHS_identifies_active_of_ge
    {v m δ w : ℕ} {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α)
    (hδ1 : 1 ≤ δ) (hδv : δ ≤ v)
    {active : Finset (Fin v → F)} (hact_sub : active ⊆ reedSolomonFHS α δ)
    (hact_card : active.card ≤ w + 1)
    {I : Finset (Fin v)} (hI : (δ - 1) * (w + 1) ^ 2 + 1 ≤ I.card)
    {D : Fin v → F} (hlucky : IsPartialDescendant D I active) :
    ∃ Xstar ∈ active,
      ∀ P : Finset (Fin v → F),
        IsPartialParentSet (reedSolomonFHS α δ) w D I P → Xstar ∈ P := by
  classical
  have hcover : I ⊆ active.biUnion fun Y ↦ I.filter fun i ↦ Y i = D i := by
    intro i hiI
    obtain ⟨Y, hYa, hYi⟩ := hlucky i hiI
    exact Finset.mem_biUnion.mpr ⟨Y, hYa, Finset.mem_filter.mpr ⟨hiI, hYi⟩⟩
  have hsum_ge :
      (δ - 1) * (w + 1) ^ 2 + 1 ≤ ∑ Y ∈ active, (I.filter fun i ↦ Y i = D i).card :=
    le_trans hI (le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le)
  have hex_heavy : ∃ Xstar ∈ active,
      (δ - 1) * (w + 1) + 1 ≤ (I.filter fun i ↦ Xstar i = D i).card := by
    by_contra hno
    push Not at hno
    have hle_each : ∀ Y ∈ active, (I.filter fun i ↦ Y i = D i).card ≤ (δ - 1) * (w + 1) := by
      intro Y hYa
      have hlt := hno Y hYa
      omega
    have hsum_le :
        ∑ Y ∈ active, (I.filter fun i ↦ Y i = D i).card ≤
          active.card * ((δ - 1) * (w + 1)) := by
      calc
        ∑ Y ∈ active, (I.filter fun i ↦ Y i = D i).card
          ≤ ∑ _Y ∈ active, ((δ - 1) * (w + 1)) := Finset.sum_le_sum hle_each
        _ = active.card * ((δ - 1) * (w + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have hprod_le : active.card * ((δ - 1) * (w + 1)) ≤ (δ - 1) * (w + 1) ^ 2 := by
      calc
        active.card * ((δ - 1) * (w + 1))
          ≤ (w + 1) * ((δ - 1) * (w + 1)) := Nat.mul_le_mul_right _ hact_card
        _ = (δ - 1) * (w + 1) ^ 2 := by ring
    omega
  obtain ⟨Xstar, hXstar_act, hXstar_cnt⟩ := hex_heavy
  refine ⟨Xstar, hXstar_act, fun P ⟨hPS, hPcard, hPD⟩ ↦ ?_⟩
  by_contra hnotP
  have hcover_Xstar :
      I.filter (fun i ↦ Xstar i = D i) ⊆ P.biUnion fun Y ↦ I.filter fun i ↦ Y i = Xstar i := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hXstari⟩
    obtain ⟨Y, hYP, hYi⟩ := hPD i hiI
    exact Finset.mem_biUnion.mpr
      ⟨Y, hYP, Finset.mem_filter.mpr ⟨hiI, hYi.trans hXstari.symm⟩⟩
  have hsum_le_Xstar :
      (I.filter fun i ↦ Xstar i = D i).card ≤ ∑ Y ∈ P, (I.filter fun i ↦ Y i = Xstar i).card :=
    le_trans (Finset.card_le_card hcover_Xstar) Finset.card_biUnion_le
  have hagree_le : ∀ Y ∈ P, (I.filter fun i ↦ Y i = Xstar i).card ≤ δ - 1 := by
    intro Y hYP
    have hYX : Y ≠ Xstar := fun hEq ↦ hnotP (hEq ▸ hYP)
    exact card_filter_eq_le_sub_one_of_reedSolomonFHS hF hα hδ1 hδv I
      (hPS hYP) (hact_sub hXstar_act) hYX
  have hbound : (I.filter fun i ↦ Xstar i = D i).card ≤ (δ - 1) * (w + 1) := by
    calc
      (I.filter fun i ↦ Xstar i = D i).card
        ≤ ∑ Y ∈ P, (I.filter fun i ↦ Y i = Xstar i).card := hsum_le_Xstar
      _ ≤ ∑ _Y ∈ P, (δ - 1) := Finset.sum_le_sum hagree_le
      _ = P.card * (δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (w + 1) * (δ - 1) := Nat.mul_le_mul_right _ hPcard
      _ = (δ - 1) * (w + 1) := mul_comm _ _
  omega

/-- Positive special cases of Theorem 4.11 (`main.tex:958-970`) where `δ * (w + 1) + 1` lucky
eavesdropped slots suffice to identify an active sequence: `w = 0`, `δ = 1`, or
`(δ = 2 ∧ w = 1)`. -/
theorem reedSolomonFHS_identifies_active_special_cases
    {v m δ w : ℕ} {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α)
    (hδ1 : 1 ≤ δ) (hδv : δ ≤ v)
    (hspec : w = 0 ∨ δ = 1 ∨ (δ = 2 ∧ w = 1))
    {active : Finset (Fin v → F)} (hact_sub : active ⊆ reedSolomonFHS α δ)
    (hact_card : active.card ≤ w + 1)
    {I : Finset (Fin v)} (hI : δ * (w + 1) + 1 ≤ I.card)
    {D : Fin v → F} (hlucky : IsPartialDescendant D I active) :
    ∃ Xstar ∈ active,
      ∀ P : Finset (Fin v → F),
        IsPartialParentSet (reedSolomonFHS α δ) w D I P → Xstar ∈ P := by
  have hthresh : (δ - 1) * (w + 1) ^ 2 + 1 ≤ δ * (w + 1) + 1 := by
    rcases hspec with rfl | rfl | ⟨rfl, rfl⟩
    · simp
    · simp
    · norm_num
  exact reedSolomonFHS_identifies_active_of_ge hF hα hδ1 hδv hact_sub hact_card
    (le_trans hthresh hI) hlucky

/-- Local primality fact for `7`, used in the Theorem 4.11 Reed-Solomon counterexample without
leaking a global `Fact` instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Counterexample to the un-squared `δ * (w + 1) + 1` bound in Theorem 4.11
(`main.tex:958-993`)**: over `F = ZMod 7` (`v = 7, m = 7, α i = (i : ZMod 7), δ = 2, w = 2`), the
active coalition `A = {C 0, C 1, C 2}` of `w + 1 = 3` constant sequences and the disjoint
`3`-element set `P = {5*X, 5*(X - 1), 3*(X - 2)}` of degree-`< 2` Reed-Solomon sequences are both
`3`-element partial parent sets of `D = ![0, 0, 0, 1, 1, 2, 2]` across all `δ * (w + 1) + 1 = 7`
slots. Hence no active sequence in `A` is determined after `δ * (w + 1) + 1` lucky slots. -/
theorem counterexample_theorem3_rs_delta_mul_succ_add_one :
    let α : Fin 7 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
    let S : Finset (Fin 7 → ZMod 7) := reedSolomonFHS α 2
    let I : Finset (Fin 7) := Finset.univ
    let D : Fin 7 → ZMod 7 := ![0, 0, 0, 1, 1, 2, 2]
    ∃ A P : Finset (Fin 7 → ZMod 7),
      Function.Injective α ∧
      IsFHSCode 7 (7 ^ 2) 7 (7 - 2 + 1) S ∧
      I.card = 2 * (2 + 1) + 1 ∧
      IsPartialParentSet S 2 D I A ∧
      A.card = 2 + 1 ∧
      IsPartialParentSet S 2 D I P ∧
      P.card = 2 + 1 ∧
      Disjoint A P ∧
      (∀ X ∈ A, ∃ Q, IsPartialParentSet S 2 D I Q ∧ X ∉ Q) := by
  intro α S I D
  have hα : Function.Injective α := by decide
  have hCode : IsFHSCode 7 (7 ^ 2) 7 (7 - 2 + 1) S :=
    isFHSCode_reedSolomonFHS (ZMod.card 7) hα (by decide) (by decide)
  let x₀ : Fin 7 → ZMod 7 := ![0, 0, 0, 0, 0, 0, 0]
  let x₁ : Fin 7 → ZMod 7 := ![1, 1, 1, 1, 1, 1, 1]
  let x₂ : Fin 7 → ZMod 7 := ![2, 2, 2, 2, 2, 2, 2]
  let y₀ : Fin 7 → ZMod 7 := ![0, 5, 3, 1, 6, 4, 2]
  let y₁ : Fin 7 → ZMod 7 := ![2, 0, 5, 3, 1, 6, 4]
  let y₂ : Fin 7 → ZMod 7 := ![1, 4, 0, 3, 6, 2, 5]
  let A : Finset (Fin 7 → ZMod 7) := {x₀, x₁, x₂}
  let P : Finset (Fin 7 → ZMod 7) := {y₀, y₁, y₂}
  have hc_deg : ∀ c : ZMod 7,
      (Polynomial.C c : Polynomial (ZMod 7)) ∈ Polynomial.degreeLT (ZMod 7) 2 := by
    intro c
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hC_mul_X_deg : ∀ c : ZMod 7,
      (Polynomial.C c * Polynomial.X : Polynomial (ZMod 7)) ∈ Polynomial.degreeLT (ZMod 7) 2 := by
    intro c
    rw [Polynomial.mem_degreeLT]
    calc
      (Polynomial.C c * Polynomial.X).degree
        ≤ (Polynomial.C c).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
      _ < (2 : ℕ) := by decide
  have hx₀S : x₀ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 0, hc_deg 0, fun i ↦ ?_⟩
    rw [Polynomial.eval_C]
    fin_cases i <;> decide
  have hx₁S : x₁ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 1, hc_deg 1, fun i ↦ ?_⟩
    rw [Polynomial.eval_C]
    fin_cases i <;> decide
  have hx₂S : x₂ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 2, hc_deg 2, fun i ↦ ?_⟩
    rw [Polynomial.eval_C]
    fin_cases i <;> decide
  have hy₀S : y₀ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 5 * Polynomial.X, hC_mul_X_deg 5, fun i ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, α]
    fin_cases i <;> decide
  have hy₁S : y₁ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 5 * Polynomial.X - Polynomial.C 5,
      Submodule.sub_mem _ (hC_mul_X_deg 5) (hc_deg 5), fun i ↦ ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, α]
    fin_cases i <;> decide
  have hy₂S : y₂ ∈ S := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.C 3 * Polynomial.X - Polynomial.C 6,
      Submodule.sub_mem _ (hC_mul_X_deg 3) (hc_deg 6), fun i ↦ ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, α]
    fin_cases i <;> decide
  have hAS : A ⊆ S := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hPS : P ⊆ S := by
    intro z hz
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hAcard : A.card = 2 + 1 := by decide
  have hPcard : P.card = 2 + 1 := by decide
  have hAD : IsPartialDescendant D I A := by
    intro i _
    fin_cases i
    · exact ⟨x₀, by decide, by decide⟩
    · exact ⟨x₀, by decide, by decide⟩
    · exact ⟨x₀, by decide, by decide⟩
    · exact ⟨x₁, by decide, by decide⟩
    · exact ⟨x₁, by decide, by decide⟩
    · exact ⟨x₂, by decide, by decide⟩
    · exact ⟨x₂, by decide, by decide⟩
  have hPD : IsPartialDescendant D I P := by
    intro i _
    fin_cases i
    · exact ⟨y₀, by decide, by decide⟩
    · exact ⟨y₁, by decide, by decide⟩
    · exact ⟨y₂, by decide, by decide⟩
    · exact ⟨y₀, by decide, by decide⟩
    · exact ⟨y₁, by decide, by decide⟩
    · exact ⟨y₂, by decide, by decide⟩
    · exact ⟨y₀, by decide, by decide⟩
  have hdisj : Disjoint A P := by decide
  refine ⟨A, P, hα, hCode, by decide, ⟨hAS, by omega, hAD⟩, hAcard, ⟨hPS, by omega, hPD⟩,
    hPcard, hdisj, fun X hXA ↦ ⟨P, ⟨hPS, by omega, hPD⟩, Finset.disjoint_left.mp hdisj hXA⟩⟩

end Papers.arxiv_1508_02570
