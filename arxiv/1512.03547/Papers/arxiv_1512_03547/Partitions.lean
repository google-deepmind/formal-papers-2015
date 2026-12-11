module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 5.1: Colored `α`-Partitions

Definitions `def:partition`, `def:canonical-partition`, Proposition `prop:equipartition1`, and the
dominant-class observation (`main.tex:2741–2799`) of Babai,
*Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `ColoredPartition`: a coloring `color : Ω → C` together with an equivalence relation `equiv`
  refining the color classes.
- `ColoredPartition.IsEquipartition`, `ColoredPartition.IsAdmissible`,
  `ColoredPartition.IsAlphaPartition`.
- `ColoredPartition.refineToEquipartition`, `prop_equipartition1`: Proposition
  `prop:equipartition1` (canonical refinement of a colored partition to a colored equipartition
  without changing the blocks).
- `obs_alpha_partition_of_equipartition`: Observation after `prop:equipartition1` (for `α ≥ 1/2`,
  an admissible colored equipartition is an `α`-partition if either every color class has size
  `≤ α n` or the unique dominant color class of size `> n / 2` is nontrivially partitioned).
-/

public section

open Finset

namespace Papers.arxiv_1512_03547

/-- **Definition `def:partition`.** A *colored partition* of `Ω` with color set `C` consists of a
coloring `color : Ω → C` together with an equivalence relation `equiv` on `Ω` whose equivalence
classes (blocks) refine the color classes. -/
structure ColoredPartition (Ω C : Type*) where
  /-- The vertex coloring. -/
  color : Ω → C
  /-- The equivalence relation whose classes are the blocks within each color class. -/
  equiv : Setoid Ω
  /-- Equivalent elements have the same color. -/
  color_eq_of_rel : ∀ {x y : Ω}, equiv.r x y → color x = color y

namespace ColoredPartition

section Basic

variable {Ω C : Type*} [Fintype Ω]

/-- The color class of color `c`. -/
def colorClass [DecidableEq C] (P : ColoredPartition Ω C) (c : C) : Finset Ω :=
  univ.filter fun x ↦ P.color x = c

/-- The block containing `x` (the equivalence class of `x` under `P.equiv`). -/
def blockOf (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] (x : Ω) : Finset Ω :=
  univ.filter fun y ↦ P.equiv.r x y

theorem mem_colorClass [DecidableEq C] {P : ColoredPartition Ω C} {c : C} {x : Ω} :
    x ∈ P.colorClass c ↔ P.color x = c := by
  simp [colorClass]

theorem mem_blockOf {P : ColoredPartition Ω C} [DecidableRel P.equiv.r] {x y : Ω} :
    y ∈ P.blockOf x ↔ P.equiv.r x y := by
  simp [blockOf]

theorem blockOf_subset_colorClass [DecidableEq C] (P : ColoredPartition Ω C)
    [DecidableRel P.equiv.r] (x : Ω) :
    P.blockOf x ⊆ P.colorClass (P.color x) := by
  intro y hy
  rw [mem_colorClass]
  exact (P.color_eq_of_rel (mem_blockOf.mp hy)).symm

theorem blockOf_disjoint_of_not_rel (P : ColoredPartition Ω C) [DecidableRel P.equiv.r]
    {x y : Ω} (hxy : ¬P.equiv.r x y) : Disjoint (P.blockOf x) (P.blockOf y) := by
  rw [disjoint_left]
  intro z hzx hzy
  exact hxy (P.equiv.trans (mem_blockOf.mp hzx) (P.equiv.symm (mem_blockOf.mp hzy)))

/-- A colored partition is a *colored equipartition* if all blocks within the same color class have
equal size. -/
def IsEquipartition (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] : Prop :=
  ∀ x y : Ω, P.color x = P.color y → #(P.blockOf x) = #(P.blockOf y)

/-- A colored partition is *admissible* if every color class of size `≥ 2` has all blocks of size
`≥ 2`. -/
def IsAdmissible [DecidableEq C] (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] : Prop :=
  ∀ x : Ω, 2 ≤ #(P.colorClass (P.color x)) → 2 ≤ #(P.blockOf x)

/-- A colored partition is a *colored `α`-partition* if it is admissible and every block has size
at most `α * |Ω|`. -/
def IsAlphaPartition [DecidableEq C] (P : ColoredPartition Ω C) [DecidableRel P.equiv.r]
    (α : ℝ) : Prop :=
  P.IsAdmissible ∧ ∀ x : Ω, (#(P.blockOf x) : ℝ) ≤ α * (Fintype.card Ω : ℝ)

theorem isEquipartition_iff (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] :
    P.IsEquipartition ↔ ∀ x y : Ω, P.color x = P.color y → #(P.blockOf x) = #(P.blockOf y) :=
  Iff.rfl

theorem isAdmissible_iff [DecidableEq C] (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] :
    P.IsAdmissible ↔ ∀ x : Ω, 2 ≤ #(P.colorClass (P.color x)) → 2 ≤ #(P.blockOf x) :=
  Iff.rfl

theorem isAlphaPartition_iff [DecidableEq C] (P : ColoredPartition Ω C) [DecidableRel P.equiv.r]
    (α : ℝ) :
    P.IsAlphaPartition α ↔
      P.IsAdmissible ∧ ∀ x : Ω, (#(P.blockOf x) : ℝ) ≤ α * (Fintype.card Ω : ℝ) :=
  Iff.rfl

omit [Fintype Ω] in
/-- A colored partition `P` of `Ω` is *invariant under* a permutation group `G ≤ Perm Ω` if every
`g ∈ G` preserves vertex colors and block equivalence. In Babai's terminology, a canonical colored
partition of a structure `X` (relative to an individualized set `S`) is in particular invariant
under `Aut(X)_(S)`. -/
def IsInvariantUnder (P : ColoredPartition Ω C) (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ g ∈ G, (∀ x : Ω, P.color (g x) = P.color x) ∧
    (∀ x y : Ω, P.equiv.r x y ↔ P.equiv.r (g x) (g y))

omit [Fintype Ω] in
theorem isInvariantUnder_iff (P : ColoredPartition Ω C) (G : Subgroup (Equiv.Perm Ω)) :
    P.IsInvariantUnder G ↔
      ∀ g ∈ G, (∀ x : Ω, P.color (g x) = P.color x) ∧
        (∀ x y : Ω, P.equiv.r x y ↔ P.equiv.r (g x) (g y)) :=
  Iff.rfl

omit [Fintype Ω] in
theorem IsInvariantUnder.mono {P : ColoredPartition Ω C} {H G : Subgroup (Equiv.Perm Ω)}
    (hHG : H ≤ G) (hP : P.IsInvariantUnder G) : P.IsInvariantUnder H :=
  fun g hg ↦ hP g (hHG hg)

/-- Canonical refinement of a colored partition `P` to a colored equipartition by encoding the size
of each element's block into its color (Proposition `prop:equipartition1`). -/
@[expose] def refineToEquipartition (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] :
    ColoredPartition Ω (C × ℕ) where
  color x := (P.color x, #(P.blockOf x))
  equiv := P.equiv
  color_eq_of_rel {x y} hxy := by
    refine Prod.ext (P.color_eq_of_rel hxy) ?_
    dsimp only
    congr 1
    ext z
    simp only [mem_blockOf]
    exact ⟨fun hxz ↦ P.equiv.trans (P.equiv.symm hxy) hxz, fun hyz ↦ P.equiv.trans hxy hyz⟩

instance (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] :
    DecidableRel P.refineToEquipartition.equiv.r :=
  inferInstanceAs (DecidableRel P.equiv.r)

theorem refineToEquipartition_blockOf (P : ColoredPartition Ω C) [DecidableRel P.equiv.r]
    (x : Ω) : (P.refineToEquipartition).blockOf x = P.blockOf x := by
  ext y
  rw [mem_blockOf, mem_blockOf]
  rfl

/-- **Proposition `prop:equipartition1`.** Refining a colored partition by encoding each block's
size into the color produces a colored equipartition with the same blocks; it preserves
admissibility and is canonical with respect to bijections preserving the colored partition. -/
theorem prop_equipartition1 [DecidableEq C] (P : ColoredPartition Ω C) [DecidableRel P.equiv.r] :
    (P.refineToEquipartition).IsEquipartition ∧
      (∀ x, (P.refineToEquipartition).blockOf x = P.blockOf x) ∧
      (P.IsAdmissible → (P.refineToEquipartition).IsAdmissible) := by
  refine ⟨fun x y hxy ↦ ?_, refineToEquipartition_blockOf P, fun hadm x hx ↦ ?_⟩
  · exact congrArg Prod.snd hxy
  · have hsub : (P.refineToEquipartition).colorClass ((P.refineToEquipartition).color x) ⊆
        P.colorClass (P.color x) := by
      intro y hy
      rw [mem_colorClass] at hy ⊢
      exact congrArg Prod.fst hy
    exact hadm x (hx.trans (card_le_card hsub))

/-- Canonicity of `refineToEquipartition`: any bijection `e : Ω ≃ Ω'` preserving colors (up to a
color map `f`) and the block equivalence relation also preserves `refineToEquipartition`. -/
theorem refineToEquipartition_canonical {Ω' C' : Type*} [Fintype Ω']
    (P : ColoredPartition Ω C) [DecidableRel P.equiv.r]
    (P' : ColoredPartition Ω' C') [DecidableRel P'.equiv.r]
    (e : Ω ≃ Ω') (f : C → C')
    (hcol : ∀ x, P'.color (e x) = f (P.color x))
    (hrel : ∀ x y, P'.equiv.r (e x) (e y) ↔ P.equiv.r x y) (x : Ω) :
    (P'.refineToEquipartition).color (e x) =
      (f ((P.refineToEquipartition).color x).fst, ((P.refineToEquipartition).color x).snd) := by
  refine Prod.ext (hcol x) ?_
  change #(P'.blockOf (e x)) = #(P.blockOf x)
  refine card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [mem_blockOf] at hy ⊢
    have h := (hrel x (e.symm y)).mp
    rw [Equiv.apply_symm_apply] at h
    exact h hy
  · intro y₁ _ y₂ _ heq
    exact e.symm.injective heq
  · intro z hz
    refine ⟨e z, ?_, e.symm_apply_apply z⟩
    rw [mem_blockOf] at hz ⊢
    exact (hrel x z).mpr hz

/-- **Observation after `prop:equipartition1`.** Let `α ≥ 1/2`. An admissible colored equipartition
is a colored `α`-partition if either every color class has size `≤ α n`, or every dominant color
class (of size `> n / 2`) is nontrivially partitioned into at least two blocks. -/
theorem obs_alpha_partition_of_equipartition [DecidableEq C] (P : ColoredPartition Ω C)
    [DecidableRel P.equiv.r] {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α) (hadm : P.IsAdmissible)
    (hequi : P.IsEquipartition)
    (hdom : (∀ x, (#(P.colorClass (P.color x)) : ℝ) ≤ α * (Fintype.card Ω : ℝ)) ∨
      (∀ x, Fintype.card Ω < 2 * #(P.colorClass (P.color x)) →
        ∃ y ∈ P.colorClass (P.color x), ¬P.equiv.r x y)) :
    P.IsAlphaPartition α := by
  classical
  refine ⟨hadm, fun x ↦ ?_⟩
  rcases hdom with hsmall | hnontriv
  · have hle : (#(P.blockOf x) : ℝ) ≤ (#(P.colorClass (P.color x)) : ℝ) :=
      Nat.cast_le.mpr (card_le_card (P.blockOf_subset_colorClass x))
    exact hle.trans (hsmall x)
  · by_cases hbig : Fintype.card Ω < 2 * #(P.colorClass (P.color x))
    · obtain ⟨y, hyC, hxy⟩ := hnontriv x hbig
      have hcol : P.color y = P.color x := mem_colorClass.mp hyC
      have hcard_eq : #(P.blockOf x) = #(P.blockOf y) := hequi x y hcol.symm
      have hdisj : Disjoint (P.blockOf x) (P.blockOf y) := P.blockOf_disjoint_of_not_rel hxy
      have hunion_le : #(P.blockOf x ∪ P.blockOf y) ≤ Fintype.card Ω := card_le_univ _
      rw [card_union_of_disjoint hdisj, ← hcard_eq] at hunion_le
      have hle2 : 2 * (#(P.blockOf x) : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast (show 2 * #(P.blockOf x) ≤ Fintype.card Ω by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
    · have hle1 : #(P.blockOf x) ≤ #(P.colorClass (P.color x)) :=
        card_le_card (P.blockOf_subset_colorClass x)
      have hle2 : 2 * (#(P.blockOf x) : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast (show 2 * #(P.blockOf x) ≤ Fintype.card Ω by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]

end Basic

end ColoredPartition

end Papers.arxiv_1512_03547
