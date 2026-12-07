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

public import Papers.arxiv_1505_04602.BinaryMatroid
public import Papers.arxiv_1505_04602.GraphCharacterizations

/-!
# Strong Isomorphism of Simple Segment Binary Matroids and Graph Isomorphism

Formalization of Section 3 of Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen, *An introduction to
coding sequences of graphs* (`arXiv:1505.04602v4`), in Lean 4 under standard Lean axioms.
Ordinary binary matroid isomorphism between $M[\beta(G, n)]$ and $M[\beta(H, n)]$ does not imply
$G \cong H$ (as witnessed by $K_{1, 3}$ and $P_4$ on $4$ vertices); requiring a
$\mathbb{Z}_2$-linear automorphism of $\mathbb{Z}_2^{n - 1}$ to preserve $C(n - 1)$ while
mapping $\beta(G, n)$ onto $\beta(H, n)$ defines *strong isomorphism* ($\cong_s$), which
characterizes graph isomorphism completely.

## Main declarations

* `Papers.arxiv_1505_04602.IsStrongIsoOperator`, `Papers.arxiv_1505_04602.IsStronglyIsoSet`,
  `Papers.arxiv_1505_04602.IsStronglyIsoMatrix`,
  `Papers.arxiv_1505_04602.IsStrongIsoOperator.setBinaryMatroidIso`,
  `Papers.arxiv_1505_04602.IsStrongIsoOperator.consecutiveOnesMatroidAut`.
* `Papers.arxiv_1505_04602.correspondsToDiff_add_of_common_left`,
  `Papers.arxiv_1505_04602.correspondsToDiff_add_of_edgeDiff`,
  `Papers.arxiv_1505_04602.IsPathGraph`, `Papers.arxiv_1505_04602.isPathGraph_tildeGraph_iff`,
  `Papers.arxiv_1505_04602.exists_isPath_codingFinset_iff`,
  `Papers.arxiv_1505_04602.add_mem_consecutiveOnesSet_iff_card_inter_eq_one`,
  `Papers.arxiv_1505_04602.correspondsToDiff_add_of_card_inter_eq_one`,
  `Papers.arxiv_1505_04602.sum_eq_zero_or_inter_eq_of_pairwise_add_mem_consecutiveOnesSet`,
  `Papers.arxiv_1505_04602.IsStrongIsoOperator.add_mem_consecutiveOnesSet_iff`.
* `Papers.arxiv_1505_04602.permLinearEquiv`,
  `Papers.arxiv_1505_04602.exists_perm_of_image_consecutiveOnesSet_eq`,
  `Papers.arxiv_1505_04602.nonempty_iso_iff_isStronglyIsoSet`,
  `Papers.arxiv_1505_04602.nonempty_iso_iff_forall_codingSequence_isStronglyIsoSet`,
  `Papers.arxiv_1505_04602.nonempty_iso_iff_isStronglyIsoMatrix`,
  `Papers.arxiv_1505_04602.starFourGraph`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_codingSet_starFourGraph_isIso_pathGraph`,
  `Papers.arxiv_1505_04602.not_nonempty_starFourGraph_iso_pathGraph_four`,
  `Papers.arxiv_1505_04602.not_isStronglyIsoSet_codingSet_starFourGraph_pathGraph_four`.

## Source correspondence

* Section 3, motivational remark (`code_sg_lncs.tex`, line 426): `starFourGraph`,
  `isTree_starFourGraph`, `setBinaryMatroid_codingSet_starFourGraph_isIso_pathGraph`,
  `not_nonempty_starFourGraph_iso_pathGraph_four`,
  `not_isStronglyIsoSet_codingSet_starFourGraph_pathGraph_four`.
* Section 3, Definition 5 (`code_sg_lncs.tex`, lines 428–444): `IsStrongIsoOperator`,
  `isStrongIsoOperator_iff_bijOn`, `IsStronglyIsoSet`, `IsStronglyIsoMatrix`,
  `isStronglyIsoMatrix_iff_isStronglyIsoSet`, `IsStrongIsoOperator.setBinaryMatroidIso`,
  `IsStrongIsoOperator.consecutiveOnesMatroidAut`, `IsStronglyIsoSet.isIso`,
  `IsStronglyIsoMatrix.isIso`.
* Section 3, Lemma 3 (`code_sg_lncs.tex`, lines 449–455): `correspondsToDiff_add_of_common_left`,
  `correspondsToDiff_add_of_edgeDiff`, `correspondsToDiff_add_edgeCodeVec_of_adj`.
* Section 3, Lemma 4 (`code_sg_lncs.tex`, lines 457–466) & Corollary 9
  (`code_sg_lncs.tex`, lines 468–477):
  `IsPathGraph`, `isPathGraph_tildeGraph_iff_of_subset_consecutiveOnesSet`,
  `isPathGraph_tildeGraph_iff`, `exists_isPath_codingFinset_iff`,
  `add_mem_consecutiveOnesSet_iff_card_inter_eq_one`, `correspondsToDiff_add_of_card_inter_eq_one`.
* Section 3, Lemma 5 (`code_sg_lncs.tex`, lines 479–485), Lemma 6 (`code_sg_lncs.tex`,
  lines 487–493), & Theorem 4 (`code_sg_lncs.tex`, lines 498–519):
  `sum_eq_zero_or_inter_eq_of_pairwise_add_mem_consecutiveOnesSet`,
  `IsStrongIsoOperator.add_mem_consecutiveOnesSet_iff`, `permLinearEquiv`,
  `exists_perm_of_image_consecutiveOnesSet_eq`, `nonempty_iso_iff_isStronglyIsoSet`,
  `nonempty_iso_iff_forall_codingSequence_isStronglyIsoSet`, `nonempty_iso_iff_isStronglyIsoMatrix`.
-/

public section

namespace Papers.arxiv_1505_04602
open scoped Papers.arxiv_1505_04602
open SimpleGraph (Walk)
/-! ### 1. Strong Isomorphism Operators, Set Strong Isomorphism, and Matrix Strong Isomorphism -/

section StrongIsomorphismDefs

/-- Predicate stating that a $\mathbb{Z}_2$-linear automorphism $T$ of $\mathbb{Z}_2^{n - 1}$
stabilizes $C(n - 1)$ and maps $S_1$ onto $S_2$. -/
def IsStrongIsoOperator (n : ℕ) (S₁ S₂ : Set (Fin (n - 1) → ZMod 2))
    (T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)) : Prop :=
  T '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1) ∧ T '' S₁ = S₂

/-- Definitional unfolding of `IsStrongIsoOperator`. -/
theorem isStrongIsoOperator_def (n : ℕ) (S₁ S₂ : Set (Fin (n - 1) → ZMod 2))
    (T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)) :
    IsStrongIsoOperator n S₁ S₂ T ↔
      T '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1) ∧ T '' S₁ = S₂ := Iff.rfl

/-- Simplification lemma unfolding `IsStrongIsoOperator`. -/
@[grind =]
theorem isStrongIsoOperator_iff {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)} :
    IsStrongIsoOperator n S₁ S₂ T ↔
      T '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1) ∧ T '' S₁ = S₂ := Iff.rfl

/-- Characterization of `IsStrongIsoOperator` via `Set.BijOn` on $C(n - 1)$ and on $S_1, S_2$. -/
theorem isStrongIsoOperator_iff_bijOn {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)} :
    IsStrongIsoOperator n S₁ S₂ T ↔ Set.BijOn T (consecutiveOnesSet (n - 1))
      (consecutiveOnesSet (n - 1)) ∧ Set.BijOn T S₁ S₂ := by
  have key : ∀ A B : Set (Fin (n - 1) → ZMod 2), T '' A = B ↔ Set.BijOn T A B := fun A B ↦
    ⟨fun h ↦ ⟨fun x hx ↦ h ▸ ⟨x, hx, rfl⟩, T.injective.injOn, fun y hy ↦ h ▸ hy⟩,
      fun h ↦ h.image_eq⟩
  rw [isStrongIsoOperator_iff, key, key]

/-- Identity strong isomorphism operator. -/
theorem IsStrongIsoOperator.refl (n : ℕ) (S : Set (Fin (n - 1) → ZMod 2)) :
    IsStrongIsoOperator n S S (LinearEquiv.refl (ZMod 2) (Fin (n - 1) → ZMod 2)) :=
  ⟨by ext; simp, by ext; simp⟩

/-- Inverse of a strong isomorphism operator. -/
theorem IsStrongIsoOperator.symm {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) : IsStrongIsoOperator n S₂ S₁ T.symm := by
  rcases hT with ⟨hC, hS⟩; refine ⟨?_, by rw [← hS, ← Set.image_comp]; ext; simp⟩
  conv_lhs => rw [← hC]
  rw [← Set.image_comp]; ext; simp

/-- Composition of strong isomorphism operators. -/
theorem IsStrongIsoOperator.trans {n : ℕ} {S₁ S₂ S₃ : Set (Fin (n - 1) → ZMod 2)}
    {T₁ T₂ : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (h₁ : IsStrongIsoOperator n S₁ S₂ T₁) (h₂ : IsStrongIsoOperator n S₂ S₃ T₂) :
    IsStrongIsoOperator n S₁ S₃ (T₁.trans T₂) := by
  rcases h₁ with ⟨hC₁, hS₁⟩; rcases h₂ with ⟨hC₂, hS₂⟩
  exact ⟨by change (T₂ ∘ T₁) '' _ = _; rw [Set.image_comp, hC₁, hC₂],
    by change (T₂ ∘ T₁) '' _ = _; rw [Set.image_comp, hS₁, hS₂]⟩

/-- Set-level strong isomorphism $S_1 \cong_s S_2$ for subsets $S_1, S_2 \subseteq C(n - 1)$. -/
def IsStronglyIsoSet (n : ℕ) (S₁ S₂ : Set (Fin (n - 1) → ZMod 2)) : Prop :=
  S₁ ⊆ consecutiveOnesSet (n - 1) ∧ S₂ ⊆ consecutiveOnesSet (n - 1) ∧
    ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2), IsStrongIsoOperator n S₁ S₂ T

/-- Definitional unfolding of `IsStronglyIsoSet`. -/
theorem isStronglyIsoSet_def (n : ℕ) (S₁ S₂ : Set (Fin (n - 1) → ZMod 2)) :
    IsStronglyIsoSet n S₁ S₂ ↔ S₁ ⊆ consecutiveOnesSet (n - 1) ∧ S₂ ⊆ consecutiveOnesSet (n - 1) ∧
      ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
        IsStrongIsoOperator n S₁ S₂ T := Iff.rfl

/-- Simplification lemma unfolding `IsStronglyIsoSet`. -/
@[grind =]
theorem isStronglyIsoSet_iff {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)} :
    IsStronglyIsoSet n S₁ S₂ ↔ S₁ ⊆ consecutiveOnesSet (n - 1) ∧ S₂ ⊆ consecutiveOnesSet (n - 1) ∧
      ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
        IsStrongIsoOperator n S₁ S₂ T := Iff.rfl

/-- Reflexivity of `IsStronglyIsoSet` on subsets of $C(n - 1)$. -/
theorem IsStronglyIsoSet.refl {n : ℕ} {S : Set (Fin (n - 1) → ZMod 2)}
    (hS : S ⊆ consecutiveOnesSet (n - 1)) : IsStronglyIsoSet n S S :=
  ⟨hS, hS, LinearEquiv.refl (ZMod 2) _, IsStrongIsoOperator.refl n S⟩

/-- Symmetry of `IsStronglyIsoSet`. -/
theorem IsStronglyIsoSet.symm {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    (h : IsStronglyIsoSet n S₁ S₂) : IsStronglyIsoSet n S₂ S₁ :=
  let ⟨hS₁, hS₂, T, hT⟩ := h; ⟨hS₂, hS₁, T.symm, hT.symm⟩

/-- Transitivity of `IsStronglyIsoSet`. -/
theorem IsStronglyIsoSet.trans {n : ℕ} {S₁ S₂ S₃ : Set (Fin (n - 1) → ZMod 2)}
    (h₁₂ : IsStronglyIsoSet n S₁ S₂) (h₂₃ : IsStronglyIsoSet n S₂ S₃) :
    IsStronglyIsoSet n S₁ S₃ :=
  let ⟨hS₁, _, T₁, hT₁⟩ := h₁₂; let ⟨_, hS₃, T₂, hT₂⟩ := h₂₃
  ⟨hS₁, hS₃, T₁.trans T₂, hT₁.trans hT₂⟩

/-- Matrix-level strong isomorphism $M[A_1] \cong_s M[A_2]$ for $(n - 1) \times m$ matrices over
$\mathbb{Z}_2$ with $n \ge 2$, simple column matroids, and consecutive-$1$'s columns. -/
def IsStronglyIsoMatrix {n m : ℕ} (A₁ A₂ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)) : Prop :=
  2 ≤ n ∧ (columnMatroid A₁).Simple ∧ (∀ j, HasConsecutiveOnes (A₁.transpose j)) ∧
    (columnMatroid A₂).Simple ∧ (∀ j, HasConsecutiveOnes (A₂.transpose j)) ∧
    ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
      IsStrongIsoOperator n (Set.range A₁.transpose) (Set.range A₂.transpose) T

/-- Definitional unfolding of `IsStronglyIsoMatrix`. -/
theorem isStronglyIsoMatrix_def {n m : ℕ} (A₁ A₂ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)) :
    IsStronglyIsoMatrix A₁ A₂ ↔ 2 ≤ n ∧ (columnMatroid A₁).Simple ∧
      (∀ j, HasConsecutiveOnes (A₁.transpose j)) ∧ (columnMatroid A₂).Simple ∧
      (∀ j, HasConsecutiveOnes (A₂.transpose j)) ∧
      ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
        IsStrongIsoOperator n (Set.range A₁.transpose) (Set.range A₂.transpose) T := Iff.rfl

/-- Simplification lemma unfolding `IsStronglyIsoMatrix`. -/
@[grind =]
theorem isStronglyIsoMatrix_iff {n m : ℕ} {A₁ A₂ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)} :
    IsStronglyIsoMatrix A₁ A₂ ↔ 2 ≤ n ∧ (columnMatroid A₁).Simple ∧
      (∀ j, HasConsecutiveOnes (A₁.transpose j)) ∧ (columnMatroid A₂).Simple ∧
      (∀ j, HasConsecutiveOnes (A₂.transpose j)) ∧
      ∃ T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
        IsStrongIsoOperator n (Set.range A₁.transpose) (Set.range A₂.transpose) T := Iff.rfl

/-- Equivalence between `IsStronglyIsoMatrix` and `IsStronglyIsoSet` on column ranges. -/
theorem isStronglyIsoMatrix_iff_isStronglyIsoSet {n m : ℕ}
    {A₁ A₂ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)} :
    IsStronglyIsoMatrix A₁ A₂ ↔ 2 ≤ n ∧ (columnMatroid A₁).Simple ∧ (columnMatroid A₂).Simple ∧
      IsStronglyIsoSet n (Set.range A₁.transpose) (Set.range A₂.transpose) := by
  have hcol : ∀ A : Matrix (Fin (n - 1)) (Fin m) (ZMod 2),
      (∀ j, HasConsecutiveOnes (A.transpose j)) ↔
        Set.range A.transpose ⊆ consecutiveOnesSet (n - 1) := fun A ↦
    ⟨fun h _ ⟨j, hj⟩ ↦ hj ▸ mem_consecutiveOnesSet.mpr (h j),
      fun h j ↦ mem_consecutiveOnesSet.mp (h (Set.mem_range_self j))⟩
  rw [isStronglyIsoMatrix_iff, isStronglyIsoSet_iff, hcol A₁, hcol A₂]; tauto

/-- Bundled matroid isomorphism `setBinaryMatroid A → setBinaryMatroid B` induced by any
$\mathbb{Z}_2$-linear automorphism $T$ of $\mathbb{Z}_2^d$ mapping $A$ onto $B$. -/
noncomputable def setBinaryMatroidIsoOfImageEq {d : ℕ} {A B : Set (Fin d → ZMod 2)}
    (T : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (hAB : T '' A = B) :
    (setBinaryMatroid A).Iso (setBinaryMatroid B) :=
  let f : (setBinaryMatroid A).E ≃ (setBinaryMatroid B).E :=
    { toFun := fun v ↦ ⟨T v.1, Eq.mpr (congrArg (T v.1 ∈ ·) (setBinaryMatroid_ground B)) <|
        hAB ▸ ⟨v.1, Eq.mp (congrArg (v.1 ∈ ·) (setBinaryMatroid_ground A)) v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨T.symm w.1,
        Eq.mpr (congrArg (T.symm w.1 ∈ ·) (setBinaryMatroid_ground A)) <| by
          have hwB : w.1 ∈ T '' A :=
            hAB.symm ▸ Eq.mp (congrArg (w.1 ∈ ·) (setBinaryMatroid_ground B)) w.2
          rcases hwB with ⟨u, huA, huw⟩; rwa [← huw, T.symm_apply_apply]⟩
      left_inv := fun v ↦ Subtype.ext (T.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (T.apply_symm_apply w.1) }
  Matroid.Iso.ofForallIndep f fun I ↦ by
    have hsub₁ : ((↑) '' I : Set (Fin d → ZMod 2)) ⊆ A := by
      rintro _ ⟨x, _, rfl⟩; exact Eq.mp (congrArg (x.1 ∈ ·) (setBinaryMatroid_ground A)) x.2
    have hsub₂ : ((↑) '' (f '' I) : Set (Fin d → ZMod 2)) ⊆ B := by
      rintro _ ⟨y, _, rfl⟩; exact Eq.mp (congrArg (y.1 ∈ ·) (setBinaryMatroid_ground B)) y.2
    rw [setBinaryMatroid_indep_iff, setBinaryMatroid_indep_iff,
      and_iff_right hsub₁, and_iff_right hsub₂]
    let g₁ := Equiv.Set.image Subtype.val I Subtype.val_injective
    let g₂ := Equiv.Set.image f I f.injective
    let g₃ := Equiv.Set.image Subtype.val (f '' I) Subtype.val_injective
    let g := g₁.symm.trans (g₂.trans g₃)
    have hcomp : (fun y : ((↑) '' (f '' I) : Set (Fin d → ZMod 2)) ↦ y.1) ∘ g =
        T.toLinearMap ∘ (fun x : ((↑) '' I : Set (Fin d → ZMod 2)) ↦ x.1) := by
      ext x i; obtain ⟨u, huI, hux⟩ := x.2; have hg₁ : g₁ ⟨u, huI⟩ = x := Subtype.ext hux
      have hgx : (g x).1 = T u.1 := by
        rw [← hg₁]; change (g₃ (g₂ (g₁.symm (g₁ _)))).1 = T u.1; rw [g₁.symm_apply_apply]; rfl
      change (g x).1 i = T x.1 i; rw [hgx, hux]
    rw [← linearIndependent_equiv g, hcomp,
      LinearMap.linearIndependent_iff T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective)]

/-- Bundled matroid isomorphism `setBinaryMatroid S₁ → setBinaryMatroid S₂` from $T$. -/
noncomputable def IsStrongIsoOperator.setBinaryMatroidIso {n : ℕ}
    {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) : (setBinaryMatroid S₁).Iso (setBinaryMatroid S₂) :=
  setBinaryMatroidIsoOfImageEq T hT.2

/-- Underlying action of `IsStrongIsoOperator.setBinaryMatroidIso` on ground elements. -/
@[grind =]
theorem IsStrongIsoOperator.setBinaryMatroidIso_apply {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) (v : (setBinaryMatroid S₁).E) :
    ((hT.setBinaryMatroidIso).toEquiv v : Fin (n - 1) → ZMod 2) = T v.1 := by rfl

/-- Bundled matroid automorphism of $M[C(n - 1)]$ restricted from a strong isomorphism operator. -/
noncomputable def IsStrongIsoOperator.consecutiveOnesMatroidAut {n : ℕ}
    {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) :
    (setBinaryMatroid (consecutiveOnesSet (n - 1))).Iso
      (setBinaryMatroid (consecutiveOnesSet (n - 1))) :=
  setBinaryMatroidIsoOfImageEq T hT.1

/-- Underlying action of `IsStrongIsoOperator.consecutiveOnesMatroidAut` on ground elements. -/
@[grind =]
theorem IsStrongIsoOperator.consecutiveOnesMatroidAut_apply {n : ℕ}
    {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T)
    (v : (setBinaryMatroid (consecutiveOnesSet (n - 1))).E) :
    ((hT.consecutiveOnesMatroidAut).toEquiv v : Fin (n - 1) → ZMod 2) = T v.1 := by rfl

/-- Strong isomorphism of sets implies ordinary binary matroid isomorphism (`Matroid.IsIso`). -/
theorem IsStronglyIsoSet.isIso {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    (h : IsStronglyIsoSet n S₁ S₂) : (setBinaryMatroid S₁).IsIso (setBinaryMatroid S₂) :=
  let ⟨_, _, _, hT⟩ := h; ⟨hT.setBinaryMatroidIso⟩

/-- Strong isomorphism of matrices implies ordinary column matroid isomorphism (`Matroid.IsIso`). -/
theorem IsStronglyIsoMatrix.isIso {n m : ℕ} {A₁ A₂ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)}
    (h : IsStronglyIsoMatrix A₁ A₂) : (columnMatroid A₁).IsIso (columnMatroid A₂) := by
  obtain ⟨_, hA₁, hA₂, hset⟩ := isStronglyIsoMatrix_iff_isStronglyIsoSet.mp h
  exact ((columnMatroid_isIso_setBinaryMatroid hA₁).trans hset.isIso).trans
    (columnMatroid_isIso_setBinaryMatroid hA₂).symm

end StrongIsomorphismDefs

/-! ### 2. Endpoint Addition, Path Characterization, and Sum-Intersection Lemmas -/

section PathAndDifferenceLemmas

private lemma zmod2_add_self_vec {d : ℕ} (v : Fin d → ZMod 2) : v + v = 0 := by
  ext t; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (v t)

private lemma zmod2_eq_of_add_eq_zero_vec {d : ℕ} {u v : Fin d → ZMod 2} (h : u + v = 0) :
    u = v := by
  calc u = u + (v + v) := by rw [zmod2_add_self_vec, add_zero]
    _ = (u + v) + v := (add_assoc u v v).symm
    _ = v := by rw [h, zero_add]

private lemma pairCodeVec_add_cancel_middle {n : ℕ} (a b c : Fin n) :
    pairCodeVec n a b + pairCodeVec n b c = pairCodeVec n a c := by
  apply toIncidenceVec_injective n; rw [map_add]
  rcases eq_or_ne a b with rfl | hab
  · rw [pairCodeVec_self_eq_zero, map_zero, zero_add]
  rcases eq_or_ne b c with rfl | hbc
  · rw [pairCodeVec_self_eq_zero, map_zero, add_zero]
  rcases eq_or_ne a c with rfl | hac
  · rw [pairCodeVec_self_eq_zero, map_zero, pairCodeVec_comm n b a]
    ext k; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
  ext k
  simp only [Pi.add_apply, toIncidenceVec_pairCodeVec hab, toIncidenceVec_pairCodeVec hbc,
    toIncidenceVec_pairCodeVec hac]
  by_cases ha : k = a
  · subst ha; simp [hab, hac]
  by_cases hb : k = b
  · subst hb; simp only [or_true, true_or, hab.symm, hbc, or_self, ↓reduceIte]; decide
  by_cases hc : k = c
  · subst hc; simp [hac.symm, hbc.symm]
  simp [ha, hb, hc]

private lemma pairCodeVec_eq_pairCodeVec_iff' {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    pairCodeVec n a b = pairCodeVec n c d ↔ s(a, b) = s(c, d) :=
  ⟨fun h ↦ edgeCodeVec_injOn_offDiag (Equiv.refl (Fin n))
      (Sym2.mk_isDiag_iff.not.mpr hab) (Sym2.mk_isDiag_iff.not.mpr hcd) h,
    fun h ↦ by rw [pairCodeVec_def, pairCodeVec_def, h]⟩

/-- If two distinct vectors $p_1 \ne p_2$ satisfy $p_1 \sim_n |10^x - 10^y|$ and
$p_2 \sim_n |10^x - 10^z|$, then $p_1 + p_2 \sim_n |10^y - 10^z|$. -/
theorem correspondsToDiff_add_of_common_left {n : ℕ} {p₁ p₂ : Fin (n - 1) → ZMod 2} {x y z : ℕ}
    (hne : p₁ ≠ p₂) (hp₁ : CorrespondsToDiff n p₁ x y) (hp₂ : CorrespondsToDiff n p₂ x z) :
    CorrespondsToDiff n (p₁ + p₂) y z := by
  rcases correspondsToDiff_iff.mp hp₁ with ⟨hx, hy, _, rfl⟩
  rcases correspondsToDiff_iff.mp hp₂ with ⟨_, hz, _, hp₂_eq⟩
  exact correspondsToDiff_iff.mpr ⟨hy, hz, fun h ↦ hne (by subst h; exact hp₂_eq.symm),
    by rw [hp₂_eq, pairCodeVec_comm n ⟨x, hx⟩ ⟨y, hy⟩, pairCodeVec_add_cancel_middle]⟩

/-- Right-endpoint variant of `correspondsToDiff_add_of_common_left`. -/
theorem correspondsToDiff_add_of_common_right {n : ℕ} {p₁ p₂ : Fin (n - 1) → ZMod 2} {x y z : ℕ}
    (hne : p₁ ≠ p₂) (hp₁ : CorrespondsToDiff n p₁ y x) (hp₂ : CorrespondsToDiff n p₂ z x) :
    CorrespondsToDiff n (p₁ + p₂) y z :=
  correspondsToDiff_add_of_common_left hne (correspondsToDiff_symm hp₁) (correspondsToDiff_symm hp₂)

/-- Graph coding-sequence specialization of `correspondsToDiff_add_of_common_left` for distinct
elements $p_1 \ne p_2$ in $\beta(G, n)$ with edge differences $|10^x - 10^y|$ and
$|10^x - 10^z|$. -/
theorem correspondsToDiff_add_of_edgeDiff {V : Type*} {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n)
    {p₁ p₂ : Fin (n - 1) → ZMod 2} {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
    (hne : p₁ ≠ p₂)
    (hp₁ : ∃ e ∈ G.edgeSet,
      edgeDiff σ e = Int.natAbs ((10 : ℤ) ^ x - (10 : ℤ) ^ y) ∧ edgeCodeVec σ e = p₁)
    (hp₂ : ∃ e ∈ G.edgeSet,
      edgeDiff σ e = Int.natAbs ((10 : ℤ) ^ x - (10 : ℤ) ^ z) ∧ edgeCodeVec σ e = p₂) :
    CorrespondsToDiff n (p₁ + p₂) y z := by
  have hxy : x ≠ y := fun h ↦ by
    rcases hp₁ with ⟨e, he, hdiff, _⟩
    have := (edgeDiff_pos_iff σ).mpr (G.not_isDiag_of_mem_edgeSet he); subst h; simp at hdiff; omega
  have hxz : x ≠ z := fun h ↦ by
    rcases hp₂ with ⟨e, he, hdiff, _⟩
    have := (edgeDiff_pos_iff σ).mpr (G.not_isDiag_of_mem_edgeSet he); subst h; simp at hdiff; omega
  exact correspondsToDiff_add_of_common_left hne
    (((exists_edge_edgeDiff_and_edgeCodeVec_iff G σ hx hy hxy).mp hp₁).2)
    (((exists_edge_edgeDiff_and_edgeCodeVec_iff G σ hx hz hxz).mp hp₂).2)

/-- Adjacent-edge form of `correspondsToDiff_add_of_common_left`. -/
theorem correspondsToDiff_add_edgeCodeVec_of_adj {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (σ : V ≃ Fin n) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    CorrespondsToDiff n (edgeCodeVec σ s(u, v) + edgeCodeVec σ s(u, w)) (σ v) (σ w) :=
  correspondsToDiff_add_of_common_left
    (fun heq ↦ by
      rcases Sym2.eq_iff.mp (edgeCodeVec_injOn_edgeSet G σ huv huw heq) with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hvw h1
      · exact G.ne_of_adj huw h1)
    (correspondsToDiff_iff.mpr ⟨(σ u).isLt, (σ v).isLt,
      fun h ↦ G.ne_of_adj huv (σ.injective (Fin.ext h)), edgeCodeVec_mk_eq_pairCodeVec σ u v⟩)
    (correspondsToDiff_iff.mpr ⟨(σ u).isLt, (σ w).isLt,
      fun h ↦ G.ne_of_adj huw (σ.injective (Fin.ext h)), edgeCodeVec_mk_eq_pairCodeVec σ u w⟩)

/-- A simple graph `H` on `W` is a $k$-edge path graph ($k \ge 1$) if `W` is finite of cardinality
$k + 1$ and `H` is isomorphic to `SimpleGraph.pathGraph (k + 1)`. -/
def IsPathGraph {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k + 1 ∧ Nonempty (H ≃g SimpleGraph.pathGraph (k + 1))

/-- Definitional unfolding of `IsPathGraph`. -/
theorem isPathGraph_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    IsPathGraph H k ↔ 1 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k + 1 ∧
      Nonempty (H ≃g SimpleGraph.pathGraph (k + 1)) := Iff.rfl

/-- Simplification lemma unfolding `IsPathGraph`. -/
@[grind =]
theorem isPathGraph_iff {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    IsPathGraph H k ↔ 1 ≤ k ∧ ∃ _ : Fintype W, Fintype.card W = k + 1 ∧
      Nonempty (H ≃g SimpleGraph.pathGraph (k + 1)) := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsPathGraph`. -/
theorem Iso.isPathGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} : IsPathGraph G k ↔ IsPathGraph H k := by
  refine ⟨fun ⟨hk, inst, hcard, ⟨ψ⟩⟩ ↦ ?_, fun ⟨hk, inst, hcard, ⟨ψ⟩⟩ ↦ ?_⟩
  · let _ : Fintype W := Fintype.ofEquiv V φ.toEquiv
    exact ⟨hk, inferInstance, (Fintype.card_congr φ.toEquiv.symm).trans hcard, ⟨φ.symm.trans ψ⟩⟩
  · let _ : Fintype V := Fintype.ofEquiv W φ.toEquiv.symm
    exact ⟨hk, inferInstance, (Fintype.card_congr φ.toEquiv).trans hcard, ⟨φ.trans ψ⟩⟩

private lemma isAcyclic_of_induce_isAcyclic {U : Type*} {K : SimpleGraph U} {P : Set U}
    (hP : ∀ a b, K.Adj a b → a ∈ P) (hK : (K.induce P).IsAcyclic) : K.IsAcyclic := fun u c hc ↦ by
  have hc_len : 3 ≤ c.length := hc.three_le_length
  have hsupp : ∀ z ∈ c.support, z ∈ P := fun z hz ↦ by
    obtain ⟨t, hzt, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rcases eq_or_lt_of_le ht with rfl | htlt
    · have h1 := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ c.length), Walk.getVert_length] at h1
      rw [← hzt, Walk.getVert_length]; exact hP _ _ h1.symm
    · exact hzt ▸ hP _ _ (c.adj_getVert_succ htlt)
  let emb : K.induce P ↪g K := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  have lift_walk : ∀ {a b : U} (q : K.Walk a b) (ha : a ∈ P) (hb : b ∈ P),
      (∀ z ∈ q.support, z ∈ P) → ∃ qT : (K.induce P).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        qT.map emb.toHom = q := by
    intro a b q ha hb hq; induction q with
    | nil => exact ⟨Walk.nil, rfl⟩
    | @cons a₁ b₁ _ hab _ ih =>
      have hb₁ : b₁ ∈ P := hq b₁ (by simp [Walk.support_cons])
      obtain ⟨qT', hqT'⟩ := ih hb₁ hb (fun z hz ↦ hq z (by simp [Walk.support_cons, hz]))
      exact ⟨Walk.cons (show (K.induce P).Adj ⟨a₁, ha⟩ ⟨b₁, hb₁⟩ from hab) qT', by simp [hqT']⟩
  obtain ⟨cT, hcT⟩ := lift_walk c (hsupp u c.start_mem_support) (hsupp u c.start_mem_support) hsupp
  exact hK cT ((show (cT.map emb.toHom).IsCycle by rw [hcT]; exact hc).of_map)

private lemma telescoping_sum_pairCodeVec {n : ℕ} :
    ∀ (k : ℕ) (x : Fin (k + 1) → Fin n),
      ∑ i : Fin k, pairCodeVec n (x i.castSucc) (x i.succ) = pairCodeVec n (x 0) (x (Fin.last k))
  | 0, _ => by simp
  | k + 1, x => by
    rw [Fin.sum_univ_castSucc]
    have ih := telescoping_sum_pairCodeVec k (fun j ↦ x j.castSucc)
    change (∑ i : Fin k, pairCodeVec n (x i.castSucc.castSucc) (x i.succ.castSucc)) +
      pairCodeVec n (x (Fin.castSucc (Fin.last k))) (x (Fin.succ (Fin.last k))) = _
    rw [ih, Fin.castSucc_zero, Fin.succ_last, pairCodeVec_add_cancel_middle]

private def cycleGraphCast {a b : ℕ} (h : a = b) :
    SimpleGraph.cycleGraph a ≃g SimpleGraph.cycleGraph b := h ▸ SimpleGraph.Iso.refl

private def pathGraphCast {a b : ℕ} (h : a = b) :
    SimpleGraph.pathGraph a ≃g SimpleGraph.pathGraph b := h ▸ SimpleGraph.Iso.refl

private def cycleGraphAddRightIso (m : ℕ) (r : Fin (m + 3)) :
    SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph (m + 3) where
  toEquiv :=
    { toFun := (· + r), invFun := (· - r)
      left_inv := fun x ↦ add_sub_cancel_right x r, right_inv := fun x ↦ sub_add_cancel x r }
  map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private lemma cycleGraph_sdiff_wraparound_eq_pathGraph (m : ℕ) (u v : Fin (m + 3)) :
    ((SimpleGraph.cycleGraph (m + 3)).Adj u v ∧ s(u, v) ≠ s(0, Fin.last (m + 2))) ↔
      (SimpleGraph.pathGraph (m + 3)).Adj u v := by
  rw [SimpleGraph.cycleGraph_adj, SimpleGraph.pathGraph_adj, ne_eq, Sym2.eq_iff]
  have hu := u.isLt; have hv := v.isLt; constructor
  · rintro ⟨h1 | h1, hne⟩
    · obtain rfl : u = v + 1 := by rw [← h1, add_sub_cancel]
      by_cases hv_last : v = Fin.last (m + 2)
      · subst hv_last; exact (hne (Or.inl ⟨by ext; simp, rfl⟩)).elim
      · right; rw [Fin.val_add_one, ite_eq_right_iff.mpr fun h ↦ (hv_last h).elim]
    · obtain rfl : v = u + 1 := by rw [← h1, add_sub_cancel]
      by_cases hu_last : u = Fin.last (m + 2)
      · subst hu_last; exact (hne (Or.inr ⟨rfl, by ext; simp⟩)).elim
      · left; rw [Fin.val_add_one, ite_eq_right_iff.mpr fun h ↦ (hu_last h).elim]
  · rintro (huv | hvu)
    · have hv_eq : v = u + 1 := Fin.ext <| by
        rw [Fin.val_add_one, ite_eq_right_iff.mpr]; · exact huv.symm
        intro h; simp only [Fin.ext_iff, Fin.val_last] at h; omega
      exact ⟨Or.inr (by rw [hv_eq, add_sub_cancel_left]), by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega⟩
    · have hu_eq : u = v + 1 := Fin.ext <| by
        rw [Fin.val_add_one, ite_eq_right_iff.mpr]; · exact hvu.symm
        intro h; simp only [Fin.ext_iff, Fin.val_last] at h; omega
      exact ⟨Or.inl (by rw [hu_eq, add_sub_cancel_left]), by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega⟩

/-- General $C(n - 1)$ form of the path characterization: for any subset $S \subseteq C(n - 1)$,
$\tilde{G}(S)$ is a path graph of length $|S|$ if and only if $\sum_{e \in S} e \in C(n - 1)$ and
$S$ is reduced. -/
theorem isPathGraph_tildeGraph_iff_of_subset_consecutiveOnesSet {n : ℕ}
    {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1)) :
    IsPathGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) S.card ↔
      (∑ e ∈ S, e) ∈ consecutiveOnesSet (n - 1) ∧ IsReduced S := by
  classical
  let GS := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  let TS := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
  constructor
  · rintro ⟨hk, inst, _, ⟨φ⟩⟩
    let ψ : SimpleGraph.pathGraph (S.card + 1) ≃g TS := φ.symm
    let x : Fin (S.card + 1) → Fin n := fun i ↦ (ψ i).1
    have hx_inj : Function.Injective x := fun i j h ↦ ψ.injective (Subtype.ext h)
    let edgeVec : Fin S.card → Fin (n - 1) → ZMod 2 :=
      fun i ↦ pairCodeVec n (x i.castSucc) (x i.succ)
    have hedge_mem : ∀ i : Fin S.card, edgeVec i ∈ S := fun i ↦
      (tildeGraph_adj.mp (ψ.map_rel_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp))))).2
    have hedge_inj : Function.Injective edgeVec := fun i j hij ↦ by
      have hne_i : x i.castSucc ≠ x i.succ := hx_inj.ne (by simp [Fin.ext_iff])
      have hne_j : x j.castSucc ≠ x j.succ := hx_inj.ne (by simp [Fin.ext_iff])
      rcases Sym2.eq_iff.mp ((pairCodeVec_eq_pairCodeVec_iff' hne_i hne_j).mp hij) with
        ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ (hx_inj h1)
      · have hi := hx_inj h1; have hj := hx_inj h2
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hi hj; omega
    have hS_eq : Finset.univ.image edgeVec = S := Finset.eq_of_subset_of_card_le
      (fun _ hv ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hv; hi ▸ hedge_mem i)
      (by rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_fin])
    have hsum : ∑ e ∈ S, e = pairCodeVec n (x 0) (x (Fin.last S.card)) := by
      have hsum_img : ∑ e ∈ Finset.univ.image edgeVec, e = ∑ i : Fin S.card, edgeVec i :=
        Finset.sum_image (fun i _ j _ h ↦ hedge_inj h)
      rw [hS_eq] at hsum_img; exact hsum_img.trans (telescoping_sum_pairCodeVec S.card x)
    have h0_ne_last : (0 : Fin (S.card + 1)) ≠ Fin.last S.card := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    have hsum_mem : (∑ e ∈ S, e) ∈ consecutiveOnesSet (n - 1) :=
      hsum ▸ pairCodeVec_mem_consecutiveOnesSet (hx_inj.ne h0_ne_last)
    have hGS_acyc : GS.IsAcyclic := isAcyclic_of_induce_isAcyclic (P := GS.support)
      (fun _ b h ↦ ⟨b, h⟩)
      (ψ.symm.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one _)).isAcyclic
    have hno_zero := (isAcyclic_iff_codingFinset_sum_ne_zero (Equiv.refl (Fin n))).mp hGS_acyc
    rw [codingFinset_graphOfCode (by rwa [← Finset.coe_subset, coe_consecutiveOnesFinset])]
      at hno_zero
    exact ⟨hsum_mem, isReduced_iff.mpr ⟨Finset.card_pos.mp (by omega),
      fun e he ↦ (mem_consecutiveOnesSet.mp (hS he)).1,
      fun A hAS hAne ↦ hno_zero A hAS.le hAne⟩⟩
  · rintro ⟨hsum_mem, hred⟩
    rcases isReduced_iff.mp hred with ⟨hSne, _, hmin⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hSne)) with hcard1 | hk2
    · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hcard1.symm; subst he₁
      obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq (hS (Finset.mem_singleton_self e₁))
      induction pair using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hdiag
        have hp_eq : pairCodeVec n a b = e₁ := by rw [pairCodeVec_def, heq]
        have hsupp_iff : ∀ z : Fin n, z ∈ GS.support ↔ z = a ∨ z = b := fun z ↦ by
          constructor
          · rintro ⟨w, hzw⟩
            have hzw' : GS.Adj z w := hzw
            rw [graphOfCode_adj, Finset.coe_singleton, Set.mem_singleton_iff, ← hp_eq] at hzw'
            rcases Sym2.eq_iff.mp ((pairCodeVec_eq_pairCodeVec_iff' hzw'.1 hab).mp hzw'.2) with
              ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          · intro hz; rcases hz with hza | hzb
            · rw [hza]; exact ⟨b, hab, by simp [hp_eq]⟩
            · rw [hzb]; exact ⟨a, hab.symm, by rw [pairCodeVec_comm n b a, hp_eq]; simp⟩
        let f : Fin 2 ≃ GS.support :=
          { toFun := ![⟨a, (hsupp_iff a).mpr (Or.inl rfl)⟩, ⟨b, (hsupp_iff b).mpr (Or.inr rfl)⟩]
            invFun := fun z ↦ if z.1 = a then 0 else 1
            left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
            right_inv := fun z ↦ by
              rcases (hsupp_iff z.1).mp z.2 with hz | hz
              · simp only [hz, ↓reduceIte]; exact Subtype.ext hz.symm
              · simp only [hz, hab.symm, ↓reduceIte]; exact Subtype.ext hz.symm }
        rw [Finset.card_singleton]
        refine ⟨le_rfl, inferInstance, Fintype.card_congr f.symm, ⟨⟨f.symm, fun {u v} ↦ ?_⟩⟩⟩
        rw [SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj, ne_eq, f.symm.apply_eq_iff_eq]
        refine ⟨fun hne ↦ ?_, fun hadj ↦ TS.ne_of_adj hadj⟩
        rcases (hsupp_iff u.1).mp u.2 with hu | hu <;>
          rcases (hsupp_iff v.1).mp v.2 with hv | hv
        · exact (hne (Subtype.ext (hu.trans hv.symm))).elim
        · rw [tildeGraph_adj, hu, hv]; exact ⟨hab, by simp [hp_eq]⟩
        · rw [tildeGraph_adj, hu, hv, pairCodeVec_comm n b a]; exact ⟨hab.symm, by simp [hp_eq]⟩
        · exact (hne (Subtype.ext (hu.trans hv.symm))).elim
    · let e := ∑ x ∈ S, x
      have he_ne_zero : e ≠ 0 := (mem_consecutiveOnesSet.mp hsum_mem).1
      have he_not_mem : e ∉ S := fun heS ↦ by
        have hsplit := Finset.add_sum_erase S id heS
        change e + ∑ x ∈ S.erase e, x = e at hsplit
        have h2 : (e + e) + ∑ x ∈ S.erase e, x = e + e := by rw [add_assoc, hsplit]
        rw [zmod2_add_self_vec, zero_add] at h2
        exact hmin (S.erase e) (Finset.erase_ssubset heS)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem heS]; omega)) h2
      let S' : Finset (Fin (n - 1) → ZMod 2) := insert e S
      have hS'_sub : (S' : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) := by
        rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hsum_mem, hS⟩
      have hS'_sum : ∑ x ∈ S', x = 0 := by
        rw [Finset.sum_insert he_not_mem]; exact zmod2_add_self_vec e
      have hS'_red : IsReduced S' := isReduced_iff.mpr ⟨Finset.insert_nonempty e S,
        fun x hx ↦ (mem_consecutiveOnesSet.mp (hS'_sub hx)).1, fun A hAS' hAne hAsum ↦ by
          by_cases heA : e ∈ A
          · let B := S' \ A
            have hBS : B ⊆ S := fun z hz ↦
              (Finset.mem_insert.mp (Finset.mem_sdiff.mp hz).1).resolve_left
                fun hze ↦ (Finset.mem_sdiff.mp hz).2 (hze ▸ heA)
            have hB_ne_S : B ≠ S := fun hBS_eq ↦ he_ne_zero <| by
              have hA_eq : A = {e} := Finset.ext fun z ↦ by
                simp only [Finset.mem_singleton]; refine ⟨fun hzA ↦ ?_, fun hze ↦ hze ▸ heA⟩
                rcases Finset.mem_insert.mp (hAS'.le hzA) with rfl | hzS
                · rfl
                · rw [← hBS_eq] at hzS; exact ((Finset.mem_sdiff.mp hzS).2 hzA).elim
              rwa [hA_eq, Finset.sum_singleton] at hAsum
            have hsplit := Finset.sum_sdiff hAS'.le (f := id)
            change (∑ z ∈ B, z) + (∑ z ∈ A, z) = ∑ z ∈ S', z at hsplit
            rw [hAsum, hS'_sum, add_zero] at hsplit
            exact hmin B (lt_of_le_of_ne hBS hB_ne_S)
              (Finset.sdiff_nonempty.mpr fun hsub ↦ hAS'.not_ge hsub) hsplit
          · exact hmin A (lt_of_le_of_ne
              (fun z hz ↦ (Finset.mem_insert.mp (hAS'.le hz)).resolve_left fun hze ↦ heA (hze ▸ hz))
              fun hAS_eq ↦ he_ne_zero (by dsimp [e]; rw [← hAS_eq, hAsum])) hAne hAsum⟩
      have hcyc := (isCycleGraph_tildeGraph_iff hS'_sub
        (Finset.card_insert_of_notMem he_not_mem) (by omega)).mpr ⟨hS'_red, hS'_sum⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 2 := ⟨S.card - 2, by omega⟩
      let GS' := graphOfCode n (S' : Set (Fin (n - 1) → ZMod 2))
      let TS' := tildeGraph n (S' : Set (Fin (n - 1) → ZMod 2))
      rcases isCycleGraph_iff.mp hcyc with ⟨_, inst', hcard_GS', ⟨φ₀⟩⟩
      have hcard_supp' : Fintype.card GS'.support = S.card + 1 := by convert hcard_GS'
      let ψ₀ : TS' ≃g SimpleGraph.cycleGraph (m + 3) := φ₀.trans (cycleGraphCast (by omega))
      obtain ⟨pair_e, hdiag_e, heq_e⟩ := exists_offDiag_edgeCodeVec_eq hsum_mem
      induction pair_e using Sym2.ind with
      | _ a b =>
        have hab_ne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hdiag_e
        have hab_e : pairCodeVec n a b = e := by rw [pairCodeVec_def, heq_e]
        have hadj_ab' : GS'.Adj a b := ⟨hab_ne, by simp [S', hab_e]⟩
        let a' : GS'.support := ⟨a, b, hadj_ab'⟩; let b' : GS'.support := ⟨b, a, hadj_ab'.symm⟩
        have hex_rot : ∃ r : Fin (m + 3),
            s(ψ₀ a' + r, ψ₀ b' + r) = s((0 : Fin (m + 3)), Fin.last (m + 2)) := by
          have hlast_eq : (Fin.last (m + 2) : Fin (m + 3)) = -1 := by ext; simp [Fin.val_last]
          rcases SimpleGraph.cycleGraph_adj.mp
            (ψ₀.map_rel_iff.mpr (show TS'.Adj a' b' from hadj_ab')) with h1 | h1
          · refine ⟨-ψ₀ a', ?_⟩
            rw [add_neg_cancel, show ψ₀ b' + (-ψ₀ a') = -1 by
              calc ψ₀ b' + (-ψ₀ a') = -(ψ₀ a' - ψ₀ b') := by abel
                _ = -1 := by rw [h1], hlast_eq]
          · refine ⟨-ψ₀ b', ?_⟩
            rw [add_neg_cancel, show ψ₀ a' + (-ψ₀ b') = -1 by
              calc ψ₀ a' + (-ψ₀ b') = -(ψ₀ b' - ψ₀ a') := by abel
                _ = -1 := by rw [h1], hlast_eq, Sym2.eq_swap]
        obtain ⟨r, hr⟩ := hex_rot
        let ψ₁ : TS' ≃g SimpleGraph.cycleGraph (m + 3) :=
          ψ₀.trans (cycleGraphAddRightIso m (-r)).symm
        have hψ₁_pair : s(ψ₁ a', ψ₁ b') = s((0 : Fin (m + 3)), Fin.last (m + 2)) := by
          have hinv : ∀ z : Fin (m + 3), (cycleGraphAddRightIso m (-r)).symm z = z + r :=
            fun z ↦ by change z - (-r) = z + r; abel
          rw [show ψ₁ a' = ψ₀ a' + r from hinv _, show ψ₁ b' = ψ₀ b' + r from hinv _, hr]
        have hsupp_eq : ∀ z : Fin n, z ∈ GS.support ↔ z ∈ GS'.support := fun z ↦ by
          refine ⟨fun ⟨w, hzw⟩ ↦ ⟨w, hzw.1, Finset.mem_insert_of_mem hzw.2⟩, fun hz' ↦ ?_⟩
          let z' : GS'.support := ⟨z, hz'⟩
          have hex_nbr : ∃ y : Fin (m + 3), (SimpleGraph.pathGraph (m + 3)).Adj (ψ₁ z') y :=
            if hz0 : (ψ₁ z').val = 0 then
              ⟨Fin.mk 1 (by omega), SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [hz0]))⟩
            else ⟨Fin.mk ((ψ₁ z').val - 1) (by have := (ψ₁ z').isLt; omega),
              SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
          obtain ⟨y, hy_path⟩ := hex_nbr
          obtain ⟨hy_cyc, hy_ne_wrap⟩ :=
            (cycleGraph_sdiff_wraparound_eq_pathGraph m _ _).mpr hy_path
          let w' : GS'.support := ψ₁.symm y
          have hadj_zw' : TS'.Adj z' w' := by
            rw [← ψ₁.map_rel_iff, ψ₁.apply_symm_apply]; exact hy_cyc
          have hpair_ne : s(z, w'.1) ≠ s(a, b) := fun hpair ↦ hy_ne_wrap <| by
            rw [← hψ₁_pair, show y = ψ₁ w' from (ψ₁.apply_symm_apply y).symm]
            rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [show z' = a' from Subtype.ext h1, show w' = b' from Subtype.ext h2]
            · rw [show z' = b' from Subtype.ext h1, show w' = a' from Subtype.ext h2,
                Sym2.eq_swap]
          rcases tildeGraph_adj.mp hadj_zw' with ⟨hzw_ne, hzw_mem⟩
          exact ⟨w'.1, hzw_ne, (Finset.mem_insert.mp hzw_mem).resolve_left fun h_eq_e ↦
            hpair_ne ((pairCodeVec_eq_pairCodeVec_iff' hzw_ne hab_ne).mp (h_eq_e.trans hab_e.symm))⟩
        let suppEquiv : GS.support ≃ GS'.support :=
          { toFun := fun z ↦ ⟨z.1, (hsupp_eq z.1).mp z.2⟩
            invFun := fun z ↦ ⟨z.1, (hsupp_eq z.1).mpr z.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
        let isoPath : TS ≃g SimpleGraph.pathGraph (m + 3) :=
          { toEquiv := suppEquiv.trans ψ₁.toEquiv
            map_rel_iff' := fun {u v} ↦ by
              change (SimpleGraph.pathGraph (m + 3)).Adj (ψ₁ (suppEquiv u)) (ψ₁ (suppEquiv v)) ↔
                TS.Adj u v
              rw [← cycleGraph_sdiff_wraparound_eq_pathGraph m, ψ₁.map_rel_iff,
                tildeGraph_adj, tildeGraph_adj, ← hψ₁_pair]
              change ((u.1 ≠ v.1 ∧ pairCodeVec n u.1 v.1 ∈ insert e S) ∧
                s(ψ₁ (suppEquiv u), ψ₁ (suppEquiv v)) ≠ s(ψ₁ a', ψ₁ b')) ↔
                u.1 ≠ v.1 ∧ pairCodeVec n u.1 v.1 ∈ S
              have hsym_ne : s(ψ₁ (suppEquiv u), ψ₁ (suppEquiv v)) ≠ s(ψ₁ a', ψ₁ b') ↔
                  s(u.1, v.1) ≠ s(a, b) := not_congr <| by
                rw [Sym2.eq_iff, Sym2.eq_iff, ψ₁.injective.eq_iff, ψ₁.injective.eq_iff,
                  ψ₁.injective.eq_iff, ψ₁.injective.eq_iff]
                simp [suppEquiv, a', b', Subtype.ext_iff]
              rw [hsym_ne, Finset.mem_insert]; constructor
              · rintro ⟨⟨hne_uv, heq_uv | hmemS⟩, hne_ab⟩
                · exact (hne_ab ((pairCodeVec_eq_pairCodeVec_iff' hne_uv hab_ne).mp
                    (heq_uv.trans hab_e.symm))).elim
                · exact ⟨hne_uv, hmemS⟩
              · rintro ⟨hne_uv, hmemS⟩
                refine ⟨⟨hne_uv, Or.inr hmemS⟩, fun hpair ↦ he_not_mem ?_⟩
                rwa [← hab_e, ← (pairCodeVec_eq_pairCodeVec_iff' hne_uv hab_ne).mpr hpair] }
        exact ⟨by omega, inferInstance, (Fintype.card_congr suppEquiv).trans hcard_supp',
          ⟨isoPath.trans (pathGraphCast (by omega))⟩⟩

/-- **Path characterization for coding sequences**: for any subset $S \subseteq \beta(G, n)$ of a
finite simple graph $G$ on $n$ vertices, $\tilde{G}(S)$ is a path graph of length $|S|$ if and only
if $\sum_{e \in S} e \in C(n - 1)$ and $S$ is reduced. -/
theorem isPathGraph_tildeGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {σ : V ≃ Fin n} {S : Finset (Fin (n - 1) → ZMod 2)} (hS : S ⊆ codingFinset G σ) :
    IsPathGraph (tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))) S.card ↔
      (∑ e ∈ S, e) ∈ consecutiveOnesSet (n - 1) ∧ IsReduced S :=
  isPathGraph_tildeGraph_iff_of_subset_consecutiveOnesSet <|
    (Finset.coe_subset.mpr hS).trans
      (coe_codingFinset G σ ▸ codingSet_subset_consecutiveOnesSet G σ)

private def pathGraphStdWalkAux (m : ℕ) :
    ∀ (d : ℕ) (_ : d ≤ m), (SimpleGraph.pathGraph (m + 1)).Walk ⟨m - d, by omega⟩ (Fin.last m)
  | 0, _ => SimpleGraph.Walk.nil
  | d + 1, _ => SimpleGraph.Walk.cons (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
      (pathGraphStdWalkAux m d (by omega))

private lemma support_pathGraphStdWalkAux (m : ℕ) : ∀ (d : ℕ) (hd : d ≤ m) (x : Fin (m + 1)),
    x ∈ (pathGraphStdWalkAux m d hd).support → m - d ≤ x.val
  | 0, _, x, hx => by simp [pathGraphStdWalkAux, Fin.ext_iff] at hx; omega
  | d + 1, _, x, hx => by
    simp only [pathGraphStdWalkAux, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_rfl
    · have := support_pathGraphStdWalkAux m d (by omega) x hx'; omega

private lemma isPath_pathGraphStdWalkAux (m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ m), (pathGraphStdWalkAux m d hd).IsPath
  | 0, _ => SimpleGraph.Walk.IsPath.nil
  | d + 1, _ => by
    rw [SimpleGraph.Walk.isPath_def]; simp only [pathGraphStdWalkAux,
      SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, (isPath_pathGraphStdWalkAux m d (by omega)).support_nodup⟩
    have := support_pathGraphStdWalkAux m d (by omega) _ hmem; dsimp at this; omega

private lemma mem_edges_pathGraphStdWalkAux (m : ℕ) : ∀ (d : ℕ) (hd : d ≤ m) (a b : Fin (m + 1)),
    a.val + 1 = b.val → m - d ≤ a.val → s(a, b) ∈ (pathGraphStdWalkAux m d hd).edges
  | 0, _, _, b, _, _ => by have := b.isLt; omega
  | d + 1, _, a, b, hab, hma => by
    simp only [pathGraphStdWalkAux, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rcases eq_or_lt_of_le hma with h_eq | h_lt
    · left; congr 1 <;> (ext; dsimp; omega)
    · right; exact mem_edges_pathGraphStdWalkAux m d (by omega) a b hab (by omega)

private lemma walk_edges_sum_edgeCodeVec {V : Type*} {G : SimpleGraph V} {n : ℕ} (σ : V ≃ Fin n) :
    ∀ {u v : V} (p : G.Walk u v), (p.edges.map (edgeCodeVec σ)).sum = pairCodeVec n (σ u) (σ v)
  | _, _, SimpleGraph.Walk.nil => by simp
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ _ q => by
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      walk_edges_sum_edgeCodeVec σ q, edgeCodeVec_mk_eq_pairCodeVec, pairCodeVec_add_cancel_middle]

/-- Walk-level path characterization on $G$: for $S \subseteq \beta(G, n)$, there exist distinct
vertices $u \ne v$ in $G$ and a simple path $p$ from $u$ to $v$ in $G$ whose edge coding vectors
equal $S$ if and only if $\sum_{e \in S} e \in C(n - 1)$ and $S$ is reduced. -/
theorem exists_isPath_codingFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {σ : V ≃ Fin n} {S : Finset (Fin (n - 1) → ZMod 2)} (hS : S ⊆ codingFinset G σ) :
    (∃ u v : V, u ≠ v ∧ ∃ p : G.Walk u v,
        p.IsPath ∧ edgeCodeVec σ '' {e | e ∈ p.edges} = (S : Set (Fin (n - 1) → ZMod 2))) ↔
      (∑ e ∈ S, e) ∈ consecutiveOnesSet (n - 1) ∧ IsReduced S := by
  classical
  constructor
  · rintro ⟨u, v, huv, p, hp, himg⟩
    have hfin_eq : p.edges.toFinset.image (edgeCodeVec σ) = S := by
      rw [← Finset.coe_inj, Finset.coe_image, List.coe_toFinset]; exact himg
    have hinj_edges : Set.InjOn (edgeCodeVec σ) (p.edges.toFinset : Set (Sym2 V)) :=
      fun e₁ he₁ e₂ he₂ ↦ edgeCodeVec_injOn_edgeSet G σ
        (p.edges_subset_edgeSet (List.mem_toFinset.mp he₁))
        (p.edges_subset_edgeSet (List.mem_toFinset.mp he₂))
    have hsum_mem : (∑ e ∈ S, e) ∈ consecutiveOnesSet (n - 1) := by
      rw [← hfin_eq, Finset.sum_image hinj_edges, List.sum_toFinset _ hp.isTrail.edges_nodup,
        walk_edges_sum_edgeCodeVec σ p]
      exact pairCodeVec_mem_consecutiveOnesSet (σ.injective.ne huv)
    have hcode_sub : codingFinset p.toSubgraph.spanningCoe σ = S := by
      rw [← Finset.coe_inj, coe_codingFinset, codingSet_def,
        SimpleGraph.Subgraph.edgeSet_spanningCoe, SimpleGraph.Walk.edgeSet_toSubgraph]
      convert himg using 2; ext e; exact SimpleGraph.Walk.mem_edgeSet
    have hno_zero := (isAcyclic_iff_codingFinset_sum_ne_zero σ).mp <|
      isAcyclic_of_induce_isAcyclic (K := p.toSubgraph.spanningCoe) (P := p.toSubgraph.verts)
        (fun _ _ h ↦ p.toSubgraph.edge_vert h)
        (hp.pathGraphIsoToSubgraph.symm.isTree_iff.mpr
          (SimpleGraph.isTree_pathGraph_add_one _)).isAcyclic
    rw [hcode_sub] at hno_zero
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦
      not_hasConsecutiveOnes_zero (n - 1) (by rwa [hempty, Finset.sum_empty] at hsum_mem)
    have hS_sub : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
      (Finset.coe_subset.mpr hS).trans
        (coe_codingFinset G σ ▸ codingSet_subset_consecutiveOnesSet G σ)
    exact ⟨hsum_mem, isReduced_iff.mpr ⟨hSne, fun e he ↦ (mem_consecutiveOnesSet.mp (hS_sub he)).1,
      fun A hAS hAne ↦ hno_zero A hAS.le hAne⟩⟩
  · intro h_rhs
    rcases isPathGraph_iff.mp ((isPathGraph_tildeGraph_iff hS).mpr h_rhs) with ⟨hk, inst, _, ⟨φ⟩⟩
    let GS := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
    let TS := tildeGraph n (S : Set (Fin (n - 1) → ZMod 2))
    let ψ : SimpleGraph.pathGraph (S.card + 1) ≃g TS := φ.symm
    let toG : TS →g G :=
      { toFun := fun z ↦ σ.symm z.1
        map_rel' := fun {a b} hab ↦ by
          rcases tildeGraph_adj.mp hab with ⟨hne, hmem⟩
          obtain ⟨e, he, he_eq⟩ := mem_codingFinset.mp (hS hmem)
          induction e using Sym2.ind with
          | _ x y =>
            have hnot_diag : ¬ s(σ.symm a.1, σ.symm b.1).IsDiag := fun hd ↦
              hne (by rw [Sym2.mk_isDiag_iff] at hd; simpa using congrArg σ hd)
            have hcode_ab : edgeCodeVec σ s(x, y) = edgeCodeVec σ s(σ.symm a.1, σ.symm b.1) := by
              rw [he_eq, edgeCodeVec_mk_eq_pairCodeVec, σ.apply_symm_apply, σ.apply_symm_apply]
            change s(σ.symm a.1, σ.symm b.1) ∈ G.edgeSet
            rwa [← edgeCodeVec_injOn_offDiag σ
              (G.not_isDiag_of_mem_edgeSet he) hnot_diag hcode_ab] }
    have hcomp_inj : Function.Injective (toG ∘ ψ.toHom) :=
      (σ.symm.injective.comp Subtype.val_injective).comp ψ.injective
    let s₀ : Fin (S.card + 1) := ⟨S.card - S.card, by omega⟩
    let w₀ := pathGraphStdWalkAux S.card S.card le_rfl
    let p : G.Walk (toG (ψ s₀)) (toG (ψ (Fin.last S.card))) := w₀.map (toG.comp ψ.toHom)
    have h0_ne : s₀ ≠ Fin.last S.card := by simp only [s₀, ne_eq, Fin.ext_iff, Fin.val_last]; omega
    refine ⟨_, _, hcomp_inj.ne h0_ne, p,
      (isPath_pathGraphStdWalkAux S.card S.card le_rfl).map hcomp_inj, ?_⟩
    ext v; rw [show p.edges = w₀.edges.map (Sym2.map (toG.comp ψ.toHom)) from
      SimpleGraph.Walk.edges_map _ _]
    simp only [Set.mem_image, Set.mem_ofPred, List.mem_map, Finset.mem_coe]; constructor
    · rintro ⟨_, ⟨e₀, he₀_in, rfl⟩, rfl⟩
      have he₀_adj := w₀.edges_subset_edgeSet he₀_in
      induction e₀ using Sym2.ind with
      | _ i j =>
        simp only [Sym2.map_mk]; change edgeCodeVec σ s(σ.symm (ψ i).1, σ.symm (ψ j).1) ∈ S
        rw [edgeCodeVec_mk_eq_pairCodeVec, σ.apply_symm_apply, σ.apply_symm_apply]
        exact (tildeGraph_adj.mp (ψ.map_rel_iff.mpr he₀_adj)).2
    · intro hvS
      have hS_sub : (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) :=
        (Finset.coe_subset.mpr hS).trans
          (coe_codingFinset G σ ▸ codingSet_subset_consecutiveOnesSet G σ)
      obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq (hS_sub hvS)
      induction pair using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hdiag
        have hp_eq : pairCodeVec n a b = v := by rw [pairCodeVec_def, heq]
        have hadj_GS : GS.Adj a b := ⟨hab, hp_eq ▸ hvS⟩
        let a' : GS.support := ⟨a, b, hadj_GS⟩; let b' : GS.support := ⟨b, a, hadj_GS.symm⟩
        have he_w₀ : s(ψ.symm a', ψ.symm b') ∈ w₀.edges := by
          rcases SimpleGraph.pathGraph_adj.mp
            (ψ.symm.map_rel_iff.mpr (show TS.Adj a' b' from hadj_GS)) with h1 | h1
          · exact mem_edges_pathGraphStdWalkAux S.card S.card le_rfl _ _ h1 (by omega)
          · rw [Sym2.eq_swap]
            exact mem_edges_pathGraphStdWalkAux S.card S.card le_rfl _ _ h1 (by omega)
        refine ⟨s(toG a', toG b'), ⟨s(ψ.symm a', ψ.symm b'), he_w₀, by simp [Sym2.map_mk]⟩, ?_⟩
        change edgeCodeVec σ s(σ.symm a, σ.symm b) = v
        rw [edgeCodeVec_mk_eq_pairCodeVec, σ.apply_symm_apply, σ.apply_symm_apply, hp_eq]

private lemma sym2_fin_eq_of_finset_pair_eq {n i j r s : ℕ}
    (hi : i < n) (hj : j < n) (hr : r < n) (hs : s < n) (hij : i ≠ j)
    (hset : ({i, j} : Finset ℕ) = {r, s}) :
    s((⟨i, hi⟩ : Fin n), ⟨j, hj⟩) = s(⟨r, hr⟩, ⟨s, hs⟩) := by
  have hi_mem : i ∈ ({r, s} : Finset ℕ) := hset ▸ by simp
  have hj_mem : j ∈ ({r, s} : Finset ℕ) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
  rw [Sym2.eq_iff]; simp only [Fin.ext_iff]
  rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
  · exact (hij rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hij rfl).elim

/-- For distinct $p \ne q$ with $p \sim_n |10^i - 10^j|$ and $q \sim_n |10^r - 10^s|$, their sum
$p + q$ lies in $C(n - 1)$ if and only if $|\{i, j\} \cap \{r, s\}| = 1$. -/
theorem add_mem_consecutiveOnesSet_iff_card_inter_eq_one {n : ℕ} {p q : Fin (n - 1) → ZMod 2}
    {i j r s : ℕ} (hpq : p ≠ q) (hp : CorrespondsToDiff n p i j)
    (hq : CorrespondsToDiff n q r s) :
    p + q ∈ consecutiveOnesSet (n - 1) ↔ ({i, j} ∩ {r, s} : Finset ℕ).card = 1 := by
  rcases correspondsToDiff_iff.mp hp with ⟨hi, hj, hij, hp_eq⟩
  rcases correspondsToDiff_iff.mp hq with ⟨hr, hs, hrs, hq_eq⟩
  have hfin_ij : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
  have hfin_rs : (⟨r, hr⟩ : Fin n) ≠ ⟨s, hs⟩ := fun h ↦ hrs (congrArg Fin.val h)
  have hset_ne : ({i, j} : Finset ℕ) ≠ {r, s} := fun hset ↦ hpq <| by
    rw [hp_eq, hq_eq, pairCodeVec_eq_pairCodeVec_iff' hfin_ij hfin_rs]
    exact sym2_fin_eq_of_finset_pair_eq hi hj hr hs hij hset
  constructor
  · intro hsum
    have hle2 : ({i, j} ∩ {r, s} : Finset ℕ).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_pair hij).le
    have hne2 : ({i, j} ∩ {r, s} : Finset ℕ).card ≠ 2 := fun h2 ↦ hset_ne <|
      (Finset.eq_of_subset_of_card_le (s := {i, j} ∩ {r, s}) (t := {i, j})
        Finset.inter_subset_left (by rw [h2, Finset.card_pair hij])).symm.trans
      (Finset.eq_of_subset_of_card_le (s := {i, j} ∩ {r, s}) (t := {r, s})
        Finset.inter_subset_right (by rw [h2, Finset.card_pair hrs]))
    by_contra hne1
    have h0 : ({i, j} ∩ {r, s} : Finset ℕ) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnot : ∀ a ∈ ({i, j} : Finset ℕ), a ∉ ({r, s} : Finset ℕ) := fun a ha har ↦ by
      have : a ∈ ({i, j} ∩ {r, s} : Finset ℕ) := Finset.mem_inter.mpr ⟨ha, har⟩; simp [h0] at this
    have hir : i ≠ r := fun h ↦ hnot i (by simp) (by simp [h])
    have his : i ≠ s := fun h ↦ hnot i (by simp) (by simp [h])
    have hjr : j ≠ r := fun h ↦ hnot j (by simp) (by simp [h])
    have hjs : j ≠ s := fun h ↦ hnot j (by simp) (by simp [h])
    have hsupp2 := (mem_consecutiveOnesSet_iff_card_support_toIncidenceVec (p + q)).mp hsum
    let fourSet : Finset (Fin n) := {⟨i, hi⟩, ⟨j, hj⟩, ⟨r, hr⟩, ⟨s, hs⟩}
    have hsub : fourSet ⊆ Finset.univ.filter (fun k : Fin n ↦ toIncidenceVec n (p + q) k = 1) := by
      intro k hk; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, ?_⟩
      rw [map_add, Pi.add_apply, hp_eq, hq_eq, toIncidenceVec_pairCodeVec hfin_ij,
        toIncidenceVec_pairCodeVec hfin_rs]
      simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · simp [Fin.ext_iff, hir, his]
      · simp [Fin.ext_iff, hjr, hjs]
      · simp [Fin.ext_iff, Ne.symm hir, Ne.symm hjr]
      · simp [Fin.ext_iff, Ne.symm his, Ne.symm hjs]
    have hcard4 : fourSet.card = 4 := by
      dsimp [fourSet]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hij, hir, his]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hjr, hjs]), Finset.card_pair hfin_rs]
    have hle := Finset.card_le_card hsub; omega
  · intro h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    rcases Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c) with ⟨hcij, hcrs⟩
    obtain ⟨x', hx'⟩ : ∃ x', CorrespondsToDiff n p c x' := by
      rcases Finset.mem_insert.mp hcij with rfl | hcj
      · exact ⟨j, hp⟩
      · rw [Finset.mem_singleton] at hcj; subst hcj; exact ⟨i, correspondsToDiff_symm hp⟩
    obtain ⟨y', hy'⟩ : ∃ y', CorrespondsToDiff n q c y' := by
      rcases Finset.mem_insert.mp hcrs with rfl | hcs
      · exact ⟨s, hq⟩
      · rw [Finset.mem_singleton] at hcs; subst hcs; exact ⟨r, correspondsToDiff_symm hq⟩
    exact correspondsToDiff_mem_consecutiveOnesSet
      (correspondsToDiff_add_of_common_left hpq hx' hy')

/-- Explicit endpoints of $p + q$ when $|\{i, j\} \cap \{r, s\}| = 1$. -/
theorem correspondsToDiff_add_of_card_inter_eq_one {n : ℕ} {p q : Fin (n - 1) → ZMod 2}
    {i j r s x y : ℕ} (hpq : p ≠ q) (hp : CorrespondsToDiff n p i j)
    (hq : CorrespondsToDiff n q r s) (hinter : ({i, j} ∩ {r, s} : Finset ℕ).card = 1)
    (hx : x ∈ ({i, j} : Finset ℕ)) (hy : y ∈ ({r, s} : Finset ℕ))
    (hx_not : x ∉ ({i, j} ∩ {r, s} : Finset ℕ)) (hy_not : y ∉ ({i, j} ∩ {r, s} : Finset ℕ)) :
    CorrespondsToDiff n (p + q) x y := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hinter
  have hc_mem : c ∈ ({i, j} ∩ {r, s} : Finset ℕ) := hc ▸ Finset.mem_singleton_self c
  rcases Finset.mem_inter.mp hc_mem with ⟨hcij, hcrs⟩
  have hpcx : CorrespondsToDiff n p c x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcij hx
    rcases hcij with rfl | rfl <;> rcases hx with rfl | rfl
    · exact (hx_not hc_mem).elim
    · exact hp
    · exact correspondsToDiff_symm hp
    · exact (hx_not hc_mem).elim
  have hqcy : CorrespondsToDiff n q c y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcrs hy
    rcases hcrs with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hy_not hc_mem).elim
    · exact hq
    · exact correspondsToDiff_symm hq
    · exact (hy_not hc_mem).elim
  exact correspondsToDiff_add_of_common_left hpq hpcx hqcy

/-- For pairwise distinct vectors $p_1, p_2, p_3$ with $p_1 \sim_n |10^i - 10^j|$,
$p_2 \sim_n |10^k - 10^l|$, and $p_3 \sim_n |10^r - 10^s|$, if all three pairwise sums belong to
$C(n - 1)$, then either $p_1 + p_2 + p_3 = 0$ or all three endpoint pairs share a common vertex. -/
theorem sum_eq_zero_or_inter_eq_of_pairwise_add_mem_consecutiveOnesSet {n : ℕ}
    {p₁ p₂ p₃ : Fin (n - 1) → ZMod 2} {i j k l r s : ℕ}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃)
    (hp₁ : CorrespondsToDiff n p₁ i j) (hp₂ : CorrespondsToDiff n p₂ k l)
    (hp₃ : CorrespondsToDiff n p₃ r s)
    (ha₁₂ : p₁ + p₂ ∈ consecutiveOnesSet (n - 1)) (ha₂₃ : p₂ + p₃ ∈ consecutiveOnesSet (n - 1))
    (ha₁₃ : p₁ + p₃ ∈ consecutiveOnesSet (n - 1)) :
    p₁ + p₂ + p₃ = 0 ∨ (({i, j} ∩ {k, l} : Finset ℕ) = {i, j} ∩ {r, s} ∧
      ({i, j} ∩ {r, s} : Finset ℕ) = {k, l} ∩ {r, s}) := by
  have hc₁₂ := (add_mem_consecutiveOnesSet_iff_card_inter_eq_one h₁₂ hp₁ hp₂).mp ha₁₂
  have hc₂₃ := (add_mem_consecutiveOnesSet_iff_card_inter_eq_one h₂₃ hp₂ hp₃).mp ha₂₃
  have hc₁₃ := (add_mem_consecutiveOnesSet_iff_card_inter_eq_one h₁₃ hp₁ hp₃).mp ha₁₃
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc₁₂
  rcases Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c) with ⟨hcij, hckl⟩
  by_cases hcrs : c ∈ ({r, s} : Finset ℕ)
  · right
    obtain ⟨d₁, hd₁⟩ := Finset.card_eq_one.mp hc₁₃
    obtain ⟨d₂, hd₂⟩ := Finset.card_eq_one.mp hc₂₃
    obtain rfl : c = d₁ := Finset.mem_singleton.mp (hd₁ ▸ Finset.mem_inter.mpr ⟨hcij, hcrs⟩)
    obtain rfl : c = d₂ := Finset.mem_singleton.mp (hd₂ ▸ Finset.mem_inter.mpr ⟨hckl, hcrs⟩)
    exact ⟨hc.trans hd₁.symm, hd₁.trans hd₂.symm⟩
  · left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc₁₃
    rcases Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a) with ⟨haij, hars⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc₂₃
    rcases Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b) with ⟨hbkl, hbrs⟩
    have hp₁₂_ab := correspondsToDiff_add_of_card_inter_eq_one h₁₂ hp₁ hp₂ hc₁₂ haij hbkl
      (by rw [hc]; simp [show a ≠ c from fun h ↦ hcrs (h ▸ hars)])
      (by rw [hc]; simp [show b ≠ c from fun h ↦ hcrs (h ▸ hbrs)])
    rcases correspondsToDiff_iff.mp hp₁₂_ab with ⟨ha_lt, hb_lt, hab_ne, hp₁₂_eq⟩
    rcases correspondsToDiff_iff.mp hp₃ with ⟨hr_lt, hs_lt, hrs_ne, hp₃_eq⟩
    have hab_eq_rs : ({a, b} : Finset ℕ) = {r, s} := Finset.eq_of_subset_of_card_le
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hab_ne, Finset.card_pair hrs_ne])
    have hp₁₂_eq_p₃ : p₁ + p₂ = p₃ := by
      rw [hp₁₂_eq, hp₃_eq, pairCodeVec_eq_pairCodeVec_iff'
        (fun h ↦ hab_ne (congrArg Fin.val h)) (fun h ↦ hrs_ne (congrArg Fin.val h))]
      exact sym2_fin_eq_of_finset_pair_eq ha_lt hb_lt hr_lt hs_lt hab_ne hab_eq_rs
    rw [hp₁₂_eq_p₃]; exact zmod2_add_self_vec p₃

/-- Any strong isomorphism operator $T$ preserves and reflects membership in $C(n - 1)$. -/
theorem IsStrongIsoOperator.mem_consecutiveOnesSet_iff {n : ℕ} {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) {v : Fin (n - 1) → ZMod 2} :
    v ∈ consecutiveOnesSet (n - 1) ↔ T v ∈ consecutiveOnesSet (n - 1) :=
  ⟨fun hv ↦ hT.1 ▸ ⟨v, hv, rfl⟩, fun hTv ↦ by
    rw [← hT.1] at hTv; rcases hTv with ⟨u, hu, huv⟩; rwa [← T.injective huv]⟩

/-- Any strong isomorphism operator $T$ preserves and reflects two-vector sums in $C(n - 1)$:
$e_1 + e_2 \in C(n - 1) \iff T(e_1) + T(e_2) \in C(n - 1)$. -/
theorem IsStrongIsoOperator.add_mem_consecutiveOnesSet_iff {n : ℕ}
    {S₁ S₂ : Set (Fin (n - 1) → ZMod 2)}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : IsStrongIsoOperator n S₁ S₂ T) {e₁ e₂ : Fin (n - 1) → ZMod 2} :
    e₁ + e₂ ∈ consecutiveOnesSet (n - 1) ↔ T e₁ + T e₂ ∈ consecutiveOnesSet (n - 1) := by
  rw [← map_add T e₁ e₂]; exact hT.mem_consecutiveOnesSet_iff

end PathAndDifferenceLemmas

/-! ### 3. Automorphisms of $C(n - 1)$ and the Graph Isomorphism Theorem -/

section GraphIsomorphismTheorem

/-- Canonical $\mathbb{Z}_2$-linear automorphism of $\mathbb{Z}_2^{n - 1}$ induced by a vertex
permutation $g \in S_n$, sending `pairCodeVec n i j` to `pairCodeVec n (g i) (g j)`. -/
noncomputable def permLinearEquiv {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2) :=
  let φ := LinearEquiv.ofInjective (toIncidenceVec n) (toIncidenceVec_injective n)
  have hmem : ∀ (h : Equiv.Perm (Fin n)) (w : LinearMap.range (toIncidenceVec n)),
      (fun k : Fin n ↦ w.1 (h.symm k)) ∈ LinearMap.range (toIncidenceVec n) := fun h w ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim (fun k : Fin 0 ↦ w.1 (h.symm k)) w.1]; exact w.2
    · have hrange := range_toIncidenceVec hn
      have hw_sum : ∑ k : Fin n, w.1 k = 0 := by
        have : w.1 ∈ (LinearMap.range (toIncidenceVec n) : Set (Fin n → ZMod 2)) := w.2
        rwa [hrange] at this
      change (fun k : Fin n ↦ w.1 (h.symm k)) ∈
        (LinearMap.range (toIncidenceVec n) : Set (Fin n → ZMod 2))
      rw [hrange]; change ∑ k : Fin n, w.1 (h.symm k) = 0; rw [Equiv.sum_comp h.symm, hw_sum]
  let restrictG : LinearMap.range (toIncidenceVec n) ≃ₗ[ZMod 2]
      LinearMap.range (toIncidenceVec n) :=
    { toFun := fun w ↦ ⟨fun k ↦ w.1 (g.symm k), hmem g w⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl
      invFun := fun w ↦ ⟨fun k ↦ w.1 (g k), by simpa only [Equiv.symm_symm] using hmem g.symm w⟩
      left_inv := fun w ↦ Subtype.ext <| by ext k; exact congrArg w.1 (g.symm_apply_apply k)
      right_inv := fun w ↦ Subtype.ext <| by ext k; exact congrArg w.1 (g.apply_symm_apply k) }
  φ.trans (restrictG.trans φ.symm)

/-- Incidence-coordinate formula for `permLinearEquiv g`. -/
@[simp]
theorem toIncidenceVec_permLinearEquiv_apply {n : ℕ} (g : Equiv.Perm (Fin n))
    (v : Fin (n - 1) → ZMod 2) (k : Fin n) :
    toIncidenceVec n (permLinearEquiv g v) k = toIncidenceVec n v (g.symm k) := by
  let φ := LinearEquiv.ofInjective (toIncidenceVec n) (toIncidenceVec_injective n)
  rw [show toIncidenceVec n (permLinearEquiv g v) = (φ (permLinearEquiv g v)).1 from rfl]
  unfold permLinearEquiv; dsimp only [LinearEquiv.trans_apply]
  exact congr_fun (congrArg Subtype.val (φ.apply_symm_apply _)) k

/-- `permLinearEquiv g` maps `pairCodeVec n i j` to `pairCodeVec n (g i) (g j)`. -/
@[simp, grind =]
theorem permLinearEquiv_pairCodeVec {n : ℕ} (g : Equiv.Perm (Fin n)) (i j : Fin n) :
    permLinearEquiv g (pairCodeVec n i j) = pairCodeVec n (g i) (g j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · apply toIncidenceVec_injective n; ext k
    rw [toIncidenceVec_permLinearEquiv_apply, toIncidenceVec_pairCodeVec hij,
      toIncidenceVec_pairCodeVec (g.injective.ne hij)]
    exact if_congr (or_congr g.symm_apply_eq g.symm_apply_eq) rfl rfl

/-- `permLinearEquiv` maps the identity permutation to the identity linear equivalence. -/
@[simp]
theorem permLinearEquiv_refl (n : ℕ) :
    permLinearEquiv (Equiv.refl (Fin n)) = LinearEquiv.refl (ZMod 2) (Fin (n - 1) → ZMod 2) := by
  ext v t; exact congr_fun (toIncidenceVec_injective n (by ext k; simp)) t

/-- `permLinearEquiv` commutes with inversion. -/
@[simp]
theorem permLinearEquiv_symm {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permLinearEquiv g).symm = permLinearEquiv g.symm := by
  ext v t; exact congr_fun ((permLinearEquiv g).injective <| by
    rw [LinearEquiv.apply_symm_apply]; exact toIncidenceVec_injective n (by ext k; simp)) t

/-- For every vertex permutation $g \in S_n$, `permLinearEquiv g` maps $C(n - 1)$ onto itself. -/
@[simp]
theorem permLinearEquiv_image_consecutiveOnesSet {n : ℕ} (g : Equiv.Perm (Fin n)) :
    permLinearEquiv g '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1) := by
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩; obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq hu
    induction pair using Sym2.ind with
    | _ i j =>
      rw [show u = pairCodeVec n i j by rw [pairCodeVec_def, heq], permLinearEquiv_pairCodeVec]
      exact pairCodeVec_mem_consecutiveOnesSet (g.injective.ne (Sym2.mk_isDiag_iff.not.mp hdiag))
  · intro hv; obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq hv
    induction pair using Sym2.ind with
    | _ i j =>
      refine ⟨pairCodeVec n (g.symm i) (g.symm j), pairCodeVec_mem_consecutiveOnesSet
        (g.symm.injective.ne (Sym2.mk_isDiag_iff.not.mp hdiag)), ?_⟩
      rw [permLinearEquiv_pairCodeVec, g.apply_symm_apply, g.apply_symm_apply, pairCodeVec_def, heq]

private lemma fin2_sym2_eq : ∀ a b i j : Fin 2, a ≠ b → i ≠ j → s(a, b) = s(i, j) := by decide

private lemma fin3_exists_perm_of_pair : ∀ u ∈ consecutiveOnesFinset 2,
    ∀ w ∈ consecutiveOnesFinset 2, u ≠ w → ∃ g : Equiv.Perm (Fin 3),
      pairCodeVec 3 (g 0) (g 1) = u ∧ pairCodeVec 3 (g 1) (g 2) = w := by decide

private def starFinset (n : ℕ) (v : Fin n) : Finset (Fin (n - 1) → ZMod 2) :=
  (Finset.univ.erase v).image (pairCodeVec n v)

private lemma mem_starFinset_iff {n : ℕ} {v : Fin n} {p : Fin (n - 1) → ZMod 2} :
    p ∈ starFinset n v ↔ ∃ w : Fin n, w ≠ v ∧ pairCodeVec n v w = p := by simp [starFinset]

private lemma card_starFinset {n : ℕ} (v : Fin n) : (starFinset n v).card = n - 1 := by
  dsimp [starFinset]
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  intro w₁ hw₁ w₂ hw₂ heq; rw [Finset.mem_coe, Finset.mem_erase] at hw₁ hw₂
  exact ((Sym2.eq_iff.mp ((pairCodeVec_eq_pairCodeVec_iff' hw₁.1.symm hw₂.1.symm).mp heq)).elim
    (fun h ↦ h.2) fun h ↦ (hw₂.1 h.1.symm).elim)

private lemma starFinset_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (starFinset n) := by
  intro a b hab; by_contra hne; change a ≠ b at hne
  obtain ⟨c, hc⟩ := (Finset.card_pos (s := (Finset.univ.erase a).erase b)).mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  obtain ⟨d, hdb, hd_eq⟩ := mem_starFinset_iff.mp (hab ▸ mem_starFinset_iff.mpr ⟨c, hca, rfl⟩)
  exact ((Sym2.eq_iff.mp ((pairCodeVec_eq_pairCodeVec_iff' hdb.symm hca.symm).mp hd_eq)).elim
    (fun h ↦ hne h.1.symm) fun h ↦ hcb h.1.symm)

private lemma starFinset_sum_three_ne_zero {n : ℕ} {v w₁ w₂ w₃ : Fin n}
    (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) (hw₃ : w₃ ≠ v) (h12 : w₁ ≠ w₂) :
    pairCodeVec n v w₁ + pairCodeVec n v w₂ + pairCodeVec n v w₃ ≠ 0 := fun hsum ↦ by
  rw [pairCodeVec_comm n v w₁, pairCodeVec_add_cancel_middle] at hsum
  exact ((Sym2.eq_iff.mp ((pairCodeVec_eq_pairCodeVec_iff' h12 hw₃.symm).mp
    (zmod2_eq_of_add_eq_zero_vec hsum))).elim (fun h ↦ hw₁ h.1) fun h ↦ hw₂ h.2)

/-- Every $\mathbb{Z}_2$-linear automorphism $T$ of $\mathbb{Z}_2^{n - 1}$ stabilizing $C(n - 1)$
is induced by a vertex permutation $g \in S_n$ (`T = permLinearEquiv g`). -/
theorem exists_perm_of_image_consecutiveOnesSet_eq {n : ℕ}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)}
    (hT : T '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1)) :
    ∃ g : Equiv.Perm (Fin n),
      T = permLinearEquiv g ∧ ∀ i j : Fin n, T (pairCodeVec n i j) = pairCodeVec n (g i) (g j) := by
  classical
  have eq_of_forall_pair : ∀ g : Equiv.Perm (Fin n),
      (∀ i j : Fin n, T (pairCodeVec n i j) = pairCodeVec n (g i) (g j)) →
      T = permLinearEquiv g := fun g hg ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · ext v t; exact Fin.elim0 t
    · have hconn_top : (⊤ : SimpleGraph (Fin n)).Connected := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact SimpleGraph.connected_top
      have hspan := (connected_iff_codingFinset_span_eq_top hn1 (Equiv.refl (Fin n))).mp hconn_top
      rw [coe_codingFinset, codingSet_top] at hspan
      have heq_on_C : ∀ v ∈ consecutiveOnesSet (n - 1), T v = permLinearEquiv g v := fun v hv ↦ by
        obtain ⟨pair, _, heq⟩ := exists_offDiag_edgeCodeVec_eq hv
        induction pair using Sym2.ind with
        | _ i j => rw [show v = pairCodeVec n i j by rw [pairCodeVec_def, heq], hg i j,
            permLinearEquiv_pairCodeVec]
      ext v t; exact congr_fun (Submodule.span_induction
        (p := fun y _ ↦ T y = permLinearEquiv g y) heq_on_C (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) (by rw [hspan]; trivial)) t
  suffices hex : ∃ g : Equiv.Perm (Fin n),
      ∀ i j : Fin n, T (pairCodeVec n i j) = pairCodeVec n (g i) (g j) by
    obtain ⟨g, hg⟩ := hex; exact ⟨g, eq_of_forall_pair g hg, hg⟩
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
    · refine ⟨Equiv.refl (Fin 1), fun i j ↦ ?_⟩; obtain rfl : i = j := Subsingleton.elim i j; simp
    · refine ⟨Equiv.refl (Fin 2), fun i j ↦ ?_⟩; rcases eq_or_ne i j with rfl | hij; · simp
      obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq
        (hT ▸ ⟨_, pairCodeVec_mem_consecutiveOnesSet hij, rfl⟩ :
          T (pairCodeVec 2 i j) ∈ consecutiveOnesSet 1)
      induction pair using Sym2.ind with
      | _ a b => rw [← heq, ← pairCodeVec_def, pairCodeVec_def,
          fin2_sym2_eq a b i j (Sym2.mk_isDiag_iff.not.mp hdiag) hij]; rfl
  · rcases eq_or_lt_of_le hn3 with rfl | hn4
    · have hu : T (pairCodeVec 3 0 1) ∈ consecutiveOnesFinset 2 := mem_consecutiveOnesFinset.mpr
        (mem_consecutiveOnesSet.mp (hT ▸ ⟨_, pairCodeVec_mem_consecutiveOnesSet (by decide), rfl⟩))
      have hw : T (pairCodeVec 3 1 2) ∈ consecutiveOnesFinset 2 := mem_consecutiveOnesFinset.mpr
        (mem_consecutiveOnesSet.mp (hT ▸ ⟨_, pairCodeVec_mem_consecutiveOnesSet (by decide), rfl⟩))
      obtain ⟨g, hg01, hg12⟩ := fin3_exists_perm_of_pair _ hu _ hw (T.injective.ne (by decide))
      have hg02 : pairCodeVec 3 (g 0) (g 2) = T (pairCodeVec 3 0 2) := by
        rw [← pairCodeVec_add_cancel_middle (0 : Fin 3) 1 2, map_add, ← hg01, ← hg12,
          pairCodeVec_add_cancel_middle]
      refine ⟨g, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j
      · simp
      · exact hg01.symm
      · exact hg02.symm
      · rw [pairCodeVec_comm 3 _ _, pairCodeVec_comm 3 (g _) (g _)]; exact hg01.symm
      · simp
      · exact hg12.symm
      · rw [pairCodeVec_comm 3 _ _, pairCodeVec_comm 3 (g _) (g _)]; exact hg02.symm
      · rw [pairCodeVec_comm 3 _ _, pairCodeVec_comm 3 (g _) (g _)]; exact hg12.symm
      · simp
    · have hop : IsStrongIsoOperator n ∅ ∅ T := ⟨hT, by simp⟩
      have hstar_img : ∀ v : Fin n, ∃ u : Fin n, (starFinset n v).image T = starFinset n u := by
        intro v
        obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase v)
          (n := 3) (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]; omega)
        obtain ⟨w₁, w₂, _, hw12, _, _, rfl⟩ := Finset.card_eq_three.mp hS3_card
        have hw₁v : w₁ ≠ v := (Finset.mem_erase.mp (hS3_sub (by simp))).1
        have hw₂v : w₂ ≠ v := (Finset.mem_erase.mp (hS3_sub (by simp))).1
        let qVec : Fin n → Fin (n - 1) → ZMod 2 := fun w ↦ T (pairCodeVec n v w)
        have hq_inj : Set.InjOn qVec (Finset.univ.erase v : Set (Fin n)) := fun a ha b hb hab ↦ by
          rw [Finset.mem_coe, Finset.mem_erase] at ha hb
          rcases Sym2.eq_iff.mp
            ((pairCodeVec_eq_pairCodeVec_iff' ha.1.symm hb.1.symm).mp (T.injective hab)) with
            ⟨_, rfl⟩ | ⟨hva, _⟩
          · rfl
          · exact (hb.1 hva.symm).elim
        have hq_diff : ∀ w : Fin n, w ≠ v → ∃ a b : ℕ, CorrespondsToDiff n (qVec w) a b :=
          fun w hw ↦ by
            obtain ⟨pair, hdiag, heq⟩ := exists_offDiag_edgeCodeVec_eq
              (hT ▸ ⟨_, pairCodeVec_mem_consecutiveOnesSet hw.symm, rfl⟩ :
                qVec w ∈ consecutiveOnesSet (n - 1))
            induction pair using Sym2.ind with
            | _ a b => exact ⟨a.val, b.val, correspondsToDiff_iff.mpr
                ⟨a.isLt, b.isLt, fun h ↦ Sym2.mk_isDiag_iff.not.mp hdiag (Fin.ext h),
                  by rw [pairCodeVec_def, heq]⟩⟩
        obtain ⟨i₁, j₁, hdiff₁⟩ := hq_diff w₁ hw₁v; obtain ⟨i₂, j₂, hdiff₂⟩ := hq_diff w₂ hw₂v
        have hq12_ne : qVec w₁ ≠ qVec w₂ := fun h ↦ hw12 <| hq_inj
          (Finset.mem_erase.mpr ⟨hw₁v, Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨hw₂v, Finset.mem_univ _⟩) h
        have hq_pair_sum : ∀ a b : Fin n, a ≠ b → qVec a + qVec b ∈ consecutiveOnesSet (n - 1) :=
          fun a b hab ↦ by rw [← hop.add_mem_consecutiveOnesSet_iff, pairCodeVec_comm n v a,
            pairCodeVec_add_cancel_middle]; exact pairCodeVec_mem_consecutiveOnesSet hab
        obtain ⟨uNat, huNat⟩ := Finset.card_eq_one.mp
          ((add_mem_consecutiveOnesSet_iff_card_inter_eq_one hq12_ne hdiff₁ hdiff₂).mp
            (hq_pair_sum w₁ w₂ hw12))
        have hu_in_12 : uNat ∈ ({i₁, j₁} ∩ {i₂, j₂} : Finset ℕ) :=
          huNat ▸ Finset.mem_singleton_self uNat
        have hu_lt : uNat < n := by
          rcases correspondsToDiff_iff.mp hdiff₁ with ⟨hi₁_lt, hj₁_lt, _, _⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu_in_12).1 with rfl | h
          · exact hi₁_lt
          · rw [Finset.mem_singleton] at h; exact h ▸ hj₁_lt
        let u : Fin n := ⟨uNat, hu_lt⟩
        have hmem_star_of_mem_pair : ∀ {q : Fin (n - 1) → ZMod 2} {a b : ℕ},
            CorrespondsToDiff n q a b → uNat ∈ ({a, b} : Finset ℕ) → q ∈ starFinset n u := by
          intro q a b hqab huab; rcases correspondsToDiff_iff.mp hqab with ⟨ha_lt, hb_lt, hab, rfl⟩
          rw [mem_starFinset_iff]; rcases Finset.mem_insert.mp huab with rfl | hub
          · exact ⟨⟨b, hb_lt⟩, fun h ↦ hab (congrArg Fin.val h).symm, rfl⟩
          · rw [Finset.mem_singleton] at hub; subst hub
            exact ⟨⟨a, ha_lt⟩, fun h ↦ hab (congrArg Fin.val h), pairCodeVec_comm n _ _⟩
        have hsub : (starFinset n v).image T ⊆ starFinset n u := by
          intro q hq_in; obtain ⟨p, hp_in, rfl⟩ := Finset.mem_image.mp hq_in
          obtain ⟨w, hwv, rfl⟩ := mem_starFinset_iff.mp hp_in; change qVec w ∈ starFinset n u
          by_cases hw1 : w = w₁
          · subst hw1; exact hmem_star_of_mem_pair hdiff₁ (Finset.mem_inter.mp hu_in_12).1
          by_cases hw2 : w = w₂
          · subst hw2; exact hmem_star_of_mem_pair hdiff₂ (Finset.mem_inter.mp hu_in_12).2
          obtain ⟨iw, jw, hdiff_w⟩ := hq_diff w hwv
          have hq1w_ne : qVec w₁ ≠ qVec w := fun h ↦ (Ne.symm hw1) <| hq_inj
            (Finset.mem_erase.mpr ⟨hw₁v, Finset.mem_univ _⟩)
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩) h
          have hq2w_ne : qVec w₂ ≠ qVec w := fun h ↦ (Ne.symm hw2) <| hq_inj
            (Finset.mem_erase.mpr ⟨hw₂v, Finset.mem_univ _⟩)
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩) h
          have hq12w_ne_zero : qVec w₁ + qVec w₂ + qVec w ≠ 0 := by
            dsimp [qVec]; rw [← map_add, ← map_add]
            exact fun h0 ↦ starFinset_sum_three_ne_zero hw₁v hw₂v hwv hw12
              (T.injective (h0.trans (map_zero T).symm))
          have hinter_w := (sum_eq_zero_or_inter_eq_of_pairwise_add_mem_consecutiveOnesSet
            hq12_ne hq2w_ne hq1w_ne hdiff₁ hdiff₂ hdiff_w
            (hq_pair_sum w₁ w₂ hw12) (hq_pair_sum w₂ w (Ne.symm hw2))
            (hq_pair_sum w₁ w (Ne.symm hw1))).resolve_left hq12w_ne_zero
          exact hmem_star_of_mem_pair hdiff_w (Finset.mem_inter.mp (hinter_w.1 ▸ hu_in_12)).2
        exact ⟨u, Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ T.injective, card_starFinset, card_starFinset])⟩
      let gFun : Fin n → Fin n := fun v ↦ Classical.choose (hstar_img v)
      have hg_spec : ∀ v : Fin n, (starFinset n v).image T = starFinset n (gFun v) :=
        fun v ↦ Classical.choose_spec (hstar_img v)
      have hg_inj : Function.Injective gFun := fun v₁ v₂ h12 ↦ starFinset_injective (by omega) <| by
        have himg_eq : (starFinset n v₁).image T = (starFinset n v₂).image T := by
          rw [hg_spec v₁, h12, ← hg_spec v₂]
        ext p; constructor <;> intro hp
        · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_image_of_mem T hp)
          exact T.injective hqp ▸ hq
        · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_image_of_mem T hp)
          exact T.injective hqp ▸ hq
      let g : Equiv.Perm (Fin n) :=
        Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, rfl⟩)
      refine ⟨g, fun i j ↦ ?_⟩; rcases eq_or_ne i j with rfl | hij
      · simp
      · have hmem_i : T (pairCodeVec n i j) ∈ starFinset n (g i) := by
          change T (pairCodeVec n i j) ∈ starFinset n (gFun i); rw [← hg_spec i]
          exact Finset.mem_image_of_mem T (mem_starFinset_iff.mpr ⟨j, hij.symm, rfl⟩)
        have hmem_j : T (pairCodeVec n i j) ∈ starFinset n (g j) := by
          change T (pairCodeVec n i j) ∈ starFinset n (gFun j)
          rw [← hg_spec j, pairCodeVec_comm n i j]
          exact Finset.mem_image_of_mem T (mem_starFinset_iff.mpr ⟨i, hij, rfl⟩)
        obtain ⟨w₁, hw₁, hw₁_eq⟩ := mem_starFinset_iff.mp hmem_i
        obtain ⟨w₂, hw₂, hw₂_eq⟩ := mem_starFinset_iff.mp hmem_j
        rcases Sym2.eq_iff.mp
          ((pairCodeVec_eq_pairCodeVec_iff' hw₁.symm hw₂.symm).mp (hw₁_eq.trans hw₂_eq.symm)) with
          ⟨h_eq, _⟩ | ⟨_, rfl⟩
        · exact (g.injective.ne hij h_eq).elim
        · exact hw₁_eq.symm

/-- Complete classification of linear automorphisms of $\mathbb{Z}_2^{n - 1}$ stabilizing
$C(n - 1)$: $T(C(n - 1)) = C(n - 1)$ iff $T = \mathrm{permLinearEquiv}(g)$ for some $g \in S_n$. -/
theorem image_consecutiveOnesSet_eq_iff_exists_perm {n : ℕ}
    {T : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2)} :
    T '' consecutiveOnesSet (n - 1) = consecutiveOnesSet (n - 1) ↔
      ∃ g : Equiv.Perm (Fin n), T = permLinearEquiv g :=
  ⟨fun hT ↦ let ⟨g, hg, _⟩ := exists_perm_of_image_consecutiveOnesSet_eq hT; ⟨g, hg⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ permLinearEquiv_image_consecutiveOnesSet g⟩

/-- **Graph isomorphism $\iff$ strong isomorphism of coding sets** (single-labeling form): for
simple graphs $G$ and $H$ equipped with vertex bijections $\sigma_G : V \simeq \mathrm{Fin}\,n$ and
$\sigma_H : W \simeq \mathrm{Fin}\,n$, $G \cong H$ if and only if $\beta(G, n)$ and $\beta(H, n)$
are strongly isomorphic (`IsStronglyIsoSet`). -/
theorem nonempty_iso_iff_isStronglyIsoSet {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    {n : ℕ} (σG : V ≃ Fin n) (σH : W ≃ Fin n) :
    Nonempty (G ≃g H) ↔ IsStronglyIsoSet n (codingSet G σG) (codingSet H σH) := by
  constructor
  · rintro ⟨φ⟩
    let g : Equiv.Perm (Fin n) := σG.symm.trans (φ.toEquiv.trans σH)
    refine ⟨codingSet_subset_consecutiveOnesSet G σG, codingSet_subset_consecutiveOnesSet H σH,
      permLinearEquiv g, permLinearEquiv_image_consecutiveOnesSet g, ?_⟩
    ext v; simp only [Set.mem_image, mem_codingSet]; constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; induction e using Sym2.ind with
      | _ u w =>
        refine ⟨s(φ u, φ w), φ.map_rel_iff.mpr he, ?_⟩
        rw [edgeCodeVec_mk_eq_pairCodeVec, edgeCodeVec_mk_eq_pairCodeVec,
          permLinearEquiv_pairCodeVec]; simp [g]
    · rintro ⟨e, he, rfl⟩; induction e using Sym2.ind with
      | _ u w =>
        refine ⟨edgeCodeVec σG s(φ.symm u, φ.symm w),
          ⟨s(φ.symm u, φ.symm w), φ.symm.map_rel_iff.mpr he, rfl⟩, ?_⟩
        rw [edgeCodeVec_mk_eq_pairCodeVec, edgeCodeVec_mk_eq_pairCodeVec,
          permLinearEquiv_pairCodeVec]; simp [g]
  · rintro ⟨_, _, T, hT_C, hT_S⟩
    obtain ⟨g, _, hg_pair⟩ := exists_perm_of_image_consecutiveOnesSet_eq hT_C
    let eVW : V ≃ W := σG.trans (g.trans σH.symm)
    refine ⟨⟨eVW, fun {u v} ↦ ⟨fun hadjH ↦ ?_, fun hadjG ↦ ?_⟩⟩⟩
    · have hneW : eVW u ≠ eVW v := H.ne_of_adj hadjH
      have hmemH : T (edgeCodeVec σG s(u, v)) ∈ codingSet H σH := by
        rw [show T (edgeCodeVec σG s(u, v)) = edgeCodeVec σH s(eVW u, eVW v) by
          rw [edgeCodeVec_mk_eq_pairCodeVec, edgeCodeVec_mk_eq_pairCodeVec, hg_pair]; simp [eVW]]
        exact ⟨s(eVW u, eVW v), hadjH, rfl⟩
      rw [← hT_S] at hmemH; rcases hmemH with ⟨w, ⟨e, heG, he_eq⟩, hwT⟩
      obtain rfl : w = edgeCodeVec σG s(u, v) := T.injective hwT
      rwa [← G.mem_edgeSet, ← edgeCodeVec_injOn_offDiag σG (G.not_isDiag_of_mem_edgeSet heG)
        (Sym2.mk_isDiag_iff.not.mpr fun h ↦ hneW (congrArg eVW h)) he_eq]
    · have hneW : eVW u ≠ eVW v := eVW.injective.ne (G.ne_of_adj hadjG)
      have hmemG : edgeCodeVec σH s(eVW u, eVW v) ∈ codingSet H σH := by
        rw [show edgeCodeVec σH s(eVW u, eVW v) = T (edgeCodeVec σG s(u, v)) by
          rw [edgeCodeVec_mk_eq_pairCodeVec, edgeCodeVec_mk_eq_pairCodeVec, hg_pair]; simp [eVW]]
        exact hT_S ▸ ⟨edgeCodeVec σG s(u, v), ⟨s(u, v), hadjG, rfl⟩, rfl⟩
      rcases hmemG with ⟨e, heH, he_eq⟩; change s(eVW u, eVW v) ∈ H.edgeSet
      rwa [← edgeCodeVec_injOn_offDiag σH (H.not_isDiag_of_mem_edgeSet heH)
        (Sym2.mk_isDiag_iff.not.mpr hneW) he_eq]

/-- Finite `codingFinset` form of `nonempty_iso_iff_isStronglyIsoSet`. -/
theorem nonempty_iso_iff_isStronglyIsoSet_codingFinset {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ} (σG : V ≃ Fin n) (σH : W ≃ Fin n) :
    Nonempty (G ≃g H) ↔ IsStronglyIsoSet n (codingFinset G σG : Set (Fin (n - 1) → ZMod 2))
      (codingFinset H σH : Set (Fin (n - 1) → ZMod 2)) := by
  rw [coe_codingFinset, coe_codingFinset, nonempty_iso_iff_isStronglyIsoSet]

/-- **Graph isomorphism $\iff$ strong isomorphism for all coding sequences**: two simple graphs
$G$ and $H$ on $n$ vertices each are isomorphic if and only if every pair of coding sequences
$B_1$ of $G$ and $B_2$ of $H$ satisfies $M[B_1] \cong_s M[B_2]$ (`IsStronglyIsoSet`). -/
theorem nonempty_iso_iff_forall_codingSequence_isStronglyIsoSet {V W : Type*}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) :
    Nonempty (G ≃g H) ↔ ∀ B₁ B₂ : Finset (Fin (n - 1) → ZMod 2),
      IsCodingSequence G n B₁ → IsCodingSequence H n B₂ →
        IsStronglyIsoSet n (B₁ : Set (Fin (n - 1) → ZMod 2))
          (B₂ : Set (Fin (n - 1) → ZMod 2)) :=
  ⟨fun hIso _ _ hB₁ hB₂ ↦ by
    obtain ⟨σG, rfl⟩ := isCodingSequence_iff.mp hB₁; obtain ⟨σH, rfl⟩ := isCodingSequence_iff.mp hB₂
    exact (nonempty_iso_iff_isStronglyIsoSet_codingFinset G H σG σH).mp hIso,
   fun hall ↦ (nonempty_iso_iff_isStronglyIsoSet_codingFinset G H
      (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hW)).mpr
      (hall _ _ (codingFinset_isCodingSequence G _) (codingFinset_isCodingSequence H _))⟩

/-- **Matrix form of the graph isomorphism theorem**: for finite $n$-vertex simple graphs $G$ and
$H$ with $n \ge 2$, labelings $\sigma_G, \sigma_H$, and $|\beta(G, n)| = |\beta(H, n)|$,
$G \cong H$ if and only if the coding-sequence matrices satisfy `IsStronglyIsoMatrix`. -/
theorem nonempty_iso_iff_isStronglyIsoMatrix {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ} (hn : 2 ≤ n)
    (σG : V ≃ Fin n) (σH : W ≃ Fin n)
    (hcard : (codingFinset G σG).card = (codingFinset H σH).card) :
    Nonempty (G ≃g H) ↔ IsStronglyIsoMatrix (matrixOfFinset (codingFinset G σG))
      ((matrixOfFinset (codingFinset H σH)).submatrix id ⇑(finCongr hcard)) := by
  let A₁ := matrixOfFinset (codingFinset G σG)
  let A₂ := (matrixOfFinset (codingFinset H σH)).submatrix id ⇑(finCongr hcard)
  have h0G : (0 : Fin (n - 1) → ZMod 2) ∉ codingFinset G σG := fun h0 ↦
    not_hasConsecutiveOnes_zero (n - 1) <| mem_consecutiveOnesSet.mp <|
      codingSet_subset_consecutiveOnesSet G σG (coe_codingFinset G σG ▸ h0)
  have h0H : (0 : Fin (n - 1) → ZMod 2) ∉ codingFinset H σH := fun h0 ↦
    not_hasConsecutiveOnes_zero (n - 1) <| mem_consecutiveOnesSet.mp <|
      codingSet_subset_consecutiveOnesSet H σH (coe_codingFinset H σH ▸ h0)
  have hA₁_simple : (columnMatroid A₁).Simple := columnMatroid_matrixOfFinset_simple_iff.mpr h0G
  have hA₂_col : ∀ j, A₂.transpose j =
      (matrixOfFinset (codingFinset H σH)).transpose (finCongr hcard j) := fun _ ↦ rfl
  have hA₂_range : Set.range A₂.transpose = codingSet H σH := by
    rw [← coe_codingFinset, ← range_transpose_matrixOfFinset]
    ext v; refine ⟨fun ⟨j, hj⟩ ↦ ⟨finCongr hcard j, (hA₂_col j).symm.trans hj⟩,
      fun ⟨k, hk⟩ ↦ ⟨(finCongr hcard).symm k, ?_⟩⟩
    rw [hA₂_col, (finCongr hcard).apply_symm_apply, hk]
  have hA₂_simple : (columnMatroid A₂).Simple := columnMatroid_simple_iff.mpr
    ⟨fun j hj ↦ h0H <| by
      rw [hA₂_col] at hj
      have hmem : (matrixOfFinset (codingFinset H σH)).transpose (finCongr hcard j) ∈
          (codingFinset H σH : Set (Fin (n - 1) → ZMod 2)) :=
        range_transpose_matrixOfFinset (codingFinset H σH) ▸ Set.mem_range_self _
      exact hj ▸ hmem,
     fun j₁ j₂ h12 ↦ (finCongr hcard).injective
      (injective_transpose_matrixOfFinset _ (by rwa [hA₂_col, hA₂_col] at h12))⟩
  rw [isStronglyIsoMatrix_iff_isStronglyIsoSet, and_iff_right hn, and_iff_right hA₁_simple,
    and_iff_right hA₂_simple, range_transpose_matrixOfFinset, coe_codingFinset, hA₂_range,
    nonempty_iso_iff_isStronglyIsoSet]

end GraphIsomorphismTheorem

/-! ### 4. Sharpness Witness: $K_{1, 3}$ vs $P_4$ on $4$ Vertices -/

section SharpnessWitnesses

/-- The $4$-vertex star graph $K_{1, 3}$ on `Fin 4` with center `3` and leaves `0, 1, 2`. -/
@[expose] def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
  symm := ⟨fun {u v} ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Definitional unfolding of adjacency in `starFourGraph`. -/
theorem starFourGraph_def (u v : Fin 4) :
    starFourGraph.Adj u v ↔ (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3) := Iff.rfl

/-- Adjacency characterization for `starFourGraph`. -/
@[simp, grind =]
theorem starFourGraph_adj {u v : Fin 4} :
    starFourGraph.Adj u v ↔ (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3) := Iff.rfl

/-- Decidable adjacency on `starFourGraph`. -/
scoped instance instDecidableRelStarFourGraphAdj : DecidableRel starFourGraph.Adj :=
  fun u v ↦ by unfold starFourGraph; exact inferInstance

private lemma starFourGraph_pairCodeVec_mem : ∀ a b : Fin 4, starFourGraph.Adj a b →
    pairCodeVec 4 a b = ![1, 0, 0] ∨ pairCodeVec 4 a b = ![1, 1, 0] ∨
      pairCodeVec 4 a b = ![1, 1, 1] := by decide

private lemma pathGraph_four_pairCodeVec_mem : ∀ a b : Fin 4, (SimpleGraph.pathGraph 4).Adj a b →
    pairCodeVec 4 a b = ![1, 0, 0] ∨ pairCodeVec 4 a b = ![0, 1, 0] ∨
      pairCodeVec 4 a b = ![0, 0, 1] := by decide

private lemma codingSet_starFourGraph_refl :
    codingSet starFourGraph (Equiv.refl (Fin 4)) = {![1, 0, 0], ![1, 1, 0], ![1, 1, 1]} := by
  ext v; simp only [mem_codingSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨e, he, hv⟩ ↦ Sym2.ind (fun a b he hv ↦ hv ▸ edgeCodeVec_mk_eq_pairCodeVec
    (Equiv.refl _) a b ▸ starFourGraph_pairCodeVec_mem a b he) e he hv, fun hv ↦ ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact ⟨s(2, 3), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩
  · exact ⟨s(1, 3), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩
  · exact ⟨s(0, 3), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩

private lemma codingSet_pathGraph_four_refl :
    codingSet (SimpleGraph.pathGraph 4) (Equiv.refl (Fin 4)) =
      {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
  ext v; simp only [mem_codingSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨e, he, hv⟩ ↦ Sym2.ind (fun a b he hv ↦ hv ▸ edgeCodeVec_mk_eq_pairCodeVec
    (Equiv.refl _) a b ▸ pathGraph_four_pairCodeVec_mem a b he) e he hv, fun hv ↦ ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact ⟨s(2, 3), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩
  · exact ⟨s(1, 2), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩
  · exact ⟨s(0, 1), by decide, by rw [edgeCodeVec_mk_eq_pairCodeVec]; decide⟩

/-- Both `starFourGraph` ($K_{1, 3}$) and `SimpleGraph.pathGraph 4` ($P_4$) are $4$-vertex trees. -/
theorem isTree_starFourGraph : starFourGraph.IsTree ∧ (SimpleGraph.pathGraph 4).IsTree := by
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩,
    SimpleGraph.isTree_pathGraph_add_one 3⟩
  · have h3 : ∀ x : Fin 4, starFourGraph.Reachable 3 x := fun x ↦
      if hx : x = 3 then by rw [hx] else SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (h3 u).symm.trans (h3 v)
  · rw [Nat.card_eq_fintype_card, ← starFourGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]; decide

/-- The coding-sequence binary matroids $M[\beta(K_{1, 3}, 4)]$ and $M[\beta(P_4, 4)]$ are
isomorphic as ordinary binary matroids (`Matroid.IsIso`). -/
theorem setBinaryMatroid_codingSet_starFourGraph_isIso_pathGraph :
    (setBinaryMatroid (codingSet starFourGraph (Equiv.refl (Fin 4)))).IsIso
      (setBinaryMatroid (codingSet (SimpleGraph.pathGraph 4) (Equiv.refl (Fin 4)))) := by
  rw [setBinaryMatroid_isIso_iff_exists_linearEquiv, codingSet_starFourGraph_refl,
    codingSet_pathGraph_four_refl]
  let T : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 1 + v 2, v 2]
      map_add' := fun v w ↦ by revert v w; decide
      map_smul' := fun c v ↦ by revert c v; decide
      invFun := fun w ↦ ![w 0 + w 1 + w 2, w 1 + w 2, w 2]
      left_inv := fun v ↦ by revert v; decide, right_inv := fun w ↦ by revert w; decide }
  refine ⟨T, ?_⟩; simp only [Set.image_insert_eq, Set.image_singleton]
  rw [show T ![1, 0, 0] = ![1, 0, 0] by decide, show T ![1, 1, 0] = ![0, 1, 0] by decide,
    show T ![1, 1, 1] = ![0, 0, 1] by decide]

/-- The $4$-vertex star graph $K_{1, 3}$ and path graph $P_4$ are not isomorphic as graphs. -/
theorem not_nonempty_starFourGraph_iso_pathGraph_four :
    ¬ Nonempty (starFourGraph ≃g SimpleGraph.pathGraph 4) := by
  rintro ⟨φ⟩; have hdeg := φ.degree_eq 3
  rw [show starFourGraph.degree 3 = 3 by decide] at hdeg
  exact (by decide : ∀ x : Fin 4, (SimpleGraph.pathGraph 4).degree x ≠ 3) (φ 3) hdeg

/-- Although $M[\beta(K_{1, 3}, 4)]$ and $M[\beta(P_4, 4)]$ are isomorphic as ordinary binary
matroids, their coding sets are not strongly isomorphic (`¬ IsStronglyIsoSet 4 ...`). -/
theorem not_isStronglyIsoSet_codingSet_starFourGraph_pathGraph_four :
    ¬ IsStronglyIsoSet 4 (codingSet starFourGraph (Equiv.refl (Fin 4)))
        (codingSet (SimpleGraph.pathGraph 4) (Equiv.refl (Fin 4))) := by
  rw [← nonempty_iso_iff_isStronglyIsoSet]; exact not_nonempty_starFourGraph_iso_pathGraph_four

end SharpnessWitnesses

end Papers.arxiv_1505_04602
