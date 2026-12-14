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

public import Papers.arxiv_1512_03547.DesignLemma
public import Papers.arxiv_1512_03547.JohnsonResilience
public import Papers.arxiv_1512_03547.Hypergraph
import Mathlib.Tactic.Linarith

/-!
# Sections 7.3–7.10: Split-or-Johnson and the Extended Design Lemma

Sections 7.3–7.10 (`main.tex:3523–4662`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `IsJohnsonSchemeOn`, `SplitOrJohnsonOutcome`: nontrivial Johnson scheme `J(m, t)` (`2 ≤ t`,
  `2 * t < m`) embedded on a subset `W ⊆ Ω` and the Split-or-Johnson dichotomy (colored
  `α`-partition or large embedded nontrivial Johnson scheme).
- `lem_reduce_part2_by_color`: Lemma (`main.tex:3687`, `Reduce-Part2-by-Color`) — splitting `V₂`
  into `C₁ ∪ C₂` in a twin-free bipartite graph preserves symmetry defect `≥ 1 - α` on at least one
  side.
- `lem_UPCC_to_bipartite`: Lemma `lem:UPCC-to-bipartite` — reducing a UPCC `X` to either a colored
  `β`-partition or a nontrivial semiregular bipartite graph on `(C₂, Cᵢ)` with `|C₂| > β n`,
  `|Cᵢ| < |C₂| / 2`, and relative symmetry defect `≥ 1/2`.
- `lem_contracting`: Lemma `lem:contracting` — handling the imprimitive case of Bipartite
  Split-or-Johnson via block contraction and `prop_semiregular_defect`.
- `obs_trace` and `cor_johnson_individualize`: Observation `obs:trace` and Corollary
  `cor:johnson-individualize` — a uniform hypergraph with defect set `S` is determined by its trace
  on `S`, so individualizing `S(v)` separates `v` from every non-twin.
- `thm_UPCC_of_bipartite`: reduction of Theorem `thm:UPCC` (UPCC Split-or-Johnson) to Theorem
  `thm:bipartite` (Bipartite Split-or-Johnson) via `lem_UPCC_to_bipartite`.
- `thm_extended_design`: Theorem `thm:extended-design` (Extended Design Lemma) — combining
  Theorem `thm:design` (Design Lemma) and Theorem `thm:UPCC` (UPCC Split-or-Johnson).
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

/-! ### Johnson Scheme Embeddings and Split-or-Johnson Outcome -/

/-- Restriction of a `W`-invariant permutation group `G ≤ Perm Ω` to `Perm {x // x ∈ W}`. -/
def restrictPermSubgroup {Ω : Type*} (G : Subgroup (Perm Ω)) (W : Finset Ω)
    (_hW : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W) : Subgroup (Perm {x // x ∈ W}) where
  carrier := {σ : Perm {x // x ∈ W} | ∃ g ∈ G, ∀ x : {x // x ∈ W}, (σ x).1 = g x.1}
  one_mem' := ⟨1, G.one_mem, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro σ τ ⟨g, hg, hσ⟩ ⟨h, hh, hτ⟩
    exact ⟨g * h, G.mul_mem hg hh, fun x ↦ by
      simp only [Perm.mul_apply, hσ, hτ]⟩
  inv_mem' := by
    rintro σ ⟨g, hg, hσ⟩
    refine ⟨g⁻¹, G.inv_mem hg, fun x ↦ ?_⟩
    have h1 := hσ (σ⁻¹ x)
    have h2 : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    rw [h2] at h1
    exact (Perm.inv_eq_iff_eq.mpr h1).symm

theorem mem_restrictPermSubgroup {Ω : Type*} {G : Subgroup (Perm Ω)} {W : Finset Ω}
    {hW : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W} {σ : Perm {x // x ∈ W}} :
    σ ∈ restrictPermSubgroup G W hW ↔ ∃ g ∈ G, ∀ x : {x // x ∈ W}, (σ x).1 = g x.1 :=
  Iff.rfl

/-- A nontrivial Johnson scheme `J(m, t)` (`2 ≤ t`, `2 * t < m`) embedded on a `G`-invariant
subset `W ⊆ Ω`: witnessed by a bijection `e : W ≃ powersetCard t (Fin m)` whose induced Johnson
adjacency (`|(e x) ∩ (e y)| = t - 1`) is preserved by every `g ∈ G`. -/
def IsJohnsonSchemeOn {Ω : Type*} (G : Subgroup (Perm Ω)) (W : Finset Ω) (m t : ℕ) : Prop :=
  2 ≤ t ∧ 2 * t < m ∧
    ∃ hW : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W,
    ∃ e : {x // x ∈ W} ≃ Finset.powersetCard t (univ : Finset (Fin m)),
      ∀ g (hg : g ∈ G) (x y : {x // x ∈ W}),
        #((e ⟨g x.1, (hW g hg x.1).mpr x.2⟩).1 ∩ (e ⟨g y.1, (hW g hg y.1).mpr y.2⟩).1) = t - 1 ↔
        #((e x).1 ∩ (e y).1) = t - 1

theorem isJohnsonSchemeOn_iff {Ω : Type*} {G : Subgroup (Perm Ω)} {W : Finset Ω} {m t : ℕ} :
    IsJohnsonSchemeOn G W m t ↔
      2 ≤ t ∧ 2 * t < m ∧
        ∃ hW : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W,
        ∃ e : {x // x ∈ W} ≃ Finset.powersetCard t (univ : Finset (Fin m)),
          ∀ g (hg : g ∈ G) (x y : {x // x ∈ W}),
            #((e ⟨g x.1, (hW g hg x.1).mpr x.2⟩).1 ∩
                (e ⟨g y.1, (hW g hg y.1).mpr y.2⟩).1) = t - 1 ↔
            #((e x).1 ∩ (e y).1) = t - 1 := Iff.rfl

/-- The Split-or-Johnson dichotomy on a finite set `Ω` with symmetry group `G ≤ Perm Ω` and
threshold `α`: either (a) a `G`-invariant colored `α`-partition of `Ω`, or (b) a `G`-invariant
nontrivial Johnson scheme embedded on a subset `W ⊆ Ω` of size `|W| ≥ α |Ω|`. -/
def SplitOrJohnsonOutcome {Ω : Type*} [Fintype Ω] (G : Subgroup (Perm Ω)) (α : ℝ) : Prop :=
  (∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Ω C) (_ : DecidableRel P.equiv.r),
      P.IsInvariantUnder G ∧ P.IsAlphaPartition α) ∨
  (∃ (W : Finset Ω) (m t : ℕ), α * (Fintype.card Ω : ℝ) ≤ #W ∧ IsJohnsonSchemeOn G W m t)

/-- Extending a `G_W`-invariant colored `α`-partition on a `G`-invariant subset `W ⊆ Ω`
(`|W| ≥ α₀ |Ω|`, `α |W| ≤ α₀ |Ω|`) to a `G`-invariant colored `α₀`-partition on all of `Ω` by
placing `Ω \ W` in a separate color class. -/
theorem lift_alphaPartition_of_subset {Ω : Type*} [Fintype Ω]
    {G : Subgroup (Perm Ω)} {W : Finset Ω}
    (hW_inv : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W)
    {α₀ α : ℝ} (hα₀ : (1 / 2 : ℝ) ≤ α₀)
    (hW : α₀ * (Fintype.card Ω : ℝ) ≤ #W)
    (hrel : α * (#W : ℝ) ≤ α₀ * (Fintype.card Ω : ℝ))
    {C : Type} [DecidableEq C] (P : ColoredPartition {x // x ∈ W} C) [DecidableRel P.equiv.r]
    (hP_inv : P.IsInvariantUnder (restrictPermSubgroup G W hW_inv))
    (hP : P.IsAlphaPartition α) :
    ∃ (C' : Type) (_ : DecidableEq C') (P' : ColoredPartition Ω C') (_ : DecidableRel P'.equiv.r),
      P'.IsInvariantUnder G ∧ P'.IsAlphaPartition α₀ := by
  classical
  rw [ColoredPartition.isAlphaPartition_iff, ColoredPartition.isAdmissible_iff] at hP
  rw [ColoredPartition.isInvariantUnder_iff] at hP_inv
  let rel : Ω → Ω → Prop := fun x y ↦
    if hx : x ∈ W then
      if hy : y ∈ W then P.equiv.r ⟨x, hx⟩ ⟨y, hy⟩ else False
    else y ∉ W
  have hrel_eqv : Equivalence rel := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; by_cases hx : x ∈ W
      · simp only [rel, hx, ↓reduceDIte]; exact P.equiv.refl ⟨x, hx⟩
      · simp only [rel, hx, ↓reduceDIte, not_false_eq_true]
    · intro x y h; simp only [rel] at h ⊢
      by_cases hx : x ∈ W
      · by_cases hy : y ∈ W
        · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact P.equiv.symm h
        · simp only [hx, hy, ↓reduceDIte] at h
      · simp only [hx, ↓reduceDIte] at h; simp only [h, ↓reduceDIte, hx, not_false_eq_true]
    · intro x y z h1 h2; simp only [rel] at h1 h2 ⊢
      by_cases hx : x ∈ W
      · by_cases hy : y ∈ W
        · simp only [hx, hy, ↓reduceDIte] at h1 h2 ⊢
          by_cases hz : z ∈ W
          · simp only [hz, ↓reduceDIte] at h2 ⊢; exact P.equiv.trans h1 h2
          · simp only [hz, ↓reduceDIte] at h2
        · simp only [hx, hy, ↓reduceDIte] at h1
      · simp only [hx, ↓reduceDIte] at h1 ⊢; simp only [h1, ↓reduceDIte] at h2; exact h2
  let P' : ColoredPartition Ω (Option C) :=
    { color := fun x ↦ if hx : x ∈ W then some (P.color ⟨x, hx⟩) else none
      equiv := ⟨rel, hrel_eqv⟩
      color_eq_of_rel := fun {x y} h ↦ by
        simp only [rel] at h
        by_cases hx : x ∈ W
        · by_cases hy : y ∈ W
          · simp only [hx, hy, ↓reduceDIte] at h ⊢
            exact congrArg some (P.color_eq_of_rel h)
          · simp only [hx, hy, ↓reduceDIte] at h
        · simp only [hx, ↓reduceDIte] at h; simp only [hx, h, ↓reduceDIte] }
  have hP'_inv : P'.IsInvariantUnder G := by
    rw [ColoredPartition.isInvariantUnder_iff]
    intro g hg
    let σ : Perm {x // x ∈ W} :=
      { toFun := fun x ↦ ⟨g x.1, (hW_inv g hg x.1).mpr x.2⟩
        invFun := fun x ↦ ⟨g⁻¹ x.1, (hW_inv g⁻¹ (G.inv_mem hg) x.1).mpr x.2⟩
        left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (g.apply_symm_apply x.1) }
    have hσ : σ ∈ restrictPermSubgroup G W hW_inv := ⟨g, hg, fun _ ↦ rfl⟩
    obtain ⟨hcol, hrel_inv⟩ := hP_inv σ hσ
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [P']
      by_cases hx : x ∈ W
      · have hgx : g x ∈ W := (hW_inv g hg x).mpr hx
        simp only [hx, hgx, ↓reduceDIte]
        exact congrArg some (hcol ⟨x, hx⟩)
      · have hgx : g x ∉ W := fun h ↦ hx ((hW_inv g hg x).mp h)
        simp only [hx, hgx, ↓reduceDIte]
    · change rel x y ↔ rel (g x) (g y)
      simp only [rel]
      by_cases hx : x ∈ W
      · have hgx : g x ∈ W := (hW_inv g hg x).mpr hx
        by_cases hy : y ∈ W
        · have hgy : g y ∈ W := (hW_inv g hg y).mpr hy
          simp only [hx, hy, hgx, hgy, ↓reduceDIte]
          exact hrel_inv ⟨x, hx⟩ ⟨y, hy⟩
        · have hgy : g y ∉ W := fun h ↦ hy ((hW_inv g hg y).mp h)
          simp only [hx, hy, hgx, hgy, ↓reduceDIte]
      · have hgx : g x ∉ W := fun h ↦ hx ((hW_inv g hg x).mp h)
        simp only [hx, hgx, ↓reduceDIte, hW_inv g hg]
  refine ⟨Option C, inferInstance, P', inferInstance, hP'_inv,
    (ColoredPartition.isAlphaPartition_iff P' α₀).mpr
      ⟨(ColoredPartition.isAdmissible_iff P').mpr ?_, ?_⟩⟩
  · intro x hx
    by_cases hxW : x ∈ W
    · have hcol_eq : #(P'.colorClass (P'.color x)) = #(P.colorClass (P.color ⟨x, hxW⟩)) := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
          have h := ColoredPartition.mem_colorClass.mp hy
          simp only [P', hxW, ↓reduceDIte] at h
          by_contra hyW
          simp [hyW] at h⟩) ?_ ?_ ?_
        · intro y hy
          have h := ColoredPartition.mem_colorClass.mp hy
          simp only [P', hxW, ↓reduceDIte] at h
          have hyW : y ∈ W := by by_contra h'; simp [h'] at h
          simp only [hyW, ↓reduceDIte, Option.some.injEq] at h
          exact ColoredPartition.mem_colorClass.mpr h
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro ⟨y, hyW⟩ hy
          refine ⟨y, ?_, rfl⟩
          rw [ColoredPartition.mem_colorClass]
          simp only [P', hxW, hyW, ↓reduceDIte, Option.some.injEq]
          exact ColoredPartition.mem_colorClass.mp hy
      have hblk_eq : #(P'.blockOf x) = #(P.blockOf ⟨x, hxW⟩) := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxW, ↓reduceDIte] at h
          by_contra hyW; simp only [hyW, ↓reduceDIte] at h⟩) ?_ ?_ ?_
        · intro y hy
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxW, ↓reduceDIte] at h
          have hyW : y ∈ W := by by_contra h'; simp only [h', ↓reduceDIte] at h
          simp only [hyW, ↓reduceDIte] at h
          exact ColoredPartition.mem_blockOf.mpr h
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro ⟨y, hyW⟩ hy
          refine ⟨y, ?_, rfl⟩
          rw [ColoredPartition.mem_blockOf]
          change rel x y
          simp only [rel, hxW, hyW, ↓reduceDIte]
          exact ColoredPartition.mem_blockOf.mp hy
      rw [hblk_eq]
      exact hP.1 ⟨x, hxW⟩ (hcol_eq ▸ hx)
    · have hblk : P'.blockOf x = P'.colorClass (P'.color x) := by
        ext y
        rw [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass]
        change rel x y ↔ (if hy : y ∈ W then some (P.color ⟨y, hy⟩) else none) =
          (if hx : x ∈ W then some (P.color ⟨x, hx⟩) else none)
        by_cases hy : y ∈ W <;> simp [rel, hxW, hy]
      rw [hblk]; exact hx
  · intro x
    by_cases hxW : x ∈ W
    · have hblk_eq : #(P'.blockOf x) = #(P.blockOf ⟨x, hxW⟩) := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxW, ↓reduceDIte] at h
          by_contra hyW; simp only [hyW, ↓reduceDIte] at h⟩) ?_ ?_ ?_
        · intro y hy
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxW, ↓reduceDIte] at h
          have hyW : y ∈ W := by by_contra h'; simp only [h', ↓reduceDIte] at h
          simp only [hyW, ↓reduceDIte] at h
          exact ColoredPartition.mem_blockOf.mpr h
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro ⟨y, hyW⟩ hy
          refine ⟨y, ?_, rfl⟩
          rw [ColoredPartition.mem_blockOf]
          change rel x y
          simp only [rel, hxW, hyW, ↓reduceDIte]
          exact ColoredPartition.mem_blockOf.mp hy
      rw [hblk_eq]
      have h1 := hP.2 ⟨x, hxW⟩
      rw [Fintype.card_coe] at h1
      exact h1.trans hrel
    · have hblk : P'.blockOf x = Wᶜ := by
        ext y
        rw [ColoredPartition.mem_blockOf, mem_compl]
        change rel x y ↔ y ∉ W
        simp [rel, hxW]
      rw [hblk, card_compl, Nat.cast_sub (card_le_univ W)]
      have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
      nlinarith

/-! ### Section 7.4: `Reduce-Part2-by-Color` (`main.tex:3687`) -/

/-- **Lemma (`Reduce-Part2-by-Color`, `main.tex:3687`).** Let `X = (V₁, V₂; E)` be a bipartite
graph with `|V₁| ≥ 3` and no twins in `V₁`, and let `2/3 ≤ α < 1`. If `V₂ = C₁ ∪ C₂`, then in at
least one of the induced bipartite subgraphs `X₁ = (V₁, C₁)` or `X₂ = (V₁, C₂)`, every symmetrical
(all-twin) subset `D ⊆ V₁` satisfies `|D| ≤ α |V₁|` (symmetry defect `≥ 1 - α`). -/
theorem lem_reduce_part2_by_color {V₁ V₂ : Type*} [Fintype V₁]
    (E : V₁ → V₂ → Prop) {α : ℝ} (hα : (2 / 3 : ℝ) ≤ α)
    (hV₁ : 3 ≤ Fintype.card V₁)
    (hnotwins : ∀ x₁ x₂ : V₁, ¬ BipTwins E x₁ x₂)
    (C₁ C₂ : Set V₂) (hcov : ∀ y : V₂, y ∈ C₁ ∨ y ∈ C₂) :
    (∀ D : Finset V₁, (∀ x ∈ D, ∀ y ∈ D, ∀ z : C₁, E x z.1 ↔ E y z.1) →
      (#D : ℝ) ≤ α * (Fintype.card V₁ : ℝ)) ∨
    (∀ D : Finset V₁, (∀ x ∈ D, ∀ y ∈ D, ∀ z : C₂, E x z.1 ↔ E y z.1) →
      (#D : ℝ) ≤ α * (Fintype.card V₁ : ℝ)) := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨D₁, hD₁_tw, hD₁_big⟩, ⟨D₂, hD₂_tw, hD₂_big⟩⟩ := hboth
  have hinter_le1 : #(D₁ ∩ D₂) ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
    rw [mem_inter] at hx hy
    apply hnotwins x y
    refine (bipTwins_iff E).mpr ⟨hxy, fun z ↦ ?_⟩
    rcases hcov z with hz₁ | hz₂
    · exact hD₁_tw x hx.1 y hy.1 ⟨z, hz₁⟩
    · exact hD₂_tw x hx.2 y hy.2 ⟨z, hz₂⟩
  have hunion_le : #(D₁ ∪ D₂) ≤ Fintype.card V₁ := card_le_univ _
  have hadd := card_union_add_card_inter D₁ D₂
  have hreal_inter : (#(D₁ ∩ D₂) : ℝ) ≤ 1 := by exact_mod_cast hinter_le1
  have hreal_add : (#D₁ : ℝ) + (#D₂ : ℝ) ≤ (Fintype.card V₁ : ℝ) + (#(D₁ ∩ D₂) : ℝ) := by
    have : #D₁ + #D₂ ≤ Fintype.card V₁ + #(D₁ ∩ D₂) := by omega
    exact_mod_cast this
  have hV₁_real : (3 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hV₁
  nlinarith

/-! ### Section 7.4: Lemma `lem:UPCC-to-bipartite` -/

/-- **Lemma `lem:UPCC-to-bipartite`.** Let `X` be a uniprimitive coherent configuration (UPCC) on
a finite vertex set `V` and let `2/3 ≤ β < 1`. Fixing any `x₀ ∈ V` and partitioning `V` into its
out-neighborhoods `C_i = {y | X.color x₀ y = i}`, either:
1. every `C_i` has size `≤ β |V|`, yielding a colored `β`-partition of `V` invariant under
   `X.ccAut ⊓ fixingSubgroup (Perm V) {x₀}`; or
2. some off-diagonal color `c₂` has `|C_{c₂}| > β |V|`, and for some third color `cᵢ ≠ c₂`
   (`cᵢ ≠ X.vcolor x₀`) and some color `cⱼ`, the induced bipartite graph
   `E(u, v) ↔ X.color u v = cⱼ` on `(C_{c₂}, C_{cᵢ})` is nontrivial and semiregular with
   `|C_{cᵢ}| < |C_{c₂}| / 2` and relative symmetry defect `≥ 1/2` in `C_{c₂}`. -/
theorem lem_UPCC_to_bipartite {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (X : ClassicalCC V ι) (hupcc : X.IsUniprimitive) {β : ℝ} (hβ : (2 / 3 : ℝ) ≤ β)
    (x₀ : V) :
    (∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition V C) (_ : DecidableRel P.equiv.r),
      P.IsInvariantUnder (X.ccAut ⊓ fixingSubgroup (Perm V) ({x₀} : Set V)) ∧
      P.IsAlphaPartition β) ∨
    ∃ (c₂ cᵢ cⱼ : ι),
      c₂ ≠ X.vcolor x₀ ∧ cᵢ ≠ X.vcolor x₀ ∧ cᵢ ≠ c₂ ∧
      β * (Fintype.card V : ℝ) < #(univ.filter fun y : V ↦ X.color x₀ y = c₂) ∧
      2 * #(univ.filter fun y : V ↦ X.color x₀ y = cᵢ) <
        #(univ.filter fun y : V ↦ X.color x₀ y = c₂) ∧
      let V₁ := univ.filter fun y : V ↦ X.color x₀ y = c₂
      let V₂ := univ.filter fun y : V ↦ X.color x₀ y = cᵢ
      let E : V₁ → V₂ → Prop := fun u v ↦ X.color u.1 v.1 = cⱼ
      IsSemiregular E ∧ IsNontrivialBipartite E ∧
      (∀ T : Finset V₁, IsDefectSet (bipAutLeft E) T → Fintype.card V₁ ≤ 2 * #T) := by
  classical
  let C : ι → Finset V := fun i ↦ univ.filter fun y : V ↦ X.color x₀ y = i
  by_cases hsmall : ∀ i : ι, (#(C i) : ℝ) ≤ β * (Fintype.card V : ℝ)
  · left
    let e := Fintype.equivFin V
    let _ : LinearOrder V := LinearOrder.lift' e e.injective
    let rep : V → Fin (Fintype.card V) := fun y ↦
      e ((C (X.color x₀ y)).min' ⟨y, by simp [C]⟩)
    let P : ColoredPartition V (Fin (Fintype.card V)) :=
      { color := rep
        equiv :=
          { r := fun y z ↦ X.color x₀ y = X.color x₀ z
            iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
        color_eq_of_rel := fun {y z} h ↦ by
          have hc : X.color x₀ y = X.color x₀ z := h
          simp only [rep, hc] }
    have hrep_iff : ∀ y z : V, rep y = rep z ↔ X.color x₀ y = X.color x₀ z := by
      intro y z
      constructor
      · intro h
        have hmin : (C (X.color x₀ y)).min' ⟨y, by simp [C]⟩ =
            (C (X.color x₀ z)).min' ⟨z, by simp [C]⟩ := e.injective h
        have hmy := Finset.min'_mem (C (X.color x₀ y)) ⟨y, by simp [C]⟩
        have hmz := Finset.min'_mem (C (X.color x₀ z)) ⟨z, by simp [C]⟩
        rw [hmin] at hmy
        simp only [C, mem_filter, mem_univ, true_and] at hmy hmz
        exact hmy.symm.trans hmz
      · intro h; simp only [rep, h]
    have hP_inv : P.IsInvariantUnder (X.ccAut ⊓ fixingSubgroup (Perm V) ({x₀} : Set V)) := by
      rw [ColoredPartition.isInvariantUnder_iff]
      intro g ⟨hg_cc, hg_fix⟩
      have hgx₀ : g x₀ = x₀ := hg_fix ⟨x₀, Set.mem_singleton x₀⟩
      have hcol : ∀ y : V, X.color x₀ (g y) = X.color x₀ y := fun y ↦ by
        calc X.color x₀ (g y) = X.color (g x₀) (g y) := by rw [hgx₀]
          _ = X.color x₀ y := (X.mem_ccAut.mp hg_cc) x₀ y
      exact ⟨fun y ↦ by simp only [P, rep, hcol],
        fun y z ↦ by change X.color x₀ y = X.color x₀ z ↔ X.color x₀ (g y) = X.color x₀ (g z)
                     rw [hcol, hcol]⟩
    refine ⟨Fin (Fintype.card V), inferInstance, P, inferInstance, hP_inv,
      (ColoredPartition.isAlphaPartition_iff P β).mpr
        ⟨(ColoredPartition.isAdmissible_iff P).mpr ?_, ?_⟩⟩
    · intro y hy
      have hblk : P.blockOf y = P.colorClass (P.color y) := by
        ext z
        simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P, hrep_iff]
        exact eq_comm
      rw [hblk]; exact hy
    · intro y
      have hblk : P.blockOf y = C (X.color x₀ y) := by
        ext z
        simp only [ColoredPartition.mem_blockOf, C, mem_filter, mem_univ, true_and, P]
        exact eq_comm
      rw [hblk]; exact hsmall (X.color x₀ y)
  · right
    push Not at hsmall
    obtain ⟨c₂, hc₂_big⟩ := hsmall
    -- Since `X` is a UPCC, it is homogeneous and not a clique, so there are ≥ 2 off-diag colors.
    obtain ⟨hprim, hnot_clq⟩ := X.isUniprimitive_iff.mp hupcc
    obtain ⟨hhom, hconn⟩ := X.isPrimitive_iff.mp hprim
    have hhom' : ∀ x y : V, X.vcolor x = X.vcolor y := X.isHomogeneous_iff.mp hhom
    -- Show `∃ a b u v, a ≠ b ∧ u ≠ v ∧ X.color a b ≠ X.color u v`.
    have htwo_off : ∃ a b u v : V, a ≠ b ∧ u ≠ v ∧ X.color a b ≠ X.color u v := by
      by_contra hall
      push Not at hall
      exact hnot_clq (X.isClique_iff.mpr ⟨hhom, hall⟩)
    obtain ⟨a, b, u, v, hab, huv, hcol_ne⟩ := htwo_off
    -- Transport both off-diagonal colors to start at `x₀` by homogeneity!
    obtain ⟨y₁, hy₁⟩ := X.exists_color_eq_of_vcolor_eq (x := a) (y := b) (u := x₀) (hhom' x₀ a)
    obtain ⟨y₂, hy₂⟩ := X.exists_color_eq_of_vcolor_eq (x := u) (y := v) (u := x₀) (hhom' x₀ u)
    have hx₀y₁ : x₀ ≠ y₁ := fun h ↦ hab (X.diag_sep x₀ a b (h ▸ hy₁))
    have hx₀y₂ : x₀ ≠ y₂ := fun h ↦ huv (X.diag_sep x₀ u v (h ▸ hy₂))
    have hne_col : X.color x₀ y₁ ≠ X.color x₀ y₂ := by rw [hy₁, hy₂]; exact hcol_ne
    -- Hence `Fintype.card V ≥ 3` (since `x₀, y₁, y₂` are distinct).
    have hcard_ge3 : 3 ≤ Fintype.card V := by
      have hy₁y₂ : y₁ ≠ y₂ := fun h ↦ hne_col (by rw [h])
      have hsub : ({x₀, y₁, y₂} : Finset V) ⊆ univ := subset_univ _
      have h3 : #({x₀, y₁, y₂} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hx₀y₁, hx₀y₂]), card_pair hy₁y₂]
      exact h3 ▸ card_le_card hsub
    -- Since `|C(vcolor x₀)| = 1` and `|C(c₂)| > β n ≥ 2`, `c₂ ≠ X.vcolor x₀`.
    have hc₂_ne_diag : c₂ ≠ X.vcolor x₀ := by
      intro h
      have hsub : C c₂ ⊆ {x₀} := by
        intro y hy
        rw [mem_singleton]
        simp only [C, mem_filter, mem_univ, true_and, h] at hy
        exact (X.diag_sep x₀ x₀ y (by simpa [ClassicalCC.vcolor_def] using hy.symm)).symm
      have hle1 : #(C c₂) ≤ 1 := (card_le_card hsub).trans (by simp)
      have hle1' : (#(C c₂) : ℝ) ≤ 1 := by exact_mod_cast hle1
      have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge3
      nlinarith
    -- Pick `cᵢ ≠ c₂`, `cᵢ ≠ X.vcolor x₀` from `{X.color x₀ y₁, X.color x₀ y₂}`.
    have hex_ci : ∃ yᵢ : V, x₀ ≠ yᵢ ∧ X.color x₀ yᵢ ≠ c₂ := by
      by_cases h1 : X.color x₀ y₁ = c₂
      · exact ⟨y₂, hx₀y₂, by rw [← h1]; exact hne_col.symm⟩
      · exact ⟨y₁, hx₀y₁, h1⟩
    obtain ⟨yᵢ, hx₀yᵢ, hci_ne_c₂⟩ := hex_ci
    set cᵢ := X.color x₀ yᵢ with hcᵢ_def
    have hci_ne_diag : cᵢ ≠ X.vcolor x₀ := fun h ↦
      hx₀yᵢ (X.diag_sep x₀ x₀ yᵢ (by simpa [ClassicalCC.vcolor_def] using h.symm))
    -- `C c₂` and `C cᵢ` are disjoint, and `x₀ ∉ C c₂ ∪ C cᵢ`, so `|C cᵢ| < |C c₂| / 2`.
    have hdisj : Disjoint (C c₂) (C cᵢ) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [C, mem_filter, mem_univ, true_and] at hz1 hz2
      exact hci_ne_c₂ (hz2.symm.trans hz1)
    have hCi_small : 2 * #(C cᵢ) < #(C c₂) := by
      have hle : #(C c₂) + #(C cᵢ) ≤ Fintype.card V := by
        rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
      have hreal : (#(C c₂) : ℝ) + (#(C cᵢ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
      have hlt : 2 * (#(C cᵢ) : ℝ) < (#(C c₂) : ℝ) := by nlinarith
      exact_mod_cast hlt
    -- Since `|C c₂| > 2n/3 > n/2`, `c₂` is symmetric (`X.inv c₂ = c₂`). If every `z ∈ C c₂` had
    -- `X.color z yᵢ = c₂`, then `x₀` and `yᵢ` would have the same `c₂`-out-neighborhood `C c₂`,
    -- and every `cᵢ`-edge would preserve the `c₂`-out-neighborhood, contradicting primitivity.
    have hinv_c₂ : X.inv c₂ = c₂ := by
      have hcard_inv : #(C (X.inv c₂)) = #(C c₂) := by
        have h1 : #(C (X.inv c₂)) = X.inDeg c₂ x₀ := by
          rw [X.inDeg_def]
          refine Finset.card_bij (fun y _ ↦ y) ?_ ?_ ?_
          · intro y hy
            simp only [C, mem_filter, mem_univ, true_and] at hy
            exact mem_filter.mpr ⟨mem_univ y, by rw [X.color_swap, hy, X.inv_inv]⟩
          · intro _ _ _ _ h; exact h
          · intro y hy
            simp only [mem_filter, mem_univ, true_and] at hy
            exact ⟨y, mem_filter.mpr ⟨mem_univ y, by rw [X.color_swap, hy]⟩, rfl⟩
        have h2 : #(C c₂) = X.outDeg c₂ x₀ := (X.outDeg_def c₂ x₀).symm
        -- By double counting edges of color `c₂` and homogeneity, `outDeg c₂ x₀ = inDeg c₂ x₀`.
        have hsum : Fintype.card V * X.outDeg c₂ x₀ = Fintype.card V * X.inDeg c₂ x₀ := by
          calc Fintype.card V * X.outDeg c₂ x₀
              = ∑ _a : V, X.outDeg c₂ x₀ := by rw [Finset.sum_const, card_univ, smul_eq_mul]
            _ = ∑ a : V, X.outDeg c₂ a := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [X.outDeg_eq_p, X.outDeg_eq_p, hhom' x₀ a]
            _ = ∑ a : V, ∑ b : V, if X.color a b = c₂ then 1 else 0 := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [X.outDeg_def, Finset.card_filter]
            _ = ∑ b : V, ∑ a : V, if X.color a b = c₂ then 1 else 0 := Finset.sum_comm
            _ = ∑ b : V, X.inDeg c₂ b := by
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [X.inDeg_def, Finset.card_filter]
            _ = ∑ _b : V, X.inDeg c₂ x₀ := by
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [X.inDeg_eq_p, X.inDeg_eq_p, hhom' b x₀]
            _ = Fintype.card V * X.inDeg c₂ x₀ := by rw [Finset.sum_const, card_univ, smul_eq_mul]
        have hVpos : 0 < Fintype.card V := by omega
        have hout_eq_in : X.outDeg c₂ x₀ = X.inDeg c₂ x₀ := Nat.eq_of_mul_eq_mul_left hVpos hsum
        rw [h1, ← hout_eq_in, h2]
      by_contra hne
      have hdisj' : Disjoint (C c₂) (C (X.inv c₂)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [C, mem_filter, mem_univ, true_and] at hz1 hz2
        exact hne (hz2.symm.trans hz1)
      have hle : #(C c₂) + #(C (X.inv c₂)) ≤ Fintype.card V := by
        rw [← card_union_of_disjoint hdisj']; exact card_le_univ _
      have hreal : (#(C c₂) : ℝ) + (#(C (X.inv c₂)) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hle
      have hreal_eq : (#(C (X.inv c₂)) : ℝ) = (#(C c₂) : ℝ) := by exact_mod_cast hcard_inv
      have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge3
      nlinarith
    -- Prove `∃ z ∈ C c₂, X.color z yᵢ ≠ c₂`.
    have hex_ne : ∃ z ∈ C c₂, X.color z yᵢ ≠ c₂ := by
      by_contra hall
      push Not at hall
      -- Every `z ∈ C c₂` has `X.color z yᵢ = c₂`, so `p c₂ c₂ cᵢ = |C c₂|`.
      have hp_eq : X.p c₂ c₂ cᵢ = #(C c₂) := by
        rw [hcᵢ_def, ← X.coherent x₀ yᵢ c₂ c₂]
        congr 1; ext z
        simp only [C, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall z (mem_filter.mpr ⟨mem_univ z, h⟩)⟩⟩
      -- Any two vertices `u, v` with `X.color u v = cᵢ` have the same `c₂`-out-neighborhood!
      have hsame_nbhd : ∀ u v : V, X.color u v = cᵢ →
          (univ.filter fun z : V ↦ X.color u z = c₂) =
          (univ.filter fun z : V ↦ X.color v z = c₂) := by
        intro u v huv
        have hcard_u : #(univ.filter fun z : V ↦ X.color u z = c₂) = #(C c₂) := by
          rw [← X.outDeg_def, X.outDeg_eq_p, hhom' u x₀, ← X.outDeg_eq_p, X.outDeg_def]
        have hcard_v : #(univ.filter fun z : V ↦ X.color v z = c₂) = #(C c₂) := by
          rw [← X.outDeg_def, X.outDeg_eq_p, hhom' v x₀, ← X.outDeg_eq_p, X.outDeg_def]
        have hinter_card : #(univ.filter fun z : V ↦ X.color u z = c₂ ∧ X.color z v = c₂) =
            #(C c₂) := by
          rw [X.coherent u v c₂ c₂, huv, hp_eq]
        have hsub1 : (univ.filter fun z : V ↦ X.color u z = c₂ ∧ X.color z v = c₂) ⊆
            (univ.filter fun z : V ↦ X.color u z = c₂) :=
          fun z hz ↦ mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
        have hsub2 : (univ.filter fun z : V ↦ X.color u z = c₂ ∧ X.color z v = c₂) ⊆
            (univ.filter fun z : V ↦ X.color v z = c₂) := by
          intro z hz
          have hzv : X.color z v = c₂ := (mem_filter.mp hz).2.2
          exact mem_filter.mpr ⟨mem_univ z, by rw [X.color_swap, hzv, hinv_c₂]⟩
        have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
        have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
        exact heq1.symm.trans heq2
      -- Therefore `X.WeakReach cᵢ x₀ w` implies `w` has the same `c₂`-out-neighborhood as `x₀`!
      have hreach_nbhd : ∀ w : V, X.WeakReach cᵢ x₀ w →
          (univ.filter fun z : V ↦ X.color w z = c₂) = C c₂ := by
        intro w hw
        rw [X.weakReach_def] at hw
        induction hw with
        | refl => rfl
        | @tail a b _ hstep ih =>
          simp only [mem_insert, mem_singleton] at hstep
          rcases hstep with hab | hab
          · rw [← hsame_nbhd a b hab, ih]
          · have hba : X.color b a = cᵢ := by rw [X.color_swap, hab, X.inv_inv]
            rw [hsame_nbhd b a hba, ih]
      -- Pick any `z₀ ∈ C c₂`. By primitivity, `X.WeakReach cᵢ x₀ z₀`.
      have hC₂_ne : (C c₂).Nonempty := by
        rw [← card_pos]
        have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge3
        have : (2 : ℝ) < (#(C c₂) : ℝ) := by nlinarith
        have : 2 < #(C c₂) := by exact_mod_cast this
        omega
      obtain ⟨z₀, hz₀⟩ := hC₂_ne
      have hreach := hconn cᵢ ⟨x₀, yᵢ, hx₀yᵢ, rfl⟩ x₀ z₀
      have hnb := hreach_nbhd z₀ hreach
      have hz₀_in : z₀ ∈ univ.filter fun z : V ↦ X.color z₀ z = c₂ := by
        rw [hnb]; exact hz₀
      simp only [mem_filter, mem_univ, true_and] at hz₀_in
      have hz₀_vc : c₂ = X.vcolor z₀ := by rw [ClassicalCC.vcolor_def]; exact hz₀_in.symm
      exact hc₂_ne_diag (hz₀_vc.trans (hhom' z₀ x₀))
    obtain ⟨z, hzC₂, hzyᵢ_ne⟩ := hex_ne
    set cⱼ := X.color z yᵢ with hcⱼ_def
    refine ⟨c₂, cᵢ, cⱼ, hc₂_ne_diag, hci_ne_diag, hci_ne_c₂, hc₂_big, hCi_small, ?_⟩
    dsimp only
    let V₁ := univ.filter fun y : V ↦ X.color x₀ y = c₂
    let V₂ := univ.filter fun y : V ↦ X.color x₀ y = cᵢ
    let E : V₁ → V₂ → Prop := fun u v ↦ X.color u.1 v.1 = cⱼ
    have hsemi : IsSemiregular E := by
      rw [isSemiregular_iff]
      refine ⟨X.p cⱼ (X.inv cᵢ) (X.inv c₂), X.p c₂ cⱼ cᵢ, ?_, ?_⟩
      · intro ⟨u, hu⟩
        have hux : X.color u x₀ = X.inv c₂ := by
          rw [X.color_swap, (mem_filter.mp hu).2]
        rw [nbhdLeft, ← hux, ← X.coherent u x₀ cⱼ (X.inv cᵢ)]
        refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
        · intro ⟨v, hv⟩ hve
          simp only [mem_filter, mem_univ, true_and, E] at hve ⊢
          exact ⟨hve, by rw [X.color_swap, (mem_filter.mp hv).2]⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          have hvV₂ : v ∈ V₂ := mem_filter.mpr ⟨mem_univ v, by rw [X.color_swap, hv.2, X.inv_inv]⟩
          exact ⟨⟨v, hvV₂⟩, mem_filter.mpr ⟨mem_univ _, hv.1⟩, rfl⟩
      · intro ⟨v, hv⟩
        have hxv : X.color x₀ v = cᵢ := (mem_filter.mp hv).2
        rw [nbhdRight, ← hxv, ← X.coherent x₀ v c₂ cⱼ]
        refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
        · intro ⟨u, hu⟩ hue
          simp only [mem_filter, mem_univ, true_and, E] at hue ⊢
          exact ⟨(mem_filter.mp hu).2, hue⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨⟨u, mem_filter.mpr ⟨mem_univ u, hu.1⟩⟩, mem_filter.mpr ⟨mem_univ _, hu.2⟩, rfl⟩
    have hnt : IsNontrivialBipartite E := by
      rw [isNontrivialBipartite_iff]
      refine ⟨⟨⟨z, hzC₂⟩, ⟨yᵢ, mem_filter.mpr ⟨mem_univ yᵢ, rfl⟩⟩, rfl⟩, ?_⟩
      -- Since `cⱼ ≠ c₂`, `X.inDeg cⱼ yᵢ = |C(X.inv cⱼ)| < |C c₂|`, so some `u ∈ V₁` has `¬ E u yᵢ`.
      have hinv_ne : X.inv cⱼ ≠ c₂ := fun h ↦ hzyᵢ_ne (by rw [← X.inv_inv cⱼ, h, hinv_c₂])
      have hdeg_lt : X.inDeg cⱼ yᵢ < #V₁ := by
        have hcard_eq : X.inDeg cⱼ yᵢ = #(C (X.inv cⱼ)) := by
          rw [X.inDeg_eq_p, hhom' yᵢ x₀, ← X.inDeg_eq_p, X.inDeg_def]
          refine Finset.card_bij (fun u _ ↦ u) ?_ ?_ ?_
          · intro u hu
            simp only [mem_filter, mem_univ, true_and] at hu
            exact mem_filter.mpr ⟨mem_univ u, by rw [X.color_swap, hu]⟩
          · intro _ _ _ _ h; exact h
          · intro u hu
            simp only [C, mem_filter, mem_univ, true_and] at hu
            exact ⟨u, mem_filter.mpr ⟨mem_univ u, by rw [X.color_swap, hu, X.inv_inv]⟩, rfl⟩
        rw [hcard_eq]
        have hdisj' : Disjoint (C c₂) (C (X.inv cⱼ)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [C, mem_filter, mem_univ, true_and] at hu1 hu2
          exact hinv_ne (hu2.symm.trans hu1)
        have hle : #(C c₂) + #(C (X.inv cⱼ)) ≤ Fintype.card V := by
          rw [← card_union_of_disjoint hdisj']; exact card_le_univ _
        have hreal : (#(C c₂) : ℝ) + (#(C (X.inv cⱼ)) : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast hle
        have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge3
        have hlt : (#(C (X.inv cⱼ)) : ℝ) < (#(C c₂) : ℝ) := by nlinarith
        exact_mod_cast hlt
      have hex_non : (V₁.filter fun u ↦ ¬ X.color u yᵢ = cⱼ).Nonempty := by
        rw [← card_pos]
        have hadd := card_filter_add_card_filter_not (s := V₁) (fun u ↦ X.color u yᵢ = cⱼ)
        have hsub : (V₁.filter fun u ↦ X.color u yᵢ = cⱼ) ⊆
            (univ.filter fun u : V ↦ X.color u yᵢ = cⱼ) :=
          fun u hu ↦ mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
        have hle : #(V₁.filter fun u ↦ X.color u yᵢ = cⱼ) ≤ X.inDeg cⱼ yᵢ := by
          rw [X.inDeg_def]; exact card_le_card hsub
        omega
      obtain ⟨u, hu⟩ := hex_non
      rw [mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, ⟨yᵢ, mem_filter.mpr ⟨mem_univ yᵢ, rfl⟩⟩, hu.2⟩
    exact ⟨hsemi, hnt, fun T hT ↦ prop_semiregular_defect E hsemi hnt hT⟩

/-! ### Section 7.6: Block Contraction (`lem:contracting`, `lem:imprimitive`) -/

/-- **Lemma `lem:contracting` (Contracting blocks).** Let `V₁` and `V₂` be finite sets, let
`B : Fin m → Finset V₂` be a partition of `V₂` into `m` blocks, and let `c : V₁ → V₂ → ι` be a
pair coloring such that:
- for a dominant color `j` with `∀ y ∈ V₂, 2 * #{x ∈ V₁ | c x y = j} > |V₁|`, every block `B i`
  has a subset `C i ⊆ V₁` of size `2 * #(C i) > |V₁|` whose vertices are pairwise twins in
  `(V₁, B i; c · · = j)`;
- for a second color `h ≠ j` that occurs between `V₁` and `V₂`, the contracted bipartite graph
  `Y(x, i) ↔ ∃ y ∈ B i, c x y = h` on `(V₁, Fin m)` is semiregular.
Then `Y` is nontrivial and has relative symmetry defect `≥ 1/2` in `V₁`. -/
theorem lem_contracting {V₁ V₂ ι : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq ι]
    {m : ℕ} (B : Fin m → Finset V₂) (c : V₁ → V₂ → ι) {j h : ι} (hjh : h ≠ j)
    (hdom : ∀ y : V₂, Fintype.card V₁ < 2 * #(univ.filter fun x : V₁ ↦ c x y = j))
    (htwin : ∀ i : Fin m, ∃ C : Finset V₁, Fintype.card V₁ < 2 * #C ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ y ∈ B i, c x₁ y = j ↔ c x₂ y = j)
    (hocc : ∃ (x : V₁) (i : Fin m) (y : V₂), y ∈ B i ∧ c x y = h)
    [DecidableRel (fun (x : V₁) (i : Fin m) ↦ ∃ y ∈ B i, c x y = h)]
    (hsemi : IsSemiregular (fun (x : V₁) (i : Fin m) ↦ ∃ y ∈ B i, c x y = h)) :
    IsNontrivialBipartite (fun (x : V₁) (i : Fin m) ↦ ∃ y ∈ B i, c x y = h) ∧
    ∀ T : Finset V₁,
      IsDefectSet (bipAutLeft (fun (x : V₁) (i : Fin m) ↦ ∃ y ∈ B i, c x y = h)) T →
      Fintype.card V₁ ≤ 2 * #T := by
  classical
  let Y : V₁ → Fin m → Prop := fun x i ↦ ∃ y ∈ B i, c x y = h
  have hnt : IsNontrivialBipartite Y := by
    rw [isNontrivialBipartite_iff]
    obtain ⟨x₀, i₀, y₀, hy₀, hxy₀⟩ := hocc
    refine ⟨⟨x₀, i₀, y₀, hy₀, hxy₀⟩, ?_⟩
    obtain ⟨C, hC_big, hC_tw⟩ := htwin i₀
    have hC_ne : C.Nonempty := card_pos.mp (by omega)
    obtain ⟨x₁, hx₁C⟩ := hC_ne
    refine ⟨x₁, i₀, ?_⟩
    rintro ⟨y, hyB, hxy_h⟩
    have hdisj : Disjoint C (univ.filter fun x : V₁ ↦ c x y = j) := by
      rw [Finset.disjoint_left]
      intro x hxC hxj
      rw [mem_filter] at hxj
      have := (hC_tw x hxC x₁ hx₁C y hyB).mp hxj.2
      exact hjh (hxy_h.symm.trans this)
    have hle : #C + #(univ.filter fun x : V₁ ↦ c x y = j) ≤ Fintype.card V₁ := by
      rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
    have hdom_y := hdom y
    omega
  exact ⟨hnt, fun T hT ↦ prop_semiregular_defect Y hsemi hnt hT⟩

/-! ### Section 7.10: Trace Observation (`obs:trace`, `cor:johnson-individualize`) -/

/-- **Observation `obs:trace`.** Let `H` be a `t`-uniform hypergraph on `Γ` and `S ⊆ Γ` a set
whose complement `Sᶜ` is strongly symmetrical in `H`. Then whether a `t`-subset `E ⊆ Γ` belongs
to `H` depends only on its trace `E ∩ S`: if `E₁, E₂ ⊆ Γ` have `#E₁ = #E₂ = t` and
`E₁ ∩ S = E₂ ∩ S`, then `E₁ ∈ H ↔ E₂ ∈ H`. -/
theorem obs_trace {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {t : ℕ} {H : Finset (Finset Γ)} {S : Finset Γ}
    (hSym : StronglySymmetrical (hypAut H) Sᶜ)
    {E₁ E₂ : Finset Γ} (hE₁ : #E₁ = t) (hE₂ : #E₂ = t)
    (htrace : E₁ ∩ S = E₂ ∩ S) :
    E₁ ∈ H ↔ E₂ ∈ H := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ A B : Finset Γ, #A = t → #B = t →
      A ∩ S = B ∩ S → #((A \ S) \ (B \ S)) = n → (A ∈ H ↔ B ∈ H) from
    hgen _ E₁ E₂ hE₁ hE₂ htrace rfl
  intro n
  induction n with
  | zero =>
    intro A B hA hB htr h0
    have hcard_sdiff : #(A \ S) = #(B \ S) := by
      have h1 := card_sdiff_add_card_inter A S
      have h2 := card_sdiff_add_card_inter B S
      rw [hA, htr] at h1
      rw [hB] at h2
      omega
    have hsub : A \ S ⊆ B \ S := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
    have hsdiff_eq : A \ S = B \ S := eq_of_subset_of_card_le hsub hcard_sdiff.ge
    have hAB : A = B := by
      rw [← sdiff_union_inter A S, ← sdiff_union_inter B S, hsdiff_eq, htr]
    rw [hAB]
  | succ k ih =>
    intro A B hA hB htr hk
    have hcard_sdiff : #(A \ S) = #(B \ S) := by
      have h1 := card_sdiff_add_card_inter A S
      have h2 := card_sdiff_add_card_inter B S
      rw [hA, htr] at h1
      rw [hB] at h2
      omega
    have hdiff_eq' : #((A \ S) \ (B \ S)) = #((B \ S) \ (A \ S)) := by
      have h1 := card_sdiff_add_card_inter (A \ S) (B \ S)
      have h2 := card_sdiff_add_card_inter (B \ S) (A \ S)
      rw [inter_comm] at h2
      omega
    obtain ⟨a, ha_mem⟩ := card_pos.mp (by omega : 0 < #((A \ S) \ (B \ S)))
    obtain ⟨b, hb_mem⟩ := card_pos.mp (by omega : 0 < #((B \ S) \ (A \ S)))
    have ha := mem_sdiff.mp ha_mem
    have hb := mem_sdiff.mp hb_mem
    have ha1 := mem_sdiff.mp ha.1
    have hb1 := mem_sdiff.mp hb.1
    have hab : a ≠ b := fun h ↦ hb.2 (h ▸ ha.1)
    have haSc : a ∈ Sᶜ := mem_compl.mpr ha1.2
    have hbSc : b ∈ Sᶜ := mem_compl.mpr hb1.2
    have hswap_mem : swap a b ∈ hypAut H :=
      (strongTwins_iff.mp ((stronglySymmetrical_def _).mp hSym |>.2 a haSc b hbSc hab)).2
    have hA_eq : A ∈ H ↔ A.image (swap a b) ∈ H := ((mem_hypAut.mp hswap_mem) A).symm
    rw [hA_eq]
    have hA'_card : #(A.image (swap a b)) = t := by
      rw [card_image_of_injective _ (swap a b).injective, hA]
    have hA'_tr : A.image (swap a b) ∩ S = B ∩ S := by
      rw [← htr]
      ext z
      simp only [mem_inter, mem_image]
      constructor
      · rintro ⟨⟨w, hwA, rfl⟩, hswS⟩
        have hwa : w ≠ a := fun h ↦ hb1.2 (by rwa [h, swap_apply_left] at hswS)
        have hwb : w ≠ b := fun h ↦ ha1.2 (by rwa [h, swap_apply_right] at hswS)
        rw [swap_apply_of_ne_of_ne hwa hwb] at hswS ⊢
        exact ⟨hwA, hswS⟩
      · rintro ⟨hzA, hzS⟩
        have hza : z ≠ a := fun h ↦ ha1.2 (h ▸ hzS)
        have hzb : z ≠ b := fun h ↦ hb1.2 (h ▸ hzS)
        exact ⟨⟨z, hzA, swap_apply_of_ne_of_ne hza hzb⟩, hzS⟩
    have hA'_sdiff : (A.image (swap a b) \ S) \ (B \ S) = ((A \ S) \ (B \ S)).erase a := by
      ext z
      simp only [mem_sdiff, mem_erase, mem_image]
      constructor
      · rintro ⟨⟨⟨w, hwA, rfl⟩, hswS⟩, hnotB⟩
        have hwb : w ≠ b := fun h ↦ hb.2 (mem_sdiff.mpr ⟨h ▸ hwA, hb1.2⟩)
        by_cases hwa : w = a
        · subst hwa; rw [swap_apply_left] at hnotB
          exact (hnotB ⟨hb1.1, hb1.2⟩).elim
        · rw [swap_apply_of_ne_of_ne hwa hwb] at hswS hnotB ⊢
          exact ⟨hwa, ⟨hwA, hswS⟩, hnotB⟩
      · rintro ⟨hza, ⟨hzA, hzS⟩, hnotB⟩
        have hzb : z ≠ b := fun h ↦ hnotB ⟨h ▸ hb1.1, hzS⟩
        refine ⟨⟨⟨z, hzA, swap_apply_of_ne_of_ne hza hzb⟩, hzS⟩, hnotB⟩
    have hA'_card_k : #((A.image (swap a b) \ S) \ (B \ S)) = k := by
      rw [hA'_sdiff, card_erase_of_mem ha_mem, hk]; omega
    exact ih (A.image (swap a b)) B hA'_card hB hA'_tr hA'_card_k

/-- **Corollary `cor:johnson-individualize`.** If a bipartite graph `X` on `(V₁, powersetCard t Γ)`
has no twins in `V₁`, and `S(v) ⊆ Γ` is a defect set for the neighborhood hypergraph `H(v)` of
`v ∈ V₁`, then any vertex `v' ∈ V₁` whose neighborhood hypergraph `H(v')` has the same trace on
`S(v)` and also has `S(v)ᶜ` strongly symmetrical must equal `v`. -/
theorem cor_johnson_individualize {V₁ Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {t : ℕ} (H : V₁ → Finset (Finset Γ))
    (hunif : ∀ v : V₁, ∀ E ∈ H v, #E = t)
    (hnotwins : ∀ v₁ v₂ : V₁, H v₁ = H v₂ → v₁ = v₂)
    {v v' : V₁} {S : Finset Γ}
    (hSym_v : StronglySymmetrical (hypAut (H v)) Sᶜ)
    (hSym_v' : StronglySymmetrical (hypAut (H v')) Sᶜ)
    (htrace : ∀ E : Finset Γ, #E = t →
      ((∃ E' ∈ H v, E' ∩ S = E ∩ S) ↔ (∃ E' ∈ H v', E' ∩ S = E ∩ S))) :
    v = v' := by
  apply hnotwins
  ext E
  constructor
  · intro hEv
    have hEt : #E = t := hunif v E hEv
    obtain ⟨E', hE'v', htr⟩ := (htrace E hEt).mp ⟨E, hEv, rfl⟩
    exact (obs_trace hSym_v' hEt (hunif v' E' hE'v') htr.symm).mpr hE'v'
  · intro hEv'
    have hEt : #E = t := hunif v' E hEv'
    obtain ⟨E', hE'v, htr⟩ := (htrace E hEt).mpr ⟨E, hEv', rfl⟩
    exact (obs_trace hSym_v hEt (hunif v E' hE'v) htr.symm).mpr hE'v

/-! ### Section 7.3: UPCC Split-or-Johnson and Extended Design Lemma -/

/-- Lifting a `G_W`-invariant Johnson scheme on `W' ⊆ W` to a `G`-invariant Johnson scheme on
`W'.image Subtype.val ⊆ Ω`. -/
private theorem lift_johnsonScheme_of_subset {Ω : Type*} [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {W : Finset Ω}
    (hW_inv : ∀ g ∈ G, ∀ x : Ω, g x ∈ W ↔ x ∈ W)
    {W' : Finset {x // x ∈ W}} {m t : ℕ}
    (hJ : IsJohnsonSchemeOn (restrictPermSubgroup G W hW_inv) W' m t) :
    IsJohnsonSchemeOn G (W'.image Subtype.val) m t := by
  rcases hJ with ⟨ht2, h2tm, hW'_inv, e, he_adj⟩
  have hW''_inv : ∀ g ∈ G, ∀ x : Ω, g x ∈ W'.image Subtype.val ↔ x ∈ W'.image Subtype.val := by
    intro g hg x
    let σ : Perm {y // y ∈ W} :=
      { toFun := fun y ↦ ⟨g y.1, (hW_inv g hg y.1).mpr y.2⟩
        invFun := fun y ↦ ⟨g⁻¹ y.1, (hW_inv g⁻¹ (G.inv_mem hg) y.1).mpr y.2⟩
        left_inv := fun y ↦ Subtype.ext (g.symm_apply_apply y.1)
        right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.1) }
    have hσ : σ ∈ restrictPermSubgroup G W hW_inv := ⟨g, hg, fun _ ↦ rfl⟩
    constructor
    · intro hgx
      obtain ⟨u, hu, hu_eq⟩ := mem_image.mp hgx
      have hxW : x ∈ W := (hW_inv g hg x).mp (hu_eq ▸ u.2)
      have hσx : σ ⟨x, hxW⟩ = u := Subtype.ext hu_eq.symm
      have hxW' : ⟨x, hxW⟩ ∈ W' := (hW'_inv σ hσ ⟨x, hxW⟩).mp (hσx.symm ▸ hu)
      exact mem_image.mpr ⟨⟨x, hxW⟩, hxW', rfl⟩
    · intro hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      have hσu : σ u ∈ W' := (hW'_inv σ hσ u).mpr hu
      exact mem_image.mpr ⟨σ u, hσu, rfl⟩
  let f : {y // y ∈ W'.image Subtype.val} ≃ {u : {x // x ∈ W} // u ∈ W'} :=
    Equiv.ofBijective
      (fun x ↦ ⟨⟨x.1, by
        obtain ⟨u, _, hu_eq⟩ := mem_image.mp x.2; exact hu_eq ▸ u.2⟩, by
        obtain ⟨u, hu, hu_eq⟩ := mem_image.mp x.2
        convert hu using 1; exact Subtype.ext hu_eq.symm⟩)
      ⟨fun a b h ↦ Subtype.ext (congrArg (fun z : {u : {x // x ∈ W} // u ∈ W'} ↦ z.1.1) h),
       fun ⟨u, hu⟩ ↦ ⟨⟨u.1, mem_image_of_mem Subtype.val hu⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
  refine ⟨ht2, h2tm, hW''_inv, f.trans e, fun g hg x y ↦ ?_⟩
  let σ : Perm {z // z ∈ W} :=
    { toFun := fun z ↦ ⟨g z.1, (hW_inv g hg z.1).mpr z.2⟩
      invFun := fun z ↦ ⟨g⁻¹ z.1, (hW_inv g⁻¹ (G.inv_mem hg) z.1).mpr z.2⟩
      left_inv := fun z ↦ Subtype.ext (g.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (g.apply_symm_apply z.1) }
  have hσ : σ ∈ restrictPermSubgroup G W hW_inv := ⟨g, hg, fun _ ↦ rfl⟩
  have hfx : f ⟨g x.1, (hW''_inv g hg x.1).mpr x.2⟩ =
      ⟨σ (f x).1, (hW'_inv σ hσ (f x).1).mpr (f x).2⟩ := Subtype.ext (Subtype.ext rfl)
  have hfy : f ⟨g y.1, (hW''_inv g hg y.1).mpr y.2⟩ =
      ⟨σ (f y).1, (hW'_inv σ hσ (f y).1).mpr (f y).2⟩ := Subtype.ext (Subtype.ext rfl)
  simp only [Equiv.trans_apply, hfx, hfy]
  exact he_adj σ hσ (f x) (f y)

/-- **Theorem `thm:UPCC` (reduction from Theorem `thm:bipartite`).** Assuming Bipartite
Split-or-Johnson (`thm:bipartite`) holds for nontrivial semiregular bipartite graphs `(V₁, V₂)`
with `|V₂| < α |V₁|` and symmetry defect `≥ 1 - α` (producing a `G`-invariant outcome for any
subgroup `G ≤ Perm V₁` preserving `E` via its action on `(V₁, V₂)`), UPCC Split-or-Johnson
(`thm:UPCC`) holds for every UPCC `X` and `2/3 ≤ β < 1`, relative to individualizing `x₀`. -/
theorem thm_UPCC_of_bipartite {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (X : ClassicalCC V ι) (hupcc : X.IsUniprimitive) {β : ℝ} (hβ : (2 / 3 : ℝ) ≤ β)
    (x₀ : V)
    (hbip : ∀ (V₁ V₂ : Finset V) (E : V₁ → V₂ → Prop) [DecidableRel E]
      (G₁ : Subgroup (Perm V₁)) (α : ℝ),
      (2 / 3 : ℝ) ≤ α → α < 1 →
      (#V₂ : ℝ) < α * (#V₁ : ℝ) →
      IsSemiregular E → IsNontrivialBipartite E →
      (∀ T : Finset V₁, IsDefectSet (bipAutLeft E) T → (1 - α) * (#V₁ : ℝ) ≤ #T) →
      (∀ g ∈ G₁, ∃ τ : Perm V₂, ∀ u v, E (g u) (τ v) ↔ E u v) →
      SplitOrJohnsonOutcome G₁ α) :
    SplitOrJohnsonOutcome (X.ccAut ⊓ fixingSubgroup (Perm V) ({x₀} : Set V)) β := by
  classical
  set G₀ : Subgroup (Perm V) := X.ccAut ⊓ fixingSubgroup (Perm V) ({x₀} : Set V)
  rcases lem_UPCC_to_bipartite X hupcc hβ x₀ with hpart | ⟨c₂, cᵢ, cⱼ, -, -, -, hc₂_big, hCi_small,
      hsemi, hnt, hdef⟩
  · exact Or.inl hpart
  · set V₁ : Finset V := univ.filter fun y : V ↦ X.color x₀ y = c₂
    set V₂ : Finset V := univ.filter fun y : V ↦ X.color x₀ y = cᵢ
    let E : V₁ → V₂ → Prop := fun u v ↦ X.color u.1 v.1 = cⱼ
    have hV₁_inv : ∀ g ∈ G₀, ∀ y : V, g y ∈ V₁ ↔ y ∈ V₁ := by
      intro g ⟨hg_cc, hg_fix⟩ y
      have hgx₀ : g x₀ = x₀ := hg_fix ⟨x₀, Set.mem_singleton x₀⟩
      have hcol : X.color x₀ (g y) = X.color x₀ y := by
        calc X.color x₀ (g y) = X.color (g x₀) (g y) := by rw [hgx₀]
          _ = X.color x₀ y := (X.mem_ccAut.mp hg_cc) x₀ y
      simp only [V₁, mem_filter, mem_univ, true_and, hcol]
    have hV₂_inv : ∀ g ∈ G₀, ∀ y : V, g y ∈ V₂ ↔ y ∈ V₂ := by
      intro g ⟨hg_cc, hg_fix⟩ y
      have hgx₀ : g x₀ = x₀ := hg_fix ⟨x₀, Set.mem_singleton x₀⟩
      have hcol : X.color x₀ (g y) = X.color x₀ y := by
        calc X.color x₀ (g y) = X.color (g x₀) (g y) := by rw [hgx₀]
          _ = X.color x₀ y := (X.mem_ccAut.mp hg_cc) x₀ y
      simp only [V₂, mem_filter, mem_univ, true_and, hcol]
    have hG₁_pres : ∀ σ ∈ restrictPermSubgroup G₀ V₁ hV₁_inv,
        ∃ τ : Perm V₂, ∀ u v, E (σ u) (τ v) ↔ E u v := by
      rintro σ ⟨g, hg, hσ⟩
      let τ : Perm V₂ :=
        { toFun := fun v ↦ ⟨g v.1, (hV₂_inv g hg v.1).mpr v.2⟩
          invFun := fun v ↦ ⟨g⁻¹ v.1, (hV₂_inv g⁻¹ (G₀.inv_mem hg) v.1).mpr v.2⟩
          left_inv := fun v ↦ Subtype.ext (g.symm_apply_apply v.1)
          right_inv := fun v ↦ Subtype.ext (g.apply_symm_apply v.1) }
      refine ⟨τ, fun u v ↦ ?_⟩
      simp only [E, hσ u]
      change X.color (g u.1) (g v.1) = cⱼ ↔ X.color u.1 v.1 = cⱼ
      rw [(X.mem_ccAut.mp hg.1) u.1 v.1]
    have hV₁_pos : (0 : ℝ) < (#V₁ : ℝ) := by
      have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ β * (Fintype.card V : ℝ) := mul_nonneg (by linarith) hV_nonneg
      linarith
    set α : ℝ := β * (Fintype.card V : ℝ) / (#V₁ : ℝ) with hα_def
    have hα_lt1 : α < 1 := (div_lt_one hV₁_pos).mpr hc₂_big
    have hα_ge_β : β ≤ α := by
      rw [hα_def, le_div_iff₀ hV₁_pos]
      have hle : (#V₁ : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ V₁
      nlinarith
    have hα_ge : (2 / 3 : ℝ) ≤ α := le_trans hβ hα_ge_β
    have hV₂_lt : (#V₂ : ℝ) < α * (#V₁ : ℝ) := by
      have h1 : 2 * (#V₂ : ℝ) < (#V₁ : ℝ) := by exact_mod_cast hCi_small
      nlinarith
    have hdef_α : ∀ T : Finset V₁, IsDefectSet (bipAutLeft E) T → (1 - α) * (#V₁ : ℝ) ≤ #T := by
      intro T hT
      have h1 := hdef T hT
      rw [Fintype.card_coe] at h1
      have h1' : (#V₁ : ℝ) ≤ 2 * (#T : ℝ) := by exact_mod_cast h1
      nlinarith
    have hout := hbip V₁ V₂ E (restrictPermSubgroup G₀ V₁ hV₁_inv) α
      hα_ge hα_lt1 hV₂_lt hsemi hnt hdef_α hG₁_pres
    have hmul : α * (#V₁ : ℝ) = β * (Fintype.card V : ℝ) := div_mul_cancel₀ _ hV₁_pos.ne'
    rcases hout with ⟨C, _, P, _, hP_inv, hP⟩ | ⟨W, m, t, hW_size, hJ⟩
    · left
      exact lift_alphaPartition_of_subset hV₁_inv (by linarith) (le_of_lt hc₂_big)
        (le_of_eq hmul) P hP_inv hP
    · right
      let W' : Finset V := W.image Subtype.val
      have hW'_card : #W' = #W := card_image_of_injective W Subtype.val_injective
      refine ⟨W', m, t, ?_, lift_johnsonScheme_of_subset hV₁_inv hJ⟩
      rw [hW'_card]
      rw [Fintype.card_coe] at hW_size
      linarith

/-- **Theorem `thm:extended-design` (Extended Design Lemma — reduction from `thm:UPCC`).** Let
`3/4 ≤ α < 1`, `2 ≤ k`, `2 * k ≤ |Ω|`, and let `R` be a `k`-ary relational structure on `Ω` with
relative strong symmetry defect `≥ 1 - α`. Combining the Design Lemma (`thm_design`) and UPCC
Split-or-Johnson (`thm:UPCC`) yields an individualized set `S ⊆ Ω` (`|S| ≤ k`) and a
`(relAut R ⊓ fixingSubgroup (Perm Ω) S)`-invariant Split-or-Johnson outcome at threshold `α`. -/
theorem thm_extended_design {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    {R : I → Set (Fin k → Ω)} (WLS : KDimWLSystem k R)
    {α : ℝ} (hα : (3 / 4 : ℝ) ≤ α) (hkn : 2 * k ≤ Fintype.card Ω)
    (hdefect : ∀ U : Finset Ω, StronglySymmetrical (relAut R) U →
      (#U : ℝ) ≤ α * (Fintype.card Ω : ℝ))
    (hUPCC : ∀ (W : Finset Ω) (ι : Type) [DecidableEq ι] (X : ClassicalCC W ι),
      X.IsUniprimitive → ∀ (β : ℝ) (x₀ : W), (2 / 3 : ℝ) ≤ β → β < 1 →
        SplitOrJohnsonOutcome (X.ccAut ⊓ fixingSubgroup (Perm W) ({x₀} : Set W)) β) :
    ∃ S : Finset Ω, #S ≤ k ∧
      SplitOrJohnsonOutcome (relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω)) α := by
  classical
  have hk := WLS.hk
  have hdl := (designLemmaOutcome_iff WLS α).mp (thm_design WLS (by linarith) hkn hdefect)
  obtain ⟨S, hSk, hpart | ⟨c, hc_size, hc_upcc⟩⟩ := hdl
  · exact ⟨S, by omega, Or.inl hpart⟩
  · set W := (WLS.skel S).vcolorClass c with hW_def
    have hW_inv : ∀ g ∈ relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω),
        ∀ x : Ω, g x ∈ W ↔ x ∈ W := by
      intro g hg x
      have hg_cc : g ∈ (WLS.skel S).ccAut := WLS.skel_invariant S hg
      simp only [hW_def, ClassicalCC.mem_vcolorClass, ClassicalCC.vcolor_def]
      rw [((WLS.skel S).mem_ccAut.mp hg_cc) x x]
    by_cases heq : (#W : ℝ) = α * (Fintype.card Ω : ℝ)
    · -- If `|W| = α n` exactly, `(W, Ω \ W)` is already a colored `α`-partition of `Ω`!
      refine ⟨S, by omega, Or.inl ?_⟩
      let P : ColoredPartition Ω Bool :=
        { color := fun x ↦ decide (x ∈ W)
          equiv :=
            { r := fun x y ↦ decide (x ∈ W) = decide (y ∈ W)
              iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
          color_eq_of_rel := fun h ↦ h }
      have hP_inv : P.IsInvariantUnder (relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω)) := by
        rw [ColoredPartition.isInvariantUnder_iff]
        intro g hg
        exact ⟨fun x ↦ by simp [P, hW_inv g hg], fun x y ↦ by simp [P, hW_inv g hg]⟩
      refine ⟨Bool, inferInstance, P, inferInstance, hP_inv,
        (ColoredPartition.isAlphaPartition_iff P α).mpr
          ⟨(ColoredPartition.isAdmissible_iff P).mpr ?_, ?_⟩⟩
      · intro x hx
        have hblk : P.blockOf x = P.colorClass (P.color x) := by
          ext y
          simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P]
          exact eq_comm
        rw [hblk]; exact hx
      · intro x
        have hblk : P.blockOf x = P.colorClass (P.color x) := by
          ext y
          simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P]
          exact eq_comm
        rw [hblk]
        by_cases hxW : x ∈ W
        · have hc : P.colorClass (P.color x) = W := by
            ext y; simp [ColoredPartition.mem_colorClass, P, hxW]
          rw [hc, heq]
        · have hc : P.colorClass (P.color x) = Wᶜ := by
            ext y; simp [ColoredPartition.mem_colorClass, P, hxW]
          rw [hc, card_compl, Nat.cast_sub (card_le_univ W)]
          have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
          nlinarith
    · -- Otherwise `|W| > α n`, so `β := α n / |W|` satisfies `2/3 ≤ 3/4 ≤ α ≤ β < 1`.
      have hW_gt : α * (Fintype.card Ω : ℝ) < (#W : ℝ) := lt_of_le_of_ne hc_size (Ne.symm heq)
      have hW_pos : (0 : ℝ) < (#W : ℝ) := by
        have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hW_ne : W.Nonempty := card_pos.mp (by exact_mod_cast hW_pos)
      obtain ⟨x₀_val, hx₀_mem⟩ := hW_ne
      let x₀ : {x // x ∈ W} := ⟨x₀_val, hx₀_mem⟩
      set β : ℝ := α * (Fintype.card Ω : ℝ) / (#W : ℝ) with hβ_def
      have hβ_lt1 : β < 1 := (div_lt_one hW_pos).mpr hW_gt
      have hβ_ge_α : α ≤ β := by
        rw [hβ_def, le_div_iff₀ hW_pos]
        have hle : (#W : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast card_le_univ W
        nlinarith
      have hβ_ge : (2 / 3 : ℝ) ≤ β := by linarith
      have hmul : β * (#W : ℝ) = α * (Fintype.card Ω : ℝ) := div_mul_cancel₀ _ hW_pos.ne'
      let S' : Finset Ω := insert x₀_val S
      have hS'_card : #S' ≤ k := by
        calc #S' ≤ #S + 1 := card_insert_le x₀_val S
          _ ≤ k := by omega
      let X_W := (WLS.skel S).induce W (fun _ hx _ hy ↦ by
        rw [hW_def, ClassicalCC.mem_vcolorClass] at hx ⊢; exact hy.trans hx)
      have hW_inv' : ∀ g ∈ relAut R ⊓ fixingSubgroup (Perm Ω) (S' : Set Ω),
          ∀ x : Ω, g x ∈ W ↔ x ∈ W := fun g hg x ↦
        hW_inv g ⟨hg.1, fun ⟨s, hs⟩ ↦ hg.2 ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs)⟩⟩ x
      have hsub_aut :
          restrictPermSubgroup (relAut R ⊓ fixingSubgroup (Perm Ω) (S' : Set Ω)) W hW_inv' ≤
            X_W.ccAut ⊓ fixingSubgroup (Perm W) ({x₀} : Set W) := by
        rintro σ ⟨g, ⟨hgR, hgS'⟩, hσ⟩
        have hgS : g ∈ fixingSubgroup (Perm Ω) (S : Set Ω) := fun ⟨s, hs⟩ ↦
          hgS' ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs)⟩
        have hg_cc : g ∈ (WLS.skel S).ccAut := WLS.skel_invariant S ⟨hgR, hgS⟩
        refine ⟨X_W.mem_ccAut.mpr fun a b ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · apply Subtype.ext
          rw [ClassicalCC.induce_color_val, ClassicalCC.induce_color_val, hσ a, hσ b]
          exact ((WLS.skel S).mem_ccAut.mp hg_cc) a.1 b.1
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          apply Subtype.ext
          rw [Perm.smul_def, hσ x₀]
          exact hgS' ⟨x₀_val, Finset.mem_coe.mpr (Finset.mem_insert_self x₀_val S)⟩
      have hout := hUPCC W _ X_W hc_upcc β x₀ hβ_ge hβ_lt1
      refine ⟨S', hS'_card, ?_⟩
      rcases hout with ⟨C, _, P, _, hP_inv, hP⟩ | ⟨W', m, t, hW'_size, hJ⟩
      · left
        exact lift_alphaPartition_of_subset hW_inv' (by linarith) hc_size (le_of_eq hmul) P
          (hP_inv.mono hsub_aut) hP
      · right
        have hJ' : IsJohnsonSchemeOn
            (restrictPermSubgroup (relAut R ⊓ fixingSubgroup (Perm Ω) (S' : Set Ω)) W hW_inv')
            W' m t := by
          rcases hJ with ⟨ht2, h2tm, hW'_inv, e, he_adj⟩
          exact ⟨ht2, h2tm, fun σ hσ ↦ hW'_inv σ (hsub_aut hσ), e,
            fun σ hσ ↦ he_adj σ (hsub_aut hσ)⟩
        let W'' : Finset Ω := W'.image Subtype.val
        have hW''_card : #W'' = #W' := card_image_of_injective W' Subtype.val_injective
        refine ⟨W'', m, t, ?_, lift_johnsonScheme_of_subset hW_inv' hJ'⟩
        rw [hW''_card]
        rw [Fintype.card_coe] at hW'_size
        linarith

end Papers.arxiv_1512_03547
