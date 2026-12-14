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

public import Papers.arxiv_1512_03547.CoherentConfig
public import Papers.arxiv_1512_03547.Partitions
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 6: Breaking Symmetry — The Design Lemma and Local Guides

Section 6 (`main.tex:2920–3320`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `fishers_inequality`: Fisher's inequality for balanced incomplete block designs (`v ≤ b` whenever
  every point lies in `r` blocks, every distinct pair lies in `λ` blocks, and `λ < r`).
- `ClassicalCC.IsHomogeneous`, `ClassicalCC.IsClique`, `ClassicalCC.IsPrimitive`,
  `ClassicalCC.IsUniprimitive`: primitivity and uniprimitivity for classical coherent
  configurations.
- `KDimWLSystem`: canonical `k`-dimensional Weisfeiler–Leman refinement system with
  individualization for a `k`-ary relational structure.
- `DesignLemmaOutcome`, `thm_design_mono`, `thm_design`: Theorem `thm:design` (Design Lemma) and
  the monotonicity observation `DL(α) → DL(α')`.
- `LocalGuide`, `prop_localguide`: Proposition `prop:localguide` (Local Guide), constructing
  canonical `k`-ary relational structures with strong symmetry defect at least `n - k + 1`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

/-! ### Fisher's Inequality for Block Designs -/

/-- **Fisher's Inequality.** Let `V` be a finite point set and `B` a finite block-index set with
blocks `M : B → Finset V`. If every point `u ∈ V` lies in exactly `r` blocks, every pair of
distinct points `u ≠ w` lies in exactly `λ` blocks, and `λ < r`, then `|V| ≤ |B|`. -/
theorem fishers_inequality {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V]
    (M : B → Finset V) {r lam : ℕ} (hlam : lam < r)
    (hreg : ∀ u : V, #(univ.filter fun y : B ↦ u ∈ M y) = r)
    (hpair : ∀ u w : V, u ≠ w → #(univ.filter fun y : B ↦ u ∈ M y ∧ w ∈ M y) = lam) :
    Fintype.card V ≤ Fintype.card B := by
  by_contra hlt
  push Not at hlt
  -- Incidence linear map `T : (V → ℝ) →ₗ[ℝ] (B → ℝ)` given by `(T f) y = ∑ u ∈ M y, f u`.
  let T : (V → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun f y ↦ ∑ u ∈ M y, f u
      map_add' := fun f g ↦ by ext y; simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by ext y; simp [Finset.mul_sum] }
  have hfin : Module.finrank ℝ (B → ℝ) < Module.finrank ℝ (V → ℝ) := by
    simpa [Module.finrank_pi] using hlt
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦
    not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : ∃ f : V → ℝ, f ≠ 0 ∧ T f = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    intro f g hfg
    have hsub : T (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    by_contra hne
    exact hall (f - g) (sub_ne_zero.mpr hne) hsub
  obtain ⟨f, hf_ne, hTf⟩ := hker
  -- Expand `0 = ∑ y : B, (∑ u ∈ M y, f u) ^ 2`.
  have hzero : (∑ y : B, (∑ u ∈ M y, f u) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hy : ∑ u ∈ M y, f u = 0 := congrFun hTf y
    rw [hy, zero_pow (by decide : 2 ≠ 0)]
  have hexpand : ∑ y : B, (∑ u ∈ M y, f u) ^ 2 =
      ((r : ℝ) - (lam : ℝ)) * (∑ u : V, (f u) ^ 2) + (lam : ℝ) * (∑ u : V, f u) ^ 2 := by
    have h1 : ∀ y : B, (∑ u ∈ M y, f u) ^ 2 =
        ∑ u : V, ∑ w : V, if u ∈ M y ∧ w ∈ M y then f u * f w else 0 := by
      intro y
      rw [sq, Finset.sum_mul_sum]
      calc ∑ u ∈ M y, ∑ w ∈ M y, f u * f w
          = ∑ u : V, if u ∈ M y then ∑ w ∈ M y, f u * f w else 0 := by
              rw [← Finset.sum_filter]; simp
        _ = ∑ u : V, ∑ w : V, if u ∈ M y ∧ w ∈ M y then f u * f w else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : u ∈ M y
              · simp only [hu, true_and, ↓reduceIte]
                rw [← Finset.sum_filter]; simp
              · simp [hu]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ u : V,
        (∑ y : B, ∑ w : V, if u ∈ M y ∧ w ∈ M y then f u * f w else 0) =
        ∑ w : V, (#(univ.filter fun y : B ↦ u ∈ M y ∧ w ∈ M y) : ℝ) * (f u * f w) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h2]
    have h3 : ∀ u : V,
        (∑ w : V, (#(univ.filter fun y : B ↦ u ∈ M y ∧ w ∈ M y) : ℝ) * (f u * f w)) =
        ((r : ℝ) - (lam : ℝ)) * (f u) ^ 2 + (lam : ℝ) * (f u * ∑ w : V, f w) := by
      intro u
      have hsplit : ∀ w : V,
          (#(univ.filter fun y : B ↦ u ∈ M y ∧ w ∈ M y) : ℝ) * (f u * f w) =
          (if w = u then ((r : ℝ) - (lam : ℝ)) * (f u) ^ 2 else 0) +
            (lam : ℝ) * (f u * f w) := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          have hcard : #(univ.filter fun y : B ↦ w ∈ M y ∧ w ∈ M y) = r := by
            simpa [and_self] using hreg w
          rw [hcard]
          simp only [↓reduceIte]
          ring
        · have hcard : #(univ.filter fun y : B ↦ u ∈ M y ∧ w ∈ M y) = lam :=
            hpair u w (Ne.symm hwu)
          rw [hcard]
          simp only [hwu, ↓reduceIte]
          ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  -- Positivity contradiction: `r - λ > 0` and `∑ (f u)^2 > 0`.
  have hsum_pos : 0 < ∑ u : V, (f u) ^ 2 := by
    have hex : ∃ u : V, f u ≠ 0 := by
      by_contra h; push Not at h; exact hf_ne (funext h)
    obtain ⟨u₀, hu₀⟩ := hex
    exact Finset.sum_pos' (fun u _ ↦ sq_nonneg (f u)) ⟨u₀, mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hrlam : (0 : ℝ) < (r : ℝ) - (lam : ℝ) := by
    have : (lam : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hlam
    linarith
  have hlam_nonneg : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
  have hsq_nonneg : (0 : ℝ) ≤ (∑ u : V, f u) ^ 2 := sq_nonneg _
  have hprod_pos : (0 : ℝ) < ((r : ℝ) - (lam : ℝ)) * (∑ u : V, (f u) ^ 2) :=
    mul_pos hrlam hsum_pos
  have hprod_nonneg : (0 : ℝ) ≤ (lam : ℝ) * (∑ u : V, f u) ^ 2 :=
    mul_nonneg hlam_nonneg hsq_nonneg
  linarith

/-! ### Homogeneity, Primitivity, Cliques, and Uniprimitivity for Coherent Configurations -/

namespace ClassicalCC

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]

/-- A classical coherent configuration is *homogeneous* if all vertices have the same color. -/
def IsHomogeneous (X : ClassicalCC Ω ι) : Prop :=
  ∀ x y : Ω, X.vcolor x = X.vcolor y

theorem isHomogeneous_iff (X : ClassicalCC Ω ι) :
    X.IsHomogeneous ↔ ∀ x y : Ω, X.vcolor x = X.vcolor y := Iff.rfl

/-- A classical coherent configuration is a *clique configuration* if it is homogeneous and all
ordered pairs of distinct vertices have the same color. -/
def IsClique (X : ClassicalCC Ω ι) : Prop :=
  X.IsHomogeneous ∧ ∀ x y u v : Ω, x ≠ y → u ≠ v → X.color x y = X.color u v

theorem isClique_iff (X : ClassicalCC Ω ι) :
    X.IsClique ↔ X.IsHomogeneous ∧ ∀ x y u v : Ω, x ≠ y → u ≠ v → X.color x y = X.color u v :=
  Iff.rfl

/-- A homogeneous classical coherent configuration is *primitive* if every off-diagonal constituent
graph is weakly connected. -/
def IsPrimitive (X : ClassicalCC Ω ι) : Prop :=
  X.IsHomogeneous ∧ ∀ i : ι, (∃ x y : Ω, x ≠ y ∧ X.color x y = i) →
    ∀ x y : Ω, X.WeakReach i x y

theorem isPrimitive_iff (X : ClassicalCC Ω ι) :
    X.IsPrimitive ↔ X.IsHomogeneous ∧ ∀ i : ι, (∃ x y : Ω, x ≠ y ∧ X.color x y = i) →
      ∀ x y : Ω, X.WeakReach i x y := Iff.rfl

/-- A classical coherent configuration is *uniprimitive* (a UPCC) if it is primitive and not a
clique configuration. -/
def IsUniprimitive (X : ClassicalCC Ω ι) : Prop :=
  X.IsPrimitive ∧ ¬ X.IsClique

theorem isUniprimitive_iff (X : ClassicalCC Ω ι) :
    X.IsUniprimitive ↔ X.IsPrimitive ∧ ¬ X.IsClique := Iff.rfl

/-- If `X` is homogeneous and not primitive, then some off-diagonal constituent `i` is disconnected;
its weak-reachability relation partitions `Ω` into equal-sized blocks of size `≥ 2` and `≤ |Ω| / 2`.
-/
theorem imprimitive_block_partition (X : ClassicalCC Ω ι) (hhom : X.IsHomogeneous)
    (himp : ¬ X.IsPrimitive) :
    ∃ i : ι, (∃ x y : Ω, x ≠ y ∧ X.color x y = i) ∧
      (∀ x : Ω, 2 ≤ ({y : Ω | X.WeakReach i x y}).ncard) ∧
      (∀ x : Ω, 2 * ({y : Ω | X.WeakReach i x y}).ncard ≤ Fintype.card Ω) := by
  classical
  have hnot : ∃ i : ι, (∃ x y : Ω, x ≠ y ∧ X.color x y = i) ∧
      ∃ a b : Ω, ¬ X.WeakReach i a b := by
    by_contra hall
    push Not at hall
    exact himp ⟨hhom, hall⟩
  obtain ⟨i, ⟨x₀, y₀, hxy₀, hcol₀⟩, a, b, hab⟩ := hnot
  refine ⟨i, ⟨x₀, y₀, hxy₀, hcol₀⟩, ?_, ?_⟩
  · -- Every component has size `≥ 2`: since `X` is homogeneous, every `x` has an `i`-neighbor.
    intro x
    obtain ⟨y, hy⟩ := X.exists_color_eq_of_vcolor_eq (x := x₀) (y := y₀) (u := x) (hhom x x₀)
    have hxy : x ≠ y := by
      intro h; subst h
      exact hxy₀ (X.diag_sep x x₀ y₀ hy)
    have hx_mem : x ∈ univ.filter fun z : Ω ↦ X.WeakReach i x z := by
      simp [X.weakReach_refl]
    have hy_mem : y ∈ univ.filter fun z : Ω ↦ X.WeakReach i x z := by
      simp only [mem_filter, mem_univ, true_and]
      exact X.weakReach_single i (hy.trans hcol₀)
    have hpair_sub : ({x, y} : Finset Ω) ⊆ univ.filter fun z : Ω ↦ X.WeakReach i x z := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hx_mem
      · rw [mem_singleton.mp hz']; exact hy_mem
    have hcard_eq : ({z : Ω | X.WeakReach i x z}).ncard =
        #(univ.filter fun z : Ω ↦ X.WeakReach i x z) := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext z; simp
    rw [hcard_eq]
    calc 2 = #({x, y} : Finset Ω) := (card_pair hxy).symm
      _ ≤ #(univ.filter fun z : Ω ↦ X.WeakReach i x z) := card_le_card hpair_sub
  · -- Every component has the same size, and there are at least 2 disjoint components.
    intro x
    let C : Ω → Finset Ω := fun u ↦ univ.filter fun z : Ω ↦ X.WeakReach i u z
    have hdisj : Disjoint (C a) (C b) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      rw [mem_filter] at hza hzb
      exact hab (X.weakReach_trans i hza.2 (X.weakReach_symm i hzb.2))
    have hsame : ∀ u v : Ω, #(C u) = #(C v) := by
      intro u v
      have hcard := X.ncard_setOf_eq_of_vcolor_eq (R := X.WeakReach i)
        (fun {_ _ _ _} hcol ↦ X.weakReach_iff_of_color_eq i hcol) (hhom u v)
      have hcu : ({z : Ω | X.WeakReach i u z}).ncard = #(C u) := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [C]
      have hcv : ({z : Ω | X.WeakReach i v z}).ncard = #(C v) := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [C]
      omega
    have hcx : ({z : Ω | X.WeakReach i x z}).ncard = #(C x) := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [C]
    rw [hcx]
    have hle : #(C a) + #(C b) ≤ Fintype.card Ω := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_univ _
    have h1 := hsame x a
    have h2 := hsame x b
    omega

end ClassicalCC

/-! ### Section 6.1: The Design Lemma (`thm:design`) -/

/-- A canonical `k`-dimensional Weisfeiler–Leman refinement system for a `k`-ary relational
structure `R : I → Set (Fin k → Ω)`: for each individualized subset `S ⊆ Ω` (`|S| ≤ k - 1`),
`skel S` is the 2-skeleton classical coherent configuration `X_{(S)}^{(2)}`. -/
structure KDimWLSystem {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (k : ℕ)
    (R : I → Set (Fin k → Ω)) where
  /-- Dimension lower bound `2 ≤ k`. -/
  hk : 2 ≤ k
  /-- Color type of the 2-skeleton after individualizing `S`. -/
  Color : Finset Ω → Type
  /-- Decidable equality on colors. -/
  [decColor : ∀ S, DecidableEq (Color S)]
  /-- The 2-skeleton classical coherent configuration `X_{(S)}^{(2)}`. -/
  skel : ∀ S : Finset Ω, ClassicalCC Ω (Color S)
  /-- Canonicity of the 2-skeleton: every automorphism of `R` fixing `S` pointwise is an
  automorphism of `skel S`. -/
  skel_invariant : ∀ S : Finset Ω,
    relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω) ≤ (skel S).ccAut
  /-- Individualizing more vertices refines the pair coloring. -/
  refines : ∀ {Q S : Finset Ω}, Q ⊆ S →
    ∀ x y x' y' : Ω, (skel S).color x y = (skel S).color x' y' →
      (skel Q).color x y = (skel Q).color x' y'
  /-- Individualized vertices lie in singleton vertex-color classes. -/
  indiv_singleton : ∀ (S : Finset Ω) (s : Ω), s ∈ S →
    ∀ y : Ω, (skel S).vcolor y = (skel S).vcolor s → y = s
  /-- At `S = ∅`, the pair coloring is aware of strong twins of `relAut R` (Cor. 2.5.13). -/
  st_aware : ∀ x y x' y' : Ω, (skel ∅).color x y = (skel ∅).color x' y' →
    (StrongTwins (relAut R) x y ↔ StrongTwins (relAut R) x' y')
  /-- Witness-tuple splitting: if `(x y) ∉ Aut(R)`, some subset `S` of size `≤ k - 1` disjoint
  from `{x, y}` separates `x` and `y` in `skel S`. -/
  witness_split : ∀ x y : Ω, x ≠ y → swap x y ∉ relAut R →
    ∃ S : Finset Ω, #S ≤ k - 1 ∧ x ∉ S ∧ y ∉ S ∧ (skel S).vcolor x ≠ (skel S).vcolor y
  /-- 1-step individualization regularity (Case 1 of `thm:design`): for `|Q| ≤ k - 2`, if `C` and
  `B` are vertex-color classes of `skel Q`, and for every `y ∈ B` there is a unique dominant
  vertex-color class `M(y) ⊆ C` of `skel (insert y Q)` of size `> n / 2`, then the excluded
  subsets `C \ M(y)` (`y ∈ B`) are regular and pairwise balanced on `C` with respect to
  `skel Q`. -/
  step_bibd_aware : ∀ (Q : Finset Ω), #Q ≤ k - 2 →
    ∀ (cC cB : Color Q) (M : Ω → Finset Ω),
      (∀ y ∈ (skel Q).vcolorClass cB,
        (∃ c, M y = (skel (insert y Q)).vcolorClass c) ∧
        M y ⊆ (skel Q).vcolorClass cC ∧
        2 * #(M y) > Fintype.card Ω) →
      (∀ u₁ ∈ (skel Q).vcolorClass cC, ∀ u₂ ∈ (skel Q).vcolorClass cC,
        #(((skel Q).vcolorClass cB).filter fun y ↦ u₁ ∉ M y) =
        #(((skel Q).vcolorClass cB).filter fun y ↦ u₂ ∉ M y)) ∧
      (∀ u₁ ∈ (skel Q).vcolorClass cC, ∀ w₁ ∈ (skel Q).vcolorClass cC,
        ∀ u₂ ∈ (skel Q).vcolorClass cC, ∀ w₂ ∈ (skel Q).vcolorClass cC,
        (skel Q).color u₁ w₁ = (skel Q).color u₂ w₂ →
        #(((skel Q).vcolorClass cB).filter fun y ↦ u₁ ∉ M y ∧ w₁ ∉ M y) =
        #(((skel Q).vcolorClass cB).filter fun y ↦ u₂ ∉ M y ∧ w₂ ∉ M y))
  /-- 1-step individualization size uniformity: if `y₁, y₂` have the same vertex color in
  `skel Q`, then the maximum size of a vertex-color class of `skel (insert y Q)` inside a color
  class `C` of `skel Q` is the same for `y₁` and `y₂`. -/
  step_max_class_eq : ∀ (Q : Finset Ω), #Q ≤ k - 2 →
    ∀ (C : Finset Ω) (y₁ y₂ : Ω), (skel Q).vcolor y₁ = (skel Q).vcolor y₂ →
      ∀ (M₁ M₂ : Finset Ω),
        (∃ c₁, M₁ = (skel (insert y₁ Q)).vcolorClass c₁) → M₁ ⊆ C → 2 * #M₁ > Fintype.card Ω →
        (∃ c₂, M₂ = (skel (insert y₂ Q)).vcolorClass c₂) → M₂ ⊆ C → 2 * #M₂ > Fintype.card Ω →
        #M₁ = #M₂
  /-- 1-step individualization digraph awareness (Case 2 of `thm:design`): for `|Q| ≤ k - 2` and a
  vertex-color class `C` of `skel Q`, if for every `y ∈ C` there is a unique dominant color class
  `M(y) ⊆ C` of `skel (insert y Q)` of size `> n / 2` with `M(y) ⊊ C \ {y}`, then `skel Q` is
  aware of the non-trivial digraph `y → z ↔ z ∈ C \ (M(y) ∪ {y})`, so `skel Q` cannot be a clique
  on `C`. -/
  step_digraph_aware : ∀ (Q : Finset Ω), #Q ≤ k - 2 →
    ∀ (cC : Color Q) (M : Ω → Finset Ω),
      (∀ y ∈ (skel Q).vcolorClass cC,
        (∃ c, M y = (skel (insert y Q)).vcolorClass c) ∧
        M y ⊆ (skel Q).vcolorClass cC ∧
        2 * #(M y) > Fintype.card Ω ∧
        (∃ z ∈ (skel Q).vcolorClass cC, z ≠ y ∧ z ∉ M y)) →
      ∀ y₁ z₁ y₂ z₂ : Ω,
        y₁ ∈ (skel Q).vcolorClass cC → z₁ ∈ (skel Q).vcolorClass cC →
        y₂ ∈ (skel Q).vcolorClass cC → z₂ ∈ (skel Q).vcolorClass cC →
        (skel Q).color y₁ z₁ = (skel Q).color y₂ z₂ →
        (z₁ ∈ M y₁ ↔ z₂ ∈ M y₂)

attribute [instance] KDimWLSystem.decColor

/-- Outcome of the Design Lemma (`thm:design`) for threshold `α`: relative to an individualized
subset `S ⊆ Ω` of size `|S| ≤ k - 1`, either (a) a colored `α`-partition of `Ω` invariant under
`Aut(R)_(S)`, or (b) an embedded uniprimitive coherent configuration on a vertex-color class `W`
of `skel S` of size `|W| ≥ α |Ω|` (also `Aut(R)_(S)`-invariant by `skel_invariant`). -/
def DesignLemmaOutcome {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    {R : I → Set (Fin k → Ω)} (WLS : KDimWLSystem k R) (α : ℝ) : Prop :=
  ∃ S : Finset Ω, #S ≤ k - 1 ∧
    ((∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Ω C) (_ : DecidableRel P.equiv.r),
        P.IsInvariantUnder (relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω)) ∧
        P.IsAlphaPartition α) ∨
     (∃ (c : WLS.Color S),
        α * (Fintype.card Ω : ℝ) ≤ #((WLS.skel S).vcolorClass c) ∧
        ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
          (fun _ hx _ hy ↦ by
            rw [ClassicalCC.mem_vcolorClass] at hx ⊢
            exact hy.trans hx)).IsUniprimitive))

theorem designLemmaOutcome_iff {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    {R : I → Set (Fin k → Ω)} (WLS : KDimWLSystem k R) (α : ℝ) :
    DesignLemmaOutcome WLS α ↔
      ∃ S : Finset Ω, #S ≤ k - 1 ∧
        ((∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Ω C) (_ : DecidableRel P.equiv.r),
            P.IsInvariantUnder (relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω)) ∧
            P.IsAlphaPartition α) ∨
         (∃ (c : WLS.Color S),
            α * (Fintype.card Ω : ℝ) ≤ #((WLS.skel S).vcolorClass c) ∧
            ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
              (fun _ hx _ hy ↦ by
                rw [ClassicalCC.mem_vcolorClass] at hx ⊢
                exact hy.trans hx)).IsUniprimitive)) := Iff.rfl

/-- **Observation (Monotonicity of `DL(α)`).** If `1/2 ≤ α ≤ α' < 1`, then a Design Lemma outcome
for `α` implies a Design Lemma outcome for `α'`. -/
theorem thm_design_mono {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    {R : I → Set (Fin k → Ω)} (WLS : KDimWLSystem k R) {α α' : ℝ}
    (hα : (1 / 2 : ℝ) ≤ α) (hαα' : α ≤ α')
    (h : DesignLemmaOutcome WLS α) : DesignLemmaOutcome WLS α' := by
  classical
  obtain ⟨S, hSk, hpart | ⟨c, hc_size, hc_upcc⟩⟩ := h
  · refine ⟨S, hSk, Or.inl ?_⟩
    obtain ⟨C, _, P, _, hinv, hαP⟩ := hpart
    rw [ColoredPartition.isAlphaPartition_iff] at hαP
    refine ⟨C, inferInstance, P, inferInstance, hinv,
      (ColoredPartition.isAlphaPartition_iff P α').mpr ⟨hαP.1, fun x ↦ ?_⟩⟩
    exact (hαP.2 x).trans (mul_le_mul_of_nonneg_right hαα' (Nat.cast_nonneg _))
  · by_cases hbig : α' * (Fintype.card Ω : ℝ) ≤ #((WLS.skel S).vcolorClass c)
    · exact ⟨S, hSk, Or.inr ⟨c, hbig, hc_upcc⟩⟩
    · -- Otherwise `(W, Ω \ W)` is a 2-color partition with both parts of size `≤ α' n`,
      -- invariant under `(WLS.skel S).ccAut` and hence under `Aut(R)_(S)`.
      push Not at hbig
      refine ⟨S, hSk, Or.inl ?_⟩
      let W := (WLS.skel S).vcolorClass c
      let P : ColoredPartition Ω Bool :=
        { color := fun x ↦ decide (x ∈ W)
          equiv :=
            { r := fun x y ↦ decide (x ∈ W) = decide (y ∈ W)
              iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
          color_eq_of_rel := fun h ↦ h }
      have hP_inv :
          P.IsInvariantUnder (relAut R ⊓ fixingSubgroup (Perm Ω) (S : Set Ω)) := by
        rw [ColoredPartition.isInvariantUnder_iff]
        intro g hg
        have hg_cc : g ∈ (WLS.skel S).ccAut := WLS.skel_invariant S hg
        have hvc : ∀ x : Ω, (WLS.skel S).vcolor (g x) = (WLS.skel S).vcolor x := fun x ↦ by
          rw [ClassicalCC.vcolor_def, ClassicalCC.vcolor_def]
          exact ((WLS.skel S).mem_ccAut.mp hg_cc) x x
        have hmem : ∀ x : Ω, g x ∈ W ↔ x ∈ W := fun x ↦ by
          simp only [W, ClassicalCC.mem_vcolorClass, hvc]
        exact ⟨fun x ↦ by simp [P, hmem], fun x y ↦ by simp [P, hmem]⟩
      refine ⟨Bool, inferInstance, P, inferInstance, hP_inv,
        (ColoredPartition.isAlphaPartition_iff P α').mpr
          ⟨(ColoredPartition.isAdmissible_iff P).mpr ?_, ?_⟩⟩
      · intro x hx
        have hblock : P.blockOf x = P.colorClass (P.color x) := by
          ext y
          simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P]
          exact eq_comm
        rw [hblock]; exact hx
      · intro x
        have hblock : P.blockOf x = P.colorClass (P.color x) := by
          ext y
          simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P]
          exact eq_comm
        rw [hblock]
        by_cases hxW : x ∈ W
        · have heq : P.colorClass (P.color x) = W := by
            ext y; simp [ColoredPartition.mem_colorClass, P, hxW]
          rw [heq]; exact le_of_lt hbig
        · have heq : P.colorClass (P.color x) = Wᶜ := by
            ext y; simp [ColoredPartition.mem_colorClass, P, hxW]
          rw [heq, card_compl]
          have hW_le : #W ≤ Fintype.card Ω := card_le_univ W
          have hcast : ((Fintype.card Ω - #W : ℕ) : ℝ) = (Fintype.card Ω : ℝ) - (#W : ℝ) :=
            Nat.cast_sub hW_le
          rw [hcast]
          have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
          nlinarith

/-- Helper: if every vertex-color class of `X` has size `≤ α n`, then `X` yields an
`X.ccAut`-invariant colored `α`-partition (with each color class as a single block). -/
private theorem alphaPartition_of_small_classes {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (X : ClassicalCC Ω ι) {α : ℝ}
    (hsmall : ∀ c : ι, (#(X.vcolorClass c) : ℝ) ≤ α * (Fintype.card Ω : ℝ)) :
    ∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Ω C) (_ : DecidableRel P.equiv.r),
      P.IsInvariantUnder X.ccAut ∧ P.IsAlphaPartition α := by
  classical
  let e := Fintype.equivFin Ω
  let _ : LinearOrder Ω := LinearOrder.lift' e e.injective
  let rep : Ω → Fin (Fintype.card Ω) := fun x ↦
    e ((X.vcolorClass (X.vcolor x)).min' ⟨x, X.mem_vcolorClass.mpr rfl⟩)
  let P' : ColoredPartition Ω (Fin (Fintype.card Ω)) :=
    { color := rep
      equiv :=
        { r := fun x y ↦ X.vcolor x = X.vcolor y
          iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
      color_eq_of_rel := fun {x y} h ↦ by
        have hvc : X.vcolor x = X.vcolor y := h
        simp only [rep, hvc] }
  have hrep_iff : ∀ x y : Ω, rep x = rep y ↔ X.vcolor x = X.vcolor y := by
    intro x y
    constructor
    · intro h
      have hmin : (X.vcolorClass (X.vcolor x)).min' ⟨x, X.mem_vcolorClass.mpr rfl⟩ =
          (X.vcolorClass (X.vcolor y)).min' ⟨y, X.mem_vcolorClass.mpr rfl⟩ :=
        e.injective h
      have hmx := Finset.min'_mem (X.vcolorClass (X.vcolor x)) ⟨x, X.mem_vcolorClass.mpr rfl⟩
      have hmy := Finset.min'_mem (X.vcolorClass (X.vcolor y)) ⟨y, X.mem_vcolorClass.mpr rfl⟩
      rw [hmin] at hmx
      rw [ClassicalCC.mem_vcolorClass] at hmx hmy
      exact hmx.symm.trans hmy
    · intro h
      simp only [rep, h]
  have hP'_inv : P'.IsInvariantUnder X.ccAut := by
    rw [ColoredPartition.isInvariantUnder_iff]
    intro g hg
    have hvc : ∀ x : Ω, X.vcolor (g x) = X.vcolor x := fun x ↦ by
      rw [ClassicalCC.vcolor_def, ClassicalCC.vcolor_def]
      exact (X.mem_ccAut.mp hg) x x
    exact ⟨fun x ↦ by simp only [P', rep, hvc],
      fun x y ↦ by change X.vcolor x = X.vcolor y ↔ X.vcolor (g x) = X.vcolor (g y); rw [hvc, hvc]⟩
  refine ⟨Fin (Fintype.card Ω), inferInstance, P', inferInstance, hP'_inv,
    (ColoredPartition.isAlphaPartition_iff P' α).mpr
      ⟨(ColoredPartition.isAdmissible_iff P').mpr ?_, ?_⟩⟩
  · intro x hx
    have hblock : P'.blockOf x = P'.colorClass (P'.color x) := by
      ext y
      simp [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P', hrep_iff, eq_comm]
    rw [hblock]; exact hx
  · intro x
    have hblock : P'.blockOf x = X.vcolorClass (X.vcolor x) := by
      ext y; simp [ColoredPartition.mem_blockOf, ClassicalCC.mem_vcolorClass, P', eq_comm]
    rw [hblock]
    exact hsmall (X.vcolor x)

/-- Helper: if `X` has a dominant color class `C = X.vcolorClass c` (`|C| > α n`, `α ≥ 1/2`) on
which the induced CC is imprimitive, then `X` yields an `X.ccAut`-invariant `α`-partition. -/
private theorem alphaPartition_of_imprimitive_dominant {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (X : ClassicalCC Ω ι) {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α)
    {c : ι} (hbig : α * (Fintype.card Ω : ℝ) < #(X.vcolorClass c))
    (himp : ¬ (X.induce (X.vcolorClass c)
      (fun _ hx _ hy ↦ by
        rw [ClassicalCC.mem_vcolorClass] at hx ⊢
        exact hy.trans hx)).IsPrimitive) :
    ∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Ω C) (_ : DecidableRel P.equiv.r),
      P.IsInvariantUnder X.ccAut ∧ P.IsAlphaPartition α := by
  classical
  set Δ := X.vcolorClass c with hΔ_def
  have hΔ_closed : ∀ x ∈ Δ, ∀ y : Ω, X.vcolor y = X.vcolor x → y ∈ Δ := by
    intro x hx y hy
    rw [hΔ_def, ClassicalCC.mem_vcolorClass] at hx ⊢
    exact hy.trans hx
  let X' := X.induce Δ hΔ_closed
  have hhom : X'.IsHomogeneous := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    rw [ClassicalCC.induce_vcolor_val, ClassicalCC.induce_vcolor_val]
    rw [hΔ_def, ClassicalCC.mem_vcolorClass] at hx hy
    exact hx.trans hy.symm
  obtain ⟨i, -, hge2, hle_half⟩ := X'.imprimitive_block_partition hhom himp
  -- Define a 2-color partition (`Bool`: in `Δ` vs outside `Δ`) where `Δ` is partitioned into
  -- `WeakReach i`-components of `X'`, and `Δᶜ` is a single block.
  let rel : Ω → Ω → Prop := fun x y ↦
    if hx : x ∈ Δ then
      if hy : y ∈ Δ then X'.WeakReach i ⟨x, hx⟩ ⟨y, hy⟩ else False
    else y ∉ Δ
  have hrel_equiv : Equivalence rel := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; simp only [rel]; split_ifs with hx
      · exact X'.weakReach_refl i ⟨x, hx⟩
      · exact hx
    · intro x y h; simp only [rel] at h ⊢
      by_cases hx : x ∈ Δ
      · by_cases hy : y ∈ Δ
        · simp only [hx, hy, ↓reduceDIte] at h ⊢
          exact X'.weakReach_symm i h
        · simp only [hx, hy, ↓reduceDIte] at h
      · simp only [hx, ↓reduceDIte] at h
        simp only [h, ↓reduceDIte]
        exact hx
    · intro x y z h1 h2; simp only [rel] at h1 h2 ⊢
      by_cases hx : x ∈ Δ
      · by_cases hy : y ∈ Δ
        · simp only [hx, hy, ↓reduceDIte] at h1 h2 ⊢
          by_cases hz : z ∈ Δ
          · simp only [hz, ↓reduceDIte] at h2 ⊢
            exact X'.weakReach_trans i h1 h2
          · simp only [hz, ↓reduceDIte] at h2
        · simp only [hx, hy, ↓reduceDIte] at h1
      · simp only [hx, ↓reduceDIte] at h1 ⊢
        simp only [h1, ↓reduceDIte] at h2
        exact h2
  let P : ColoredPartition Ω Bool :=
    { color := fun x ↦ decide (x ∈ Δ)
      equiv := ⟨rel, hrel_equiv⟩
      color_eq_of_rel := fun {x y} h ↦ by
        simp only [rel] at h
        by_cases hx : x ∈ Δ
        · by_cases hy : y ∈ Δ
          · simp [hx, hy]
          · simp only [hx, hy, ↓reduceDIte] at h
        · simp only [hx, ↓reduceDIte] at h; simp [hx, h] }
  have hP_inv : P.IsInvariantUnder X.ccAut := by
    rw [ColoredPartition.isInvariantUnder_iff]
    intro g hg
    have hg_col : ∀ x y : Ω, X.color (g x) (g y) = X.color x y := X.mem_ccAut.mp hg
    have hmemΔ : ∀ x : Ω, g x ∈ Δ ↔ x ∈ Δ := fun x ↦ by
      simp only [hΔ_def, ClassicalCC.mem_vcolorClass, ClassicalCC.vcolor_def, hg_col]
    refine ⟨fun x ↦ by simp [P, hmemΔ], fun x y ↦ ?_⟩
    change rel x y ↔ rel (g x) (g y)
    simp only [rel]
    by_cases hx : x ∈ Δ
    · have hgx : g x ∈ Δ := (hmemΔ x).mpr hx
      by_cases hy : y ∈ Δ
      · have hgy : g y ∈ Δ := (hmemΔ y).mpr hy
        simp only [hx, hy, hgx, hgy, ↓reduceDIte]
        have hcol' : X'.color ⟨g x, hgx⟩ ⟨g y, hgy⟩ = X'.color ⟨x, hx⟩ ⟨y, hy⟩ := by
          apply Subtype.ext
          rw [ClassicalCC.induce_color_val, ClassicalCC.induce_color_val, hg_col]
        exact (X'.weakReach_iff_of_color_eq i hcol').symm
      · have hgy : g y ∉ Δ := fun h ↦ hy ((hmemΔ y).mp h)
        simp only [hx, hy, hgx, hgy, ↓reduceDIte]
    · have hgx : g x ∉ Δ := fun h ↦ hx ((hmemΔ x).mp h)
      simp only [hx, hgx, ↓reduceDIte, hmemΔ]
  refine ⟨Bool, inferInstance, P, inferInstance, hP_inv,
    (ColoredPartition.isAlphaPartition_iff P α).mpr
      ⟨(ColoredPartition.isAdmissible_iff P).mpr ?_, ?_⟩⟩
  · -- Admissible: blocks inside `Δ` have size `≥ 2`; outside `Δ`, the single block equals `Δᶜ`.
    intro x hx
    by_cases hxΔ : x ∈ Δ
    · have hcard_eq : #(P.blockOf x) =
          #(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxΔ, ↓reduceDIte] at h
          by_contra hyΔ
          simp only [hyΔ, ↓reduceDIte] at h⟩) ?_ ?_ ?_
        · intro y hy
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxΔ, ↓reduceDIte] at h
          have hyΔ : y ∈ Δ := by by_contra h'; simp only [h', ↓reduceDIte] at h
          simp only [hyΔ, ↓reduceDIte] at h
          simpa using h
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro ⟨y, hyΔ⟩ hy
          refine ⟨y, ?_, rfl⟩
          rw [ColoredPartition.mem_blockOf]
          change rel x y
          simp only [rel, hxΔ, hyΔ, ↓reduceDIte]
          simpa using hy
      rw [hcard_eq]
      have hnc : ({y : {z // z ∈ Δ} | X'.WeakReach i ⟨x, hxΔ⟩ y}).ncard =
          #(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext y; simp
      rw [← hnc]
      exact hge2 ⟨x, hxΔ⟩
    · have hblock : P.blockOf x = P.colorClass (P.color x) := by
        ext y
        simp only [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass, P]
        change rel x y ↔ decide (y ∈ Δ) = decide (x ∈ Δ)
        simp [rel, hxΔ]
      rw [hblock]; exact hx
  · -- Every block has size `≤ α n`.
    intro x
    by_cases hxΔ : x ∈ Δ
    · have hcard_eq : #(P.blockOf x) =
          #(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxΔ, ↓reduceDIte] at h
          by_contra hyΔ
          simp only [hyΔ, ↓reduceDIte] at h⟩) ?_ ?_ ?_
        · intro y hy
          have h := ColoredPartition.mem_blockOf.mp hy
          change rel x y at h
          simp only [rel, hxΔ, ↓reduceDIte] at h
          have hyΔ : y ∈ Δ := by by_contra h'; simp only [h', ↓reduceDIte] at h
          simp only [hyΔ, ↓reduceDIte] at h
          simpa using h
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro ⟨y, hyΔ⟩ hy
          refine ⟨y, ?_, rfl⟩
          rw [ColoredPartition.mem_blockOf]
          change rel x y
          simp only [rel, hxΔ, hyΔ, ↓reduceDIte]
          simpa using hy
      rw [hcard_eq]
      have h2 := hle_half ⟨x, hxΔ⟩
      have hnc : ({y : {z // z ∈ Δ} | X'.WeakReach i ⟨x, hxΔ⟩ y}).ncard =
          #(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext y; simp
      rw [hnc] at h2
      have hcardΔ : Fintype.card {z // z ∈ Δ} = #Δ := Fintype.card_coe Δ
      have hΔle : #Δ ≤ Fintype.card Ω := card_le_univ Δ
      have hnat : 2 * #(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) ≤
          Fintype.card Ω := by omega
      have hreal : (2 : ℝ) * (#(univ.filter fun y : {z // z ∈ Δ} ↦ X'.WeakReach i ⟨x, hxΔ⟩ y) : ℝ) ≤
          (Fintype.card Ω : ℝ) := by exact_mod_cast hnat
      nlinarith
    · have hblock : P.blockOf x = Δᶜ := by
        ext y
        rw [ColoredPartition.mem_blockOf, mem_compl]
        change rel x y ↔ y ∉ Δ
        simp [rel, hxΔ]
      rw [hblock, card_compl]
      have hΔle : #Δ ≤ Fintype.card Ω := card_le_univ Δ
      rw [Nat.cast_sub hΔle]
      have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **Theorem `thm:design` (Design Lemma).** Let `1/2 ≤ α < 1`, `2 ≤ k`, and let `R` be a `k`-ary
relational structure on a finite vertex set `Ω` with relative strong symmetry defect `≥ 1 - α`
(every strongly symmetrical subset `U ⊆ Ω` has `|U| ≤ α |Ω|`). Then for any canonical `k`-dim WL
refinement system `WLS`, there exists `S ⊆ Ω` with `|S| ≤ k - 1` yielding either (a) a colored
`α`-partition of `Ω`, or (b) an embedded uniprimitive coherent configuration on a vertex-color class
of `WLS.skel S` of size `≥ α |Ω|`. -/
theorem thm_design {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    {R : I → Set (Fin k → Ω)} (WLS : KDimWLSystem k R)
    {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α) (hkn : 2 * k ≤ Fintype.card Ω)
    (hdefect : ∀ U : Finset Ω, StronglySymmetrical (relAut R) U →
      (#U : ℝ) ≤ α * (Fintype.card Ω : ℝ)) :
    DesignLemmaOutcome WLS α := by
  classical
  have hk := WLS.hk
  have hn4 : 4 ≤ Fintype.card Ω := by omega
  have hαn_ge2 : (2 : ℝ) ≤ α * (Fintype.card Ω : ℝ) := by
    have : (4 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hn4
    nlinarith
  -- Helper: if for some `S` with `#S ≤ k - 1` we are NOT in the "dominant clique" case, we win!
  have hwin_of_not_dom_clique : ∀ (S : Finset Ω), #S ≤ k - 1 →
      (¬ ∃ c : WLS.Color S, α * (Fintype.card Ω : ℝ) < #((WLS.skel S).vcolorClass c) ∧
        ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
          (fun _ hx _ hy ↦ by
            rw [ClassicalCC.mem_vcolorClass] at hx ⊢
            exact hy.trans hx)).IsClique) →
      DesignLemmaOutcome WLS α := by
    intro S hSk hnot
    by_cases hsmall : ∀ c : WLS.Color S,
        (#((WLS.skel S).vcolorClass c) : ℝ) ≤ α * (Fintype.card Ω : ℝ)
    · obtain ⟨C, _, P, _, hinv, hαP⟩ := alphaPartition_of_small_classes (WLS.skel S) hsmall
      exact ⟨S, hSk, Or.inl ⟨C, inferInstance, P, inferInstance,
        hinv.mono (WLS.skel_invariant S), hαP⟩⟩
    · push Not at hsmall
      obtain ⟨c, hc_big⟩ := hsmall
      have hnot_clq : ¬ ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
          (fun _ hx _ hy ↦ by
            rw [ClassicalCC.mem_vcolorClass] at hx ⊢
            exact hy.trans hx)).IsClique := fun hclq ↦ hnot ⟨c, hc_big, hclq⟩
      by_cases hprim : ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
          (fun _ hx _ hy ↦ by
            rw [ClassicalCC.mem_vcolorClass] at hx ⊢
            exact hy.trans hx)).IsPrimitive
      · exact ⟨S, hSk, Or.inr ⟨c, le_of_lt hc_big, hprim, hnot_clq⟩⟩
      · obtain ⟨C, _, P, _, hinv, hαP⟩ :=
          alphaPartition_of_imprimitive_dominant (WLS.skel S) hα hc_big hprim
        exact ⟨S, hSk, Or.inl ⟨C, inferInstance, P, inferInstance,
          hinv.mono (WLS.skel_invariant S), hαP⟩⟩
  -- Suppose for contradiction that every `S` with `#S ≤ k - 1` has a dominant clique color class.
  by_contra hfail
  have hdom : ∀ S : Finset Ω, #S ≤ k - 1 →
      ∃ c : WLS.Color S, α * (Fintype.card Ω : ℝ) < #((WLS.skel S).vcolorClass c) ∧
        ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
          (fun _ hx _ hy ↦ by
            rw [ClassicalCC.mem_vcolorClass] at hx ⊢
            exact hy.trans hx)).IsClique := by
    intro S hSk
    by_contra hnot
    exact hfail (hwin_of_not_dom_clique S hSk hnot)
  -- At `S = ∅`, obtain the dominant color class `C = C(∅)` of size `> α n`.
  obtain ⟨c₀, hc₀_big, hc₀_clq⟩ := hdom ∅ (by simp)
  set C : Finset Ω := (WLS.skel ∅).vcolorClass c₀ with hC_def
  -- Uniqueness of any dominant color class of size `> α n ≥ n / 2` and inclusion in `C \ S`.
  have hsub_C : ∀ (S : Finset Ω) (c : WLS.Color S),
      α * (Fintype.card Ω : ℝ) < #((WLS.skel S).vcolorClass c) →
      (WLS.skel S).vcolorClass c ⊆ C \ S := by
    intro S c hc_big
    have hinter_ne : ((WLS.skel S).vcolorClass c ∩ C).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint ((WLS.skel S).vcolorClass c) C :=
        Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hle : #((WLS.skel S).vcolorClass c) + #C ≤ Fintype.card Ω := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_univ _
      have hreal : (#((WLS.skel S).vcolorClass c) : ℝ) + (#C : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast hle
      have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨w, hw⟩ := hinter_ne
    rw [mem_inter] at hw
    have hw_c : (WLS.skel S).vcolor w = c := ((WLS.skel S).mem_vcolorClass).mp hw.1
    have hw_c0 : (WLS.skel ∅).vcolor w = c₀ := ((WLS.skel ∅).mem_vcolorClass).mp hw.2
    intro z hz
    have hz_c : (WLS.skel S).vcolor z = c := ((WLS.skel S).mem_vcolorClass).mp hz
    rw [mem_sdiff]
    refine ⟨?_, ?_⟩
    · have hvc : (WLS.skel ∅).vcolor z = (WLS.skel ∅).vcolor w := by
        rw [ClassicalCC.vcolor_def, ClassicalCC.vcolor_def]
        exact WLS.refines (empty_subset S) z z w w
          (by simpa [ClassicalCC.vcolor_def] using hz_c.trans hw_c.symm)
      exact ((WLS.skel ∅).mem_vcolorClass).mpr (hvc.trans hw_c0)
    · intro hzS
      have hsing : (WLS.skel S).vcolorClass c ⊆ {z} := by
        intro u hu
        rw [mem_singleton]
        have hu_c : (WLS.skel S).vcolor u = (WLS.skel S).vcolor z :=
          (((WLS.skel S).mem_vcolorClass).mp hu).trans hz_c.symm
        exact WLS.indiv_singleton S z hzS u hu_c
      have hcard1 : #((WLS.skel S).vcolorClass c) ≤ 1 := (card_le_card hsing).trans (by simp)
      have hcard1' : (#((WLS.skel S).vcolorClass c) : ℝ) ≤ 1 := by exact_mod_cast hcard1
      linarith
  -- Claim 1: no transposition `(x y)` with `x, y ∈ C` (`x ≠ y`) belongs to `relAut R`.
  have hno_swap : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → swap x y ∉ relAut R := by
    intro x hx y hy hxy hswap
    have hSymC : StronglySymmetrical (relAut R) C := by
      rw [stronglySymmetrical_def]
      refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
      · have hCgt2 : (2 : ℝ) < (#C : ℝ) := lt_of_le_of_lt hαn_ge2 hc₀_big
        have : (2 : ℕ) < #C := by exact_mod_cast hCgt2
        omega
      · have hcol : (WLS.skel ∅).color u v = (WLS.skel ∅).color x y := by
          have hclq := hc₀_clq.2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨x, hx⟩ ⟨y, hy⟩
            (fun h ↦ huv (congrArg Subtype.val h)) (fun h ↦ hxy (congrArg Subtype.val h))
          have hval := congrArg Subtype.val hclq
          rwa [ClassicalCC.induce_color_val, ClassicalCC.induce_color_val] at hval
        exact (WLS.st_aware u v x y hcol).mpr (strongTwins_iff.mpr ⟨hxy, hswap⟩)
    exact not_le_of_gt hc₀_big (hdefect C hSymC)
  -- For each `S` with `#S ≤ k - 1`, choose its dominant color `domC S`.
  have hdom_ex : ∀ S : Finset Ω, ∃ c : WLS.Color S, #S ≤ k - 1 →
      α * (Fintype.card Ω : ℝ) < #((WLS.skel S).vcolorClass c) ∧
      ((WLS.skel S).induce ((WLS.skel S).vcolorClass c)
        (fun _ hx _ hy ↦ by
          rw [ClassicalCC.mem_vcolorClass] at hx ⊢
          exact hy.trans hx)).IsClique := by
    intro S
    by_cases hSk : #S ≤ k - 1
    · obtain ⟨c, hc1, hc2⟩ := hdom S hSk
      exact ⟨c, fun _ ↦ ⟨hc1, hc2⟩⟩
    · have hne : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
      exact ⟨(WLS.skel S).vcolor (Classical.arbitrary Ω), fun h ↦ (hSk h).elim⟩
  choose domC hdomC using hdom_ex
  -- Claim 2: some `S` with `#S ≤ k - 1` has `(WLS.skel S).vcolorClass (domC S) ≠ C \ S`.
  let badSets : Finset (Finset Ω) := (univ : Finset (Finset Ω)).filter fun S ↦
    #S ≤ k - 1 ∧ (WLS.skel S).vcolorClass (domC S) ≠ C \ S
  have hbad_ne : badSets.Nonempty := by
    have hCgt2 : 2 < #C := by
      have : (2 : ℝ) < (#C : ℝ) := lt_of_le_of_lt hαn_ge2 hc₀_big
      exact_mod_cast this
    obtain ⟨x, hxC, y, hyC, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #C)
    obtain ⟨S, hSk, hxS, hyS, hvc_ne⟩ := WLS.witness_split x y hxy (hno_swap x hxC y hyC hxy)
    refine ⟨S, mem_filter.mpr ⟨mem_univ S, hSk, fun heq ↦ hvc_ne ?_⟩⟩
    have hx_in : x ∈ (WLS.skel S).vcolorClass (domC S) := heq ▸ mem_sdiff.mpr ⟨hxC, hxS⟩
    have hy_in : y ∈ (WLS.skel S).vcolorClass (domC S) := heq ▸ mem_sdiff.mpr ⟨hyC, hyS⟩
    rw [ClassicalCC.mem_vcolorClass] at hx_in hy_in
    exact hx_in.trans hy_in.symm
  -- Pick a minimal `S ∈ badSets`.
  obtain ⟨S, hS_mem, hS_min⟩ := exists_min_image badSets Finset.card hbad_ne
  rw [mem_filter] at hS_mem
  obtain ⟨-, hSk, hS_ne⟩ := hS_mem
  -- `S` is nonempty (since for `S = ∅`, any dominant color class equals `C = C \ ∅`).
  have hS_nonempty : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hS0
    subst hS0
    apply hS_ne
    have hsub := hsub_C ∅ (domC ∅) (hdomC ∅ hSk).1
    rw [sdiff_empty] at hsub ⊢
    -- Both `vcolorClass (domC ∅)` and `C = vcolorClass c₀` are vertex-color classes of `skel ∅`,
    -- and the former is nonempty and contained in the latter, so they are equal!
    have hne : ((WLS.skel ∅).vcolorClass (domC ∅)).Nonempty := by
      rw [← card_pos]
      have : (2 : ℝ) < (#((WLS.skel ∅).vcolorClass (domC ∅)) : ℝ) :=
        lt_of_le_of_lt hαn_ge2 (hdomC ∅ hSk).1
      have : 2 < #((WLS.skel ∅).vcolorClass (domC ∅)) := by exact_mod_cast this
      omega
    obtain ⟨w, hw⟩ := hne
    have hwC : w ∈ C := hsub hw
    have hc_eq : domC ∅ = c₀ := by
      rw [hC_def, ClassicalCC.mem_vcolorClass] at hwC
      rw [ClassicalCC.mem_vcolorClass] at hw
      exact hw.symm.trans hwC
    rw [hc_eq]
  obtain ⟨x, hxS⟩ := hS_nonempty
  set Q := S.erase x with hQ_def
  have hQ_card : #Q ≤ k - 2 := by
    rw [hQ_def, card_erase_of_mem hxS]
    have : 1 ≤ #S := card_pos.mpr ⟨x, hxS⟩
    omega
  have hQ_le : #Q ≤ k - 1 := by omega
  have hQ_eq : (WLS.skel Q).vcolorClass (domC Q) = C \ Q := by
    by_contra hne
    have hQ_bad : Q ∈ badSets := mem_filter.mpr ⟨mem_univ Q, hQ_le, hne⟩
    have hle := hS_min Q hQ_bad
    rw [hQ_def, card_erase_of_mem hxS] at hle
    have : 1 ≤ #S := card_pos.mpr ⟨x, hxS⟩
    omega
  have hQ_clq := (hdomC Q hQ_le).2
  have hS_sub : (WLS.skel S).vcolorClass (domC S) ⊆ C \ S := hsub_C S (domC S) (hdomC S hSk).1
  have hS_ssub : (WLS.skel S).vcolorClass (domC S) ⊂ C \ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, hS_ne⟩
  have hS_ins : insert x Q = S := insert_erase hxS
  -- Break into Case 1 (`x ∉ C`) and Case 2 (`x ∈ C`).
  by_cases hxC : x ∈ C
  · -- Case 2: `x ∈ C`, so `x ∈ C \ Q`.
    have hxCQ : x ∈ (WLS.skel Q).vcolorClass (domC Q) := by
      rw [hQ_eq, mem_sdiff]
      exact ⟨hxC, notMem_erase x S⟩
    let M : Ω → Finset Ω := fun y ↦ (WLS.skel (insert y Q)).vcolorClass (domC (insert y Q))
    have hM_props : ∀ y ∈ (WLS.skel Q).vcolorClass (domC Q),
        (∃ c, M y = (WLS.skel (insert y Q)).vcolorClass c) ∧
        M y ⊆ (WLS.skel Q).vcolorClass (domC Q) ∧
        2 * #(M y) > Fintype.card Ω ∧
        (∃ z ∈ (WLS.skel Q).vcolorClass (domC Q), z ≠ y ∧ z ∉ M y) := by
      intro y hy
      have hyQ_card : #(insert y Q) ≤ k - 1 := by
        calc #(insert y Q) ≤ #Q + 1 := card_insert_le y Q
          _ ≤ k - 1 := by omega
      have hy_big := (hdomC (insert y Q) hyQ_card).1
      have hy_sub : M y ⊆ C \ insert y Q := hsub_C (insert y Q) (domC (insert y Q)) hy_big
      have hy_sub_CQ : M y ⊆ (WLS.skel Q).vcolorClass (domC Q) := by
        rw [hQ_eq]
        exact hy_sub.trans (sdiff_subset_sdiff Subset.rfl (subset_insert y Q))
      have hy_gt_half : 2 * #(M y) > Fintype.card Ω := by
        have h1 : (Fintype.card Ω : ℝ) < 2 * (#(M y) : ℝ) := by
          have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast h1
      have hvc_eq : (WLS.skel Q).vcolor y = (WLS.skel Q).vcolor x :=
        (((WLS.skel Q).mem_vcolorClass).mp hy).trans (((WLS.skel Q).mem_vcolorClass).mp hxCQ).symm
      have hx_big := (hdomC S hSk).1
      have hMx_eq : M x = (WLS.skel S).vcolorClass (domC S) := by dsimp only [M]; rw [hS_ins]
      have hx_gt_half : 2 * #(M x) > Fintype.card Ω := by
        have h1 : (Fintype.card Ω : ℝ) < 2 * (#(M x) : ℝ) := by
          rw [hMx_eq]
          have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast h1
      have hx_sub_CQ : M x ⊆ (WLS.skel Q).vcolorClass (domC Q) := by
        rw [hQ_eq, hMx_eq]
        exact hS_sub.trans (sdiff_subset_sdiff Subset.rfl (erase_subset x S))
      have hMy_eq_Mx : #(M y) = #(M x) :=
        WLS.step_max_class_eq Q hQ_card ((WLS.skel Q).vcolorClass (domC Q)) y x hvc_eq
          (M y) (M x) ⟨domC (insert y Q), rfl⟩ hy_sub_CQ hy_gt_half
          ⟨domC (insert x Q), rfl⟩ hx_sub_CQ hx_gt_half
      have hMy_lt : #(M y) < #((C \ Q).erase y) := by
        have h1 : #(M x) < #(C \ S) := by
          rw [hMx_eq]
          exact card_lt_card hS_ssub
        have h2 : C \ S = (C \ Q).erase x := by
          ext z; simp only [mem_sdiff, mem_erase, hQ_def]
          exact ⟨fun ⟨hzC, hzS⟩ ↦ ⟨fun h ↦ hzS (h ▸ hxS), hzC, fun h ↦ hzS h.2⟩,
            fun ⟨hzx, hzC, hzQ⟩ ↦ ⟨hzC, fun hzS ↦ hzQ ⟨hzx, hzS⟩⟩⟩
        have hyCQ : y ∈ C \ Q := hQ_eq ▸ hy
        have hxCQ' : x ∈ C \ Q := hQ_eq ▸ hxCQ
        rw [hMy_eq_Mx, card_erase_of_mem hyCQ, ← card_erase_of_mem hxCQ', ← h2]
        exact h1
      have hMy_sub_er : M y ⊆ (C \ Q).erase y := by
        intro z hz
        have hz' := hy_sub hz
        rw [mem_sdiff, mem_insert] at hz'
        rw [mem_erase, mem_sdiff]
        exact ⟨fun h ↦ hz'.2 (Or.inl h), hz'.1, fun h ↦ hz'.2 (Or.inr h)⟩
      obtain ⟨z, hz_er, hz_notM⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hMy_sub_er, fun heq ↦ ne_of_lt hMy_lt (by rw [heq])⟩)
      rw [mem_erase] at hz_er
      exact ⟨⟨domC (insert y Q), rfl⟩, hy_sub_CQ, hy_gt_half,
        ⟨z, hQ_eq.symm ▸ hz_er.2, hz_er.1, hz_notM⟩⟩
    obtain ⟨-, hMx_sub, hMx_half, z₂, hz₂_CQ, hz₂_ne, hz₂_notM⟩ := hM_props x hxCQ
    have hMx_ne : (M x).Nonempty := card_pos.mp (by omega)
    obtain ⟨z₁, hz₁_M⟩ := hMx_ne
    have hz₁_CQ : z₁ ∈ (WLS.skel Q).vcolorClass (domC Q) := hMx_sub hz₁_M
    have hz₁_ne : z₁ ≠ x := by
      intro h; subst h
      have h1 : z₁ ∈ C \ insert z₁ Q := hsub_C (insert z₁ Q) (domC (insert z₁ Q))
        (by rw [hS_ins]; exact (hdomC S hSk).1) hz₁_M
      exact (mem_sdiff.mp h1).2 (mem_insert_self _ _)
    have hcol : (WLS.skel Q).color x z₁ = (WLS.skel Q).color x z₂ := by
      have hclq := hQ_clq.2 ⟨x, hxCQ⟩ ⟨z₁, hz₁_CQ⟩ ⟨x, hxCQ⟩ ⟨z₂, hz₂_CQ⟩
        (fun h ↦ hz₁_ne (congrArg Subtype.val h).symm)
        (fun h ↦ hz₂_ne (congrArg Subtype.val h).symm)
      have hval := congrArg Subtype.val hclq
      rwa [ClassicalCC.induce_color_val, ClassicalCC.induce_color_val] at hval
    have hiff := WLS.step_digraph_aware Q hQ_card (domC Q) M hM_props
      x z₁ x z₂ hxCQ hz₁_CQ hxCQ hz₂_CQ hcol
    exact hz₂_notM (hiff.mp hz₁_M)
  · -- Case 1: `x ∉ C`. Use Fisher's inequality on the BIBD `(C \ Q, {Mbar(y) : y ∈ B})`.
    set cB := (WLS.skel Q).vcolor x with hcB_def
    set B := (WLS.skel Q).vcolorClass cB with hB_def
    have hxB : x ∈ B := ((WLS.skel Q).mem_vcolorClass).mpr rfl
    have hB_disj : Disjoint B (C \ Q) := by
      rw [Finset.disjoint_left]
      intro z hzB hzCQ
      rw [← hQ_eq] at hzCQ
      have hzB' : (WLS.skel Q).vcolor z = cB := ((WLS.skel Q).mem_vcolorClass).mp hzB
      have hzCQ' : (WLS.skel Q).vcolor z = domC Q := ((WLS.skel Q).mem_vcolorClass).mp hzCQ
      have hxCQ : x ∈ C \ Q := by
        rw [← hQ_eq, ClassicalCC.mem_vcolorClass]
        exact hzB'.symm.trans hzCQ'
      exact hxC (mem_sdiff.mp hxCQ).1
    have hB_lt_CQ : #B < #(C \ Q) := by
      have hle : #B + #(C \ Q) ≤ Fintype.card Ω := by
        rw [← card_union_of_disjoint hB_disj]
        exact card_le_univ _
      have hCQ_big : α * (Fintype.card Ω : ℝ) < #(C \ Q) := by
        rw [← hQ_eq]; exact (hdomC Q hQ_le).1
      have hreal : (#B : ℝ) + (#(C \ Q) : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hle
      have hlt : (#B : ℝ) < (#(C \ Q) : ℝ) := by
        have hn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact_mod_cast hlt
    let M : Ω → Finset Ω := fun y ↦ (WLS.skel (insert y Q)).vcolorClass (domC (insert y Q))
    let Mbar : Ω → Finset Ω := fun y ↦ (C \ Q) \ M y
    have hM_sub_CQ : ∀ y ∈ B, M y ⊆ C \ Q := by
      intro y _
      have hyQ_card : #(insert y Q) ≤ k - 1 := by
        calc #(insert y Q) ≤ #Q + 1 := card_insert_le y Q
          _ ≤ k - 1 := by omega
      exact (hsub_C (insert y Q) (domC (insert y Q)) (hdomC (insert y Q) hyQ_card).1).trans
        (sdiff_subset_sdiff Subset.rfl (subset_insert y Q))
    have hM_props_bibd : ∀ y ∈ B,
        (∃ c, M y = (WLS.skel (insert y Q)).vcolorClass c) ∧
        M y ⊆ (WLS.skel Q).vcolorClass (domC Q) ∧
        2 * #(M y) > Fintype.card Ω := by
      intro y hy
      have hy_card : #(insert y Q) ≤ k - 1 := by
        calc #(insert y Q) ≤ #Q + 1 := card_insert_le y Q
          _ ≤ k - 1 := by omega
      have hgt : 2 * #(M y) > Fintype.card Ω := by
        have h1 : (Fintype.card Ω : ℝ) < 2 * (#(M y) : ℝ) := by
          have := (hdomC (insert y Q) hy_card).1
          have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast h1
      exact ⟨⟨domC (insert y Q), rfl⟩, hQ_eq.symm ▸ hM_sub_CQ y hy, hgt⟩
    have hM_card_eq : ∀ y₁ ∈ B, ∀ y₂ ∈ B, #(M y₁) = #(M y₂) := by
      intro y₁ hy₁ y₂ hy₂
      have hvc : (WLS.skel Q).vcolor y₁ = (WLS.skel Q).vcolor y₂ :=
        (((WLS.skel Q).mem_vcolorClass).mp hy₁).trans
          (((WLS.skel Q).mem_vcolorClass).mp hy₂).symm
      exact WLS.step_max_class_eq Q hQ_card (C \ Q) y₁ y₂ hvc (M y₁) (M y₂)
        (hM_props_bibd y₁ hy₁).1 (hM_sub_CQ y₁ hy₁) (hM_props_bibd y₁ hy₁).2.2
        (hM_props_bibd y₂ hy₂).1 (hM_sub_CQ y₂ hy₂) (hM_props_bibd y₂ hy₂).2.2
    have hMbar_card_eq : ∀ y₁ ∈ B, ∀ y₂ ∈ B, #(Mbar y₁) = #(Mbar y₂) := by
      intro y₁ hy₁ y₂ hy₂
      simp only [Mbar, card_sdiff_of_subset (hM_sub_CQ y₁ hy₁),
        card_sdiff_of_subset (hM_sub_CQ y₂ hy₂), hM_card_eq y₁ hy₁ y₂ hy₂]
    obtain ⟨hreg_raw, hpair_raw⟩ :=
      WLS.step_bibd_aware Q hQ_card (domC Q) cB M hM_props_bibd
    -- `C \ S = C \ Q` since `x ∉ C`.
    have hCS_eq_CQ : C \ S = C \ Q := by
      ext z
      simp only [mem_sdiff, hQ_def, mem_erase]
      constructor
      · exact fun ⟨hzC, hzS⟩ ↦ ⟨hzC, fun h ↦ hzS h.2⟩
      · exact fun ⟨hzC, hzQ⟩ ↦ ⟨hzC, fun hzS ↦ hzQ ⟨fun h ↦ hxC (h ▸ hzC), hzS⟩⟩
    have hMx_eq : M x = (WLS.skel S).vcolorClass (domC S) := by dsimp only [M]; rw [hS_ins]
    have hMx_lt_CQ : #(M x) < #(C \ Q) := by
      rw [hMx_eq, ← hCS_eq_CQ]
      exact card_lt_card hS_ssub
    have hMx_pos : 0 < #(M x) := by
      have : (2 : ℝ) < (#(M x) : ℝ) := by
        rw [hMx_eq]
        exact lt_of_le_of_lt hαn_ge2 (hdomC S hSk).1
      have : 2 < #(M x) := by exact_mod_cast this
      omega
    set d := #(Mbar x) with hd_def
    have hd_pos : 0 < d := by
      rw [hd_def, card_sdiff_of_subset (hM_sub_CQ x hxB)]; omega
    have hd_lt : d < #(C \ Q) := by
      rw [hd_def, card_sdiff_of_subset (hM_sub_CQ x hxB)]; omega
    -- Pick two distinct elements `u₀, w₀ ∈ C \ Q` (since `#(C \ Q) > 2`).
    have hCQ_gt2 : 2 < #(C \ Q) := by
      have : (2 : ℝ) < (#(C \ Q) : ℝ) := by
        rw [← hQ_eq]; exact lt_of_le_of_lt hαn_ge2 (hdomC Q hQ_le).1
      exact_mod_cast this
    obtain ⟨u₀, hu₀, w₀, hw₀, huw₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #(C \ Q))
    set r := #(B.filter fun y ↦ u₀ ∈ Mbar y) with hr_def
    set lam := #(B.filter fun y ↦ u₀ ∈ Mbar y ∧ w₀ ∈ Mbar y) with hlam_def
    have hreg : ∀ u : {z // z ∈ C \ Q},
        #(univ.filter fun y : {z // z ∈ B} ↦ u.1 ∈ Mbar y.1) = r := by
      intro ⟨u, hu⟩
      have hbij : #(univ.filter fun y : {z // z ∈ B} ↦ u ∈ Mbar y.1) =
          #(B.filter fun y ↦ u ∈ Mbar y) := by
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro ⟨y, hyB⟩ hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hyB, hy⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy; rw [mem_filter] at hy; exact ⟨⟨y, hy.1⟩, by simpa using hy.2, rfl⟩
      rw [hbij, hr_def]
      have h1 : B.filter (fun y ↦ u ∈ Mbar y) =
          ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u ∉ M y) := by
        ext y; simp [Mbar, hu, hB_def]
      have h2 : B.filter (fun y ↦ u₀ ∈ Mbar y) =
          ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u₀ ∉ M y) := by
        ext y; simp [Mbar, hu₀, hB_def]
      rw [h1, h2]
      exact hreg_raw u (hQ_eq.symm ▸ hu) u₀ (hQ_eq.symm ▸ hu₀)
    have hpair : ∀ u w : {z // z ∈ C \ Q}, u ≠ w →
        #(univ.filter fun y : {z // z ∈ B} ↦ u.1 ∈ Mbar y.1 ∧ w.1 ∈ Mbar y.1) = lam := by
      intro ⟨u, hu⟩ ⟨w, hw⟩ huw
      have hbij : #(univ.filter fun y : {z // z ∈ B} ↦ u ∈ Mbar y.1 ∧ w ∈ Mbar y.1) =
          #(B.filter fun y ↦ u ∈ Mbar y ∧ w ∈ Mbar y) := by
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro ⟨y, hyB⟩ hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hyB, hy⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy; rw [mem_filter] at hy; exact ⟨⟨y, hy.1⟩, by simpa using hy.2, rfl⟩
      rw [hbij, hlam_def]
      have hcol : (WLS.skel Q).color u w = (WLS.skel Q).color u₀ w₀ := by
        have hclq := hQ_clq.2 ⟨u, hQ_eq.symm ▸ hu⟩ ⟨w, hQ_eq.symm ▸ hw⟩
          ⟨u₀, hQ_eq.symm ▸ hu₀⟩ ⟨w₀, hQ_eq.symm ▸ hw₀⟩
          (by intro h; exact huw (Subtype.ext (congrArg
            (fun a : {z // z ∈ (WLS.skel Q).vcolorClass (domC Q)} ↦ a.1) h)))
          (fun h ↦ huw₀ (congrArg Subtype.val h))
        have hval := congrArg Subtype.val hclq
        rwa [ClassicalCC.induce_color_val, ClassicalCC.induce_color_val] at hval
      have h1 : B.filter (fun y ↦ u ∈ Mbar y ∧ w ∈ Mbar y) =
          ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u ∉ M y ∧ w ∉ M y) := by
        ext y; simp [Mbar, hu, hw, hB_def]
      have h2 : B.filter (fun y ↦ u₀ ∈ Mbar y ∧ w₀ ∈ Mbar y) =
          ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u₀ ∉ M y ∧ w₀ ∉ M y) := by
        ext y; simp [Mbar, hu₀, hw₀, hB_def]
      rw [h1, h2]
      exact hpair_raw u (hQ_eq.symm ▸ hu) w (hQ_eq.symm ▸ hw)
        u₀ (hQ_eq.symm ▸ hu₀) w₀ (hQ_eq.symm ▸ hw₀) hcol
    -- Prove `r > 0` by double counting `{(u, y) | u ∈ Mbar y}`.
    have hr_pos : 0 < r := by
      have hdc : #(C \ Q) * r = #B * d := by
        calc #(C \ Q) * r
            = ∑ _u ∈ C \ Q, r := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ u ∈ C \ Q, #(B.filter fun y ↦ u ∈ Mbar y) := by
                refine Finset.sum_congr rfl fun u hu ↦ ?_
                have h1 : B.filter (fun y ↦ u ∈ Mbar y) =
                    ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u ∉ M y) := by
                  ext y; simp [Mbar, hu, hB_def]
                have h2 : B.filter (fun y ↦ u₀ ∈ Mbar y) =
                    ((WLS.skel Q).vcolorClass cB).filter (fun y ↦ u₀ ∉ M y) := by
                  ext y; simp [Mbar, hu₀, hB_def]
                rw [hr_def, h1, h2]
                exact (hreg_raw u (hQ_eq.symm ▸ hu) u₀ (hQ_eq.symm ▸ hu₀)).symm
          _ = ∑ u ∈ C \ Q, ∑ y ∈ B, if u ∈ Mbar y then 1 else 0 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.card_filter]
          _ = ∑ y ∈ B, ∑ u ∈ C \ Q, if u ∈ Mbar y then 1 else 0 := Finset.sum_comm
          _ = ∑ y ∈ B, #(Mbar y) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.card_filter]
                congr 1; ext u; simp only [mem_filter, Mbar, mem_sdiff]; tauto
          _ = ∑ _y ∈ B, d := Finset.sum_congr rfl fun y hy ↦ hMbar_card_eq y hy x hxB
          _ = #B * d := by rw [Finset.sum_const, smul_eq_mul]
      have hBpos : 0 < #B := card_pos.mpr ⟨x, hxB⟩
      have hmul_pos : 0 < #B * d := Nat.mul_pos hBpos hd_pos
      by_contra hr0
      have : r = 0 := by omega
      rw [this, mul_zero] at hdc
      omega
    -- Prove `lam < r` by double counting `{(w, y) | w ≠ u₀, u₀ ∈ Mbar y, w ∈ Mbar y}`.
    have hlam_lt : lam < r := by
      have hdc : (#(C \ Q) - 1) * lam = r * (d - 1) := by
        have hLHS : (#(C \ Q) - 1) * lam =
            ∑ w ∈ (C \ Q).erase u₀, #(B.filter fun y ↦ u₀ ∈ Mbar y ∧ w ∈ Mbar y) := by
          calc (#(C \ Q) - 1) * lam
              = #((C \ Q).erase u₀) * lam := by rw [card_erase_of_mem hu₀]
            _ = ∑ _w ∈ (C \ Q).erase u₀, lam := by rw [Finset.sum_const, smul_eq_mul]
            _ = ∑ w ∈ (C \ Q).erase u₀, #(B.filter fun y ↦ u₀ ∈ Mbar y ∧ w ∈ Mbar y) := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                rw [mem_erase] at hw
                have hp := hpair ⟨u₀, hu₀⟩ ⟨w, hw.2⟩ (fun h ↦ hw.1 (congrArg Subtype.val h).symm)
                have hbij : #(univ.filter fun y : {z // z ∈ B} ↦ u₀ ∈ Mbar y.1 ∧ w ∈ Mbar y.1) =
                    #(B.filter fun y ↦ u₀ ∈ Mbar y ∧ w ∈ Mbar y) := by
                  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
                  · intro ⟨y, hyB⟩ hy
                    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hyB, hy⟩
                  · intro y₁ _ y₂ _ h; exact Subtype.ext h
                  · intro y hy; rw [mem_filter] at hy; exact ⟨⟨y, hy.1⟩, by simpa using hy.2, rfl⟩
                exact (hbij.symm.trans hp).symm
        rw [hLHS]
        calc ∑ w ∈ (C \ Q).erase u₀, #(B.filter fun y ↦ u₀ ∈ Mbar y ∧ w ∈ Mbar y)
            = ∑ w ∈ (C \ Q).erase u₀, ∑ y ∈ B.filter (fun y ↦ u₀ ∈ Mbar y),
                if w ∈ Mbar y then 1 else 0 := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.card_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                by_cases h1 : u₀ ∈ Mbar y <;> by_cases h2 : w ∈ Mbar y <;> simp [h1, h2]
          _ = ∑ y ∈ B.filter (fun y ↦ u₀ ∈ Mbar y),
                ∑ w ∈ (C \ Q).erase u₀, if w ∈ Mbar y then 1 else 0 := Finset.sum_comm
          _ = ∑ y ∈ B.filter (fun y ↦ u₀ ∈ Mbar y), (d - 1) := by
                refine Finset.sum_congr rfl fun y hy ↦ ?_
                rw [mem_filter] at hy
                rw [← Finset.card_filter]
                have hfilt : ((C \ Q).erase u₀).filter (fun w ↦ w ∈ Mbar y) =
                    (Mbar y).erase u₀ := by
                  ext w
                  simp only [mem_filter, mem_erase, Mbar, mem_sdiff]
                  tauto
                rw [hfilt, card_erase_of_mem hy.2, hMbar_card_eq y hy.1 x hxB]
          _ = r * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, hr_def]
      have hd1 : d - 1 < #(C \ Q) - 1 := by omega
      have hmul : r * (d - 1) < r * (#(C \ Q) - 1) := Nat.mul_lt_mul_of_pos_left hd1 hr_pos
      have hmul' : (#(C \ Q) - 1) * lam < (#(C \ Q) - 1) * r := by
        rw [hdc, mul_comm (#(C \ Q) - 1) r]; exact hmul
      exact Nat.lt_of_mul_lt_mul_left hmul'
    -- Apply Fisher's inequality to `(C \ Q, B)`!
    let Msub : {z // z ∈ B} → Finset {z // z ∈ C \ Q} := fun y ↦
      univ.filter fun u : {z // z ∈ C \ Q} ↦ u.1 ∈ Mbar y.1
    have hfish := fishers_inequality Msub hlam_lt
      (fun u ↦ by simpa [Msub] using hreg u)
      (fun u w huw ↦ by simpa [Msub] using hpair u w huw)
    simp only [Fintype.card_coe] at hfish
    omega

/-! ### Section 6.2: Local Guides (`prop:localguide`) -/

/-- A concrete `k`-local guide (Section 6.2) for a pair of objects `(Ω₁, Ω₂)` with automorphism
groups / isomorphism sets `iso i j`: for each `i ∈ {0, 1}` and `k`-subset `L ⊆ Ω_i`, `localIso`
assigns a groupoid of bijections between `k`-subsets such that every global isomorphism restricts
to a local isomorphism. -/
structure LocalGuide (Ω : Fin 2 → Type*) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (k : ℕ) where
  /-- Global isomorphisms `f : Ω i ≃ Ω j`. -/
  globalIso : ∀ i j : Fin 2, Set (Ω i ≃ Ω j)
  /-- Local isomorphisms between subsets `L₁ ⊆ Ω i` and `L₂ ⊆ Ω j` (used on `k`-subsets). -/
  localIso : ∀ {i j : Fin 2} (L₁ : Finset (Ω i)) (L₂ : Finset (Ω j)),
    Set ({x // x ∈ L₁} ≃ {y // y ∈ L₂})
  /-- Identity is a local isomorphism. -/
  localIso_refl : ∀ {i : Fin 2} (L : Finset (Ω i)), #L = k →
    Equiv.refl {x // x ∈ L} ∈ localIso L L
  /-- Local isomorphisms are closed under inversion. -/
  localIso_symm : ∀ {i j : Fin 2} {L₁ : Finset (Ω i)} {L₂ : Finset (Ω j)}
    {α : {x // x ∈ L₁} ≃ {y // y ∈ L₂}},
    α ∈ localIso L₁ L₂ → α.symm ∈ localIso L₂ L₁
  /-- Local isomorphisms are closed under composition. -/
  localIso_trans : ∀ {i j l : Fin 2} {L₁ : Finset (Ω i)} {L₂ : Finset (Ω j)} {L₃ : Finset (Ω l)}
    {α : {x // x ∈ L₁} ≃ {y // y ∈ L₂}} {β : {y // y ∈ L₂} ≃ {z // z ∈ L₃}},
    α ∈ localIso L₁ L₂ → β ∈ localIso L₂ L₃ → α.trans β ∈ localIso L₁ L₃
  /-- Local guide compatibility: every global isomorphism restricts to a local isomorphism on every
  `k`-subset `L`. -/
  restrict_mem : ∀ {i j : Fin 2} {f : Ω i ≃ Ω j}, f ∈ globalIso i j →
    ∀ (L : Finset (Ω i)), #L = k →
      (Equiv.ofBijective
        (fun x : {x // x ∈ L} ↦ (⟨f x.1, mem_image_of_mem f x.2⟩ : {y // y ∈ L.image f}))
        ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
           exact ⟨⟨x, hx⟩, rfl⟩⟩) ∈
        localIso L (L.image f)

/-- A `k`-subset `L ⊆ Ω i` is *full* in a `k`-local guide if every permutation of `L` is a local
automorphism of `X_i(L)`. -/
def LocalGuide.IsFull {Ω : Fin 2 → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {k : ℕ}
    (LG : LocalGuide Ω k) (i : Fin 2) (L : Finset (Ω i)) : Prop :=
  ∀ σ : Perm {x // x ∈ L}, σ ∈ LG.localIso L L

/-- Equivalence relation `~` on ordered `k`-tuples of distinct elements (proof of
`prop:localguide`): two injective `k`-tuples `(u, i)` and `(v, j)` are equivalent iff some local
isomorphism `α : L(u) ≃ L(v)` maps `u` coordinatewise to `v`. -/
def LocalGuide.tupleEquiv {Ω : Fin 2 → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {k : ℕ} (LG : LocalGuide Ω k) :
    (i : Fin 2) × (Fin k ↪ Ω i) → (i : Fin 2) × (Fin k ↪ Ω i) → Prop :=
  fun ⟨_, u⟩ ⟨_, v⟩ ↦
    ∃ α : {x // x ∈ univ.image u} ≃ {y // y ∈ univ.image v},
      α ∈ LG.localIso (univ.image u) (univ.image v) ∧
      ∀ r : Fin k, (α ⟨u r, mem_image_of_mem u (mem_univ r)⟩).1 = v r

/-- **Proposition `prop:localguide` (Local Guide).** Let `LG` be a `k`-local guide for `(Ω₀, Ω₁)`.
Assume no `k`-subset of `Ω₀` is full. Then either some `k`-subset of `Ω₁` is full (refuting global
isomorphism `LG.globalIso 0 1 = ∅`), or there exist canonical `k`-ary relational structures `Z₀` on
`Ω₀` and `Z₁` on `Ω₁` (preserved by every global isomorphism in `LG.globalIso`) such that neither
`Z₀` nor `Z₁` has any strongly symmetrical subset of size `≥ k` (so each has strong symmetry defect
at least `|Ω_i| - k + 1`). -/
theorem prop_localguide.{u} {Ω : Fin 2 → Type u} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {k : ℕ} (LG : LocalGuide Ω k)
    (hnotfull₀ : ∀ L : Finset (Ω 0), #L = k → ¬ LG.IsFull 0 L) :
    (LG.globalIso 0 1 = ∅) ∨
    ∃ (I : Type u) (Z : ∀ i : Fin 2, I → Set (Fin k → Ω i)),
      (∀ (i j : Fin 2) (f : Ω i ≃ Ω j), f ∈ LG.globalIso i j →
        ∀ (q : I) (w : Fin k → Ω i), w ∈ Z i q ↔ (f ∘ w) ∈ Z j q) ∧
      (∀ (i : Fin 2) (U : Finset (Ω i)), StronglySymmetrical (relAut (Z i)) U → #U < k) := by
  classical
  -- Check whether any `k`-subset of `Ω 1` is full; if so, `globalIso 0 1 = ∅`.
  by_cases hfull₁ : ∃ L : Finset (Ω 1), #L = k ∧ LG.IsFull 1 L
  · left
    obtain ⟨L₁, hL₁, hfullL₁⟩ := hfull₁
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hf
    let L₀ := L₁.image f.symm
    have hL₀ : #L₀ = k := by rw [card_image_of_injective _ f.symm.injective, hL₁]
    apply hnotfull₀ L₀ hL₀
    intro σ
    have himg : L₀.image f = L₁ := by
      ext y; simp only [L₀, mem_image]
      refine ⟨?_, fun hy ↦ ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [Equiv.apply_symm_apply] at h
      exact h ▸ hz
    let φ : {x // x ∈ L₀} ≃ {y // y ∈ L₀.image f} :=
      Equiv.ofBijective
        (fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩)
        ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hφ_mem : φ ∈ LG.localIso L₀ (L₀.image f) := LG.restrict_mem hf L₀ hL₀
    have hfull_img : LG.IsFull 1 (L₀.image f) := by rw [himg]; exact hfullL₁
    have hconj : φ.symm.trans (σ.trans φ) ∈ LG.localIso (L₀.image f) (L₀.image f) :=
      hfull_img (φ.symm.trans (σ.trans φ))
    have hcomp := LG.localIso_trans (LG.localIso_trans hφ_mem hconj) (LG.localIso_symm hφ_mem)
    have hσ_eq : (φ.trans (φ.symm.trans (σ.trans φ))).trans φ.symm = σ := by
      ext x; simp
    rwa [hσ_eq] at hcomp
  · -- Neither `Ω 0` nor `Ω 1` has a full `k`-subset.
    right
    push Not at hfull₁
    have hnotfull : ∀ (i : Fin 2) (L : Finset (Ω i)), #L = k → ¬ LG.IsFull i L := by
      intro i
      fin_cases i
      · exact hnotfull₀
      · exact hfull₁
    let I := (i : Fin 2) × (Fin k ↪ Ω i)
    let Z : ∀ i : Fin 2, I → Set (Fin k → Ω i) := fun i q ↦
      {w : Fin k → Ω i | ∃ hw : Function.Injective w, LG.tupleEquiv ⟨i, ⟨w, hw⟩⟩ q}
    refine ⟨I, Z, ?_, ?_⟩
    · -- Canonicity: every global isomorphism `f ∈ globalIso i j` preserves every `Z _ q`.
      intro i j f hf q w
      simp only [Z, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hw, α, hα_mem, hα_eq⟩
        have hfw : Function.Injective (f ∘ w) := f.injective.comp hw
        refine ⟨hfw, ?_⟩
        let L := univ.image (⟨w, hw⟩ : Fin k ↪ Ω i)
        have hL : #L = k := by
          dsimp only [L]
          rw [card_image_of_injective _ (⟨w, hw⟩ : Fin k ↪ Ω i).injective,
            card_univ, Fintype.card_fin]
        have hLf : L.image f = univ.image (⟨f ∘ w, hfw⟩ : Fin k ↪ Ω j) := by
          ext y; simp [L, Finset.mem_image]
        let φ : {x // x ∈ L} ≃ {y // y ∈ L.image f} :=
          Equiv.ofBijective
            (fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩)
            ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
             fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
        have hφ_mem : φ ∈ LG.localIso L (L.image f) := LG.restrict_mem hf L hL
        have hcomp : φ.symm.trans α ∈ LG.localIso (L.image f) (univ.image q.2) :=
          LG.localIso_trans (LG.localIso_symm hφ_mem) hα_mem
        have htr : ∀ {A B : Finset (Ω j)} (hAB : A = B)
            (γ : {x // x ∈ A} ≃ {y // y ∈ univ.image q.2}),
            γ ∈ LG.localIso A (univ.image q.2) →
            ∃ γ' : {x // x ∈ B} ≃ {y // y ∈ univ.image q.2},
              γ' ∈ LG.localIso B (univ.image q.2) ∧
              ∀ (b : Ω j) (hb : b ∈ B), (γ' ⟨b, hb⟩).1 = (γ ⟨b, hAB.symm ▸ hb⟩).1 := by
          rintro A B rfl γ hγ; exact ⟨γ, hγ, fun _ _ ↦ rfl⟩
        obtain ⟨β, hβ_mem, hβ_val⟩ := htr hLf (φ.symm.trans α) hcomp
        refine ⟨β, hβ_mem, fun r ↦ ?_⟩
        rw [hβ_val _ _]
        have h1 : φ ⟨w r, mem_image_of_mem (⟨w, hw⟩ : Fin k ↪ Ω i) (mem_univ r)⟩ =
            ⟨f (w r), hLf.symm ▸ mem_image_of_mem (⟨f ∘ w, hfw⟩ : Fin k ↪ Ω j) (mem_univ r)⟩ :=
          Subtype.ext rfl
        have h2 : φ.symm ⟨f (w r),
            hLf.symm ▸ mem_image_of_mem (⟨f ∘ w, hfw⟩ : Fin k ↪ Ω j) (mem_univ r)⟩ =
            ⟨w r, mem_image_of_mem (⟨w, hw⟩ : Fin k ↪ Ω i) (mem_univ r)⟩ := by
          rw [← h1, Equiv.symm_apply_apply]
        change (α (φ.symm ⟨f (w r), _⟩)).1 = q.2 r
        rw [h2]
        exact hα_eq r
      · rintro ⟨hfw, β, hβ_mem, hβ_eq⟩
        have hw : Function.Injective w := fun a b h ↦ hfw (by simp [Function.comp, h])
        refine ⟨hw, ?_⟩
        let L := univ.image (⟨w, hw⟩ : Fin k ↪ Ω i)
        have hL : #L = k := by
          dsimp only [L]
          rw [card_image_of_injective _ (⟨w, hw⟩ : Fin k ↪ Ω i).injective,
            card_univ, Fintype.card_fin]
        have hLf : L.image f = univ.image (⟨f ∘ w, hfw⟩ : Fin k ↪ Ω j) := by
          ext y; simp [L, Finset.mem_image]
        let φ : {x // x ∈ L} ≃ {y // y ∈ L.image f} :=
          Equiv.ofBijective
            (fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩)
            ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
             fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
        have hφ_mem : φ ∈ LG.localIso L (L.image f) := LG.restrict_mem hf L hL
        have htr : ∀ {A B : Finset (Ω j)} (hAB : A = B)
            (γ : {x // x ∈ B} ≃ {y // y ∈ univ.image q.2}),
            γ ∈ LG.localIso B (univ.image q.2) →
            ∃ γ' : {x // x ∈ A} ≃ {y // y ∈ univ.image q.2},
              γ' ∈ LG.localIso A (univ.image q.2) ∧
              ∀ (a : Ω j) (ha : a ∈ A), (γ' ⟨a, ha⟩).1 = (γ ⟨a, hAB ▸ ha⟩).1 := by
          rintro A B rfl γ hγ; exact ⟨γ, hγ, fun _ _ ↦ rfl⟩
        obtain ⟨β', hβ'_mem, hβ'_val⟩ := htr hLf β hβ_mem
        refine ⟨φ.trans β', LG.localIso_trans hφ_mem hβ'_mem, fun r ↦ ?_⟩
        change (β' ⟨f (w r), _⟩).1 = q.2 r
        rw [hβ'_val]
        exact hβ_eq r
    · -- Strong symmetry defect ≥ `n - k + 1`: no subset `U` of size `≥ k` is strongly symmetrical.
      intro i U hSymU
      by_contra hge
      push Not at hge
      obtain ⟨L, hLU, hLcard⟩ := exists_subset_card_eq hge
      apply hnotfull i L hLcard
      intro σ
      have heq_card : Fintype.card {x // x ∈ L} = k := by rw [Fintype.card_coe, hLcard]
      let e : Fin k ≃ {x // x ∈ L} := (Fintype.equivFinOfCardEq heq_card).symm
      let u : Fin k ↪ Ω i := ⟨fun r ↦ (e r).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
      have himg_u : univ.image u = L := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by
          change (e (e.symm ⟨x, hx⟩)).1 = x; simp⟩⟩
      let τ : Perm (Ω i) := Equiv.Perm.ofSubtype σ
      have hτ_mem : τ ∈ relAut (Z i) := by
        have hS := (stronglySymmetrical_def (G := relAut (Z i)) U).mp hSymU
        have hle : symOn L ≤ relAut (Z i) := symOn_le_iff.mpr fun x hx y hy hxy ↦
          (strongTwins_iff.mp (hS.2 x (hLU hx) y (hLU hy) hxy)).2
        exact hle (ofSubtype_mem_symOn σ)
      have hu_mem : (u : Fin k → Ω i) ∈ Z i ⟨i, u⟩ := by
        refine ⟨u.injective, Equiv.refl _, LG.localIso_refl _ ?_, fun r ↦ rfl⟩
        have heq : (⟨u, u.injective⟩ : Fin k ↪ Ω i) = u := by ext r; rfl
        rw [heq, himg_u, hLcard]
      have hτu_mem : (τ ∘ u) ∈ Z i ⟨i, u⟩ := (mem_relAut.mp hτ_mem ⟨i, u⟩ u).mpr hu_mem
      obtain ⟨hτu_inj, α, hα_mem, hα_eq⟩ := hτu_mem
      have himg_τu : univ.image (⟨τ ∘ u, hτu_inj⟩ : Fin k ↪ Ω i) = L := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          have h1 : τ (u r) = (σ (e r)).1 := Equiv.Perm.ofSubtype_apply_coe σ (e r)
          change τ (u r) ∈ L
          rw [h1]
          exact (σ (e r)).2
        · intro hx
          refine ⟨e.symm (σ.symm ⟨x, hx⟩), ?_⟩
          change τ (u (e.symm (σ.symm ⟨x, hx⟩))) = x
          have h1 : u (e.symm (σ.symm ⟨x, hx⟩)) = (σ.symm ⟨x, hx⟩).1 := by
            change (e (e.symm (σ.symm ⟨x, hx⟩))).1 = _; simp
          rw [h1, Equiv.Perm.ofSubtype_apply_coe σ (σ.symm ⟨x, hx⟩)]
          simp
      have htransport : ∀ {L₁ L₂ : Finset (Ω i)} (h1 : L₁ = L) (h2 : L₂ = L)
          (β : {x // x ∈ L₁} ≃ {y // y ∈ L₂}), β ∈ LG.localIso L₁ L₂ →
          ∃ α' : Perm {x // x ∈ L}, α' ∈ LG.localIso L L ∧
            ∀ (a : Ω i) (ha : a ∈ L), (α' ⟨a, ha⟩).1 = (β ⟨a, h1.symm ▸ ha⟩).1 := by
        rintro L₁ L₂ rfl rfl β hβ
        exact ⟨β, hβ, fun _ _ ↦ rfl⟩
      obtain ⟨α', hα'_mem, hα'_eq⟩ := htransport himg_τu himg_u α hα_mem
      have hα'_spec : ∀ a : {x // x ∈ L}, α' (σ a) = a := by
        intro a
        apply Subtype.ext
        rw [hα'_eq (σ a).1 (σ a).2]
        have ha := hα_eq (e.symm a)
        have h1 : (⟨τ ∘ u, hτu_inj⟩ : Fin k ↪ Ω i) (e.symm a) = (σ a).1 := by
          change τ (u (e.symm a)) = (σ a).1
          have hu_eq : u (e.symm a) = a.1 := by change (e (e.symm a)).1 = a.1; simp
          rw [hu_eq]
          exact Equiv.Perm.ofSubtype_apply_coe σ a
        have h2 : u (e.symm a) = a.1 := by change (e (e.symm a)).1 = a.1; simp
        have hsub : (⟨(σ a).1, himg_τu.symm ▸ (σ a).2⟩ :
            {x // x ∈ univ.image (⟨τ ∘ u, hτu_inj⟩ : Fin k ↪ Ω i)}) =
            ⟨(⟨τ ∘ u, hτu_inj⟩ : Fin k ↪ Ω i) (e.symm a),
              mem_image_of_mem (⟨τ ∘ u, hτu_inj⟩ : Fin k ↪ Ω i) (mem_univ (e.symm a))⟩ :=
          Subtype.ext h1.symm
        rw [hsub, ha, h2]
      have hσ_eq : σ = α'.symm := by
        ext a
        exact congrArg Subtype.val ((Equiv.eq_symm_apply α').mpr (hα'_spec a))
      rw [hσ_eq]
      exact LG.localIso_symm hα'_mem

end Papers.arxiv_1512_03547

