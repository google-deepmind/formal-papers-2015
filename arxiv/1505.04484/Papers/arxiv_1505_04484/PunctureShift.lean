/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hilary Hunt, Hannah Keese, Anthony Licata,
   Kim Morrison, "Computing annular Khovanov homology", arXiv:1505.04484 (v1),
   https://arxiv.org/abs/1505.04484. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1505_04484.AnnularCut
import Mathlib.Data.Fintype.Sum

/-!
# Moving a strand across the puncture

After Lemma 1.1, Hunt, Keese, Licata and Morrison (*Computing annular Khovanov homology*,
`arXiv:1505.04484v1`) remark that under the isotopy moving a single strand across the puncture,
"each homogeneous representative of sutured annular Khovanov homology changes annular grading by
`±1`". This module proves the chain-level statement behind the remark: the annular grading of
every enhanced state changes by exactly `±1`.

Moving an arc across the puncture is modelled by `AnnularCut.toggleHalfEdge`, which adds the arc
to, or removes it from, the set of arcs met by the ray. In every resolution this flips the
essentiality of the one circle through that arc
(`AnnularCut.circleEssential_toggleHalfEdge_self`) and no other
(`AnnularCut.circleEssential_toggleHalfEdge_ne`), so every enhanced state moves by `±1` in annular
grading (`AnnularCut.enhancedAnnularDegree_toggleHalfEdge_shift_pm_one`).

As written, the remark does not hold for sutured annular Khovanov homology itself, whose total
dimension can change under this move; see the Formalization Notes in `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

/-! ### Changing the parity of one circle -/

section PunctureShift

variable {n : ℕ} {D : PDCode n}

/-- Changing a circle from trivial to essential, or back, changes the annular grading of either
of its generators by `±1`. -/
private theorem circleWeightVal_flip_shift_pm_one (e₁ e₂ : ZMod 2) (hne : e₁ ≠ e₂) (b : Bool) :
    AnnularCut.circleWeightVal e₂ b = AnnularCut.circleWeightVal e₁ b + 1 ∨
    AnnularCut.circleWeightVal e₂ b = AnnularCut.circleWeightVal e₁ b - 1 := by
  revert e₁ e₂ b
  decide

/-- **Section 1 remark (strand across the puncture)**: If two annular embeddings `cut₁, cut₂` of a
diagram `D` differ in essentiality parity on exactly one resolved circle `C₀` of a state `s` (as
happens when a single strand is isotoped across the puncture), then every circle labeling changes
annular grading by `±1`. -/
theorem AnnularCut.labelingAnnularDegree_flip_circle_shift_pm_one
    (cut₁ cut₂ : AnnularCut D) (s : Fin n → Bool) (C₀ : D.ResolvedCircle s)
    (hdiff : cut₁.circleEssential s C₀ ≠ cut₂.circleEssential s C₀)
    (hsame : ∀ C : D.ResolvedCircle s, C ≠ C₀ →
      cut₂.circleEssential s C = cut₁.circleEssential s C)
    (l : D.ResolvedCircle s → Bool) :
    cut₂.labelingAnnularDegree s l = cut₁.labelingAnnularDegree s l + 1 ∨
    cut₂.labelingAnnularDegree s l = cut₁.labelingAnnularDegree s l - 1 := by
  -- The circles other than `C₀` contribute equally to both gradings.
  have hrest :
      ∑ C ∈ Finset.univ.erase C₀, circleWeightVal (cut₂.circleEssential s C) (l C) =
      ∑ C ∈ Finset.univ.erase C₀, circleWeightVal (cut₁.circleEssential s C) (l C) :=
    Finset.sum_congr rfl fun C hC => by rw [hsame C (Finset.ne_of_mem_erase hC)]
  have hC₀ := circleWeightVal_flip_shift_pm_one _ _ hdiff (l C₀)
  rw [cut₂.labelingAnnularDegree_eq_add_sum_erase s l C₀,
    cut₁.labelingAnnularDegree_eq_add_sum_erase s l C₀, hrest]
  omega

/-- The same statement for an enhanced state `e`: if two marked points give the same parity to
every circle of the resolution underlying `e` except one, then the two annular gradings of `e`
differ by `±1`. -/
theorem AnnularCut.enhancedAnnularDegree_flip_circle_shift_pm_one
    (cut₁ cut₂ : AnnularCut D) (e : D.EnhancedState) (C₀ : D.ResolvedCircle e.fst)
    (hdiff : cut₁.circleEssential e.fst C₀ ≠ cut₂.circleEssential e.fst C₀)
    (hsame : ∀ C : D.ResolvedCircle e.fst, C ≠ C₀ →
      cut₂.circleEssential e.fst C = cut₁.circleEssential e.fst C) :
    cut₂.enhancedAnnularDegree e = cut₁.enhancedAnnularDegree e + 1 ∨
    cut₂.enhancedAnnularDegree e = cut₁.enhancedAnnularDegree e - 1 :=
  cut₁.labelingAnnularDegree_flip_circle_shift_pm_one cut₂ e.fst C₀ hdiff hsame e.snd

/-! ### Moving an arc across the puncture -/

/-- The marked point obtained from `cut` by moving the arc through the half-edge `h₀` across the
puncture: the half-edge `h₀` is removed from the set of arcs met by the ray if it was there, and
added otherwise. The other half-edge of the arc must not already be listed. -/
@[expose] def AnnularCut.toggleHalfEdge (cut : AnnularCut D) (h₀ : Fin (4 * n))
    (hpair : D.edgePair.val h₀ ∉ cut.rayHalfEdges) : AnnularCut D where
  rayHalfEdges :=
    if h₀ ∈ cut.rayHalfEdges then cut.rayHalfEdges.erase h₀ else insert h₀ cut.rayHalfEdges
  disjoint_edgePair := by
    intro h hh
    split_ifs at hh ⊢ with hmem
    · -- Removing a half-edge keeps the remaining ones on distinct arcs.
      exact fun h' =>
        cut.disjoint_edgePair h (Finset.mem_of_mem_erase hh) (Finset.mem_of_mem_erase h')
    · -- After adding `h₀`, compare each of `h` and its partner with `h₀`.
      intro h'
      rcases Finset.mem_insert.mp hh with rfl | hhold <;>
        rcases Finset.mem_insert.mp h' with heq | h'old
      · exact D.edgePair.property.apply_ne h heq
      · exact hpair h'old
      · have heq' : h = D.edgePair.val h₀ := by
          rw [← heq, D.edgePair.property.apply_apply]
        exact hpair (heq' ▸ hhold)
      · exact cut.disjoint_edgePair h hhold h'old
  circleWeight := cut.circleWeight

/-- Moving the arc through `h₀` across the puncture changes the parity of a circle `C` of a
resolution exactly when `C` is the circle through `h₀`. -/
private theorem AnnularCut.circleEssential_toggleHalfEdge_inl (cut : AnnularCut D)
    (h₀ : Fin (4 * n)) (hpair : D.edgePair.val h₀ ∉ cut.rayHalfEdges) (s : Fin n → Bool)
    (C : D.CrossingCircle s) :
    (cut.toggleHalfEdge h₀ hpair).circleEssential s (.inl C) =
      cut.circleEssential s (.inl C) +
        if (⟦h₀⟧ : D.CrossingCircle s) = C then (1 : ZMod 2) else 0 := by
  unfold AnnularCut.circleEssential AnnularCut.toggleHalfEdge
  dsimp only
  by_cases hmem : h₀ ∈ cut.rayHalfEdges
  · -- `h₀` is removed from the ray: in `ZMod 2`, subtracting its contribution is adding it.
    rw [ite_eq_left hmem, ← Finset.add_sum_erase _ _ hmem, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
  · -- `h₀` is added to the ray.
    rw [ite_eq_right hmem, Finset.sum_insert hmem, add_comm]

/-- Moving the arc through `h₀` across the puncture changes the parity of the circle through `h₀`
in every resolution. -/
theorem AnnularCut.circleEssential_toggleHalfEdge_self (cut : AnnularCut D) (h₀ : Fin (4 * n))
    (hpair : D.edgePair.val h₀ ∉ cut.rayHalfEdges) (s : Fin n → Bool) :
    (cut.toggleHalfEdge h₀ hpair).circleEssential s (.inl ⟦h₀⟧) =
      cut.circleEssential s (.inl ⟦h₀⟧) + 1 := by
  rw [cut.circleEssential_toggleHalfEdge_inl h₀ hpair s, ite_eq_left rfl]

/-- Moving the arc through `h₀` across the puncture does not change the parity of any circle that
does not pass through `h₀`. -/
theorem AnnularCut.circleEssential_toggleHalfEdge_ne (cut : AnnularCut D) (h₀ : Fin (4 * n))
    (hpair : D.edgePair.val h₀ ∉ cut.rayHalfEdges) (s : Fin n → Bool)
    {C : D.ResolvedCircle s} (hC : C ≠ .inl ⟦h₀⟧) :
    (cut.toggleHalfEdge h₀ hpair).circleEssential s C = cut.circleEssential s C := by
  cases C with
  | inr i => rfl
  | inl C =>
    have hne : (⟦h₀⟧ : D.CrossingCircle s) ≠ C := fun h => hC (congrArg Sum.inl h.symm)
    rw [cut.circleEssential_toggleHalfEdge_inl h₀ hpair s, ite_eq_right hne, add_zero]

/-- Moving a single arc across the puncture changes the annular grading of every enhanced state by
`±1`. This is the chain-level form of the remark after Lemma 1.1. -/
theorem AnnularCut.enhancedAnnularDegree_toggleHalfEdge_shift_pm_one (cut : AnnularCut D)
    (h₀ : Fin (4 * n)) (hpair : D.edgePair.val h₀ ∉ cut.rayHalfEdges) (e : D.EnhancedState) :
    (cut.toggleHalfEdge h₀ hpair).enhancedAnnularDegree e = cut.enhancedAnnularDegree e + 1 ∨
    (cut.toggleHalfEdge h₀ hpair).enhancedAnnularDegree e = cut.enhancedAnnularDegree e - 1 := by
  refine cut.enhancedAnnularDegree_flip_circle_shift_pm_one (cut.toggleHalfEdge h₀ hpair) e
    (.inl ⟦h₀⟧) ?_ fun C hC => cut.circleEssential_toggleHalfEdge_ne h₀ hpair e.fst hC
  -- The circle through `h₀` changes parity, since `x ≠ x + 1` in `ZMod 2`.
  rw [cut.circleEssential_toggleHalfEdge_self h₀ hpair]
  exact fun h => one_ne_zero (α := ZMod 2) (left_eq_add.mp h)

end PunctureShift

end Papers.arxiv_1505_04484
