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

public import Papers.arxiv_1505_04484.Conjectures
public import Papers.arxiv_1505_04484.Sl2Action
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge

/-!
# The 1-strand unknot

The closure of the empty braid on one strand, `BR[1, {}]`, is a single essential circle. Its
deformed annular Khovanov complex has two generators `v_+` and `v_-`, in tridegrees `(0, 1, 1)`
and `(0, -1, -1)`, and zero differential (`unknot1DeformedComplexIso`).

This gives the base case `n = 0` of both conjectures of Section 4 of Hunt, Keese, Licata and
Morrison, *Computing annular Khovanov homology* (`arXiv:1505.04484v1`):

* `braidDimW_unknot1_zero`: `dim W_0 = q z + q^{-1} z^{-1}` (Conjecture 4.1 with no
  stabilizations);
* `braidDimW_unknot1_higher`: `W_k = 0` for all `k ≥ 1` (Conjecture 4.2).

It is also the smallest example of the `sl_2` action of Section 1: with the sign datum
`unknot1AnnularSign`, the operators `e`, `f` and `h` act on `span {v_+, v_-}` as on the standard
representation (`unknot1_sl2E_entry`, `unknot1_sl2F_entry`, `unknot1_sl2H_entries`), and `e` is
nonzero on sutured annular Khovanov homology (`unknot1_sl2ECohom_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section UnknotBaseCase

/-! ### The diagram and its two enhanced states -/

/-- The 1-strand unknot braid word `BR[1, {}]`. -/
@[expose] def unknot1 : BraidWord 1 := []

private theorem unknot1_cless : unknot1.closure.crossinglessComponentCount = 1 := by
  rw [crossinglessComponentCount_closure_eq]; decide

private theorem unknot1_pos : unknot1.closure.positiveCrossingCount = 0 := by
  rw [positiveCrossingCount_closure_eq]; decide

private theorem unknot1_neg : unknot1.closure.negativeCrossingCount = 0 := by
  rw [negativeCrossingCount_closure_eq]; decide

/-- The unique smoothing state on the 0-crossing diagram of `unknot1`. -/
@[expose] def unknot1S0 : Fin unknot1.length → Bool := Fin.elim0

/-- The circle of the diagram: its one crossingless component. -/
private def unknot1_circle : unknot1.closure.toPDCode.ResolvedCircle unknot1S0 :=
  Sum.inr ⟨0, by rw [unknot1_cless]; omega⟩

private theorem unknot1_circle_unique (s : Fin unknot1.length → Bool)
    (C : unknot1.closure.toPDCode.ResolvedCircle s) :
    ∃ h : s = unknot1S0, C = h ▸ unknot1_circle := by
  have hs : s = unknot1S0 := funext fun i => Fin.elim0 i
  subst hs
  refine ⟨rfl, ?_⟩
  rcases C with C | i
  · exfalso
    refine Quotient.inductionOn C fun h => ?_
    exact Fin.elim0 (Fin.cast (by decide) h)
  · congr 1
    apply Fin.ext
    have hlt : i.val < 1 := lt_of_lt_of_eq i.isLt unknot1_cless
    -- Simplify the `.val` of the `⟨0, _⟩` component index.
    change i.val = 0
    omega

/-- The diagram has only one circle. -/
private theorem unknot1_circle_eq (C : unknot1.closure.toPDCode.ResolvedCircle unknot1S0) :
    C = unknot1_circle := by
  obtain ⟨_, hC⟩ := unknot1_circle_unique unknot1S0 C
  exact hC

/-- A sum over the circles of the diagram has one term. -/
private theorem unknot1_sum_circle {M : Type*} [AddCommMonoid M]
    (f : unknot1.closure.toPDCode.ResolvedCircle unknot1S0 → M) :
    ∑ C, f C = f unknot1_circle :=
  Finset.sum_eq_single _ (fun C _ hne => absurd (unknot1_circle_eq C) hne)
    fun h => absurd (Finset.mem_univ _) h

/-- The two enhanced states of `BR[1, {}]`: `unknot1State false` (`v_+`) and
`unknot1State true` (`v_-`). -/
@[expose] def unknot1State (b : Bool) : unknot1.closure.toPDCode.EnhancedState :=
  ⟨unknot1S0, fun _ => b⟩

/-- Every enhanced state is `v_+` or `v_-`. -/
private theorem exists_eq_unknot1State (e : unknot1.closure.toPDCode.EnhancedState) :
    ∃ b, e = unknot1State b := by
  obtain ⟨s, l⟩ := e
  obtain rfl : s = unknot1S0 := funext fun i => Fin.elim0 i
  exact ⟨l unknot1_circle,
    Sigma.ext rfl (heq_of_eq (_root_.funext fun C => congrArg l (unknot1_circle_eq C)))⟩

private def unknot1_basisEquiv :
    unknot1.closure.toPDCode.EnhancedState ≃ (PUnit ⊕ PUnit) where
  toFun e :=
    if e.snd (by
      have hs : e.fst = unknot1S0 := funext fun i => Fin.elim0 i
      exact hs ▸ unknot1_circle) then Sum.inr PUnit.unit else Sum.inl PUnit.unit
  invFun
    | Sum.inl _ => unknot1State false
    | Sum.inr _ => unknot1State true
  left_inv e := by
    obtain ⟨b, rfl⟩ := exists_eq_unknot1State e
    cases b <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ <;> simp [unknot1State]

/-- The tridegrees of the two enhanced states: `v_+` is in `(0, 1, 1)` and `v_-` is in
`(0, -1, -1)`. -/
private theorem unknot1_state_gradings (b : Bool) :
    unknot1.closure.stateCochainDegree (unknot1State b).fst = 0 ∧
    unknot1.closure.enhancedQuantumDegree (unknot1State b) = (if b then -1 else 1) ∧
    (braidAnnularCut unknot1).enhancedAnnularDegree (unknot1State b) = (if b then -1 else 1) := by
  have hcube : unknot1S0 = PDCode.cubeState (∅ : Finset (Fin unknot1.length)) :=
    funext fun i => Fin.elim0 i
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [unknot1State]
    rw [hcube, OrientedPDCode.stateCochainDegree_cubeState, unknot1_neg, Finset.card_empty]
    omega
  · rw [OrientedPDCode.enhancedQuantumDegree_def, Khovanov.labelingQuantumDegree_def]
    dsimp only [unknot1State]
    refine (congrArg (_ + ·) (unknot1_sum_circle _)).trans ?_
    rw [hcube, OrientedPDCode.stateQuantumShift_cubeState, unknot1_pos, unknot1_neg,
      Finset.card_empty]
    cases b <;> decide
  · unfold AnnularCut.enhancedAnnularDegree AnnularCut.labelingAnnularDegree
    dsimp only [unknot1State]
    refine (unknot1_sum_circle _).trans ?_
    dsimp only [unknot1_circle, AnnularCut.circleEssential, braidAnnularCut,
      AnnularCut.circleWeightVal]
    cases b <;> decide

/-! ### The complex and the base cases of the conjectures -/

/-- Over any field `K`, the deformed annular Khovanov complex of the 1-strand unknot `BR[1, {}]` is
graded-isomorphic to `elemZero 0 1 1 ⊕ elemZero 0 (-1) (-1)`. -/
def unknot1DeformedComplexIso (K : Type) [Field K] :
    GradedFreePolyComplex.Iso
      (braidAnnularDeformedComplex unknot1 K)
      ((GradedFreePolyComplex.elemZero (K := K) 0 1 1).directSum
        (GradedFreePolyComplex.elemZero (K := K) 0 (-1) (-1))) := by
  refine (GradedFreePolyComplex.isoOfBasisEquiv unknot1_basisEquiv.symm ?_ ?_ ?_ ?_).symm
  · rintro (⟨⟩ | ⟨⟩)
    · exact (unknot1_state_gradings false).left
    · exact (unknot1_state_gradings true).left
  · rintro (⟨⟩ | ⟨⟩)
    · exact (unknot1_state_gradings false).right.left
    · exact (unknot1_state_gradings true).right.left
  · rintro (⟨⟩ | ⟨⟩)
    · exact (unknot1_state_gradings false).right.right
    · exact (unknot1_state_gradings true).right.right
  · intro x₂ x₁
    -- Both differentials vanish: all generators are in cohomological degree `0`.
    have hdeg : ∀ e : unknot1.closure.toPDCode.EnhancedState,
        (braidAnnularDeformedComplex unknot1 K).hDeg e = 0 := fun e => by
      obtain ⟨b, rfl⟩ := exists_eq_unknot1State e
      exact (unknot1_state_gradings b).left
    have hzero : (braidAnnularDeformedComplex unknot1 K).d
        (unknot1_basisEquiv.symm x₂) (unknot1_basisEquiv.symm x₁) = 0 := by
      by_contra hne
      have hd := (braidAnnularDeformedComplex unknot1 K).d_hDeg _ _ hne
      rw [hdeg, hdeg] at hd
      omega
    have hrhs : ((GradedFreePolyComplex.elemZero (K := K) 0 1 1).directSum
        (GradedFreePolyComplex.elemZero (K := K) 0 (-1) (-1))).d x₂ x₁ = 0 := by
      rcases x₂ with ⟨⟩ | ⟨⟩ <;> rcases x₁ with ⟨⟩ | ⟨⟩ <;> rfl
    exact hzero.trans hrhs.symm

/-- The reduced normal form of the complex of `BR[1, {}]`: two free summands and no torsion. -/
private def unknot1NormalForm : List GradedFreePolyComplex.ElemSummand :=
  [.zero 0 1 1, .zero 0 (-1) (-1)]

/-- The invariants `W_i` of `BR[1, {}]` are read off from `unknot1NormalForm`. -/
private theorem unknot1_dimW_eq (K : Type) [Field K] (i : ℕ) (s q a : ℤ) :
    (braidAnnularDeformedComplex unknot1 K).dimW i s q a =
      match i with
      | 0 => GradedFreePolyComplex.normalFormZeroCount unknot1NormalForm s q a
      | k + 1 => GradedFreePolyComplex.normalFormStepCount unknot1NormalForm (k + 1) s q a := by
  have hred : GradedFreePolyComplex.IsReducedNormalForm unknot1NormalForm := by
    intro e he
    simp only [unknot1NormalForm, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  have hnf : GradedFreePolyComplex.Iso
      ((GradedFreePolyComplex.elemZero (K := K) 0 1 1).directSum
        (GradedFreePolyComplex.elemZero (K := K) 0 (-1) (-1)))
      (GradedFreePolyComplex.normalFormComplex unknot1NormalForm) :=
    ((GradedFreePolyComplex.Iso.directSum (GradedFreePolyComplex.Iso.refl _)
      (GradedFreePolyComplex.elemZeroIsoNormalForm 0 (-1) (-1))).trans
        (GradedFreePolyComplex.normalFormComplexConsIso (.zero 0 1 1) [.zero 0 (-1) (-1)]).symm)
  exact GradedFreePolyComplex.dimW_eq_of_reducedNormalForm hred
    ⟨((unknot1DeformedComplexIso K).trans hnf).toHomotopyEquiv⟩ i s q a

/-- **Base-case verification of Conjecture 4.1 (`n = 0`)**: Over any field `K`, the 1-strand
unknot `stabilizedUnknot [] = BR[1, {}]` has `dim W_0 = q z + q^{-1} z^{-1}`. -/
theorem braidDimW_unknot1_zero (K : Type) [Field K] (s q a : ℤ) :
    braidDimW (stabilizedUnknot []) K 0 s q a =
      if s = 0 ∧ ((q = 1 ∧ a = 1) ∨ (q = -1 ∧ a = -1)) then 1 else 0 := by
  -- `stabilizedUnknot []` is definitionally `unknot1`.
  change (braidAnnularDeformedComplex unknot1 K).dimW 0 s q a = _
  rw [unknot1_dimW_eq]
  simp only [unknot1NormalForm, GradedFreePolyComplex.normalFormZeroCount, List.count_cons,
    List.count_nil, beq_iff_eq, GradedFreePolyComplex.ElemSummand.zero.injEq]
  by_cases hs : s = 0 <;> by_cases hq1 : q = 1 <;> by_cases ha1 : a = 1 <;>
    by_cases hqm : q = -1 <;> by_cases ham : a = -1 <;> simp_all [eq_comm]

/-- **Base-case verification of Conjecture 4.2**: All higher invariants `W_{k+1}` vanish on
`BR[1, {}]` over any field `K`. -/
theorem braidDimW_unknot1_higher (K : Type) [Field K] (k : ℕ) (s q a : ℤ) :
    braidDimW (stabilizedUnknot []) K (k + 1) s q a = 0 := by
  -- `stabilizedUnknot []` is definitionally `unknot1`.
  change (braidAnnularDeformedComplex unknot1 K).dimW (k + 1) s q a = 0
  rw [unknot1_dimW_eq]
  simp [unknot1NormalForm, GradedFreePolyComplex.normalFormStepCount]

/-! ### The `sl_2` action -/

/-- Sign data for the 1-strand unknot `BR[1, {}]`: the sign `+1` on its single essential circle.
There are no saddles, so the conditions of `AnnularSign` are empty. With this sign the circle
carries the standard representation `V_1`. -/
def unknot1AnnularSign : AnnularSign (D := unknot1.closure) (braidAnnularCut unknot1) where
  sign _ _ := 1
  sign_sq _ _ := rfl
  sign_saddle_unchanged := fun {_ _ c} => Fin.elim0 c
  sign_merge_ess_triv := fun {_ _ c} => Fin.elim0 c
  sign_merge_ess_ess := fun {_ _ c} => Fin.elim0 c

/-- On `BR[1, {}]` the raising operator satisfies `e v_- = v_+`. -/
theorem unknot1_sl2E_entry (K : Type) [CommRing K] :
    sl2E (braidAnnularCut unknot1) K unknot1AnnularSign
      (unknot1State false) (unknot1State true) = 1 := by
  have hupd : (fun _ : unknot1.closure.toPDCode.ResolvedCircle unknot1S0 => false) =
      Function.update (fun _ => true) unknot1_circle false :=
    _root_.funext fun C => by rw [unknot1_circle_eq C, Function.update_self]
  dsimp only [sl2E, Matrix.of_apply, unknot1State]
  simp only [↓reduceDIte]
  rw [unknot1_sum_circle]
  simp [unknot1_circle, AnnularCut.circleEssential, braidAnnularCut, unknot1AnnularSign, hupd]

/-- On `BR[1, {}]` the lowering operator satisfies `f v_+ = v_-`. -/
theorem unknot1_sl2F_entry (K : Type) [CommRing K] :
    sl2F (braidAnnularCut unknot1) K unknot1AnnularSign
      (unknot1State true) (unknot1State false) = 1 := by
  have hupd : (fun _ : unknot1.closure.toPDCode.ResolvedCircle unknot1S0 => true) =
      Function.update (fun _ => false) unknot1_circle true :=
    _root_.funext fun C => by rw [unknot1_circle_eq C, Function.update_self]
  dsimp only [sl2F, Matrix.of_apply, unknot1State]
  simp only [↓reduceDIte]
  rw [unknot1_sum_circle]
  simp [unknot1_circle, AnnularCut.circleEssential, braidAnnularCut, unknot1AnnularSign, hupd]

/-- On `BR[1, {}]` the Cartan operator satisfies `h v_+ = v_+` and `h v_- = -v_-`. -/
theorem unknot1_sl2H_entries (K : Type) [CommRing K] :
    sl2H (D := unknot1.closure) (braidAnnularCut unknot1) K
        (unknot1State false) (unknot1State false) = 1 ∧
    sl2H (D := unknot1.closure) (braidAnnularCut unknot1) K
        (unknot1State true) (unknot1State true) = -1 := by
  have h0 := (unknot1_state_gradings false).right.right
  have h1 := (unknot1_state_gradings true).right.right
  exact ⟨by simp [sl2H, h0], by simp [sl2H, h1]⟩

/-- Sutured annular Khovanov homology of `BR[1, {}]` is one-dimensional in tridegree
`(0, -1, -1)`, by Theorem 1.5 and the computation of the invariants `W_i`. -/
private theorem unknot1_finrank_evalZeroCohom (K : Type) [Field K] :
    Module.finrank K ((braidAnnularDeformedComplex unknot1 K).EvalZeroCohom 0 (-1) (-1)) = 1 := by
  have hW₀ : (braidAnnularDeformedComplex unknot1 K).dimW 0 0 (-1) (-1) = 1 :=
    braidDimW_unknot1_zero K 0 (-1) (-1)
  have hW : ∀ i ∈ Finset.Icc 1 (braidAnnularDeformedComplex unknot1 K).maxTorsionOrder,
      (braidAnnularDeformedComplex unknot1 K).dimW i 0 (-1) (-1) +
        (braidAnnularDeformedComplex unknot1 K).dimW i (0 - 1) (-1) (-1 + 2 * (i : ℤ)) = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).left
    exact (congrArg₂ (· + ·) (braidDimW_unknot1_higher K k _ _ _)
      (braidDimW_unknot1_higher K k _ _ _)).trans (add_zero 0)
  rw [braidAnnularDeformedComplex, finrank_suturedAnnular_eq_dimW]
  exact (congrArg₂ (· + ·) hW₀ (Finset.sum_eq_zero hW)).trans (add_zero 1)

/-- The lowering operator `f` vanishes on sutured annular Khovanov homology of `BR[1, {}]` in
tridegree `(0, -1, -1)`, because there are no enhanced states of quantum degree `-3`. -/
private theorem unknot1_sl2FCohom_eq_zero (K : Type) [Field K] :
    sl2FCohom (braidAnnularCut unknot1) K unknot1AnnularSign unknot1.isPlanar_closure
      0 (-1) (-1) = 0 := by
  have hempty : IsEmpty ((annularDeformedComplex unknot1.closure unknot1.isPlanar_closure K
      (braidAnnularCut unknot1)).TridegIdx 0 (-1 - 2) (-1 - 2)) := by
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    obtain ⟨b, rfl⟩ := exists_eq_unknot1State e
    have hq : unknot1.closure.enhancedQuantumDegree (unknot1State b) = -1 - 2 := he.right.left
    rw [(unknot1_state_gradings b).right.left] at hq
    cases b <;> simp at hq
  -- So the target of `f` is zero: its elements are classes of vectors indexed by the empty type.
  have hsub : Subsingleton ((annularDeformedComplex unknot1.closure unknot1.isPlanar_closure K
      (braidAnnularCut unknot1)).EvalZeroCohom 0 (-1 - 2) (-1 - 2)) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (_root_.funext fun i => hempty.elim i))⟩
  exact LinearMap.ext fun x => hsub.elim _ _

/-- On sutured annular Khovanov homology of `BR[1, {}]` over a field `K`, the raising operator
`e` from tridegree `(0, -1, -1)` to tridegree `(0, 1, 1)` is nonzero. So the action of `sl_2`
on homology constructed in `Sl2Action.lean` is not trivial.

Indeed `f` vanishes in tridegree `(0, -1, -1)`, so `e = 0` there would give `h = [e, f] = 0`,
while `h` is multiplication by `-1` on this one-dimensional space. -/
theorem unknot1_sl2ECohom_ne_zero (K : Type) [Field K] :
    sl2ECohom (braidAnnularCut unknot1) K unknot1AnnularSign unknot1.isPlanar_closure 0 (-1) (-1) ≠
      0 := by
  intro he
  -- With `e = 0` and `f = 0` the relation `[e, f] = h` reads `0 = -1` on the homology.
  have hbr := sl2ECohom_comp_sl2FCohom_sub (braidAnnularCut unknot1) K unknot1AnnularSign
    unknot1.isPlanar_closure 0 (-1) (-1)
  rw [he, unknot1_sl2FCohom_eq_zero, LinearMap.comp_zero, LinearMap.comp_zero, sub_self,
    sl2HCohom_eq_smul, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hbr
  -- But the homology is not zero.
  have hnt : Nontrivial ((braidAnnularDeformedComplex unknot1 K).EvalZeroCohom 0 (-1) (-1)) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [unknot1_finrank_evalZeroCohom]; exact one_pos)
  obtain ⟨x, hx⟩ :=
    exists_ne (0 : (braidAnnularDeformedComplex unknot1 K).EvalZeroCohom 0 (-1) (-1))
  exact hx (neg_eq_zero.mp (LinearMap.congr_fun hbr.symm x))

end UnknotBaseCase

end Papers.arxiv_1505_04484
