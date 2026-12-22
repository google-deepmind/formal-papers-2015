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

public import Papers.arxiv_1505_04484.AnnularComplex
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# The `sl_2` action on sutured annular Khovanov homology

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) recalls, following Grigsby, Licata and Wehrli, that the vector spaces
attached to the cycles of a complete resolution of an annular link diagram are representations of
`sl_2`: a trivial cycle carries `V_0 ⊕ V_0`, an odd nontrivial cycle carries the standard
representation `V_1`, and an even nontrivial cycle carries the dual representation `V_1^*`. The
annular grading is the weight space grading. The action commutes with the term `d_Kh^0` of the
differential, and with no other term, so it descends to sutured annular Khovanov homology and to
none of the other homologies of the paper. This module constructs that action and proves these
statements.

## The representations

On a trivial circle `e` and `f` act by zero and `h` acts by zero, which is `V_0 ⊕ V_0`. On a
nontrivial (essential) circle `C` the operators are
`e v_- = σ(C) v_+`, `f v_+ = σ(C) v_-`, `h v_± = ± v_±`, where `σ(C) = ±1`.
For `σ(C) = 1` this is `V_1` in its standard basis; for `σ(C) = -1` it is `V_1^*` in the dual
basis. So the parity of the nesting depth of `C` enters only through the sign `σ(C)`, and the
structure `AnnularSign` records such a choice of signs on the circles of every resolution, subject
to three conditions on each saddle of the cube of resolutions:

* a circle not passing through the saddle keeps its sign (`sign_saddle_unchanged`);
* when a nontrivial circle merges with a trivial circle, the resulting nontrivial circle has the
  sign of the nontrivial one (`sign_merge_ess_triv`);
* when two nontrivial circles merge into a trivial circle, their signs are opposite
  (`sign_merge_ess_ess`).

In the setting of the paper the sign `(-1)^(nesting depth)` has these properties, because two
nontrivial circles can only merge when they are adjacent in the nesting order. That fact is not
used here: all results take an `AnnularSign` as a hypothesis, and `Unknot.lean` and
`Sl2Witnesses.lean` construct one for some braid closures.

On the tensor product over all circles `e`, `f` and `h` act by the Leibniz rule; these are the
matrices `sl2E`, `sl2F` and `sl2H` on enhanced states.

## Main results

* `sl2H_comm_sl2E`, `sl2H_comm_sl2F`, `sl2E_comm_sl2F`: the relations `[h, e] = 2 e`,
  `[h, f] = -2 f` and `[e, f] = h`.
* `sl2E_aDeg`, `sl2F_aDeg`, `sl2E_qDeg`, `sl2F_qDeg`: `e` has tridegree `(0, 2, 2)` and `f` has
  tridegree `(0, -2, -2)`.
* `dZero_comm_sl2H`, `dZero_comm_sl2E`, `dZero_comm_sl2F`: the action commutes with `d_Kh^0`,
  given here as the matrix `dZeroMat`.
* `sl2ECohom`, `sl2FCohom`, `sl2HCohom`: the induced maps on sutured annular Khovanov homology, the
  cohomology `EvalZeroCohom` of `(C(D), d_Kh^0)`.
* `sl2HCohom_eq_smul`: `h` acts on the part of annular degree `a` as multiplication by `a`.
* `sl2HCohom_comp_sl2ECohom_sub`, `sl2HCohom_comp_sl2FCohom_sub`, `sl2ECohom_comp_sl2FCohom_sub`:
  the three relations on homology.

## Structure of the proofs

The operators `e` and `f` are the two cases `b = true` and `b = false` of one matrix `sl2Step`,
which changes the label `b` of one essential circle to `!b`, and every statement about `e` and `f`
is proved once for `sl2Step`.

For the commutation with `d_Kh^0` it suffices to treat one edge of the cube. A split is the
transpose of a merge under the duality exchanging `v_+` and `v_-` (`splitEdge0_eq_mergeEdge0_rev`),
which reduces the claim to a merge of two circles `C₀`, `C₂` into a circle `C_t`. The entries of
`d_Kh^0` on such an edge are computed in `mergeEdge0_apply`. A circle other than `C₀`, `C₂`
contributes the same term to `d_Kh^0 ∘ e` and to `e ∘ d_Kh^0` by `sign_saddle_unchanged`
(`mergeEdge0_comm_unchanged_term`), and the terms of `C₀`, `C₂` and `C_t` match by a case analysis
on which of `C₀`, `C₂` are essential, using the other two conditions (`mergeEdge0_comm_active`).
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix

section Sl2Action

variable {n : ℕ} {D : OrientedPDCode n} (cut : AnnularCut D.toPDCode)

/-! ### Sign data and the operators `e`, `f`, `h` -/

/-- A choice of sign `σ(C) = ±1` for every circle of every resolution of `D`, compatible with the
saddles of the cube of resolutions. The sign of an essential circle records the parity of its
nesting depth: the circle carries the `sl_2` representation `V_1` if `σ(C) = 1` and `V_1^*` if
`σ(C) = -1`. This is the data needed to define the `sl_2` action on `(C(D), d_Kh^0)`. -/
structure AnnularSign where
  /-- Sign `±1` attached to each resolved circle of every state `s`. -/
  sign : ∀ (s : Fin n → Bool), D.toPDCode.ResolvedCircle s → ℤ
  sign_sq : ∀ s C, sign s C * sign s C = 1
  /-- Away from the changed crossing, circle signs are preserved by every saddle. -/
  sign_saddle_unchanged : ∀ {s t : Fin n → Bool} {c : Fin n}
      (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.toPDCode.circlesAt t c) = 1)
      (C : D.toPDCode.ResolvedCircle s),
      C ≠ .inl (⟦D.toPDCode.crossing c 0⟧ : D.toPDCode.CrossingCircle s) →
      C ≠ .inl (⟦D.toPDCode.crossing c 2⟧ : D.toPDCode.CrossingCircle s) →
      sign t (D.toPDCode.saddleResolvedCircleMap hst ht C) = sign s C
  /-- Merging an essential circle with a trivial circle preserves the sign of the essential
  circle. -/
  sign_merge_ess_triv : ∀ {s t : Fin n → Bool} {c : Fin n},
      (∀ j, j ≠ c → s j = t j) → s c ≠ t c → #(D.toPDCode.circlesAt s c) = 2 →
      let C₀ : D.toPDCode.ResolvedCircle s := .inl ⟦D.toPDCode.crossing c 0⟧
      let C₂ : D.toPDCode.ResolvedCircle s := .inl ⟦D.toPDCode.crossing c 2⟧
      let Ct : D.toPDCode.ResolvedCircle t := .inl ⟦D.toPDCode.crossing c 0⟧
      (cut.circleEssential s C₀ = 1 → cut.circleEssential s C₂ = 0 → sign t Ct = sign s C₀) ∧
      (cut.circleEssential s C₀ = 0 → cut.circleEssential s C₂ = 1 → sign t Ct = sign s C₂)
  /-- Two essential circles that merge into a trivial circle have opposite signs. -/
  sign_merge_ess_ess : ∀ {s t : Fin n → Bool} {c : Fin n},
      (∀ j, j ≠ c → s j = t j) → s c ≠ t c → #(D.toPDCode.circlesAt s c) = 2 →
      let C₀ : D.toPDCode.ResolvedCircle s := .inl ⟦D.toPDCode.crossing c 0⟧
      let C₂ : D.toPDCode.ResolvedCircle s := .inl ⟦D.toPDCode.crossing c 2⟧
      cut.circleEssential s C₀ = 1 → cut.circleEssential s C₂ = 1 →
      sign s C₀ + sign s C₂ = 0

variable (K : Type) [CommRing K]

/-- The raising operator `e` of `sl_2` on enhanced states: `e v_- = σ(C) v_+` on each essential
circle `C`, extended to labelings by the Leibniz rule. (The label `true` is `v_-`.) -/
@[expose] def sl2E (sgn : AnnularSign cut) :
    Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  Matrix.of fun e₂ e₁ =>
    if hs : e₂.fst = e₁.fst then
      ∑ C : D.toPDCode.ResolvedCircle e₁.fst,
        if cut.circleEssential e₁.fst C = 1 ∧ e₁.snd C = true ∧
            (hs ▸ e₂.snd : D.toPDCode.ResolvedCircle e₁.fst → Bool) =
              Function.update e₁.snd C false then
          (sgn.sign e₁.fst C : K)
        else 0
    else 0

/-- The lowering operator `f` of `sl_2` on enhanced states: `f v_+ = σ(C) v_-` on each essential
circle `C`, extended to labelings by the Leibniz rule. (The label `false` is `v_+`.) -/
@[expose] def sl2F (sgn : AnnularSign cut) :
    Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  Matrix.of fun e₂ e₁ =>
    if hs : e₂.fst = e₁.fst then
      ∑ C : D.toPDCode.ResolvedCircle e₁.fst,
        if cut.circleEssential e₁.fst C = 1 ∧ e₁.snd C = false ∧
            (hs ▸ e₂.snd : D.toPDCode.ResolvedCircle e₁.fst → Bool) =
              Function.update e₁.snd C true then
          (sgn.sign e₁.fst C : K)
        else 0
    else 0

/-- The Cartan operator `h` of `sl_2` on enhanced states: the diagonal matrix whose eigenvalue on
an enhanced state is its annular degree `cut.enhancedAnnularDegree`. -/
@[expose] def sl2H :
    Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  Matrix.diagonal fun e => (cut.enhancedAnnularDegree e : K)

/-! ### The common shape of `e` and `f` -/

/-- The matrix that changes the label `b` of one essential circle `C` to `!b`, with coefficient
`σ(C)`. The case `b = true` is `e` and the case `b = false` is `f`. -/
private def sl2Step (sgn : AnnularSign cut) (b : Bool) :
    Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  Matrix.of fun e₂ e₁ =>
    if hs : e₂.fst = e₁.fst then
      ∑ C : D.toPDCode.ResolvedCircle e₁.fst,
        if cut.circleEssential e₁.fst C = 1 ∧ e₁.snd C = b ∧
            (hs ▸ e₂.snd : D.toPDCode.ResolvedCircle e₁.fst → Bool) =
              Function.update e₁.snd C (!b) then
          (sgn.sign e₁.fst C : K)
        else 0
    else 0

private theorem sl2E_eq_sl2Step (sgn : AnnularSign cut) :
    sl2E cut K sgn = sl2Step cut K sgn true := rfl

private theorem sl2F_eq_sl2Step (sgn : AnnularSign cut) :
    sl2F cut K sgn = sl2Step cut K sgn false := rfl

/-- The entries of `sl2Step` between two labelings of the same resolution. -/
private theorem sl2Step_apply_same (sgn : AnnularSign cut) (b : Bool) {s : Fin n → Bool}
    (l₂ l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    sl2Step cut K sgn b ⟨s, l₂⟩ ⟨s, l₁⟩ =
      ∑ C : D.toPDCode.ResolvedCircle s,
        if cut.circleEssential s C = 1 ∧ l₁ C = b ∧ l₂ = Function.update l₁ C (!b) then
          (sgn.sign s C : K)
        else 0 :=
  dite_eq_left rfl

/-- `sl2Step` vanishes between enhanced states on different resolutions. -/
private theorem sl2Step_apply_of_ne (sgn : AnnularSign cut) (b : Bool)
    {e₂ e₁ : D.toPDCode.EnhancedState} (h : e₂.fst ≠ e₁.fst) :
    sl2Step cut K sgn b e₂ e₁ = 0 :=
  dite_eq_right h

/-- A nonzero entry of `sl2Step` changes the label `b` of one essential circle to `!b`. -/
private theorem exists_of_sl2Step_ne_zero (sgn : AnnularSign cut) (b : Bool)
    {e₂ e₁ : D.toPDCode.EnhancedState} (hne : sl2Step cut K sgn b e₂ e₁ ≠ 0) :
    ∃ C, cut.circleEssential e₁.fst C = 1 ∧ e₁.snd C = b ∧
      e₂ = ⟨e₁.fst, Function.update e₁.snd C (!b)⟩ := by
  obtain ⟨s₂, l₂⟩ := e₂
  obtain ⟨s₁, l₁⟩ := e₁
  by_cases hs : s₂ = s₁
  · subst hs
    rw [sl2Step_apply_same] at hne
    obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hess, hl, rfl⟩ := (ite_ne_right_iff.mp hC).left
    exact ⟨C, hess, hl, rfl⟩
  · exact absurd (sl2Step_apply_of_ne cut K sgn b hs) hne

/-- Changing one value of a labeling changes a sum of local weights by the difference of the two
weights at that circle. -/
private theorem sum_update_label {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Bool → ℤ)
    (l : ι → Bool) (C : ι) (v : Bool) :
    ∑ C', w C' (Function.update l C v C') = ∑ C', w C' (l C') + (w C v - w C (l C)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C),
    ← Finset.add_sum_erase (f := fun C' => w C' (l C')) _ (Finset.mem_univ C),
    Function.update_self,
    Finset.sum_congr rfl fun C' hC' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hC')]]
  ring

/-- Changing the label `b` of an essential circle to `!b` changes the annular degree by `2` if
`b = true` (from `v_-` to `v_+`) and by `-2` if `b = false`. -/
private theorem enhancedAnnularDegree_update_not {s : Fin n → Bool}
    (l : D.toPDCode.ResolvedCircle s → Bool) (C : D.toPDCode.ResolvedCircle s) (b : Bool)
    (hess : cut.circleEssential s C = 1) (hl : l C = b) :
    cut.enhancedAnnularDegree ⟨s, Function.update l C (!b)⟩ =
      cut.enhancedAnnularDegree ⟨s, l⟩ + if b then 2 else -2 := by
  have h := sum_update_label
    (fun C' v => AnnularCut.circleWeightVal (cut.circleEssential s C') v) l C (!b)
  simp only [AnnularCut.enhancedAnnularDegree, AnnularCut.labelingAnnularDegree]
  rw [h, hl, hess]
  cases b <;> simp [AnnularCut.circleWeightVal]

/-- Changing the label `b` of a circle to `!b` changes the quantum degree by `2` if `b = true`
and by `-2` if `b = false`. -/
private theorem enhancedQuantumDegree_update_not {s : Fin n → Bool}
    (l : D.toPDCode.ResolvedCircle s → Bool) (C : D.toPDCode.ResolvedCircle s) (b : Bool)
    (hl : l C = b) :
    D.enhancedQuantumDegree ⟨s, Function.update l C (!b)⟩ =
      D.enhancedQuantumDegree ⟨s, l⟩ + if b then 2 else -2 := by
  have h := sum_update_label (fun _ v => bif v then (-1 : ℤ) else 1) l C (!b)
  simp only [OrientedPDCode.enhancedQuantumDegree_def, Khovanov.labelingQuantumDegree_def]
  rw [h, hl]
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
    Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### Degrees of `e` and `f` -/

/-- The raising operator `e` raises the annular degree by `2`. -/
theorem sl2E_aDeg (sgn : AnnularSign cut) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2E cut K sgn e₂ e₁ ≠ 0) :
    cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ + 2 := by
  obtain ⟨C, hess, hl, rfl⟩ := exists_of_sl2Step_ne_zero cut K sgn true hne
  exact enhancedAnnularDegree_update_not cut e₁.snd C true hess hl

/-- The lowering operator `f` lowers the annular degree by `2`. -/
theorem sl2F_aDeg (sgn : AnnularSign cut) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2F cut K sgn e₂ e₁ ≠ 0) :
    cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ - 2 := by
  obtain ⟨C, hess, hl, rfl⟩ := exists_of_sl2Step_ne_zero cut K sgn false hne
  exact enhancedAnnularDegree_update_not cut e₁.snd C false hess hl

/-- The raising operator `e` raises the quantum degree by `2`. -/
theorem sl2E_qDeg (sgn : AnnularSign cut) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2E cut K sgn e₂ e₁ ≠ 0) :
    D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ + 2 := by
  obtain ⟨C, -, hl, rfl⟩ := exists_of_sl2Step_ne_zero cut K sgn true hne
  exact enhancedQuantumDegree_update_not e₁.snd C true hl

/-- The lowering operator `f` lowers the quantum degree by `2`. -/
theorem sl2F_qDeg (sgn : AnnularSign cut) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2F cut K sgn e₂ e₁ ≠ 0) :
    D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ - 2 := by
  obtain ⟨C, -, hl, rfl⟩ := exists_of_sl2Step_ne_zero cut K sgn false hne
  exact enhancedQuantumDegree_update_not e₁.snd C false hl

/-! ### The relations of `sl_2` on the chain groups -/

/-- The relation `[h, e] = 2 e`. -/
theorem sl2H_comm_sl2E (sgn : AnnularSign cut) :
    sl2H cut K * sl2E cut K sgn - sl2E cut K sgn * sl2H cut K = (2 : ℤ) • sl2E cut K sgn := by
  ext e₂ e₁
  simp only [Matrix.sub_apply, sl2H, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, zsmul_eq_mul, Int.cast_ofNat]
  by_cases h0 : sl2E cut K sgn e₂ e₁ = 0
  · simp [h0]
  · rw [sl2E_aDeg cut K sgn h0, Int.cast_add, Int.cast_ofNat]
    ring

/-- The relation `[h, f] = -2 f`. -/
theorem sl2H_comm_sl2F (sgn : AnnularSign cut) :
    sl2H cut K * sl2F cut K sgn - sl2F cut K sgn * sl2H cut K = (-2 : ℤ) • sl2F cut K sgn := by
  ext e₂ e₁
  simp only [Matrix.sub_apply, sl2H, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
  by_cases h0 : sl2F cut K sgn e₂ e₁ = 0
  · simp [h0]
  · rw [sl2F_aDeg cut K sgn h0, Int.cast_sub, Int.cast_ofNat]
    ring

/-- A sum over enhanced states whose terms vanish away from the resolution `s` is a sum over the
labelings of the circles of `s`. -/
private theorem sum_enhancedState_eq_sum_labeling (s : Fin n → Bool)
    (F : D.toPDCode.EnhancedState → K) (hF : ∀ x, x.fst ≠ s → F x = 0) :
    ∑ x, F x = ∑ l : D.toPDCode.ResolvedCircle s → Bool, F ⟨s, l⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun l _ => hF ⟨s', l⟩ hs')
    fun h => absurd (Finset.mem_univ s) h

/-- The entries of `M * sl2Step b`: a sum over the essential circles of the source labeled `b`. -/
private theorem mul_sl2Step_apply (sgn : AnnularSign cut) (b : Bool)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K) {s₂ s₁ : Fin n → Bool}
    (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool) (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) :
    (M * sl2Step cut K sgn b) ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      ∑ C : D.toPDCode.ResolvedCircle s₁,
        if cut.circleEssential s₁ C = 1 ∧ l₁ C = b then
          (sgn.sign s₁ C : K) * M ⟨s₂, l₂⟩ ⟨s₁, Function.update l₁ C (!b)⟩
        else 0 := by
  rw [Matrix.mul_apply, sum_enhancedState_eq_sum_labeling K s₁ _ fun x hx => by
    rw [sl2Step_apply_of_ne cut K sgn b hx, mul_zero]]
  simp_rw [sl2Step_apply_same, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  -- For a fixed circle `C` only the labeling `Function.update l₁ C (!b)` contributes.
  rw [Finset.sum_eq_single (Function.update l₁ C (!b))
    (fun l _ hl => by rw [ite_eq_right fun h => hl h.right.right, mul_zero])
    fun h => absurd (Finset.mem_univ _) h]
  by_cases hC : cut.circleEssential s₁ C = 1 ∧ l₁ C = b
  · rw [ite_eq_left hC, ite_eq_left ⟨hC.left, hC.right, rfl⟩, mul_comm]
  · rw [ite_eq_right hC, ite_eq_right fun h => hC ⟨h.left, h.right.left⟩, mul_zero]

/-- A labeling `l'` is obtained from `l` by changing the label `b` at `C` to `!b` if and only if
`l` is obtained from `l'` by changing the label `!b` at `C` to `b`. -/
private theorem update_not_eq_iff {ι : Type*} [DecidableEq ι] (l l' : ι → Bool) (C : ι)
    (b : Bool) :
    (l C = b ∧ l' = Function.update l C (!b)) ↔ (l' C = !b ∧ l = Function.update l' C b) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨Function.update_self .., by rw [Function.update_idem, Function.update_eq_self]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨Function.update_self .., by rw [Function.update_idem, ← h, Function.update_eq_self]⟩

/-- The entries of `sl2Step b * M`: a sum over the essential circles of the target labeled `!b`. -/
private theorem sl2Step_mul_apply (sgn : AnnularSign cut) (b : Bool)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K) {s₂ s₁ : Fin n → Bool}
    (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool) (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) :
    (sl2Step cut K sgn b * M) ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      ∑ C' : D.toPDCode.ResolvedCircle s₂,
        if cut.circleEssential s₂ C' = 1 ∧ l₂ C' = !b then
          (sgn.sign s₂ C' : K) * M ⟨s₂, Function.update l₂ C' b⟩ ⟨s₁, l₁⟩
        else 0 := by
  rw [Matrix.mul_apply, sum_enhancedState_eq_sum_labeling K s₂ _ fun x hx => by
    rw [sl2Step_apply_of_ne cut K sgn b (Ne.symm hx), zero_mul]]
  simp_rw [sl2Step_apply_same, Finset.sum_mul, update_not_eq_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C' _ => ?_
  -- For a fixed circle `C'` only the labeling `Function.update l₂ C' b` contributes.
  rw [Finset.sum_eq_single (Function.update l₂ C' b)
    (fun l _ hl => by rw [ite_eq_right fun h => hl h.right.right, zero_mul])
    fun h => absurd (Finset.mem_univ _) h]
  by_cases hC' : cut.circleEssential s₂ C' = 1 ∧ l₂ C' = !b
  · rw [ite_eq_left hC', ite_eq_left ⟨hC'.left, hC'.right, rfl⟩]
  · rw [ite_eq_right hC', ite_eq_right fun h => hC' ⟨h.left, h.right.left⟩, zero_mul]

/-- One term of `mul_sl2Step_apply` for `M = sl2Step b'`, expanded as a sum over a second
circle `C'`. -/
private theorem sl2Step_double_term (sgn : AnnularSign cut) (b b' : Bool) {s : Fin n → Bool}
    (l₂ l₁ : D.toPDCode.ResolvedCircle s → Bool) (C : D.toPDCode.ResolvedCircle s) :
    (if cut.circleEssential s C = 1 ∧ l₁ C = b then
      (sgn.sign s C : K) * sl2Step cut K sgn b' ⟨s, l₂⟩ ⟨s, Function.update l₁ C b'⟩
    else 0) =
    ∑ C' : D.toPDCode.ResolvedCircle s,
      if cut.circleEssential s C = 1 ∧ l₁ C = b ∧
          cut.circleEssential s C' = 1 ∧ Function.update l₁ C b' C' = b' ∧
          l₂ = Function.update (Function.update l₁ C b') C' (!b') then
        (sgn.sign s C : K) * (sgn.sign s C' : K)
      else 0 := by
  by_cases hC : cut.circleEssential s C = 1 ∧ l₁ C = b
  · rw [ite_eq_left hC, sl2Step_apply_same, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C' _ => ?_
    simp only [hC, true_and, mul_ite, mul_zero]
  · rw [ite_eq_right hC]
    exact (Finset.sum_eq_zero fun C' _ => ite_eq_right fun h => hC ⟨h.left, h.right.left⟩).symm

/-- The contribution of one circle `C` to `[e, f]`. The terms of `e f` and `f e` in which the two
operators act on different circles cancel; when both act on `C` the difference is the annular
weight of `C`. -/
private theorem sl2E_sl2F_diag_term (sgn : AnnularSign cut) {s : Fin n → Bool}
    (l₂ l₁ : D.toPDCode.ResolvedCircle s → Bool) (C : D.toPDCode.ResolvedCircle s) :
    (∑ C' : D.toPDCode.ResolvedCircle s,
      if cut.circleEssential s C = 1 ∧ l₁ C = false ∧
          cut.circleEssential s C' = 1 ∧ Function.update l₁ C true C' = true ∧
          l₂ = Function.update (Function.update l₁ C true) C' false then
        (sgn.sign s C : K) * (sgn.sign s C' : K)
      else 0) -
    (∑ C' : D.toPDCode.ResolvedCircle s,
      if cut.circleEssential s C' = 1 ∧ l₁ C' = true ∧
          cut.circleEssential s C = 1 ∧ Function.update l₁ C' false C = false ∧
          l₂ = Function.update (Function.update l₁ C' false) C true then
        (sgn.sign s C' : K) * (sgn.sign s C : K)
      else 0) =
    if l₂ = l₁ then (AnnularCut.circleWeightVal (cut.circleEssential s C) (l₁ C) : K)
    else 0 := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ C)]
  -- The terms with `C' ≠ C` cancel in pairs.
  have hoff : ∑ C' ∈ Finset.univ.erase C,
      ((if cut.circleEssential s C = 1 ∧ l₁ C = false ∧
            cut.circleEssential s C' = 1 ∧ Function.update l₁ C true C' = true ∧
            l₂ = Function.update (Function.update l₁ C true) C' false then
          (sgn.sign s C : K) * (sgn.sign s C' : K)
        else 0) -
       (if cut.circleEssential s C' = 1 ∧ l₁ C' = true ∧
            cut.circleEssential s C = 1 ∧ Function.update l₁ C' false C = false ∧
            l₂ = Function.update (Function.update l₁ C' false) C true then
          (sgn.sign s C' : K) * (sgn.sign s C : K)
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun C' hC' => ?_
    have hne : C' ≠ C := Finset.ne_of_mem_erase hC'
    rw [Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Function.update_comm hne.symm true false l₁, mul_comm (sgn.sign s C' : K), sub_eq_zero]
    exact if_congr (by tauto) rfl rfl
  rw [hoff, add_zero]
  -- The term with `C' = C`.
  have hsq : (sgn.sign s C : K) * (sgn.sign s C : K) = 1 := by
    rw [← Int.cast_mul, sgn.sign_sq, Int.cast_one]
  have hself : Function.update l₁ C (l₁ C) = l₁ := Function.update_eq_self C l₁
  by_cases hl : l₂ = l₁ <;> by_cases hess : cut.circleEssential s C = 1 <;>
    cases hlC : l₁ C <;> rw [hlC] at hself <;>
    simp [hl, hess, hlC, hsq, hself, AnnularCut.circleWeightVal]

/-- The relation `[e, f] = h`. -/
theorem sl2E_comm_sl2F (sgn : AnnularSign cut) :
    sl2E cut K sgn * sl2F cut K sgn - sl2F cut K sgn * sl2E cut K sgn = sl2H cut K := by
  rw [sl2E_eq_sl2Step, sl2F_eq_sl2Step]
  ext ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  rw [Matrix.sub_apply, mul_sl2Step_apply, mul_sl2Step_apply, sl2H, Matrix.diagonal_apply]
  by_cases hs : s₂ = s₁
  · subst hs
    -- Expand both products as double sums over circles and compare them circle by circle.
    simp only [Bool.not_false, Bool.not_true]
    simp_rw [sl2Step_double_term cut K sgn false true, sl2Step_double_term cut K sgn true false]
    simp only [Bool.not_false, Bool.not_true]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    simp_rw [sl2E_sl2F_diag_term cut K sgn l₂ l₁]
    by_cases hl : l₂ = l₁
    · subst hl
      simp only [↓reduceIte, AnnularCut.enhancedAnnularDegree, AnnularCut.labelingAnnularDegree,
        Int.cast_sum]
    · have hne : (⟨s₂, l₂⟩ : D.toPDCode.EnhancedState) ≠ ⟨s₂, l₁⟩ :=
        fun h => hl (eq_of_heq (Sigma.mk.inj_iff.mp h).right)
      simp [hl, hne]
  · have hne : (⟨s₂, l₂⟩ : D.toPDCode.EnhancedState) ≠ ⟨s₁, l₁⟩ :=
      fun h => hs (congrArg Sigma.fst h)
    have hzero : ∀ b l l', sl2Step cut K sgn b ⟨s₂, l⟩ ⟨s₁, l'⟩ = 0 :=
      fun b l l' => sl2Step_apply_of_ne cut K sgn b hs
    simp only [hzero, mul_zero, ite_self, Finset.sum_const_zero, sub_self, ite_eq_right hne]

/-! ### Commutation with `d_Kh^0` -/

/-- The term `d_Kh^0` of the differential of the annular Khovanov complex, as a matrix on enhanced
states: the entries of the Khovanov differential between states of equal annular degree. -/
@[expose] def dZeroMat (hD : D.toPDCode.IsPlanar) :
    Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  (annularFilteredComplex D hD K cut).dZero

private theorem dZeroMat_apply (hD : D.toPDCode.IsPlanar) (e₂ e₁ : D.toPDCode.EnhancedState) :
    dZeroMat cut K hD e₂ e₁ =
      if cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ then
        khovanovMatrix D hD K e₂ e₁
      else 0 := rfl

/-- The Cartan operator `h` commutes with `d_Kh^0`, because `d_Kh^0` preserves the annular
grading. -/
theorem dZero_comm_sl2H (hD : D.toPDCode.IsPlanar) :
    dZeroMat cut K hD * sl2H cut K = sl2H cut K * dZeroMat cut K hD := by
  ext e₂ e₁
  simp only [sl2H, Matrix.mul_diagonal, Matrix.diagonal_mul, dZeroMat_apply]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

/-! #### One edge of the cube of resolutions

Fix an edge `s → t` of the cube of resolutions, changing the smoothing of the crossing `c`. Write
`C₀` and `C₂` for the circles of `s` through the slots `0` and `2` of `c`, and `Ct` for the circle
of `t` through slot `0`. If `C₀ ≠ C₂` the edge merges `C₀` and `C₂` into `Ct`; the other case, a
split, is the transpose of a merge. -/

section Edge

variable {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)

/-- The circle of `s` through slot `0` of the crossing `c`. -/
local macro "C₀" : term =>
  `((Sum.inl ⟦($(Lean.mkIdent `D)).toPDCode.crossing $(Lean.mkIdent `c) 0⟧ :
    ($(Lean.mkIdent `D)).toPDCode.ResolvedCircle $(Lean.mkIdent `s)))
/-- The circle of `s` through slot `2` of the crossing `c`. -/
local macro "C₂" : term =>
  `((Sum.inl ⟦($(Lean.mkIdent `D)).toPDCode.crossing $(Lean.mkIdent `c) 2⟧ :
    ($(Lean.mkIdent `D)).toPDCode.ResolvedCircle $(Lean.mkIdent `s)))
/-- The circle of `t` through slot `0` of the crossing `c`. -/
local macro "Ct" : term =>
  `((Sum.inl ⟦($(Lean.mkIdent `D)).toPDCode.crossing $(Lean.mkIdent `c) 0⟧ :
    ($(Lean.mkIdent `D)).toPDCode.ResolvedCircle $(Lean.mkIdent `t)))

/-- The entry of `d_Kh^0` along a merge edge, without the sign of the edge. -/
private def mergeEdge0 (hs : #(D.toPDCode.circlesAt s c) = 2)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) : K :=
  if cut.labelingAnnularDegree t l₂ = cut.labelingAnnularDegree s l₁ then
    (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle t)).repr
      (D.toPDCode.resolutionMergeMap hst hc hs K (Khovanov.circleBasis K _ l₁)) l₂
  else 0

/-- The entry of `d_Kh^0` along a split edge, without the sign of the edge. -/
private def splitEdge0 (ht : #(D.toPDCode.circlesAt t c) = 2)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) : K :=
  if cut.labelingAnnularDegree t l₂ = cut.labelingAnnularDegree s l₁ then
    (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle t)).repr
      (D.toPDCode.resolutionSplitMap hst hc ht K (Khovanov.circleBasis K _ l₁)) l₂
  else 0

/-- Exchanging `v_+` and `v_-` on every circle negates the annular degree. -/
private theorem labelingAnnularDegree_not (s : Fin n → Bool)
    (l : D.toPDCode.ResolvedCircle s → Bool) :
    cut.labelingAnnularDegree s (fun C => !(l C)) = -cut.labelingAnnularDegree s l := by
  dsimp only [AnnularCut.labelingAnnularDegree]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  dsimp only [AnnularCut.circleWeightVal]
  cases l C <;> by_cases h : cut.circleEssential s C = 1 <;> simp [h]

/-- A split is the transpose of the merge along the reversed edge, under the duality exchanging
`v_+` and `v_-` on every circle. -/
private theorem splitEdge0_eq_mergeEdge0_rev (ht : #(D.toPDCode.circlesAt t c) = 2)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    splitEdge0 cut K hst hc ht l₂ l₁ =
      mergeEdge0 cut K (fun j hj => (hst j hj).symm) hc.symm ht
        (fun C => !(l₁ C)) (fun C => !(l₂ C)) := by
  have hdeg : (cut.labelingAnnularDegree t l₂ = cut.labelingAnnularDegree s l₁) ↔
      (cut.labelingAnnularDegree s (fun C => !(l₁ C)) =
        cut.labelingAnnularDegree t (fun C => !(l₂ C))) := by
    rw [labelingAnnularDegree_not, labelingAnnularDegree_not]
    omega
  have hrepr := Khovanov.circleDuality_apply_circleBasis
    (D.toPDCode.resolutionSplitMap hst hc ht K (Khovanov.circleBasis K _ l₁)) (fun C => !(l₂ C))
  simp only [Bool.not_not] at hrepr
  dsimp only [splitEdge0, mergeEdge0]
  rw [← hrepr, PDCode.circleDuality_resolutionSplitMap, Khovanov.circleDuality_comm,
    Khovanov.circleDuality_apply_circleBasis]
  exact if_congr hdeg rfl rfl

/-- A circle of `s` away from the crossing `c` is not sent to the circle `Ct`. -/
private theorem saddleResolvedCircleMap_ne_crossing (ht : #(D.toPDCode.circlesAt t c) = 1)
    {C : D.toPDCode.ResolvedCircle s} (hC0 : C ≠ C₀) (hC2 : C ≠ C₂) :
    D.toPDCode.saddleResolvedCircleMap hst ht C ≠ Ct :=
  fun h => ((D.toPDCode.saddleResolvedCircleMap_eq_crossing_iff hst ht C).mp h).elim hC0 hC2

/-- The saddle map is injective at every circle of `s` away from the crossing `c`. -/
private theorem saddleResolvedCircleMap_eq_iff_of_ne (ht : #(D.toPDCode.circlesAt t c) = 1)
    {C : D.toPDCode.ResolvedCircle s} (hC0 : C ≠ C₀) (hC2 : C ≠ C₂)
    (C' : D.toPDCode.ResolvedCircle s) :
    D.toPDCode.saddleResolvedCircleMap hst ht C' = D.toPDCode.saddleResolvedCircleMap hst ht C ↔
      C' = C := by
  rw [D.toPDCode.saddleResolvedCircleMap_eq_iff hst ht]
  exact ⟨fun h => h.elim id fun h' => h'.right.elim (absurd · hC0) (absurd · hC2), Or.inl⟩

/-- The labeling of `t` produced by merging a labeling `l` of `s` labels a circle `v_-` when some
circle of `s` mapping to it is labeled `v_-`. It is characterized by its values: it agrees with
`l` away from the crossing, and `Ct` is labeled `v_-` when `C₀` or `C₂` is. -/
private theorem eq_mergedLabeling_iff (ht : #(D.toPDCode.circlesAt t c) = 1)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l : D.toPDCode.ResolvedCircle s → Bool) :
    (l₂ = fun C => decide (∃ C', D.toPDCode.saddleResolvedCircleMap hst ht C' = C ∧ l C' = true)) ↔
      (∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l C) ∧
        l₂ Ct = (l C₀ || l C₂) := by
  have hrest : ∀ C, C ≠ C₀ → C ≠ C₂ →
      decide (∃ C', D.toPDCode.saddleResolvedCircleMap hst ht C' =
        D.toPDCode.saddleResolvedCircleMap hst ht C ∧ l C' = true) = l C := by
    intro C hC0 hC2
    simp only [saddleResolvedCircleMap_eq_iff_of_ne hst ht hC0 hC2, exists_eq_left,
      Bool.decide_eq_true]
  have hCt := D.toPDCode.decide_exists_saddleResolvedCircleMap_eq_crossing hst ht l
  constructor
  · rintro rfl
    exact ⟨hrest, hCt⟩
  · rintro ⟨hall, hlt⟩
    funext C'
    by_cases hC' : C' = Ct
    · rw [hC', hlt, hCt]
    · obtain ⟨C, rfl, -⟩ := D.toPDCode.existsUnique_saddleResolvedCircleMap_eq hst ht C' hC'
      have hC0 : C ≠ C₀ := by
        rintro rfl
        exact hC' ((D.toPDCode.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inl rfl))
      have hC2 : C ≠ C₂ := by
        rintro rfl
        exact hC' ((D.toPDCode.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inr rfl))
      rw [hall C hC0 hC2, hrest C hC0 hC2]

variable (hs : #(D.toPDCode.circlesAt s c) = 2)

local notation "ht" => D.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs

include hs in
private theorem crossing_zero_ne_two : C₀ ≠ C₂ :=
  fun h => AnnularCut.crossing_zero_ne_two_of_card_eq_two hs (Sum.inl.inj h)

/-- If two labelings agree away from a merge, their annular degrees are equal if and only if the
annular weight of `Ct` is the sum of the annular weights of `C₀` and `C₂`. -/
private theorem labelingAnnularDegree_eq_iff_of_merge
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool)
    (hall : ∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C) :
    cut.labelingAnnularDegree t l₂ = cut.labelingAnnularDegree s l₁ ↔
      AnnularCut.circleWeightVal (cut.circleEssential t Ct) (l₂ Ct) =
        AnnularCut.circleWeightVal (cut.circleEssential s C₀) (l₁ C₀) +
        AnnularCut.circleWeightVal (cut.circleEssential s C₂) (l₁ C₂) := by
  have hrest : ∑ C ∈ (Finset.univ.erase C₀).erase C₂,
        AnnularCut.circleWeightVal (cut.circleEssential s C) (l₁ C) =
      ∑ C' ∈ Finset.univ.erase Ct,
        AnnularCut.circleWeightVal (cut.circleEssential t C') (l₂ C') :=
    AnnularCut.sum_erase_two_saddle_eq hst ht _ _ fun C hC0 hC2 => by
      rw [cut.circleEssential_saddle_of_ne hst ht hC0 hC2, hall C hC0 hC2]
  dsimp only [AnnularCut.labelingAnnularDegree]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Ct),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ C₀),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨(crossing_zero_ne_two hs).symm, Finset.mem_univ C₂⟩), ← hrest]
  omega

/-- The entries of `d_Kh^0` along a merge edge. The entry from `l₁` to `l₂` is `1` if `l₂` agrees
with `l₁` away from the crossing, the labels of `C₀` and `C₂` are not both `v_-`, the circle `Ct`
is labeled `v_-` when one of `C₀`, `C₂` is, and the annular weight of `Ct` is the sum of those of
`C₀` and `C₂`. Otherwise it is `0`. -/
private theorem mergeEdge0_apply
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    mergeEdge0 cut K hst hc hs l₂ l₁ =
      if (∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C) ∧
          ¬(l₁ C₀ = true ∧ l₁ C₂ = true) ∧ l₂ Ct = (l₁ C₀ || l₁ C₂) ∧
          AnnularCut.circleWeightVal (cut.circleEssential t Ct) (l₂ Ct) =
            AnnularCut.circleWeightVal (cut.circleEssential s C₀) (l₁ C₀) +
            AnnularCut.circleWeightVal (cut.circleEssential s C₂) (l₁ C₂) then
        1
      else 0 := by
  dsimp only [mergeEdge0]
  rw [PDCode.resolutionMergeMap_circleBasis]
  by_cases hboth : l₁ C₀ = true ∧ l₁ C₂ = true
  · rw [ite_eq_left hboth, map_zero, Finsupp.zero_apply, ite_self,
      ite_eq_right fun h => h.right.left hboth]
  · rw [ite_eq_right hboth, Module.Basis.repr_self, Finsupp.single_apply, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [eq_comm (b := l₂), eq_mergedLabeling_iff]
    constructor
    · rintro ⟨hdeg, hall, hlt⟩
      exact ⟨hall, hboth, hlt,
        (labelingAnnularDegree_eq_iff_of_merge cut hst hc hs l₂ l₁ hall).mp hdeg⟩
    · rintro ⟨hall, -, hlt, hw⟩
      exact ⟨(labelingAnnularDegree_eq_iff_of_merge cut hst hc hs l₂ l₁ hall).mpr hw, hall, hlt⟩

/-- Two products of a coefficient with an indicator agree when their conditions are equivalent. -/
private theorem ite_mul_ite_congr {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R]
    [Decidable S] (x : K) (h : P ∧ Q ↔ R ∧ S) :
    (if P then x * (if Q then 1 else 0) else 0) = if R then x * (if S then 1 else 0) else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr h rfl rfl

/-- A circle `C` of `s` away from a merge contributes the same term to `d_Kh^0 ∘ sl2Step b` and
to `sl2Step b ∘ d_Kh^0`. -/
private theorem mergeEdge0_comm_unchanged_term (sgn : AnnularSign cut) (b : Bool)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool)
    (C : D.toPDCode.ResolvedCircle s) (hC0 : C ≠ C₀) (hC2 : C ≠ C₂) :
    (if cut.circleEssential t (D.toPDCode.saddleResolvedCircleMap hst ht C) = 1 ∧
        l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = !b then
      (sgn.sign t (D.toPDCode.saddleResolvedCircleMap hst ht C) : K) *
        mergeEdge0 cut K hst hc hs
          (Function.update l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) b) l₁
    else 0) =
    (if cut.circleEssential s C = 1 ∧ l₁ C = b then
      (sgn.sign s C : K) * mergeEdge0 cut K hst hc hs l₂ (Function.update l₁ C (!b))
    else 0) := by
  have hCt := saddleResolvedCircleMap_ne_crossing hst ht hC0 hC2
  rw [cut.circleEssential_saddle_of_ne hst ht hC0 hC2,
    sgn.sign_saddle_unchanged hst ht C hC0 hC2, mergeEdge0_apply, mergeEdge0_apply,
    Function.update_of_ne hC0.symm, Function.update_of_ne hC2.symm, Function.update_of_ne hCt.symm]
  -- Updating `l₂` at the image of `C` is updating `l₂ ∘ saddleResolvedCircleMap` at `C`.
  have hupd : ∀ C₁, Function.update l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) b
        (D.toPDCode.saddleResolvedCircleMap hst ht C₁) =
      Function.update (fun C₁ => l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C₁)) C b C₁ :=
    fun C₁ => by
      simp only [Function.update_apply, saddleResolvedCircleMap_eq_iff_of_ne hst ht hC0 hC2]
  -- The two conditions on the labels away from the crossing are equivalent.
  have hcond :
      (l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = !b ∧
        ∀ C₁, C₁ ≠ C₀ → C₁ ≠ C₂ →
          Function.update l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) b
            (D.toPDCode.saddleResolvedCircleMap hst ht C₁) = l₁ C₁) ↔
      (l₁ C = b ∧
        ∀ C₁, C₁ ≠ C₀ → C₁ ≠ C₂ →
          l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C₁) = Function.update l₁ C (!b) C₁) := by
    simp only [hupd]
    constructor
    · rintro ⟨h2, hall⟩
      have h1 : l₁ C = b := by simpa using (hall C hC0 hC2).symm
      refine ⟨h1, fun C₁ h10 h12 => ?_⟩
      rcases eq_or_ne C₁ C with rfl | hC₁
      · rw [h2, Function.update_self]
      · rw [Function.update_of_ne hC₁, ← hall C₁ h10 h12, Function.update_of_ne hC₁]
    · rintro ⟨h1, hall⟩
      have h2 : l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = !b := by
        simpa using hall C hC0 hC2
      refine ⟨h2, fun C₁ h10 h12 => ?_⟩
      rcases eq_or_ne C₁ C with rfl | hC₁
      · rw [h1, Function.update_self]
      · rw [Function.update_of_ne hC₁, hall C₁ h10 h12, Function.update_of_ne hC₁]
  apply ite_mul_ite_congr
  tauto

/-- The circles `C₀`, `C₂` and `Ct` of a merge contribute equally to `d_Kh^0 ∘ sl2Step b` and to
`sl2Step b ∘ d_Kh^0`. This is where the conditions `sign_merge_ess_triv` and `sign_merge_ess_ess`
on the signs are used. -/
private theorem mergeEdge0_comm_active (sgn : AnnularSign cut) (b : Bool)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    (if cut.circleEssential s C₀ = 1 ∧ l₁ C₀ = b then
        (sgn.sign s C₀ : K) * mergeEdge0 cut K hst hc hs l₂ (Function.update l₁ C₀ (!b))
      else 0) +
    (if cut.circleEssential s C₂ = 1 ∧ l₁ C₂ = b then
        (sgn.sign s C₂ : K) * mergeEdge0 cut K hst hc hs l₂ (Function.update l₁ C₂ (!b))
      else 0) =
    if cut.circleEssential t Ct = 1 ∧ l₂ Ct = !b then
      (sgn.sign t Ct : K) * mergeEdge0 cut K hst hc hs (Function.update l₂ Ct b) l₁
    else 0 := by
  have hne02 : C₀ ≠ C₂ := crossing_zero_ne_two hs
  rw [mergeEdge0_apply, mergeEdge0_apply, mergeEdge0_apply]
  -- The three conditions on the labels away from the crossing are the same condition.
  have h0 : (∀ C, C ≠ C₀ → C ≠ C₂ →
        l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = Function.update l₁ C₀ (!b) C) ↔
      ∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C :=
    forall_congr' fun C => imp_congr_right fun hC0 => by rw [Function.update_of_ne hC0]
  have h2 : (∀ C, C ≠ C₀ → C ≠ C₂ →
        l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = Function.update l₁ C₂ (!b) C) ↔
      ∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C :=
    forall_congr' fun C => imp_congr_right fun _ => imp_congr_right fun hC2 => by
      rw [Function.update_of_ne hC2]
  have ht' : (∀ C, C ≠ C₀ → C ≠ C₂ →
        Function.update l₂ Ct b (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C) ↔
      ∀ C, C ≠ C₀ → C ≠ C₂ → l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C :=
    forall_congr' fun C => imp_congr_right fun hC0 => imp_congr_right fun hC2 => by
      rw [Function.update_of_ne (saddleResolvedCircleMap_ne_crossing hst ht hC0 hC2)]
  simp only [h0, h2, ht', Function.update_self, Function.update_of_ne hne02,
    Function.update_of_ne hne02.symm]
  by_cases hall : ∀ C, C ≠ C₀ → C ≠ C₂ →
      l₂ (D.toPDCode.saddleResolvedCircleMap hst ht C) = l₁ C
  swap
  · simp only [hall, false_and, ↓reduceIte, mul_zero, add_zero, ite_self]
  simp only [eq_true hall, true_and]
  -- The remaining identity involves only the two merging circles and their labels. Abstract the
  -- signs, and split into cases according to which of `C₀`, `C₂` are essential.
  have h10 : cut.circleEssential s C₀ = 1 → cut.circleEssential s C₂ = 0 →
      (sgn.sign t Ct : K) = sgn.sign s C₀ := fun h0 h2 =>
    congrArg (Int.cast (R := K)) ((sgn.sign_merge_ess_triv hst hc hs).left h0 h2)
  have h01 : cut.circleEssential s C₀ = 0 → cut.circleEssential s C₂ = 1 →
      (sgn.sign t Ct : K) = sgn.sign s C₂ := fun h0 h2 =>
    congrArg (Int.cast (R := K)) ((sgn.sign_merge_ess_triv hst hc hs).right h0 h2)
  have h11 : cut.circleEssential s C₀ = 1 → cut.circleEssential s C₂ = 1 →
      (sgn.sign s C₀ : K) + (sgn.sign s C₂ : K) = 0 := fun h0 h2 => by
    rw [← Int.cast_add, sgn.sign_merge_ess_ess hst hc hs h0 h2, Int.cast_zero]
  rw [cut.circleEssential_merge_crossing hst hc hs]
  generalize (sgn.sign s C₀ : K) = σ₀ at h10 h01 h11 ⊢
  generalize (sgn.sign s C₂ : K) = σ₂ at h10 h01 h11 ⊢
  generalize (sgn.sign t Ct : K) = σt at h10 h01 h11 ⊢
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hzmod (cut.circleEssential s C₀) with he0 | he0 <;>
    rcases hzmod (cut.circleEssential s C₂) with he2 | he2
  · rw [he0, he2]
    simp
  · rw [h01 he0 he2, he0, he2]
    cases b <;> cases l₁ C₀ <;> cases l₁ C₂ <;> cases l₂ Ct <;>
      simp [AnnularCut.circleWeightVal]
  · rw [h10 he0 he2, he0, he2]
    cases b <;> cases l₁ C₀ <;> cases l₁ C₂ <;> cases l₂ Ct <;>
      simp [AnnularCut.circleWeightVal]
  · have hsum : σ₀ + σ₂ = 0 := h11 he0 he2
    rw [he0, he2]
    cases b <;> cases l₁ C₀ <;> cases l₁ C₂ <;> cases l₂ Ct <;>
      simp [AnnularCut.circleWeightVal, hsum]

/-- Along a merge edge, `d_Kh^0 ∘ sl2Step b` and `sl2Step b ∘ d_Kh^0` have the same entries. -/
private theorem mergeEdge0_comm_step (sgn : AnnularSign cut) (b : Bool)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    (∑ C : D.toPDCode.ResolvedCircle s,
      if cut.circleEssential s C = 1 ∧ l₁ C = b then
        (sgn.sign s C : K) * mergeEdge0 cut K hst hc hs l₂ (Function.update l₁ C (!b))
      else 0) =
    ∑ C' : D.toPDCode.ResolvedCircle t,
      if cut.circleEssential t C' = 1 ∧ l₂ C' = !b then
        (sgn.sign t C' : K) * mergeEdge0 cut K hst hc hs (Function.update l₂ C' b) l₁
      else 0 := by
  -- Split off the circles `C₀`, `C₂` on the left and `Ct` on the right.
  have hrest :
      (∑ C ∈ (Finset.univ.erase C₀).erase C₂,
        if cut.circleEssential s C = 1 ∧ l₁ C = b then
          (sgn.sign s C : K) * mergeEdge0 cut K hst hc hs l₂ (Function.update l₁ C (!b))
        else 0) =
      ∑ C' ∈ Finset.univ.erase Ct,
        if cut.circleEssential t C' = 1 ∧ l₂ C' = !b then
          (sgn.sign t C' : K) * mergeEdge0 cut K hst hc hs (Function.update l₂ C' b) l₁
        else 0 :=
    AnnularCut.sum_erase_two_saddle_eq hst ht _ _ fun C hC0 hC2 =>
      mergeEdge0_comm_unchanged_term cut K hst hc hs sgn b l₂ l₁ C hC0 hC2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₀),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨(crossing_zero_ne_two hs).symm, Finset.mem_univ C₂⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ Ct), ← add_assoc, hrest,
    mergeEdge0_comm_active cut K hst hc hs sgn b l₂ l₁]

end Edge

/-- Along a split edge, `d_Kh^0 ∘ sl2Step b` and `sl2Step b ∘ d_Kh^0` have the same entries. This
is the statement `mergeEdge0_comm_step` for the reversed edge, transposed. -/
private theorem splitEdge0_comm_step (sgn : AnnularSign cut) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (ht : #(D.toPDCode.circlesAt t c) = 2)
    (b : Bool)
    (l₂ : D.toPDCode.ResolvedCircle t → Bool) (l₁ : D.toPDCode.ResolvedCircle s → Bool) :
    (∑ C : D.toPDCode.ResolvedCircle s,
      if cut.circleEssential s C = 1 ∧ l₁ C = b then
        (sgn.sign s C : K) * splitEdge0 cut K hst hc ht l₂ (Function.update l₁ C (!b))
      else 0) =
    ∑ C' : D.toPDCode.ResolvedCircle t,
      if cut.circleEssential t C' = 1 ∧ l₂ C' = !b then
        (sgn.sign t C' : K) * splitEdge0 cut K hst hc ht (Function.update l₂ C' b) l₁
      else 0 := by
  have hmerge := mergeEdge0_comm_step cut K (fun j hj => (hst j hj).symm) hc.symm ht sgn b
    (fun C => !(l₁ C)) (fun C => !(l₂ C))
  symm
  convert hmerge using 1
  · refine Finset.sum_congr rfl fun C' _ => ?_
    have hnot : (fun C => !(Function.update l₂ C' b C)) =
        Function.update (fun C => !(l₂ C)) C' (!b) := by
      funext C; by_cases h : C = C' <;> simp [h]
    rw [splitEdge0_eq_mergeEdge0_rev, hnot]
    cases l₂ C' <;> cases b <;> simp
  · refine Finset.sum_congr rfl fun C _ => ?_
    have hnot : (fun C₁ => !(Function.update l₁ C (!b) C₁)) =
        Function.update (fun C₁ => !(l₁ C₁)) C b := by
      funext C₁; by_cases h : C₁ = C <;> simp [h]
    rw [splitEdge0_eq_mergeEdge0_rev, hnot]
    cases l₁ C <;> cases b <;> simp

/-! #### All edges -/

private lemma sum_ite_mul_zsmul {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (z : ℤ) (a f : ι → K) :
    (∑ i : ι, if P i then a i * (z • f i) else 0) =
      z • ∑ i : ι, if P i then a i * f i else 0 := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  · rw [smul_zero]

/-- The entries of `d_Kh^0` along the edge of the cube at the crossing `c`: the sign of the edge
times the entry of the merge or of the split. -/
private theorem dZeroMat_apply_edge (hD : D.toPDCode.IsPlanar) {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (hc : s₁ c ≠ s₂ c)
    (hsaddle : #(D.toPDCode.circlesAt s₁ c) = 2 ∨ #(D.toPDCode.circlesAt s₂ c) = 2)
    (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool) (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) :
    dZeroMat cut K hD ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      ((-1 : ℤ) ^ #{k : Fin n | s₁ k = false ∧ k < c}) •
        (if hs : #(D.toPDCode.circlesAt s₁ c) = 2 then
          mergeEdge0 cut K hst hc hs l₂ l₁
        else
          splitEdge0 cut K hst hc (hsaddle.resolve_left hs) l₂ l₁) := by
  rw [dZeroMat_apply, khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst, ← smul_ite_zero]
  congr 1
  by_cases hs : #(D.toPDCode.circlesAt s₁ c) = 2
  · rw [dite_eq_left hs, PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs]
    rfl
  · rw [dite_eq_right hs,
      PDCode.resolutionEdgeMap_eq_resolutionSplitMap _ _ _ _ _ (hsaddle.resolve_left hs)]
    rfl

/-- `sl2Step b` commutes with `d_Kh^0`. Both products are sums over essential circles
(`mul_sl2Step_apply`, `sl2Step_mul_apply`), and `d_Kh^0` is supported on the edges of the cube, so
the claim reduces to `mergeEdge0_comm_step` and `splitEdge0_comm_step`. -/
private theorem dZero_comm_step (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar) (b : Bool) :
    dZeroMat cut K hD * sl2Step cut K sgn b = sl2Step cut K sgn b * dZeroMat cut K hD := by
  ext ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  rw [mul_sl2Step_apply, sl2Step_mul_apply]
  by_cases hedge : ∃ c : Fin n, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k
  · obtain ⟨c, hc0, hc1, hst⟩ := hedge
    have hc : s₁ c ≠ s₂ c := by rw [hc0, hc1]; decide
    have hsaddle := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc
    simp_rw [dZeroMat_apply_edge cut K hD hc0 hc1 hst hc hsaddle]
    rw [sum_ite_mul_zsmul, sum_ite_mul_zsmul]
    congr 1
    by_cases hs : #(D.toPDCode.circlesAt s₁ c) = 2
    · simp only [dite_eq_left hs]
      exact mergeEdge0_comm_step cut K hst hc hs sgn b l₂ l₁
    · simp only [dite_eq_right hs]
      exact splitEdge0_comm_step cut K sgn hst hc (hsaddle.resolve_left hs) b l₂ l₁
  · have hzero : ∀ (la : D.toPDCode.ResolvedCircle s₂ → Bool)
        (lb : D.toPDCode.ResolvedCircle s₁ → Bool),
        dZeroMat cut K hD ⟨s₂, la⟩ ⟨s₁, lb⟩ = 0 := fun la lb => by
      rw [dZeroMat_apply, khovanovMatrix_eq_zero_of_not_edge D hD K lb la hedge, ite_self]
    simp_rw [hzero, mul_zero, ite_self]
    rw [Finset.sum_const_zero, Finset.sum_const_zero]

/-- The raising operator `e` commutes with `d_Kh^0`. -/
theorem dZero_comm_sl2E (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar) :
    dZeroMat cut K hD * sl2E cut K sgn = sl2E cut K sgn * dZeroMat cut K hD :=
  dZero_comm_step cut K sgn hD true

/-- The lowering operator `f` commutes with `d_Kh^0`. -/
theorem dZero_comm_sl2F (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar) :
    dZeroMat cut K hD * sl2F cut K sgn = sl2F cut K sgn * dZeroMat cut K hD :=
  dZero_comm_step cut K sgn hD false

/-! ### The induced action on sutured annular Khovanov homology

Sutured annular Khovanov homology in tridegree `(s, q, a)` is the cohomology `EvalZeroCohom s q a`
of `d_Kh^0`. A matrix on enhanced states which is homogeneous for the three gradings and commutes
with `dZeroMat` induces a map on it (`descendToEvalZeroCohom`). -/

section CohomologyDescent

private theorem evalZero_annularDeformedComplex_d (hD : D.toPDCode.IsPlanar)
    (e₂ e₁ : D.toPDCode.EnhancedState) :
    ((annularDeformedComplex D hD K cut).d e₂ e₁).eval 0 = dZeroMat cut K hD e₂ e₁ := by
  dsimp only [annularDeformedComplex, AnnularFilteredComplex.deformToPolyComplex,
    AnnularFilteredComplex.dDeformed, AnnularFilteredComplex.dZero, annularFilteredComplex,
    dZeroMat]
  simp only [Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, zero_mul, add_zero]
  rfl

/-- `d_Kh^0` has tridegree `(1, 0, 0)`. -/
private theorem dZeroMat_tridegree (hD : D.toPDCode.IsPlanar) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : dZeroMat cut K hD e₂ e₁ ≠ 0) :
    D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst + 1 ∧
      D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ ∧
      cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ := by
  rw [dZeroMat_apply] at hne
  obtain ⟨ha, hkh⟩ := ite_ne_right_iff.mp hne
  exact ⟨khovanovMatrix_hDeg D hD K hkh, khovanovMatrix_qDeg D hD K hkh, ha⟩

/-- The block of a matrix on enhanced states from tridegree `(s₁, q₁, a₁)` to tridegree
`(s₂, q₂, a₂)`. -/
private def restrictTridegMat (hD : D.toPDCode.IsPlanar)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K)
    (s₂ q₂ a₂ s₁ q₁ a₁ : ℤ) :
    Matrix ((annularDeformedComplex D hD K cut).TridegIdx s₂ q₂ a₂)
      ((annularDeformedComplex D hD K cut).TridegIdx s₁ q₁ a₁) K :=
  Matrix.of fun b₂ b₁ => M b₂.val b₁.val

private theorem evalZeroMat_d_eq_restrictTridegMat (hD : D.toPDCode.IsPlanar)
    (s₂ s₁ q a : ℤ) :
    GradedFreePolyComplex.evalZeroMat (annularDeformedComplex D hD K cut).d s₂ s₁ q a =
      restrictTridegMat cut K hD (dZeroMat cut K hD) s₂ q a s₁ q a := by
  ext b₂ b₁
  exact evalZero_annularDeformedComplex_d cut K hD b₂.val b₁.val

/-- Blocks multiply: if `N` shifts the tridegree by `(s₂ - s₁, q₂ - q₁, a₂ - a₁)`, then the block
of `M * N` from `(s₁, q₁, a₁)` to `(s₃, q₃, a₃)` is the product of the blocks through
`(s₂, q₂, a₂)`. -/
private theorem restrictTridegMat_mul (hD : D.toPDCode.IsPlanar)
    {M N : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K}
    (s₃ q₃ a₃ s₂ q₂ a₂ s₁ q₁ a₁ : ℤ)
    (hN_h : ∀ e₂ e₁, N e₂ e₁ ≠ 0 → D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst +
      (s₂ - s₁))
    (hN_q : ∀ e₂ e₁, N e₂ e₁ ≠ 0 → D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ +
      (q₂ - q₁))
    (hN_a : ∀ e₂ e₁, N e₂ e₁ ≠ 0 → cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ +
      (a₂ - a₁)) :
    restrictTridegMat cut K hD (M * N) s₃ q₃ a₃ s₁ q₁ a₁ =
      restrictTridegMat cut K hD M s₃ q₃ a₃ s₂ q₂ a₂ *
        restrictTridegMat cut K hD N s₂ q₂ a₂ s₁ q₁ a₁ := by
  classical
  ext b₃ b₁
  have hmul : (M * N) b₃.val b₁.val = ∑ e : D.toPDCode.EnhancedState, M b₃.val e * N e b₁.val :=
    Matrix.mul_apply
  rw [Matrix.mul_apply]
  -- Unfold the entries of the three blocks.
  change (M * N) b₃.val b₁.val =
    ∑ j : (annularDeformedComplex D hD K cut).TridegIdx s₂ q₂ a₂, M b₃.val j.val * N j.val b₁.val
  -- A state `e` with `N e b₁ ≠ 0` has tridegree `(s₂, q₂, a₂)`, so the sum over all enhanced
  -- states is a sum over the states of that tridegree.
  let P : D.toPDCode.EnhancedState → Prop := fun e =>
    (annularDeformedComplex D hD K cut).hDeg e = s₂ ∧
    (annularDeformedComplex D hD K cut).qDeg e = q₂ ∧
    (annularDeformedComplex D hD K cut).aDeg e = a₂
  have hsupp : ∀ e, M b₃.val e * N e b₁.val ≠ 0 → P e := by
    intro e hne
    have hN0 : N e b₁.val ≠ 0 := right_ne_zero_of_mul hne
    have hs₁ : D.stateCochainDegree b₁.val.fst = s₁ := b₁.property.left
    have hq₁ : D.enhancedQuantumDegree b₁.val = q₁ := b₁.property.right.left
    have ha₁ : cut.enhancedAnnularDegree b₁.val = a₁ := b₁.property.right.right
    exact ⟨(hN_h e _ hN0).trans (by omega), (hN_q e _ hN0).trans (by omega),
      (hN_a e _ hN0).trans (by omega)⟩
  rw [hmul, ← Finset.sum_filter_of_ne fun e _ => hsupp e]
  exact Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).right⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun b _ => ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩)
    fun _ _ => rfl

/-- For a matrix `M` of tridegree `(0, q₂ - q₁, a₂ - a₁)` commuting with `d_Kh^0`, the blocks of
`M` commute with the blocks of `d_Kh^0` from cohomological degree `s` to `s' = s + 1`. -/
private theorem restrictTridegMat_dZero_comm (hD : D.toPDCode.IsPlanar)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K)
    (s' s q₁ a₁ q₂ a₂ : ℤ) (hs : s' = s + 1)
    (hM_h : ∀ e₂ e₁, M e₂ e₁ ≠ 0 → D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst)
    (hM_q : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ + (q₂ - q₁))
    (hM_a : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ + (a₂ - a₁))
    (hcomm : dZeroMat cut K hD * M = M * dZeroMat cut K hD) :
    restrictTridegMat cut K hD (dZeroMat cut K hD) s' q₂ a₂ s q₂ a₂ *
        restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁ =
      restrictTridegMat cut K hD M s' q₂ a₂ s' q₁ a₁ *
        restrictTridegMat cut K hD (dZeroMat cut K hD) s' q₁ a₁ s q₁ a₁ := by
  rw [← restrictTridegMat_mul cut K hD s' q₂ a₂ s q₂ a₂ s q₁ a₁
      (fun e₂ e₁ h => by rw [hM_h e₂ e₁ h]; ring) hM_q hM_a,
    hcomm,
    restrictTridegMat_mul cut K hD s' q₂ a₂ s' q₁ a₁ s q₁ a₁
      (fun e₂ e₁ h => by rw [(dZeroMat_tridegree cut K hD h).left, hs]; ring)
      (fun e₂ e₁ h => by rw [(dZeroMat_tridegree cut K hD h).right.left]; ring)
      (fun e₂ e₁ h => by rw [(dZeroMat_tridegree cut K hD h).right.right]; ring)]

private theorem restrictTridegMat_mem_cycles (hD : D.toPDCode.IsPlanar)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K)
    (s q₁ a₁ q₂ a₂ : ℤ)
    (hM_h : ∀ e₂ e₁, M e₂ e₁ ≠ 0 → D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst)
    (hM_q : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ + (q₂ - q₁))
    (hM_a : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ + (a₂ - a₁))
    (hcomm : dZeroMat cut K hD * M = M * dZeroMat cut K hD)
    (x : (annularDeformedComplex D hD K cut).EvalZeroCycles s q₁ a₁) :
    restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁ *ᵥ x.val ∈
      (annularDeformedComplex D hD K cut).EvalZeroCycles s q₂ a₂ := by
  have hx : restrictTridegMat cut K hD (dZeroMat cut K hD) (s + 1) q₁ a₁ s q₁ a₁ *ᵥ x.val = 0 := by
    rw [← evalZeroMat_d_eq_restrictTridegMat]
    exact LinearMap.mem_ker.mp x.property
  rw [GradedFreePolyComplex.EvalZeroCycles, LinearMap.mem_ker]
  -- Unfold the differential of `EvalZeroCycles` as a block of `d_Kh^0`.
  change GradedFreePolyComplex.evalZeroMat (annularDeformedComplex D hD K cut).d (s + 1) s q₂ a₂ *ᵥ
    (restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁ *ᵥ x.val) = 0
  rw [evalZeroMat_d_eq_restrictTridegMat, Matrix.mulVec_mulVec,
    restrictTridegMat_dZero_comm cut K hD M (s + 1) s q₁ a₁ q₂ a₂ rfl hM_h hM_q hM_a hcomm,
    ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- The map induced on sutured annular Khovanov homology by a matrix `M` on enhanced states of
tridegree `(0, q₂ - q₁, a₂ - a₁)` which commutes with `d_Kh^0`. -/
private def descendToEvalZeroCohom (hD : D.toPDCode.IsPlanar)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K)
    (s q₁ a₁ q₂ a₂ : ℤ)
    (hM_h : ∀ e₂ e₁, M e₂ e₁ ≠ 0 → D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst)
    (hM_q : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ + (q₂ - q₁))
    (hM_a : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ + (a₂ - a₁))
    (hcomm : dZeroMat cut K hD * M = M * dZeroMat cut K hD) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q₁ a₁ →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s q₂ a₂ :=
  let C := annularDeformedComplex D hD K cut
  let lin : C.EvalZeroGroup s q₁ a₁ →ₗ[K] C.EvalZeroGroup s q₂ a₂ :=
    Matrix.mulVecLin (restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁)
  Submodule.mapQ (C.EvalZeroBoundaries s q₁ a₁) (C.EvalZeroBoundaries s q₂ a₂)
    (LinearMap.codRestrict (C.EvalZeroCycles s q₂ a₂)
      (lin.comp (C.EvalZeroCycles s q₁ a₁).subtype) fun x =>
        restrictTridegMat_mem_cycles cut K hD M s q₁ a₁ q₂ a₂ hM_h hM_q hM_a hcomm x)
    (by
      -- If `x = d_Kh^0 u` then `M x = d_Kh^0 (M u)`.
      intro x hx
      dsimp only [GradedFreePolyComplex.EvalZeroBoundaries] at hx ⊢
      rw [Submodule.mem_comap, LinearMap.mem_range] at hx
      rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.mem_range]
      obtain ⟨u, hu⟩ := hx
      have hu' : restrictTridegMat cut K hD (dZeroMat cut K hD) s q₁ a₁ (s - 1) q₁ a₁ *ᵥ u =
          x.val := by
        rw [← evalZeroMat_d_eq_restrictTridegMat]; exact hu
      refine ⟨Matrix.mulVecLin (restrictTridegMat cut K hD M (s - 1) q₂ a₂ (s - 1) q₁ a₁) u, ?_⟩
      -- Unfold `Matrix.mulVecLin` and the differential into `EvalZeroCycles`.
      change GradedFreePolyComplex.evalZeroMat C.d s (s - 1) q₂ a₂ *ᵥ
        (restrictTridegMat cut K hD M (s - 1) q₂ a₂ (s - 1) q₁ a₁ *ᵥ u) =
        restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁ *ᵥ x.val
      rw [evalZeroMat_d_eq_restrictTridegMat, Matrix.mulVec_mulVec,
        restrictTridegMat_dZero_comm cut K hD M s (s - 1) q₁ a₁ q₂ a₂ (by ring) hM_h hM_q hM_a
          hcomm,
        ← Matrix.mulVec_mulVec, hu'])

private theorem descendToEvalZeroCohom_mk (hD : D.toPDCode.IsPlanar)
    (M : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K)
    (s q₁ a₁ q₂ a₂ : ℤ)
    (hM_h : ∀ e₂ e₁, M e₂ e₁ ≠ 0 → D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst)
    (hM_q : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ + (q₂ - q₁))
    (hM_a : ∀ e₂ e₁, M e₂ e₁ ≠ 0 →
      cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ + (a₂ - a₁))
    (hcomm : dZeroMat cut K hD * M = M * dZeroMat cut K hD)
    (x : (annularDeformedComplex D hD K cut).EvalZeroCycles s q₁ a₁) :
    descendToEvalZeroCohom cut K hD M s q₁ a₁ q₂ a₂ hM_h hM_q hM_a hcomm
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨restrictTridegMat cut K hD M s q₂ a₂ s q₁ a₁ *ᵥ x.val,
          restrictTridegMat_mem_cycles cut K hD M s q₁ a₁ q₂ a₂ hM_h hM_q hM_a hcomm x⟩ := rfl

/-- `sl2Step b`, and so `e` and `f`, preserves the cohomological degree. -/
private theorem sl2Step_hDeg (sgn : AnnularSign cut) (b : Bool) {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2Step cut K sgn b e₂ e₁ ≠ 0) :
    D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst := by
  obtain ⟨C, -, -, rfl⟩ := exists_of_sl2Step_ne_zero cut K sgn b hne
  rfl

/-- The matrix `h` is diagonal. -/
private theorem eq_of_sl2H_ne_zero {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : sl2H (D := D) cut K e₂ e₁ ≠ 0) : e₂ = e₁ :=
  of_not_not fun h => hne (Matrix.diagonal_apply_ne _ h)

/-- The block of `h` in annular degree `a` is multiplication by `a`. -/
private theorem restrictTridegMat_sl2H (hD : D.toPDCode.IsPlanar) (s q a : ℤ) :
    restrictTridegMat cut K hD (sl2H (D := D) cut K) s q a s q a = (a : K) • 1 := by
  ext b₂ b₁
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : b₂ = b₁
  · subst h
    have ha : cut.enhancedAnnularDegree b₂.val = a := b₂.property.right.right
    have hdiag : sl2H (D := D) cut K b₂.val b₂.val = (cut.enhancedAnnularDegree b₂.val : K) :=
      Matrix.diagonal_apply_eq _ (b₂.val : D.toPDCode.EnhancedState)
    rw [ite_eq_left rfl]
    exact hdiag.trans (by rw [ha])
  · have hval : (b₂.val : D.toPDCode.EnhancedState) ≠ b₁.val := fun h' => h (Subtype.ext h')
    have hdiag : sl2H (D := D) cut K b₂.val b₁.val = 0 := Matrix.diagonal_apply_ne _ hval
    rw [ite_eq_right h]
    exact hdiag

/-- The raising operator `e` on sutured annular Khovanov homology, as a map from tridegree
`(s, q₁, a₁)` to tridegree `(s, q₂, a₂)` for any `q₂ = q₁ + 2` and `a₂ = a₁ + 2`. -/
def sl2ECohomMap (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar)
    (s q₁ a₁ q₂ a₂ : ℤ) (hq : q₂ = q₁ + 2) (ha : a₂ = a₁ + 2) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q₁ a₁ →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s q₂ a₂ :=
  descendToEvalZeroCohom cut K hD (sl2E cut K sgn) s q₁ a₁ q₂ a₂
    (fun _ _ h => sl2Step_hDeg cut K sgn true h)
    (fun _ _ h => by rw [sl2E_qDeg cut K sgn h]; omega)
    (fun _ _ h => by rw [sl2E_aDeg cut K sgn h]; omega)
    (dZero_comm_sl2E cut K sgn hD)

/-- The raising operator `e` on sutured annular Khovanov homology, of tridegree `(0, 2, 2)`. -/
def sl2ECohom (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar) (s q a : ℤ) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q a →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s (q + 2) (a + 2) :=
  sl2ECohomMap cut K sgn hD s q a (q + 2) (a + 2) rfl rfl

/-- The lowering operator `f` on sutured annular Khovanov homology, as a map from tridegree
`(s, q₁, a₁)` to tridegree `(s, q₂, a₂)` for any `q₂ = q₁ - 2` and `a₂ = a₁ - 2`. -/
def sl2FCohomMap (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar)
    (s q₁ a₁ q₂ a₂ : ℤ) (hq : q₂ = q₁ - 2) (ha : a₂ = a₁ - 2) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q₁ a₁ →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s q₂ a₂ :=
  descendToEvalZeroCohom cut K hD (sl2F cut K sgn) s q₁ a₁ q₂ a₂
    (fun _ _ h => sl2Step_hDeg cut K sgn false h)
    (fun _ _ h => by rw [sl2F_qDeg cut K sgn h]; omega)
    (fun _ _ h => by rw [sl2F_aDeg cut K sgn h]; omega)
    (dZero_comm_sl2F cut K sgn hD)

/-- The lowering operator `f` on sutured annular Khovanov homology, of tridegree
`(0, -2, -2)`. -/
def sl2FCohom (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar) (s q a : ℤ) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q a →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s (q - 2) (a - 2) :=
  sl2FCohomMap cut K sgn hD s q a (q - 2) (a - 2) rfl rfl

/-- The Cartan operator `h` on sutured annular Khovanov homology, of tridegree `(0, 0, 0)`. -/
def sl2HCohom (hD : D.toPDCode.IsPlanar) (s q a : ℤ) :
    (annularDeformedComplex D hD K cut).EvalZeroCohom s q a →ₗ[K]
      (annularDeformedComplex D hD K cut).EvalZeroCohom s q a :=
  descendToEvalZeroCohom cut K hD (sl2H (D := D) cut K) s q a q a
    (fun _ _ h => by rw [eq_of_sl2H_ne_zero cut K h])
    (fun _ _ h => by rw [eq_of_sl2H_ne_zero cut K h]; ring)
    (fun _ _ h => by rw [eq_of_sl2H_ne_zero cut K h]; ring)
    (dZero_comm_sl2H cut K hD)

/-- The Cartan operator `h` acts on sutured annular Khovanov homology in tridegree `(s, q, a)` as
multiplication by the annular degree `a`. -/
theorem sl2HCohom_eq_smul (hD : D.toPDCode.IsPlanar) (s q a : ℤ) :
    sl2HCohom cut K hD s q a = (a : K) • LinearMap.id := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun y => ?_
  -- Evaluate both sides on the class of the cycle `y`.
  change sl2HCohom cut K hD s q a (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((a : K) • y)
  rw [sl2HCohom, descendToEvalZeroCohom_mk]
  congr 1
  apply Subtype.ext
  -- The underlying vector of `(a : K) • y` is `(a : K) • y.val`.
  change restrictTridegMat cut K hD (sl2H (D := D) cut K) s q a s q a *ᵥ y.val = (a : K) • y.val
  rw [restrictTridegMat_sl2H, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The relation `[h, e] = 2 e` on sutured annular Khovanov homology. -/
theorem sl2HCohom_comp_sl2ECohom_sub (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar)
    (s q a : ℤ) :
    sl2HCohom cut K hD s (q + 2) (a + 2) ∘ₗ sl2ECohom cut K sgn hD s q a -
      sl2ECohom cut K sgn hD s q a ∘ₗ sl2HCohom cut K hD s q a =
    (2 : K) • sl2ECohom cut K sgn hD s q a := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    sl2HCohom_eq_smul, LinearMap.id_apply, map_smul, Int.cast_add, Int.cast_ofNat]
  rw [add_smul, add_sub_cancel_left]

/-- The relation `[h, f] = -2 f` on sutured annular Khovanov homology. -/
theorem sl2HCohom_comp_sl2FCohom_sub (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar)
    (s q a : ℤ) :
    sl2HCohom cut K hD s (q - 2) (a - 2) ∘ₗ sl2FCohom cut K sgn hD s q a -
      sl2FCohom cut K sgn hD s q a ∘ₗ sl2HCohom cut K hD s q a =
    (-2 : K) • sl2FCohom cut K sgn hD s q a := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    sl2HCohom_eq_smul, LinearMap.id_apply, map_smul, Int.cast_sub, Int.cast_ofNat]
  rw [sub_smul, sub_sub_cancel_left, neg_smul]

/-- The relation `[e, f] = h` on sutured annular Khovanov homology. -/
theorem sl2ECohom_comp_sl2FCohom_sub (sgn : AnnularSign cut) (hD : D.toPDCode.IsPlanar)
    (s q a : ℤ) :
    sl2ECohomMap cut K sgn hD s (q - 2) (a - 2) q a (by omega) (by omega) ∘ₗ
        sl2FCohom cut K sgn hD s q a -
      sl2FCohomMap cut K sgn hD s (q + 2) (a + 2) q a (by omega) (by omega) ∘ₗ
        sl2ECohom cut K sgn hD s q a =
    sl2HCohom cut K hD s q a := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun y => ?_
  -- Evaluate both sides on the class of the cycle `y`.
  change (sl2ECohomMap cut K sgn hD s (q - 2) (a - 2) q a (by omega) (by omega)
      (sl2FCohom cut K sgn hD s q a (Submodule.Quotient.mk y))) -
    (sl2FCohomMap cut K sgn hD s (q + 2) (a + 2) q a (by omega) (by omega)
      (sl2ECohom cut K sgn hD s q a (Submodule.Quotient.mk y))) =
    sl2HCohom cut K hD s q a (Submodule.Quotient.mk y)
  simp only [sl2ECohom, sl2FCohom, sl2ECohomMap, sl2FCohomMap, sl2HCohom,
    descendToEvalZeroCohom_mk]
  -- A difference of classes is the class of the difference.
  change Submodule.Quotient.mk (_ - _) = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  -- Pass to the underlying vectors of the cycles.
  change restrictTridegMat cut K hD (sl2E cut K sgn) s q a s (q - 2) (a - 2) *ᵥ
      (restrictTridegMat cut K hD (sl2F cut K sgn) s (q - 2) (a - 2) s q a *ᵥ y.val) -
    restrictTridegMat cut K hD (sl2F cut K sgn) s q a s (q + 2) (a + 2) *ᵥ
      (restrictTridegMat cut K hD (sl2E cut K sgn) s (q + 2) (a + 2) s q a *ᵥ y.val) =
    restrictTridegMat cut K hD (sl2H (D := D) cut K) s q a s q a *ᵥ y.val
  -- Both composites are blocks of products of matrices, and `[e, f] = h` holds for matrices.
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← restrictTridegMat_mul cut K hD s q a s (q - 2) (a - 2) s q a
      (fun _ _ h => by rw [sl2Step_hDeg cut K sgn false h]; ring)
      (fun _ _ h => by rw [sl2F_qDeg cut K sgn h]; ring)
      (fun _ _ h => by rw [sl2F_aDeg cut K sgn h]; ring),
    ← restrictTridegMat_mul cut K hD s q a s (q + 2) (a + 2) s q a
      (fun _ _ h => by rw [sl2Step_hDeg cut K sgn true h]; ring)
      (fun _ _ h => by rw [sl2E_qDeg cut K sgn h]; ring)
      (fun _ _ h => by rw [sl2E_aDeg cut K sgn h]; ring),
    ← Matrix.sub_mulVec, ← sl2E_comm_sl2F cut K sgn]
  rfl

end CohomologyDescent

end Sl2Action

end Papers.arxiv_1505_04484
