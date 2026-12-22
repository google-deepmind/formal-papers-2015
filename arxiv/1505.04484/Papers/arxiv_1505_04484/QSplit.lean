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

public import Papers.arxiv_1505_04484.Uniqueness

/-!
# Splitting a complex by quantum degree

The differential of a `GradedFreePolyComplex` preserves the quantum grading, so the complex is
the direct sum of its pieces in each quantum degree:
`C ≅ (C.restrictQ q₀).directSum (C.restrictNotQ q₀)` (`isoDirectSumRestrictQ`). Consequently the
invariants `W_i` of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) can be computed one quantum degree at a time:
`C.dimW i s q₀ a = (C.restrictQ q₀).dimW i s q₀ a` (`dimW_eq_dimW_restrictQ`).

This is what makes the certified computations of Section 3 feasible: the complex of a braid
closure with eight or ten crossings is far too large to put in normal form inside the kernel, but
its piece in a single extreme quantum degree has only a handful of generators.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open Polynomial Matrix Finset

namespace GradedFreePolyComplex

section QSplit

variable {K : Type} [CommRing K]

/-- A nonzero homogeneous matrix entry joins basis elements of the same quantum degree. -/
private theorem qDeg_eq_of_isHomogEntry {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (h : IsHomogEntry q₁ a₁ q₂ a₂ p) (hne : p ≠ 0) : q₁ = q₂ := by
  by_contra hq
  apply hne
  ext d
  by_contra hd
  rw [Polynomial.coeff_zero] at hd
  exact hq (h d hd).left

/-- The differential restricted to the basis elements whose quantum degree satisfies `P` still
squares to zero, because the differential preserves the quantum degree. -/
private theorem restrict_d_sq (C : GradedFreePolyComplex K) (P : ℤ → Prop)
    [Fintype {b : C.Basis // P (C.qDeg b)}] :
    (Matrix.of fun b₂ b₁ : {b : C.Basis // P (C.qDeg b)} => C.d b₂.val b₁.val) *
      (Matrix.of fun b₂ b₁ : {b : C.Basis // P (C.qDeg b)} => C.d b₂.val b₁.val) = 0 := by
  refine Matrix.ext fun b₃ b₁ => ?_
  have h0 := congrFun (congrFun C.d_sq b₃.val) b₁.val
  rw [Matrix.mul_apply, Matrix.zero_apply] at h0
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
  refine Finset.sum_bij_ne_zero (fun b _ _ => b.val) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
  intro b _ hne
  have h1 : C.d b b₁.val ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hq : P (C.qDeg b) := qDeg_eq_of_isHomogEntry (C.d_homog b b₁.val) h1 ▸ b₁.property
  exact ⟨⟨b, hq⟩, Finset.mem_univ _, hne, rfl⟩

/-- The subcomplex of `C` spanned by the basis elements of quantum degree `q₀`. -/
@[expose] def restrictQ (C : GradedFreePolyComplex K) (q₀ : ℤ) : GradedFreePolyComplex K where
  Basis := {b : C.Basis // C.qDeg b = q₀}
  fintypeBasis := inferInstance
  decEqBasis := inferInstance
  hDeg b := C.hDeg b.val
  qDeg b := C.qDeg b.val
  aDeg b := C.aDeg b.val
  d := Matrix.of fun b₂ b₁ => C.d b₂.val b₁.val
  d_hDeg b₂ b₁ hne := C.d_hDeg b₂.val b₁.val hne
  d_homog b₂ b₁ := C.d_homog b₂.val b₁.val
  d_sq := by exact restrict_d_sq C (· = q₀)

/-- The complementary subcomplex of `C`, spanned by the basis elements of quantum degree
different from `q₀`. -/
@[expose] def restrictNotQ (C : GradedFreePolyComplex K) (q₀ : ℤ) : GradedFreePolyComplex K where
  Basis := {b : C.Basis // C.qDeg b ≠ q₀}
  fintypeBasis := inferInstance
  decEqBasis := inferInstance
  hDeg b := C.hDeg b.val
  qDeg b := C.qDeg b.val
  aDeg b := C.aDeg b.val
  d := Matrix.of fun b₂ b₁ => C.d b₂.val b₁.val
  d_hDeg b₂ b₁ hne := C.d_hDeg b₂.val b₁.val hne
  d_homog b₂ b₁ := C.d_homog b₂.val b₁.val
  d_sq := by exact restrict_d_sq C (· ≠ q₀)

/-- `C` is the direct sum of its subcomplex in quantum degree `q₀` and the complementary
subcomplex: `C ≅ (C.restrictQ q₀).directSum (C.restrictNotQ q₀)`. -/
def isoDirectSumRestrictQ (C : GradedFreePolyComplex K) (q₀ : ℤ) :
    Iso C ((C.restrictQ q₀).directSum (C.restrictNotQ q₀)) :=
  (isoOfBasisEquiv
    { toFun := fun (x : ((C.restrictQ q₀).directSum (C.restrictNotQ q₀)).Basis) =>
        match x with | Sum.inl b => b.val | Sum.inr b => b.val
      invFun := fun b => if h : C.qDeg b = q₀ then Sum.inl ⟨b, h⟩ else Sum.inr ⟨b, h⟩
      left_inv := fun x => by
        cases x with
        | inl b => exact (dite_eq_left b.property).trans rfl
        | inr b => exact (dite_eq_right b.property).trans rfl
      right_inv := fun b => by by_cases h : C.qDeg b = q₀ <;> simp [h] }
    (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x₂ x₁ => by
      cases x₂ with
      | inl b₂ =>
        cases x₁ with
        | inl b₁ => rfl
        | inr b₁ =>
          -- The entry of `C.d` between basis elements of different quantum degrees is zero.
          change C.d b₂.val b₁.val = 0
          by_contra hne
          exact b₁.property
            ((qDeg_eq_of_isHomogEntry (C.d_homog b₂.val b₁.val) hne).trans b₂.property)
      | inr b₂ =>
        cases x₁ with
        | inl b₁ =>
          -- The entry of `C.d` between basis elements of different quantum degrees is zero.
          change C.d b₂.val b₁.val = 0
          by_contra hne
          exact b₂.property
            ((qDeg_eq_of_isHomogEntry (C.d_homog b₂.val b₁.val) hne).symm.trans b₁.property)
        | inr b₁ => rfl)).symm

/-- The direct sum of complexes is associative up to isomorphism. -/
def directSumAssocIso (C₁ C₂ C₃ : GradedFreePolyComplex K) :
    Iso ((C₁.directSum C₂).directSum C₃) (C₁.directSum (C₂.directSum C₃)) :=
  isoOfBasisEquiv (Equiv.sumAssoc C₁.Basis C₂.Basis C₃.Basis)
    (fun x => by rcases x with (b | b) | b <;> rfl)
    (fun x => by rcases x with (b | b) | b <;> rfl)
    (fun x => by rcases x with (b | b) | b <;> rfl)
    (fun x₂ x₁ => by
      rcases x₂ with (b₂ | b₂) | b₂ <;> rcases x₁ with (b₁ | b₁) | b₁ <;> rfl)

/-- The complex of a concatenation of normal forms is the direct sum of their complexes. -/
def normalFormComplexAppendIso : ∀ (L₁ L₂ : List ElemSummand),
    Iso ((normalFormComplex (K := K) L₁).directSum (normalFormComplex (K := K) L₂))
      (normalFormComplex (K := K) (L₁ ++ L₂))
  | [], _ =>
      (normalFormComplexNilIso.directSum (Iso.refl _)).trans (zeroDirectSumIso _)
  | x :: L₁, L₂ =>
      ((normalFormComplexConsIso x L₁).directSum (Iso.refl _)).trans
        ((directSumAssocIso _ _ _).trans
          (((Iso.refl _).directSum (normalFormComplexAppendIso L₁ L₂)).trans
            (normalFormComplexConsIso x (L₁ ++ L₂)).symm))

/-- The complex `0 → K[β] → 0` is the complex of the normal form with that single summand. -/
def elemZeroIsoNormalForm (s q a : ℤ) :
    Iso (elemZero (K := K) s q a) (normalFormComplex (K := K) [.zero s q a]) :=
  (zeroDirectSumRightIso _).symm.trans
    (((Iso.refl _).directSum normalFormComplexNilIso.symm).trans
      (normalFormComplexConsIso (.zero s q a) []).symm)
where
  zeroDirectSumRightIso (C : GradedFreePolyComplex K) :
      Iso (C.directSum zeroComplex) C :=
    isoOfBasisEquiv
      { toFun := fun x => match x with | .inl b => b | .inr e => PEmpty.elim e
        invFun := fun b => .inl b
        left_inv := fun x => by cases x with | inl _ => rfl | inr e => exact PEmpty.elim e
        right_inv := fun _ => rfl }
      (fun x => by cases x with | inl _ => rfl | inr e => exact PEmpty.elim e)
      (fun x => by cases x with | inl _ => rfl | inr e => exact PEmpty.elim e)
      (fun x => by cases x with | inl _ => rfl | inr e => exact PEmpty.elim e)
      (fun x₂ x₁ => by
        cases x₂ with
        | inl b₂ =>
          cases x₁ with
          | inl b₁ => rfl
          | inr e => exact PEmpty.elim e
        | inr e => exact PEmpty.elim e)

/-- The complex `0 → K[β] --(β^k)--> K[β] → 0` is the complex of the normal form with that
single summand. -/
def elemStepIsoNormalForm (s q a : ℤ) (k : ℕ) :
    Iso (elemStep (K := K) s q a k) (normalFormComplex (K := K) [.step s q a k]) :=
  (elemZeroIsoNormalForm.zeroDirectSumRightIso _).symm.trans
    (((Iso.refl _).directSum normalFormComplexNilIso.symm).trans
      (normalFormComplexConsIso (.step s q a k) []).symm)

/-- A complex with empty basis is the complex of the empty normal form. -/
def isoNormalFormNilOfIsEmpty (C : GradedFreePolyComplex K) [IsEmpty C.Basis] :
    Iso C (normalFormComplex (K := K) []) :=
  isoOfBasisEquiv
    { toFun := fun b => isEmptyElim b
      invFun := fun p => Fin.elim0 p.fst
      left_inv := fun b => isEmptyElim b
      right_inv := fun p => Fin.elim0 p.fst }
    (fun b => isEmptyElim b) (fun b => isEmptyElim b) (fun b => isEmptyElim b)
    (fun b _ => isEmptyElim b)

/-- A direct summand `0 → K[β] --(1)--> K[β] → 0` can be dropped up to homotopy equivalence. -/
def directSumElemStepZeroHomotopyEquiv (C : GradedFreePolyComplex K) (s q a : ℤ) :
    HomotopyEquiv (C.directSum (elemStep s q a 0)) C :=
  ((Iso.refl C).toHomotopyEquiv.directSum (elemStepZeroContractible s q a)).trans
    (elemZeroIsoNormalForm.zeroDirectSumRightIso C).toHomotopyEquiv

end QSplit

section QSplitField

variable {K : Type} [Field K]

/-- The dimensions of the `W_i` are additive in direct sums. -/
theorem dimW_directSum (C₁ C₂ : GradedFreePolyComplex K) (i : ℕ) (s q a : ℤ) :
    (C₁.directSum C₂).dimW i s q a = C₁.dimW i s q a + C₂.dimW i s q a := by
  obtain ⟨e₁⟩ := C₁.homotopyEquiv_chosenReducedNormalForm
  obtain ⟨e₂⟩ := C₂.homotopyEquiv_chosenReducedNormalForm
  have hred : IsReducedNormalForm (C₁.chosenReducedNormalForm ++ C₂.chosenReducedNormalForm) := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact C₁.isReducedNormalForm_chosen e h1
    · exact C₂.isReducedNormalForm_chosen e h2
  have he : Nonempty (HomotopyEquiv (C₁.directSum C₂)
      (normalFormComplex (C₁.chosenReducedNormalForm ++ C₂.chosenReducedNormalForm))) :=
    ⟨(e₁.directSum e₂).trans (normalFormComplexAppendIso _ _).toHomotopyEquiv⟩
  rw [dimW_eq_of_reducedNormalForm hred he]
  cases i with
  | zero =>
    simp [dimW, normalFormZeroCount, List.count_append]
  | succ k =>
    simp [dimW, normalFormStepCount, List.count_append]

/-- If no basis element of `C` has quantum degree `q₀`, the homology of `C` is zero in quantum
degree `q₀`. -/
private theorem subsingleton_cohom_of_forall_qDeg_ne (C : GradedFreePolyComplex K) {q₀ : ℤ}
    (h : ∀ b : C.Basis, C.qDeg b ≠ q₀) (s a : ℤ) : Subsingleton (C.Cohom s q₀ a) :=
  subsingleton_cohom_of_isEmpty_pieceIdx C s q₀ a ⟨fun b => h b.val b.property.right.left⟩

/-- If no basis element of `C` has quantum degree `q₀`, then `C.dimW i s q₀ a = 0` for all
`i, s, a`: the multiplicities of the summands of a reduced normal form are differences of values
of `freeDim` and `torsionStepDim`, which vanish in quantum degree `q₀`. -/
theorem dimW_eq_zero_of_forall_qDeg_ne (C : GradedFreePolyComplex K) {q₀ : ℤ}
    (h : ∀ b : C.Basis, C.qDeg b ≠ q₀) (i : ℕ) (s a : ℤ) :
    C.dimW i s q₀ a = 0 := by
  obtain ⟨e⟩ := C.homotopyEquiv_chosenReducedNormalForm
  cases i with
  | zero =>
    have hsub := freeDim_sub_eq_normalFormZeroCount (K := K) C.chosenReducedNormalForm s q₀ a
      _ le_rfl
    rw [← freeDim_eq_of_homotopyEquiv e s q₀ a, freeDim_eq_zero_of_subsingleton C s q₀ a _
      (subsingleton_cohom_of_forall_qDeg_ne C h s _)] at hsub
    exact (Nat.add_eq_zero_iff.mp hsub.symm).left
  | succ k =>
    have hsub := torsionStepDim_sub_eq_normalFormStepCount (K := K) C.chosenReducedNormalForm
      C.isReducedNormalForm_chosen k s q₀ a
    rw [← torsionStepDim_eq_of_homotopyEquiv e k s q₀ a, torsionStepDim_eq_zero_of_subsingleton
      C k s q₀ a (subsingleton_cohom_of_forall_qDeg_ne C h _ _)] at hsub
    exact (Nat.add_eq_zero_iff.mp hsub.symm).left

/-- The invariants `W_i` can be computed one quantum degree at a time: `C.dimW` in quantum
degree `q₀` is that of the subcomplex `C.restrictQ q₀`. -/
theorem dimW_eq_dimW_restrictQ (C : GradedFreePolyComplex K) (i : ℕ) (s q₀ a : ℤ) :
    C.dimW i s q₀ a = (C.restrictQ q₀).dimW i s q₀ a := by
  have h1 := dimW_eq_of_homotopyEquiv (C.isoDirectSumRestrictQ q₀).toHomotopyEquiv i s q₀ a
  rw [h1, dimW_directSum,
    dimW_eq_zero_of_forall_qDeg_ne (C.restrictNotQ q₀) (fun b => b.property), add_zero]

/-- If `C` has no basis element of quantum degree `q₀`, then `C.dimW i s q₀ a = 0` for all
`i, s, a`. This form takes the hypothesis as an `IsEmpty` instance. -/
theorem dimW_eq_zero_of_isEmpty_restrictQ (C : GradedFreePolyComplex K) (q₀ : ℤ)
    [IsEmpty (C.restrictQ q₀).Basis] (i : ℕ) (s a : ℤ) :
    C.dimW i s q₀ a = 0 := by
  rw [dimW_eq_dimW_restrictQ]
  have hred : IsReducedNormalForm ([] : List ElemSummand) := fun _ h => by simp at h
  rw [dimW_eq_of_reducedNormalForm hred ⟨(isoNormalFormNilOfIsEmpty _).toHomotopyEquiv⟩]
  cases i <;> rfl

end QSplitField

end GradedFreePolyComplex

end Papers.arxiv_1505_04484
