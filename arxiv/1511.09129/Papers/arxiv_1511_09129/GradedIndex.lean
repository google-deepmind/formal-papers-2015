module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Ariznabarreta, Manuel Mañas,
   "Linear spectral transformations for multivariate orthogonal polynomials and multispectral
   Toda hierarchies", arXiv:1511.09129 (v5), https://arxiv.org/abs/1511.09129. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded Multi-Indices, Graded-Lexicographic Order, and Polynomial Space Dimensions

This module formalizes the graded multi-index combinatorics and graded-lexicographic orderings
underlying Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for
multivariate orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1511.09129».GradeIdx`: multi-indices in `Fin D →₀ ℕ` of fixed total length `k`.
* `Papers.«arxiv-1511.09129».grlexLt`, `Papers.«arxiv-1511.09129».grlexLe`,
  `Papers.«arxiv-1511.09129».GrLex`: graded-lexicographic order on `Fin D →₀ ℕ` and downward
  closure under multi-index decomposition (`grlexLe_of_add_eq`).
* `Papers.«arxiv-1511.09129».TruncIdx`, `Papers.«arxiv-1511.09129».BandIdx`,
  `Papers.«arxiv-1511.09129».PrefixIdx`: multi-index types for `[l]`-truncations, degree bands,
  and multipolar jet prefixes.
* `Papers.«arxiv-1511.09129».polyDim`, `Papers.«arxiv-1511.09129».card_gradeIdx`,
  `Papers.«arxiv-1511.09129».polyDim_eq_choose`: stars-and-bars and hockey-stick dimension
  formulas together with sharpness witness `omitted_gradeOne_sum_ne_choose`.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\label{MV}`, lines 348–388) and
  Appendix A.1 (Definition A.1(1), lines 2760–2774).

## Formalization Notes

* Line 367 writes `N_k = 1 + |[2]| + ⋯ + |[k]| = \binom{D + k}{D}`, omitting the degree-`1`
  summand `|[1]| = D`; `polyDim_eq_choose` proves the full sum over `0 ≤ j ≤ k`, and
  `omitted_gradeOne_sum_ne_choose` records `D = 2, k = 1`.
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

/-- Multi-indices in `Fin D →₀ ℕ` of total length `∑ a, α a = k`. -/
def GradeIdx (D k : ℕ) : Type := { α : Fin D →₀ ℕ // (∑ a : Fin D, α a) = k }

namespace GradeIdx

/-- Underlying finitely supported multi-index of `α : GradeIdx D k`. -/
def val {D k : ℕ} (α : GradeIdx D k) : Fin D →₀ ℕ := Subtype.val α

/-- Total length identity `∑ a, α.val a = k`. -/
theorem sum_val {D k : ℕ} (α : GradeIdx D k) : (∑ a : Fin D, α.val a) = k := Subtype.prop α

@[simp, grind =]
theorem degree_val {D k : ℕ} (α : GradeIdx D k) : α.val.degree = k :=
  (Finsupp.degree_eq_sum α.val).trans α.sum_val

@[ext]
theorem ext {D k : ℕ} {α β : GradeIdx D k} (h : α.val = β.val) : α = β := Subtype.ext h

/-- Computable equivalence between `GradeIdx D k` and `D`-tuples summing to `k`. -/
def equivTupleSum (D k : ℕ) :
    GradeIdx D k ≃ { f : Fin D → ℕ // (∑ a : Fin D, f a) = k } where
  toFun α := ⟨α.val, α.sum_val⟩
  invFun f := ⟨⟨Finset.univ.filter fun a ↦ f.1 a ≠ 0, f.1, fun _ ↦ Finset.mem_filter_univ _⟩, f.2⟩
  left_inv _ := ext <| Finsupp.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ rfl

/-- Equivalence between `GradeIdx D k` and `Sym (Fin D) k`. -/
noncomputable def equivSym (D k : ℕ) : GradeIdx D k ≃ Sym (Fin D) k :=
  (equivTupleSum D k).trans (Sym.equivNatSumOfFintype (Fin D) k).symm

instance instDecidableEq (D k : ℕ) : DecidableEq (GradeIdx D k) :=
  fun α β ↦ decidable_of_iff (α.val = β.val) Subtype.ext_iff.symm

instance instFintype (D k : ℕ) : Fintype (GradeIdx D k) :=
  Fintype.ofEquiv { f : Fin D → ℕ // f ∈ Finset.Nat.antidiagonalTuple D k }
    { toFun := fun f ↦ (equivTupleSum D k).symm ⟨f.1, Finset.Nat.mem_antidiagonalTuple.mp f.2⟩
      invFun := fun α ↦ ⟨α.val, Finset.Nat.mem_antidiagonalTuple.mpr α.sum_val⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ ext <| Finsupp.ext fun _ ↦ rfl }

/-- Order-embedding code sending `α : GradeIdx D k` to `(Lex (Fin D →₀ ℕ))ᵒᵈ`. -/
def lexCode {D k : ℕ} (α : GradeIdx D k) : (Lex (Fin D →₀ ℕ))ᵒᵈ :=
  OrderDual.toDual (toLex α.val)

theorem lexCode_injective (D k : ℕ) : Function.Injective (@lexCode D k) :=
  fun _ _ h ↦ Subtype.ext (ofLex.injective (OrderDual.toDual.injective h))

/-- Linear order on `GradeIdx D k` enumerating homogeneous multi-indices in descending
lexicographic order so that unit basis vectors satisfy `single D a < single D b ↔ a < b`. -/
instance instLinearOrder (D k : ℕ) : LinearOrder (GradeIdx D k) where
  le α β := lexCode α ≤ lexCode β
  lt α β := lexCode α < lexCode β
  le_refl α := le_refl (lexCode α)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge α β := lt_iff_le_not_ge (a := lexCode α) (b := lexCode β)
  le_antisymm _ _ h₁ h₂ := lexCode_injective D k (le_antisymm h₁ h₂)
  le_total α β := le_total (lexCode α) (lexCode β)
  toDecidableLE α β := inferInstanceAs (Decidable (lexCode α ≤ lexCode β))
  toDecidableEq := instDecidableEq D k
  toDecidableLT α β := inferInstanceAs (Decidable (lexCode α < lexCode β))

theorem le_def {D k : ℕ} {α β : GradeIdx D k} : α ≤ β ↔ toLex β.val ≤ toLex α.val := Iff.rfl
theorem lt_def {D k : ℕ} {α β : GradeIdx D k} : α < β ↔ toLex β.val < toLex α.val := Iff.rfl

theorem lt_iff_exists {D k : ℕ} {α β : GradeIdx D k} :
    α < β ↔ ∃ p : Fin D, (∀ q < p, α.val q = β.val q) ∧ β.val p < α.val p := by
  rw [lt_def, Finsupp.Lex.lt_iff]; simp only [ofLex_toLex]
  exact exists_congr fun _ ↦ and_congr (forall₂_congr fun _ _ ↦ eq_comm) Iff.rfl

/-- Coordinate unit multi-index `e_a = Finsupp.single a 1` in `GradeIdx D 1`. -/
noncomputable def single (D : ℕ) (a : Fin D) : GradeIdx D 1 := ⟨Finsupp.single a 1, by simp⟩

@[simp, grind =] theorem val_single (D : ℕ) (a : Fin D) : (single D a).val = Finsupp.single a 1 :=
  rfl
@[simp, grind =] theorem single_lt_single_iff {D : ℕ} {a b : Fin D} :
    single D a < single D b ↔ a < b := Finsupp.Lex.single_lt_iff
@[simp, grind =] theorem single_le_single_iff {D : ℕ} {a b : Fin D} :
    single D a ≤ single D b ↔ a ≤ b := Finsupp.Lex.single_le_iff

/-- Unique element `0` of `GradeIdx D 0`. -/
def zero (D : ℕ) : GradeIdx D 0 := ⟨0, by simp⟩

@[simp, grind =] theorem val_zero (D : ℕ) : (zero D).val = 0 := rfl

instance instUniqueZero (D : ℕ) : Unique (GradeIdx D 0) where
  default := zero D
  uniq α := ext <| Finsupp.ext fun a ↦ by
    have hsum : (∑ b : Fin D, α.val b) = 0 := α.sum_val
    have hle : α.val a ≤ ∑ b : Fin D, α.val b :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have ha0 : α.val a = 0 := by omega
    rw [val_zero, Finsupp.zero_apply]; exact ha0

/-- Adding `e_a` sends `GradeIdx D k` to `GradeIdx D (k + 1)`. -/
noncomputable def shift {D k : ℕ} (a : Fin D) (α : GradeIdx D k) : GradeIdx D (k + 1) :=
  ⟨α.val + Finsupp.single a 1, by simp [Finsupp.add_apply, Finset.sum_add_distrib, α.sum_val]⟩

@[simp, grind =] theorem val_shift {D k : ℕ} (a : Fin D) (α : GradeIdx D k) :
    (shift a α).val = α.val + Finsupp.single a 1 := rfl

/-- In dimension `D = 1`, `GradeIdx 1 k` has the unique element `Finsupp.single 0 k`. -/
noncomputable def oneDimElem (k : ℕ) : GradeIdx 1 k := ⟨Finsupp.single 0 k, by simp⟩

@[simp, grind =] theorem val_oneDimElem (k : ℕ) : (oneDimElem k).val = Finsupp.single 0 k := rfl

noncomputable instance instUniqueOneDim (k : ℕ) : Unique (GradeIdx 1 k) where
  default := oneDimElem k
  uniq α := ext <| Finsupp.ext fun a ↦ by
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have hsum := α.sum_val
    simpa [Fin.sum_univ_one] using hsum

end GradeIdx

/-- Strict graded-lexicographic comparison on `Fin D →₀ ℕ`. -/
def grlexLt {D : ℕ} (α β : Fin D →₀ ℕ) : Prop :=
  α.degree < β.degree ∨ (α.degree = β.degree ∧ toLex β < toLex α)

/-- Reflexive graded-lexicographic comparison `α ≤ β` on `Fin D →₀ ℕ`. -/
def grlexLe {D : ℕ} (α β : Fin D →₀ ℕ) : Prop := α = β ∨ grlexLt α β

theorem grlexLt_def {D : ℕ} (α β : Fin D →₀ ℕ) :
    grlexLt α β ↔ α.degree < β.degree ∨ (α.degree = β.degree ∧ toLex β < toLex α) := Iff.rfl
theorem grlexLe_def {D : ℕ} (α β : Fin D →₀ ℕ) : grlexLe α β ↔ α = β ∨ grlexLt α β := Iff.rfl

/-- Type wrapper equipping `Fin D →₀ ℕ` with the graded-lexicographic `LinearOrder`. -/
def GrLex (D : ℕ) : Type := Fin D →₀ ℕ

namespace GrLex

/-- Wrap a multi-index in `GrLex D`. -/
def toGrLex {D : ℕ} (α : Fin D →₀ ℕ) : GrLex D := α
/-- Unwrap a multi-index from `GrLex D`. -/
def ofGrLex {D : ℕ} (α : GrLex D) : Fin D →₀ ℕ := α

@[simp, grind =] theorem ofGrLex_toGrLex {D : ℕ} (α : Fin D →₀ ℕ) : ofGrLex (toGrLex α) = α := rfl
@[simp, grind =] theorem toGrLex_ofGrLex {D : ℕ} (α : GrLex D) : toGrLex (ofGrLex α) = α := rfl

/-- Order-embedding code of `GrLex D` into `ℕ ×ₗ (Lex (Fin D →₀ ℕ))ᵒᵈ`. -/
def code {D : ℕ} (α : GrLex D) : ℕ ×ₗ (Lex (Fin D →₀ ℕ))ᵒᵈ :=
  toLex ((ofGrLex α).degree, OrderDual.toDual (toLex (ofGrLex α)))

theorem code_injective (D : ℕ) : Function.Injective (@code D) := fun _ _ h ↦
  ofLex.injective (OrderDual.toDual.injective (Prod.ext_iff.mp (ofLex.injective h)).2)

instance instDecidableEq (D : ℕ) : DecidableEq (GrLex D) :=
  inferInstanceAs (DecidableEq (Fin D →₀ ℕ))

/-- Graded-lexicographic linear order on `GrLex D`. -/
instance instLinearOrder (D : ℕ) : LinearOrder (GrLex D) where
  le α β := code α ≤ code β
  lt α β := code α < code β
  le_refl α := le_refl (code α)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge α β := lt_iff_le_not_ge (a := code α) (b := code β)
  le_antisymm _ _ h₁ h₂ := code_injective D (le_antisymm h₁ h₂)
  le_total α β := le_total (code α) (code β)
  toDecidableLE α β := inferInstanceAs (Decidable (code α ≤ code β))
  toDecidableEq := instDecidableEq D
  toDecidableLT α β := inferInstanceAs (Decidable (code α < code β))

@[simp, grind =] theorem lt_iff_grlexLt {D : ℕ} {α β : GrLex D} :
    α < β ↔ grlexLt (ofGrLex α) (ofGrLex β) := by
  change code α < code β ↔ _; rw [code, code, Prod.Lex.toLex_lt_toLex]; rfl

@[simp, grind =] theorem le_iff_grlexLe {D : ℕ} {α β : GrLex D} :
    α ≤ β ↔ grlexLe (ofGrLex α) (ofGrLex β) := by
  rw [le_iff_eq_or_lt, lt_iff_grlexLt, grlexLe]; rfl

instance instDecidableGrlexLt {D : ℕ} (α β : Fin D →₀ ℕ) : Decidable (grlexLt α β) :=
  decidable_of_iff (toGrLex α < toGrLex β) lt_iff_grlexLt

instance instDecidableGrlexLe {D : ℕ} (α β : Fin D →₀ ℕ) : Decidable (grlexLe α β) :=
  decidable_of_iff (toGrLex α ≤ toGrLex β) le_iff_grlexLe

end GrLex

@[simp] theorem grlexLe_refl {D : ℕ} (α : Fin D →₀ ℕ) : grlexLe α α := Or.inl rfl

theorem grlexLe_trans {D : ℕ} {α β γ : Fin D →₀ ℕ} (h₁ : grlexLe α β) (h₂ : grlexLe β γ) :
    grlexLe α γ :=
  GrLex.le_iff_grlexLe.mp (le_trans (GrLex.le_iff_grlexLe.mpr h₁) (GrLex.le_iff_grlexLe.mpr h₂))

@[simp] theorem grlexLe_zero {D : ℕ} (β : Fin D →₀ ℕ) : grlexLe 0 β := by
  by_cases h : β = 0
  · subst h; exact Or.inl rfl
  · rw [grlexLe_def, grlexLt_def]
    refine Or.inr (Or.inl ?_)
    have hdeg : β.degree ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
    simpa using Nat.pos_of_ne_zero hdeg

/-- Downward closure of graded-lexicographic prefixes under multi-index addition: if
`α + α' = γ` and `grlexLe γ β`, then both `grlexLe α β` and `grlexLe α' β`. -/
theorem grlexLe_of_add_eq {D : ℕ} {α α' γ β : Fin D →₀ ℕ}
    (hadd : α + α' = γ) (hγ : grlexLe γ β) : grlexLe α β ∧ grlexLe α' β := by
  have hdeg_le : γ.degree ≤ β.degree := by
    rcases hγ with heq | (hlt | ⟨heq, _⟩)
    · rw [heq]
    · omega
    · omega
  have hdeg_sum : α.degree + α'.degree = γ.degree := by rw [← hadd, map_add]
  refine ⟨?_, ?_⟩
  · by_cases hα' : α' = 0
    · have hαγ : α = γ := by simpa [hα'] using hadd
      rw [hαγ]; exact hγ
    · have hpos : 0 < α'.degree :=
        Nat.pos_of_ne_zero (by simpa [Finsupp.degree_eq_zero_iff] using hα')
      rw [grlexLe_def, grlexLt_def]; exact Or.inr (Or.inl (by omega))
  · by_cases hα : α = 0
    · have hα'γ : α' = γ := by simpa [hα] using hadd
      rw [hα'γ]; exact hγ
    · have hpos : 0 < α.degree :=
        Nat.pos_of_ne_zero (by simpa [Finsupp.degree_eq_zero_iff] using hα)
      rw [grlexLe_def, grlexLt_def]; exact Or.inr (Or.inl (by omega))

/-- Multi-indices of total degree `< l`, indexing `[l]`-truncations `A^{[l]}`. -/
def TruncIdx (D l : ℕ) : Type := Σ k : Fin l, GradeIdx D k.1

namespace TruncIdx

instance instDecidableEq (D l : ℕ) : DecidableEq (TruncIdx D l) :=
  inferInstanceAs (DecidableEq (Σ k : Fin l, GradeIdx D k.1))
instance instFintype (D l : ℕ) : Fintype (TruncIdx D l) :=
  inferInstanceAs (Fintype (Σ k : Fin l, GradeIdx D k.1))

/-- Grade component `k : Fin l` of `i : TruncIdx D l`. -/
def grade {D l : ℕ} (i : TruncIdx D l) : Fin l := Sigma.fst i
/-- Multi-index component `α : GradeIdx D i.grade.1` of `i : TruncIdx D l`. -/
def idx {D l : ℕ} (i : TruncIdx D l) : GradeIdx D i.grade.1 := Sigma.snd i

@[ext] theorem ext {D l : ℕ} {i j : TruncIdx D l} (hg : i.grade = j.grade)
    (hi : HEq i.idx j.idx) : i = j := Sigma.ext hg hi

/-- Embed `TruncIdx D l` into `GrLex D`. -/
def toGrLex {D l : ℕ} (i : TruncIdx D l) : GrLex D := GrLex.toGrLex i.idx.val

theorem toGrLex_injective (D l : ℕ) : Function.Injective (@toGrLex D l) := by
  rintro ⟨k₁, α₁⟩ ⟨k₂, α₂⟩ h
  have hval : α₁.val = α₂.val := h
  have hk : k₁ = k₂ := Fin.ext (by rw [← α₁.sum_val, ← α₂.sum_val, hval])
  subst hk; exact Sigma.ext rfl (heq_of_eq (GradeIdx.ext hval))

/-- Graded-lexicographic linear order on `TruncIdx D l`. -/
instance instLinearOrder (D l : ℕ) : LinearOrder (TruncIdx D l) where
  le i j := toGrLex i ≤ toGrLex j
  lt i j := toGrLex i < toGrLex j
  le_refl i := le_refl (toGrLex i)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge i j := lt_iff_le_not_ge (a := toGrLex i) (b := toGrLex j)
  le_antisymm _ _ h₁ h₂ := toGrLex_injective D l (le_antisymm h₁ h₂)
  le_total i j := le_total (toGrLex i) (toGrLex j)
  toDecidableLE i j := inferInstanceAs (Decidable (toGrLex i ≤ toGrLex j))
  toDecidableEq := instDecidableEq D l
  toDecidableLT i j := inferInstanceAs (Decidable (toGrLex i < toGrLex j))

/-- Canonical equivalence splitting `TruncIdx D (k + 1)` into `TruncIdx D k ⊕ GradeIdx D k`. -/
def splitSuccEquiv (D k : ℕ) : TruncIdx D (k + 1) ≃ TruncIdx D k ⊕ GradeIdx D k where
  toFun i :=
    if h : i.1.1 < k then Sum.inl ⟨⟨i.1.1, h⟩, i.2⟩
    else Sum.inr ((show i.1.1 = k by omega) ▸ i.2)
  invFun
    | Sum.inl i => ⟨⟨i.1.1, Nat.lt_succ_of_lt i.1.2⟩, i.2⟩
    | Sum.inr α => ⟨⟨k, Nat.lt_succ_self k⟩, α⟩
  left_inv := by
    rintro ⟨⟨m, hm⟩, α⟩; dsimp only; split_ifs with h
    · rfl
    · have hmk : m = k := by omega
      subst hmk; rfl
  right_inv := by rintro (⟨⟨m, hm⟩, α⟩ | α) <;> simp [*]

@[simp, grind =] theorem splitSuccEquiv_symm_inl {D k : ℕ} (i : TruncIdx D k) :
    (splitSuccEquiv D k).symm (Sum.inl i) = ⟨Fin.castSucc i.1, i.2⟩ := rfl
@[simp, grind =] theorem splitSuccEquiv_symm_inr {D k : ℕ} (α : GradeIdx D k) :
    (splitSuccEquiv D k).symm (Sum.inr α) = ⟨Fin.last k, α⟩ := rfl

end TruncIdx

/-- Multi-indices of total degree in `[a, b]`, indexing rectangular block bands. -/
def BandIdx (D a b : ℕ) : Type := Σ k : { m : ℕ // a ≤ m ∧ m ≤ b }, GradeIdx D k.1

namespace BandIdx

instance instDecidableEq (D a b : ℕ) : DecidableEq (BandIdx D a b) :=
  inferInstanceAs (DecidableEq (Σ k : { m : ℕ // a ≤ m ∧ m ≤ b }, GradeIdx D k.1))

/-- Equivalence between `{ m : ℕ // m ∈ Finset.Icc a b }` and `{ m : ℕ // a ≤ m ∧ m ≤ b }`. -/
def iccSubtypeEquiv (a b : ℕ) :
    { m : ℕ // m ∈ Finset.Icc a b } ≃ { m : ℕ // a ≤ m ∧ m ≤ b } :=
  Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc

instance instFintype (D a b : ℕ) : Fintype (BandIdx D a b) :=
  let _ : Fintype { m : ℕ // a ≤ m ∧ m ≤ b } := Fintype.ofEquiv _ (iccSubtypeEquiv a b)
  inferInstanceAs (Fintype (Σ k : { m : ℕ // a ≤ m ∧ m ≤ b }, GradeIdx D k.1))

theorem card_eq_sum_Icc (D a b : ℕ) :
    Fintype.card (BandIdx D a b) = ∑ m ∈ Finset.Icc a b, Fintype.card (GradeIdx D m) := by
  let _ : Fintype { m : ℕ // a ≤ m ∧ m ≤ b } := Fintype.ofEquiv _ (iccSubtypeEquiv a b)
  change @Fintype.card (Σ k : { m : ℕ // a ≤ m ∧ m ≤ b }, GradeIdx D k.1) _ = _
  rw [Fintype.card_sigma, ← (iccSubtypeEquiv a b).sum_comp
    (fun k : { m : ℕ // a ≤ m ∧ m ≤ b } ↦ Fintype.card (GradeIdx D k.1))]
  exact Finset.sum_coe_sort (Finset.Icc a b) (fun m ↦ Fintype.card (GradeIdx D m))

end BandIdx

/-- Multi-indices `α : Fin D →₀ ℕ` satisfying `grlexLe α β`, indexing multipolar jets up to `β`. -/
def PrefixIdx (D : ℕ) (β : Fin D →₀ ℕ) : Type := { α : Fin D →₀ ℕ // grlexLe α β }

namespace PrefixIdx

instance instDecidableEq {D : ℕ} (β : Fin D →₀ ℕ) : DecidableEq (PrefixIdx D β) :=
  inferInstanceAs (DecidableEq { α : Fin D →₀ ℕ // grlexLe α β })

/-- Every `α : PrefixIdx D β` has degree `< β.degree + 1`, embedding `PrefixIdx D β` into
`TruncIdx D (β.degree + 1)`. -/
def toTruncIdx {D : ℕ} {β : Fin D →₀ ℕ} (α : PrefixIdx D β) : TruncIdx D (β.degree + 1) :=
  ⟨⟨α.1.degree, by
      rcases α.2 with heq | (hlt | ⟨heq, _⟩)
      · rw [heq]; omega
      · omega
      · omega⟩,
   ⟨α.1, (Finsupp.degree_eq_sum α.1).symm⟩⟩

theorem toTruncIdx_injective {D : ℕ} (β : Fin D →₀ ℕ) :
    Function.Injective (@toTruncIdx D β) := fun α₁ α₂ h ↦ by
  apply Subtype.ext
  have hidx : (toTruncIdx α₁).idx.val = (toTruncIdx α₂).idx.val := by rw [h]
  exact hidx

instance instFintype {D : ℕ} (β : Fin D →₀ ℕ) : Fintype (PrefixIdx D β) :=
  Fintype.ofEquiv
    { i : TruncIdx D (β.degree + 1) // grlexLe i.idx.val β }
    { toFun := fun i ↦ ⟨i.1.idx.val, i.2⟩
      invFun := fun α ↦ ⟨toTruncIdx α, α.2⟩
      left_inv := fun _ ↦ Subtype.ext (TruncIdx.toGrLex_injective _ _ rfl)
      right_inv := fun _ ↦ rfl }

end PrefixIdx

/-- Dimension `∑_{j = 0}^k |[j]|` of the space of polynomials of degree `≤ k` in `D` variables. -/
def polyDim (D k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), Fintype.card (GradeIdx D j)

theorem polyDim_def (D k : ℕ) :
    polyDim D k = ∑ j ∈ Finset.range (k + 1), Fintype.card (GradeIdx D j) := rfl

theorem card_gradeIdx_zero (D : ℕ) : Fintype.card (GradeIdx D 0) = 1 := Fintype.card_unique

/-- Stars-and-bars dimension formula `|[k]| = \binom{D + k - 1}{k}` for `1 ≤ D`. -/
theorem card_gradeIdx {D : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    Fintype.card (GradeIdx D k) = (D + k - 1).choose k := by
  have _ : Fintype (Sym (Fin D) k) := by classical infer_instance
  have _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  rw [Fintype.card_congr (GradeIdx.equivSym D k), Sym.card_sym_eq_choose, Fintype.card_fin]

@[simp] theorem card_gradeIdx_one (D : ℕ) : Fintype.card (GradeIdx D 1) = D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ by simpa using α.sum_val⟩
  · rw [card_gradeIdx hD 1, Nat.add_sub_cancel, Nat.choose_one_right]

/-- Hockey-stick dimension formula `N_k = ∑_{j = 0}^k |[j]| = \binom{D + k}{D}` for `1 ≤ D`. -/
theorem polyDim_eq_choose {D : ℕ} (hD : 1 ≤ D) (k : ℕ) : polyDim D k = (D + k).choose D := by
  induction k with
  | zero => simp [polyDim]
  | succ k ih =>
    rw [polyDim, Finset.sum_range_succ, ← polyDim, ih, card_gradeIdx hD (k + 1)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
    have hsym : (d + (k + 1)).choose (k + 1) = (d + (k + 1)).choose d := by
      simpa [add_comm] using (Nat.choose_symm_add (a := d) (b := k + 1)).symm
    rw [show d + 1 + (k + 1) - 1 = d + (k + 1) by omega, show d + 1 + k = d + (k + 1) by omega,
      show d + 1 + (k + 1) = (d + (k + 1)) + 1 by omega, hsym, add_comm,
      ← Nat.choose_succ_succ (d + (k + 1)) d]

/-- `TruncIdx D (k + 1)` has cardinality `polyDim D k`. -/
theorem card_truncIdx_succ_eq_polyDim (D k : ℕ) :
    Fintype.card (TruncIdx D (k + 1)) = polyDim D k := by
  change Fintype.card (Σ m : Fin (k + 1), GradeIdx D m.1) = polyDim D k
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card (GradeIdx D j)) (k + 1)]
  rfl

/-- Cardinality of `TruncIdx D (k + 1)` for `1 ≤ D` equals `(D + k).choose D`. -/
theorem card_truncIdx {D : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    Fintype.card (TruncIdx D (k + 1)) = (D + k).choose D := by
  rw [card_truncIdx_succ_eq_polyDim, polyDim_eq_choose hD]

/-- Omitting the degree-`1` summand `|[1]| = D` from `1 + |[2]| + ⋯ + |[k]|` fails to match
`\binom{D + k}{D}` at `D = 2, k = 1` (`1 ≠ 3`). -/
theorem omitted_gradeOne_sum_ne_choose :
    1 + (∑ j ∈ Finset.Icc 2 1, Fintype.card (GradeIdx 2 j)) ≠ (2 + 1).choose 2 := by decide

end Papers.arxiv_1511_09129
