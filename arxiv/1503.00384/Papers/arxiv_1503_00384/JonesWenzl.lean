/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "A Formula for the
Jones-Wenzl Projections", arXiv:1503.00384 (v1), https://arxiv.org/abs/1503.00384. Original
paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/
module

public import Papers.arxiv_1503_00384.DiagramAlgebra
public import Papers.arxiv_1503_00384.QuantumIntegers
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import PaperLib.Algebra.TemperleyLieb.Basic
import TauCeti.Combinatorics.PlanarMatching.Cut

/-!
# The Jones-Wenzl Idempotent and Recurrence Simplifications (Sections 2 and 3)

This module formalizes Sections 2 and 3 of arXiv:1503.00384 in the diagrammatic Temperley-Lieb
algebra `DiagramTL R (-δ) n` (where closed loops evaluate to `-[2] = -δ`, matching the paper's
positive-coefficient convention):

* **Eq. (2.1)** (`IsJonesWenzl`): defining characterization of the Jones-Wenzl idempotent.
* **Lemma 2.1** (`IsJonesWenzl.coeff_id`): the coefficient of the identity diagram is `1`.
* **Lemma 2.2** (`IsJonesWenzl.unique`, `existsUnique_isJonesWenzl`): uniqueness of the
  Jones-Wenzl idempotent, and its existence as `jwDiagram`.
* **Proposition 2.3** (`wenzl_recurrence`, Eq. (2.2)): Wenzl recurrence formula, and the worked
  examples `jwDiagram_two` and `jwDiagram_three`.
* **Section 3 decomposition** (`JSubmodule`, `KSubmodule`, `isCompl_JSubmodule_KSubmodule`,
  `finrank_KSubmodule`, `finrank_quotient_JSubmodule`): direct sum `TL_n = J_n ⊕ K_n`,
  basis of `K_n` by single-right-cup diagrams `g_{n, i}`, and `codim J_n = n`.
* **Lemma 3.1** (`jwDiagram_mul_diagGenE_mul_of_mem_JSubmodule`): `f^(n) e_n h = 0` for
  `h ∈ J_n`.
* **Proposition 3.2** (`simplified_recurrence`, Eq. (3.1)): simplified recurrence formula.
* **Proposition 3.3** (`jwCoeff_singleRightCup`, Eq. (3.3), and `further_simplified_recurrence`,
  Eq. (3.4)): `coeff_n(g_{n, i}) = [i] / [n]` and the linear single-clasp recurrence.
* Vertical reflection invariance (`jwCoeff_verticalReflect`) used in Section 8.
-/

public section

open scoped BigOperators
open TauCeti

namespace Papers.arxiv_1503_00384

/-! ### The characterisation of the Jones-Wenzl idempotent (Section 2) -/

section Characterisation

variable {R : Type*} [CommRing R]

/-- **Equation (2.1)**: the properties characterising the Jones-Wenzl idempotent `f^(n)`. It is
nonzero, idempotent, and killed on both sides by every generator `e_i`. -/
structure IsJonesWenzl (δ : R) {n : ℕ} (f : DiagramTL R (-δ) n) : Prop where
  /-- `f^(n) ≠ 0`. -/
  ne_zero : f ≠ 0
  /-- `f^(n) f^(n) = f^(n)`. -/
  mul_self : f * f = f
  /-- `e_i f^(n) = 0`. -/
  e_mul (i : Fin (n - 1)) : diagGenE (-δ) n i * f = 0
  /-- `f^(n) e_i = 0`. -/
  mul_e (i : Fin (n - 1)) : f * diagGenE (-δ) n i = 0

/-- An element killed on the right by every generator multiplies every `y` on the left as the
coefficient of the identity diagram in `y`. -/
theorem mul_eq_diagAug_smul_of_mul_e_eq_zero {loopVal : R} {n : ℕ}
    {f : DiagramTL R loopVal n} (hf : ∀ i : Fin (n - 1), f * diagGenE loopVal n i = 0)
    (y : DiagramTL R loopVal n) :
    f * y = diagAug loopVal n y • f := by
  obtain ⟨x, rfl⟩ := toDiagram_surjective loopVal n y
  rw [diagAug_toDiagram]
  induction x using TauCeti.TemperleyLieb.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | e i => rw [toDiagram_e, TauCeti.TemperleyLieb.aug_e, zero_smul, hf i]
  | add a b iha ihb => rw [map_add, mul_add, iha, ihb, map_add, add_smul]
  | mul a b iha ihb =>
    rw [map_mul, ← mul_assoc, iha, smul_mul_assoc, ihb, map_mul, mul_comm, mul_smul, smul_comm]

/-- An element killed on the left by every generator multiplies every `y` on the right as the
coefficient of the identity diagram in `y`. -/
theorem mul_eq_diagAug_smul_of_e_mul_eq_zero {loopVal : R} {n : ℕ}
    {f : DiagramTL R loopVal n} (hf : ∀ i : Fin (n - 1), diagGenE loopVal n i * f = 0)
    (y : DiagramTL R loopVal n) :
    y * f = diagAug loopVal n y • f := by
  obtain ⟨x, rfl⟩ := toDiagram_surjective loopVal n y
  rw [diagAug_toDiagram]
  induction x using TauCeti.TemperleyLieb.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | e i => rw [toDiagram_e, TauCeti.TemperleyLieb.aug_e, zero_smul, hf i]
  | add a b iha ihb => rw [map_add, add_mul, iha, ihb, map_add, add_smul]
  | mul a b iha ihb =>
    rw [map_mul, mul_assoc, ihb, mul_smul_comm, iha, map_mul, mul_smul, smul_comm]

/-- **Lemma 2.1**: the coefficient of the identity diagram in a Jones-Wenzl idempotent is `1`. -/
theorem IsJonesWenzl.coeff_id [IsDomain R] {δ : R} {n : ℕ} {f : DiagramTL R (-δ) n}
    (hf : IsJonesWenzl δ f) : f.coeff (PlanarMatching.nested n) = 1 := by
  have hmul : f = diagAug (-δ) n f • f :=
    hf.mul_self.symm.trans (mul_eq_diagAug_smul_of_mul_e_eq_zero hf.mul_e f)
  have hzero : (1 - diagAug (-δ) n f) • f = 0 := by
    rw [sub_smul, one_smul, ← hmul, sub_self]
  rw [← diagAug_apply (-δ) n]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hf.ne_zero)).symm

/-- **Lemma 2.2**: the Jones-Wenzl idempotent, characterised by Equation (2.1), is unique. -/
theorem IsJonesWenzl.unique [IsDomain R] {δ : R} {n : ℕ} {f₁ f₂ : DiagramTL R (-δ) n}
    (hf₁ : IsJonesWenzl δ f₁) (hf₂ : IsJonesWenzl δ f₂) : f₁ = f₂ :=
  calc f₁ = f₁ * f₂ := by
        rw [mul_eq_diagAug_smul_of_mul_e_eq_zero hf₁.mul_e f₂, diagAug_apply, hf₂.coeff_id,
          one_smul]
    _ = f₂ := by
        rw [mul_eq_diagAug_smul_of_e_mul_eq_zero hf₂.e_mul f₁, diagAug_apply, hf₁.coeff_id,
          one_smul]

/-- The Jones-Wenzl idempotent `f^(n)` in the diagram algebra with loop value `-[2] = -δ`: the
image of `TauCeti.TemperleyLieb.jonesWenzl`, which is defined by Wenzl's recurrence. It satisfies
the characterisation (2.1) as soon as `[1], …, [n]` are invertible (`isJonesWenzl_jwDiagram`). -/
noncomputable def jwDiagram (δ : R) (n : ℕ) : DiagramTL R (-δ) n :=
  toDiagram (-δ) n (TauCeti.TemperleyLieb.jonesWenzl (-δ) n)

/-- The coefficient of the diagram `D` in the Jones-Wenzl idempotent `f^(n)`; the paper writes
this as `coeff_{∈ f^(n)}(D)`. -/
noncomputable def jwCoeff (δ : R) (n : ℕ) (D : PlanarMatching (n + n)) : R :=
  (jwDiagram δ n).coeff D

/-- Definitional equation unfolding `jwCoeff δ n D` as `(jwDiagram δ n).coeff D`. -/
theorem jwCoeff_def (δ : R) (n : ℕ) (D : PlanarMatching (n + n)) :
    jwCoeff δ n D = (jwDiagram δ n).coeff D := by
  rw [jwCoeff]

/-- The coefficient of the identity diagram in `f^(n)` is `1`. Unlike Lemma 2.1 this needs no
hypothesis, as `f^(n)` is defined by Wenzl's recurrence. -/
@[simp]
theorem jwCoeff_id (δ : R) (n : ℕ) : jwCoeff δ n (PlanarMatching.nested n) = 1 := by
  rw [jwCoeff, jwDiagram, ← diagAug_apply, diagAug_toDiagram,
    TauCeti.TemperleyLieb.aug_jonesWenzl]

/-- Over a nontrivial ring, the Jones-Wenzl element `f^(n)` is nonzero (its identity coefficient
is `1`). -/
theorem jwDiagram_ne_zero [Nontrivial R] (δ : R) (n : ℕ) : jwDiagram δ n ≠ 0 := fun h ↦
  one_ne_zero (α := R) <| by rw [← jwCoeff_id δ n, jwCoeff, h, DiagramTL.coeff_zero]

private theorem isUnit_qInt_neg {δ : R} {n : ℕ} (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R (-δ) k) := fun k hk ↦
  (isUnit_qInt_neg_left_iff δ k).mpr (h k hk)

/-- The Jones-Wenzl element `f^(n)` is idempotent when `[1], ..., [n]` are units. -/
theorem jwDiagram_mul_self (δ : R) (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jwDiagram δ n * jwDiagram δ n = jwDiagram δ n := by
  rw [jwDiagram, ← map_mul,
    (TauCeti.TemperleyLieb.isIdempotentElem_jonesWenzl (isUnit_qInt_neg h)).eq]

/-- Every generator `e_i` annihilates `f^(n)` on the left when `[1], ..., [n]` are units. -/
theorem diagGenE_mul_jwDiagram (δ : R) (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (i : Fin (n - 1)) : diagGenE (-δ) n i * jwDiagram δ n = 0 := by
  rw [jwDiagram, ← toDiagram_e, ← map_mul,
    TauCeti.TemperleyLieb.e_mul_jonesWenzl (isUnit_qInt_neg h) i, map_zero]

/-- Every generator `e_i` annihilates `f^(n)` on the right when `[1], ..., [n]` are units. -/
theorem jwDiagram_mul_diagGenE (δ : R) (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (i : Fin (n - 1)) : jwDiagram δ n * diagGenE (-δ) n i = 0 := by
  rw [jwDiagram, ← toDiagram_e, ← map_mul,
    TauCeti.TemperleyLieb.jonesWenzl_mul_e (isUnit_qInt_neg h) i, map_zero]

/-- When `[1], …, [n]` are invertible, `jwDiagram δ n` satisfies the characterisation (2.1) of
the Jones-Wenzl idempotent. -/
theorem isJonesWenzl_jwDiagram [Nontrivial R] (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) : IsJonesWenzl δ (jwDiagram δ n) where
  ne_zero := jwDiagram_ne_zero δ n
  mul_self := jwDiagram_mul_self δ n h
  e_mul := diagGenE_mul_jwDiagram δ n h
  mul_e := jwDiagram_mul_diagGenE δ n h

/-- **Existence and uniqueness of the Jones-Wenzl idempotent** (Section 2): over a domain in
which `[1], …, [n]` are invertible, exactly one element of `TL_n` satisfies (2.1). -/
theorem existsUnique_isJonesWenzl [IsDomain R] (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    ∃! f : DiagramTL R (-δ) n, IsJonesWenzl δ f :=
  ⟨jwDiagram δ n, isJonesWenzl_jwDiagram δ n h, fun _ hf ↦ hf.unique (isJonesWenzl_jwDiagram δ n h)⟩

/-- Reflecting every diagram in a horizontal line fixes `f^(n)`. -/
theorem diagVerticalReflect_jwDiagram (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    diagVerticalReflect (-δ) n (jwDiagram δ n) = jwDiagram δ n := by
  set f := jwDiagram δ n
  set f' := diagVerticalReflect (-δ) n f
  have haug : diagAug (-δ) n f = 1 := by rw [diagAug_apply]; exact jwCoeff_id δ n
  have haug' : diagAug (-δ) n f' = 1 := by
    rw [diagAug_apply, coeff_diagVerticalReflect, reflect_nested, ← diagAug_apply, haug]
  have hfe : ∀ i, f * diagGenE (-δ) n i = 0 := jwDiagram_mul_diagGenE δ n h
  have hef' : ∀ i, diagGenE (-δ) n i * f' = 0 := fun i ↦ by
    rw [← diagVerticalReflect_diagGenE (-δ) n i, ← diagVerticalReflect_mul, hfe i, map_zero]
  calc f' = f * f' := by rw [mul_eq_diagAug_smul_of_e_mul_eq_zero hef' f, haug, one_smul]
    _ = f := by rw [mul_eq_diagAug_smul_of_mul_e_eq_zero hfe f', haug', one_smul]

/-- **Coefficients are preserved by reflection in a horizontal line** (used in Section 8). -/
theorem jwCoeff_verticalReflect (δ : R) (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (D : PlanarMatching (n + n)) :
    jwCoeff δ n (PlanarMatching.reflect (n + n) D) = jwCoeff δ n D := by
  rw [jwCoeff, ← coeff_diagVerticalReflect (-δ), diagVerticalReflect_jwDiagram δ n h, jwCoeff]

private theorem inverse_neg_one_pow_mul (k : ℕ) (a : R) :
    Ring.inverse ((-1 : R) ^ k * a) = (-1) ^ k * Ring.inverse a := by
  have h : ((-1 : R) ^ k) = (((-1 : Rˣ) ^ k : Rˣ) : R) := by simp
  rw [Ring.mul_inverse_rev, mul_comm, h, Ring.inverse_unit]
  simp

/-- **Proposition 2.3** (Wenzl recurrence formula, Equation (2.2)):
`f^(n+1) = f^(n) + ([n] / [n+1]) f^(n) e_n f^(n)`, here with `n + 1` in place of `n`. On the right
`f^(n)` stands for its image in `TL_{n+1}`, with a vertical strand added on the right. -/
theorem wenzl_recurrence (δ : R) (n : ℕ) :
    jwDiagram δ (n + 2) =
      diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) +
        (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) •
          (diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
            diagGenE (-δ) (n + 2) (Fin.last n) *
            diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1))) := by
  have hsign : -(qInt R (-δ) (n + 1) * Ring.inverse (qInt R (-δ) (n + 2))) =
      qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2)) := by
    have hodd : (-1 : R) ^ (n + 1 + 1) * (-1) ^ (n + 2 + 1) = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨n + 2, by ring⟩
    rw [qInt_neg_left δ (n + 1), qInt_neg_left δ (n + 2), inverse_neg_one_pow_mul]
    linear_combination (-(qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2)))) * hodd
  rw [← hsign, neg_smul, ← sub_eq_add_neg]
  simp only [jwDiagram, TauCeti.TemperleyLieb.jonesWenzl_add_two, map_sub, map_smul, map_mul,
    toDiagram_strandIncl, toDiagram_e]

/-- The one-strand Jones-Wenzl idempotent is the identity diagram `1`. -/
@[simp]
theorem jwDiagram_one (δ : R) : jwDiagram δ 1 = 1 := by
  simp [jwDiagram]

/-- The two strand Jones-Wenzl idempotent is `f^(2) = 1 + (1 / [2]) e_1`. -/
theorem jwDiagram_two (δ : R) : jwDiagram δ 2 = 1 + Ring.inverse δ • diagGenE (-δ) 2 0 := by
  have h := wenzl_recurrence δ 0
  simp only [Nat.zero_add, Nat.reduceAdd] at h
  rw [h, jwDiagram_one, map_one, one_mul, mul_one, qInt_one, qInt_two, one_mul]
  rfl

/-- **The three strand idempotent** (the example of Section 2):
`f^(3) = 1 + ([2] / [3]) (e_1 + e_2) + (1 / [3]) (e_1 e_2 + e_2 e_1)`.
The five terms are the five Temperley-Lieb diagrams on three strands. -/
theorem jwDiagram_three (δ : R) (h : ∀ k ∈ Finset.Icc 1 3, IsUnit (qInt R δ k)) :
    jwDiagram δ 3 =
      1 + (qInt R δ 2 * Ring.inverse (qInt R δ 3)) • (diagGenE (-δ) 3 0 + diagGenE (-δ) 3 1) +
        Ring.inverse (qInt R δ 3) •
          (diagGenE (-δ) 3 0 * diagGenE (-δ) 3 1 + diagGenE (-δ) 3 1 * diagGenE (-δ) 3 0) := by
  have hincl : diagStrandIncl (-δ) 2 (diagGenE (-δ) 2 0) = diagGenE (-δ) 3 0 :=
    diagStrandIncl_diagGenE (-δ) 2 0
  have hadj : diagGenE (-δ) 3 0 * diagGenE (-δ) 3 1 * diagGenE (-δ) 3 0 = diagGenE (-δ) 3 0 :=
    diagGenE_mul_adj (-δ) 3 (Or.inl rfl)
  have ha : δ * Ring.inverse δ = 1 :=
    Ring.mul_inverse_cancel _ (by simpa using h 2 (by simp))
  have hb : Ring.inverse (qInt R δ 3) * (δ ^ 2 - 1) = 1 := by
    rw [← qInt_three]
    exact Ring.inverse_mul_cancel _ (h 3 (by simp))
  have hw := wenzl_recurrence δ 1
  simp only [Nat.reduceAdd] at hw
  rw [hw, jwDiagram_two, map_add, map_one, map_smul, hincl, qInt_two,
    show (Fin.last 1 : Fin (1 + 2 - 1)) = (1 : Fin (3 - 1)) from rfl]
  clear hw
  generalize Ring.inverse δ = a at *
  generalize Ring.inverse (qInt R δ 3) = b at *
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hadj]
  match_scalars
  · ring
  · linear_combination (b * a + δ * b) * ha - a * hb
  · ring
  · linear_combination b * ha
  · linear_combination b * ha

end Characterisation

/-! ### Section 3: Decomposition `TL_n = J_n ⊕ K_n`, Lemma 3.1, Propositions 3.2 and 3.3 -/

section Section3

variable {R : Type*} [CommRing R]

/-- A diagram `D` on `n` strands lies in the basis of `K_n` if every one of the leftmost `n - 2`
top points is connected to the bottom edge (i.e., is a through strand). -/
def IsKDiagram {n : ℕ} (D : PlanarMatching (n + n)) : Prop :=
  ∀ j : Fin (n - 2), (D.val.val ⟨n + n - 1 - j.val, by omega⟩ : ℕ) < n

/-- A diagram `D` on `n` strands lies in the basis of `J_n` if it is not in `K_n`, i.e., at least
one of the leftmost `n - 2` top points is connected to another top point. -/
def IsJDiagram {n : ℕ} (D : PlanarMatching (n + n)) : Prop :=
  ¬ IsKDiagram D

/-- The subspace `K_n ⊂ TL_n` spanned by diagrams in which the leftmost `n - 2` top points are
connected to the bottom edge (i.e., the single-right-cup diagrams `g_{n, i}`). -/
def KSubmodule (R : Type*) [CommRing R] (δ : R) (n : ℕ) : Submodule R (DiagramTL R (-δ) n) where
  carrier := {x | ∀ D, ¬ IsKDiagram D → x.coeff D = 0}
  add_mem' hx hy D hD := by simp [hx D hD, hy D hD]
  zero_mem' D _ := DiagramTL.coeff_zero D
  smul_mem' r x hx D hD := by simp [hx D hD]

/-- The subspace `J_n ⊂ TL_n` spanned by diagrams in which some point among the leftmost `n - 2`
top points is connected to another top point. -/
def JSubmodule (R : Type*) [CommRing R] (δ : R) (n : ℕ) : Submodule R (DiagramTL R (-δ) n) where
  carrier := {x | ∀ D, IsKDiagram D → x.coeff D = 0}
  add_mem' hx hy D hD := by simp [hx D hD, hy D hD]
  zero_mem' D _ := DiagramTL.coeff_zero D
  smul_mem' r x hx D hD := by simp [hx D hD]

/-- An element belongs to `K_n` iff its coefficient vanishes on every diagram not satisfying
`IsKDiagram`. -/
@[simp]
theorem mem_KSubmodule_iff {δ : R} {n : ℕ} {x : DiagramTL R (-δ) n} :
    x ∈ KSubmodule R δ n ↔ ∀ D, ¬ IsKDiagram D → x.coeff D = 0 := Iff.rfl

/-- An element belongs to `J_n` iff its coefficient vanishes on every diagram satisfying
`IsKDiagram`. -/
@[simp]
theorem mem_JSubmodule_iff {δ : R} {n : ℕ} {x : DiagramTL R (-δ) n} :
    x ∈ JSubmodule R δ n ↔ ∀ D, IsKDiagram D → x.coeff D = 0 := Iff.rfl

/-- Direct sum decomposition `TL_n = J_n ⊕ K_n`. -/
theorem isCompl_JSubmodule_KSubmodule (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    IsCompl (JSubmodule R δ n) (KSubmodule R δ n) := by
  classical
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxJ hxK
    apply DiagramTL.ext_coeff; intro D
    rw [DiagramTL.coeff_zero]
    by_cases hK : IsKDiagram D
    · exact hxJ D hK
    · exact hxK D hK
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xJ : DiagramTL R (-δ) n :=
      ∑ D ∈ Finset.univ.filter IsJDiagram, x.coeff D • DiagramTL.basis D
    let xK : DiagramTL R (-δ) n :=
      ∑ D ∈ Finset.univ.filter IsKDiagram, x.coeff D • DiagramTL.basis D
    have hxJ : xJ ∈ JSubmodule R δ n := fun D hK => by
      dsimp only [xJ]
      rw [DiagramTL.coeff_sum]
      refine Finset.sum_eq_zero fun D' hD' => ?_
      simp [DiagramTL.coeff_basis,
        show D' ≠ D from fun h => (Finset.mem_filter.mp hD').right (h ▸ hK)]
    have hxK : xK ∈ KSubmodule R δ n := fun D hJ => by
      dsimp only [xK]
      rw [DiagramTL.coeff_sum]
      refine Finset.sum_eq_zero fun D' hD' => ?_
      simp [DiagramTL.coeff_basis,
        show D' ≠ D from fun h => hJ (h ▸ (Finset.mem_filter.mp hD').right)]
    have hsum : xJ + xK = x := by
      apply DiagramTL.ext_coeff; intro D
      rw [DiagramTL.coeff_add, DiagramTL.coeff_sum, DiagramTL.coeff_sum]
      simp only [DiagramTL.coeff_smul, DiagramTL.coeff_basis, mul_ite, mul_one, mul_zero]
      by_cases hK : IsKDiagram D
      · have h1 : ∑ D' ∈ Finset.univ.filter IsJDiagram, (if D' = D then x.coeff D' else 0) = 0 :=
          Finset.sum_eq_zero fun D' hD' => by
            simp [show D' ≠ D from fun h => (Finset.mem_filter.mp hD').right (h ▸ hK)]
        rw [h1, Finset.sum_ite_eq']; simp [hK]
      · have h2 : ∑ D' ∈ Finset.univ.filter IsKDiagram, (if D' = D then x.coeff D' else 0) = 0 :=
          Finset.sum_eq_zero fun D' hD' => by
            simp [show D' ≠ D from fun h => hK (h ▸ (Finset.mem_filter.mp hD').right)]
        rw [h2, Finset.sum_ite_eq']; simp [IsJDiagram, hK]
    rw [← hsum]
    exact Submodule.add_mem_sup hxJ hxK

/-- Every `singleRightCup (n + 1) i` satisfies `IsKDiagram`. -/
theorem isKDiagram_singleRightCup (n : ℕ) (i : Fin (n + 1)) :
    IsKDiagram (singleRightCup (n + 1) i) := by
  rw [singleRightCup_eq_insertCap_nested]
  intro j
  have hj := j.isLt; have hi := i.isLt
  rw [insertCap_val_apply_ge (PlanarMatching.nested n) i (by dsimp; omega), coe_nested_val_apply]
  dsimp only
  split_ifs <;> omega

/-- If every top point of an `n`-strand diagram connects to the bottom edge, then the diagram is
the identity `PlanarMatching.nested n`. -/
private theorem eq_nested_of_all_top_to_bottom {n : ℕ} {D : PlanarMatching (n + n)}
    (htop : ∀ t : Fin n, (D.val.val ⟨n + t.val, by omega⟩ : ℕ) < n) :
    D = PlanarMatching.nested n := by
  let d : TLDiagram n n := TLDiagram.mk D 0
  have htop_id : d.topHalf.val = 1 := by
    apply Equiv.ext; intro j
    exact (d.topHalf_apply_eq_self_iff j).mpr <| by
      have harg : (⟨n + n - 1 - j.val, by omega⟩ : Fin (n + n)) =
          ⟨n + (n - 1 - j.val), by omega⟩ := by ext; dsimp; omega
      rw [harg]
      exact htop ⟨n - 1 - j.val, by omega⟩
  have hthru : d.through = n := by
    have hcard := d.topHalf.property.right
    rw [htop_id] at hcard
    simpa using hcard.symm
  have hbot_id : d.bottomHalf.val = 1 := by
    have hcard : (Finset.univ.filter fun a : Fin n => d.bottomHalf.val a = a).card =
        Fintype.card (Fin n) := by
      rw [d.bottomHalf.property.right, hthru, Fintype.card_fin]
    have huniv := Finset.eq_univ_of_card _ hcard
    apply Equiv.ext; intro a
    have ha : a ∈ Finset.univ.filter (fun a : Fin n => d.bottomHalf.val a = a) := by
      rw [huniv]; exact Finset.mem_univ a
    exact (Finset.mem_filter.mp ha).right
  simpa [d, TLDiagram.matching_id] using
    TLDiagram.matching_eq_of_halves (D := d) (E := TLDiagram.id n)
      (by rw [hbot_id, TLDiagram.bottomHalf_id_val])
      (by rw [htop_id, TLDiagram.topHalf_id_val])

/-- A non-identity diagram in `K_{n + 1}` must have a cup joining its two rightmost top points
`n + 1` and `n + 2`. -/
private theorem top_right_cup_of_isKDiagram_ne_nested {n : ℕ}
    {D : PlanarMatching ((n + 1) + (n + 1))} (hK : IsKDiagram D)
    (hne : D ≠ PlanarMatching.nested (n + 1)) :
    (D.val.val ⟨n + 1, by omega⟩ : ℕ) = n + 2 := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hne
    exact PlanarMatching.ext fun a => by
      have := D.val.apply_ne a; have ha := a.isLt; have hda := (D.val.val a).isLt
      ext; rw [coe_nested_val_apply]; omega
  have hnot_top : ∀ u : Fin ((n + 1) + (n + 1)), u.val = n + 1 ∨ u.val = n + 2 →
      (D.val.val u : ℕ) < n + 3 := by
    intro u hu
    by_contra hge
    set j : Fin (n + 1 - 2) := ⟨(n + 1) + (n + 1) - 1 - (D.val.val u).val, by
      have := (D.val.val u).isLt; omega⟩
    have hj := hK j
    have hfin : (⟨(n + 1) + (n + 1) - 1 - j.val, by omega⟩ : Fin ((n + 1) + (n + 1))) =
        D.val.val u := by ext; dsimp [j]; omega
    rw [hfin, D.val.apply_apply] at hj; omega
  by_contra hnc
  have hlt1 : (D.val.val ⟨n + 1, by omega⟩ : ℕ) < n + 1 := by
    have := hnot_top ⟨n + 1, by omega⟩ (Or.inl rfl)
    have hne_self : (D.val.val ⟨n + 1, by omega⟩ : ℕ) ≠ n + 1 := fun h =>
      D.val.apply_ne ⟨n + 1, by omega⟩ (Fin.ext h)
    omega
  have hlt2 : (D.val.val ⟨n + 2, by omega⟩ : ℕ) < n + 1 := by
    have := hnot_top ⟨n + 2, by omega⟩ (Or.inr rfl)
    have hne_self : (D.val.val ⟨n + 2, by omega⟩ : ℕ) ≠ n + 2 := fun h =>
      D.val.apply_ne ⟨n + 2, by omega⟩ (Fin.ext h)
    have hne_prev : (D.val.val ⟨n + 2, by omega⟩ : ℕ) ≠ n + 1 := fun h => by
      have h2 := congrArg D.val.val (Fin.ext h : D.val.val ⟨n + 2, by omega⟩ = ⟨n + 1, by omega⟩)
      rw [D.val.apply_apply] at h2
      exact hnc (congrArg Fin.val h2.symm)
    omega
  refine hne (eq_nested_of_all_top_to_bottom fun t => ?_)
  rcases t with ⟨tv, htv⟩
  match tv with
  | 0 => exact hlt1
  | 1 => exact hlt2
  | tv + 2 =>
    set j : Fin (n + 1 - 2) := ⟨n - 1 - (tv + 1), by omega⟩
    have hfin : (⟨(n + 1) + (n + 1) - 1 - j.val, by omega⟩ : Fin ((n + 1) + (n + 1))) =
        ⟨n + 1 + (tv + 2), by omega⟩ := by ext; dsimp [j]; omega
    have hj := hK j
    rwa [hfin] at hj

/-- Removing an innermost bottom cap from a non-identity diagram in `K_{n + 1}` produces the
identity diagram on `n` strands. -/
private theorem removeCap_eq_nested_of_isKDiagram {n : ℕ}
    {D : PlanarMatching ((n + 1) + (n + 1))} (hK : IsKDiagram D)
    (hcup : (D.val.val ⟨n + 1, by omega⟩ : ℕ) = n + 2)
    {a : Fin (n + 1)} (ha : (D.val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1) :
    removeCap D a = PlanarMatching.nested n := by
  have ha_lt : a.val < n := by
    by_contra hge
    have h1 : D.val.val ⟨n, by omega⟩ = ⟨n + 1, by omega⟩ := by
      ext; simpa [show a.val = n by omega] using ha
    have h2 := congrArg D.val.val h1
    rw [D.val.apply_apply] at h2
    have hv := congrArg Fin.val h2
    simp [hcup] at hv
  refine eq_nested_of_all_top_to_bottom fun t => ?_
  have hD_le : (D.val.val ⟨n + t.val + 2, by omega⟩ : ℕ) ≤ n + 1 := by
    by_cases ht0 : t.val = 0
    · have h2 := congrArg D.val.val
        (Fin.ext hcup : D.val.val ⟨n + 1, by omega⟩ = ⟨n + 2, by omega⟩)
      rw [D.val.apply_apply] at h2
      have hfin : (⟨n + t.val + 2, by omega⟩ : Fin ((n + 1) + (n + 1))) = ⟨n + 2, by omega⟩ := by
        ext; simp [ht0]
      rw [hfin, ← h2]
    · set j : Fin (n + 1 - 2) := ⟨n - 1 - t.val, by omega⟩
      have hfin : (⟨(n + 1) + (n + 1) - 1 - j.val, by omega⟩ : Fin ((n + 1) + (n + 1))) =
          ⟨n + t.val + 2, by omega⟩ := by ext; dsimp [j]; omega
      have hj := hK j; rw [hfin] at hj; omega
  have hval := insertCap_val_apply_ge (removeCap D a) a
    (x := ⟨n + t.val + 2, by omega⟩) (by dsimp; omega)
  rw [insertCap_removeCap ha] at hval
  have hidx : (⟨(⟨n + t.val + 2, by omega⟩ : Fin ((n + 1) + (n + 1))).val - 2, by omega⟩ :
      Fin (n + n)) = ⟨n + t.val, by omega⟩ := by ext; simp
  rw [hidx] at hval
  split_ifs at hval <;> omega

/-- Conversely, every diagram `D` on `n + 1` strands satisfying `IsKDiagram` is one of the
single-right-cup diagrams `singleRightCup (n + 1) i`. -/
theorem isKDiagram_iff_mem_range_singleRightCup (n : ℕ) (D : PlanarMatching ((n + 1) + (n + 1))) :
    IsKDiagram D ↔ D ∈ Set.range (singleRightCup (n + 1)) := by
  constructor
  · intro hK
    by_cases hne : D = PlanarMatching.nested (n + 1)
    · exact ⟨Fin.last n, by rw [singleRightCup_last, hne]⟩
    · have hcup := top_right_cup_of_isKDiagram_ne_nested hK hne
      obtain ⟨a, ha⟩ := exists_innermostCap D
      have hrem := removeCap_eq_nested_of_isKDiagram hK hcup ha
      exact ⟨a, by rw [singleRightCup_eq_insertCap_nested, ← hrem, insertCap_removeCap ha]⟩
  · rintro ⟨i, rfl⟩
    exact isKDiagram_singleRightCup n i

/-- Linear equivalence identifying `K_{n + 1}` with `Fin (n + 1) → R` via the coefficients of the
`n + 1` single-right-cup diagrams `g_{n + 1, i}`. -/
noncomputable def KSubmoduleEquivFun (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    KSubmodule R δ (n + 1) ≃ₗ[R] (Fin (n + 1) → R) where
  toFun x i := x.val.coeff (singleRightCup (n + 1) i)
  map_add' x y := by ext i; exact DiagramTL.coeff_add x.val y.val _
  map_smul' r x := by ext i; exact DiagramTL.coeff_smul r x.val _
  invFun c :=
    ⟨∑ i : Fin (n + 1), c i • DiagramTL.basis (singleRightCup (n + 1) i), fun D hK => by
      rw [DiagramTL.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : singleRightCup (n + 1) i ≠ D := fun h => hK (h ▸ isKDiagram_singleRightCup n i)
      simp [DiagramTL.coeff_basis, hne]⟩
  left_inv x := by
    apply Subtype.ext; apply DiagramTL.ext_coeff; intro D
    rw [DiagramTL.coeff_sum]
    by_cases hK : IsKDiagram D
    · obtain ⟨i, rfl⟩ := (isKDiagram_iff_mem_range_singleRightCup n D).mp hK
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        simp [DiagramTL.coeff_basis, show singleRightCup (n + 1) j ≠ singleRightCup (n + 1) i from
          fun h => hne (singleRightCup_injective n h)]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [x.property D hK]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [DiagramTL.coeff_basis, show singleRightCup (n + 1) i ≠ D from
        fun h => hK (h ▸ isKDiagram_singleRightCup n i)]
  right_inv c := by
    ext i
    dsimp only
    rw [DiagramTL.coeff_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [DiagramTL.coeff_basis, show singleRightCup (n + 1) j ≠ singleRightCup (n + 1) i from
        fun h => hne (singleRightCup_injective n h)]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **Section 3 (`dim K_n = n`)**: over any field `K`, for `n ≥ 1`, the subspace `K_n` spanned by
the single-right-cup diagrams `g_{n, 1}, ..., g_{n, n}` has dimension `n`. -/
theorem finrank_KSubmodule {K : Type*} [Field K] (δ : K) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (KSubmodule K δ n) = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [LinearEquiv.finrank_eq (KSubmoduleEquivFun K δ m), Module.finrank_fin_fun]

/-- **Section 3 (`codim J_n = n`)**: over any field `K`, for `n ≥ 1`, the subspace `J_n` has
codimension `n` in `TL_n`, i.e., `finrank K (TL_n ⧸ J_n) = n`. -/
theorem finrank_quotient_JSubmodule {K : Type*} [Field K] (δ : K) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (DiagramTL K (-δ) n ⧸ JSubmodule K δ n) = n := by
  rw [LinearEquiv.finrank_eq
      (Submodule.quotientEquivOfIsCompl _ _ (isCompl_JSubmodule_KSubmodule K δ n)),
    finrank_KSubmodule δ hn]

/-- Every diagram in `J_n` (`¬ IsKDiagram D`) has an innermost top cup at some position `i < n - 2`
(i.e. `1 ≤ i ≤ n - 2` in 1-indexed notation, so `e_i` commutes with `e_n` in `TL_{n+1}`). -/
private theorem exists_innermost_top_cup_of_isJDiagram {n : ℕ} {D : PlanarMatching (n + n)}
    (hJ : IsJDiagram D) :
    ∃ i : Fin (n - 2), (D.val.val ⟨n + n - 1 - i.val, by omega⟩ : ℕ) = n + n - 2 - i.val := by
  unfold IsJDiagram IsKDiagram at hJ
  push Not at hJ
  obtain ⟨j₀, hj₀⟩ := hJ
  have hex : ∃ d : ℕ, ∃ u : Fin (n + n),
      n ≤ u.val ∧ u.val < (D.val.val u : ℕ) ∧ n + 2 ≤ (D.val.val u : ℕ) ∧
        (D.val.val u : ℕ) - u.val = d := by
    set x : Fin (n + n) := ⟨n + n - 1 - j₀.val, by omega⟩
    have hx_ge : n + 2 ≤ x.val := by have := j₀.isLt; simp only [ge_iff_le, x]; omega
    have hne : (D.val.val x : ℕ) ≠ x.val := fun h => D.val.apply_ne x (Fin.ext h)
    by_cases hlt : x.val < (D.val.val x : ℕ)
    · exact ⟨_, x, by omega, hlt, by omega, rfl⟩
    · refine ⟨_, D.val.val x, hj₀, ?_, ?_, rfl⟩
      · rw [D.val.apply_apply]; omega
      · rw [D.val.apply_apply]; omega
  classical
  let d := Nat.find hex
  obtain ⟨u, hu_ge, hu_lt, hDu_ge, hspan⟩ := Nat.find_spec hex
  have hspan_one : (D.val.val u : ℕ) = u.val + 1 := by
    by_contra hne
    have hmem := D.val_apply_mem_Ioo (a := u)
      (b := ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩)
      (by simp only [Fin.lt_def, lt_add_iff_pos_right, Order.lt_one_iff])
      (by simp only [Fin.lt_def]; omega)
    have hp_lt : (D.val.val ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩ : ℕ) <
        (D.val.val u : ℕ) := hmem.right
    have hp_gt : u.val < (D.val.val ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩ : ℕ) :=
      hmem.left
    have hp_ne : (D.val.val ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩ : ℕ) ≠ u.val + 1 :=
      fun h => D.val.apply_ne ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩ (Fin.ext h)
    exact Nat.find_min hex
      (by omega : (D.val.val ⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩ : ℕ) -
        (u.val + 1) < d)
      ⟨⟨u.val + 1, by have := (D.val.val u).isLt; omega⟩,
        by dsimp; omega, by dsimp; omega, by omega, rfl⟩
  have hu_lt_top : u.val + 1 < n + n := by have := (D.val.val u).isLt; omega
  refine ⟨⟨n + n - 1 - (u.val + 1), by omega⟩, ?_⟩
  have h2 := congrArg D.val.val (Fin.ext hspan_one : D.val.val u = ⟨u.val + 1, by omega⟩)
  rw [D.val.apply_apply] at h2
  have hfin : (⟨n + n - 1 - (n + n - 1 - (u.val + 1)), by omega⟩ : Fin (n + n)) =
      ⟨u.val + 1, by omega⟩ := by ext; dsimp; omega
  rw [hfin, ← h2]
  dsimp; omega

/-- If a diagram `D` on `n` strands has an innermost top cup at position `i` (`0 ≤ i < n - 1`),
then `e_i * basis D = (-δ) • basis D` (stacking `e_i` on top closes one loop and leaves `D`
unchanged). -/
private theorem diagGenE_mul_basis_of_top_cup {δ : R} {n : ℕ} {D : PlanarMatching (n + n)}
    (i : Fin (n - 1)) (hcup : (D.val.val ⟨n + n - 1 - i.val, by omega⟩ : ℕ) = n + n - 2 - i.val) :
    diagGenE (-δ) n i * DiagramTL.basis D = (-δ) • DiagramTL.basis D := by
  apply (diagVerticalReflect (-δ) n).injective
  rw [diagVerticalReflect_mul, diagVerticalReflect_diagGenE, map_smul, diagVerticalReflect_basis]
  set Dv := PlanarMatching.reflect (n + n) D
  have hcap : (Dv.val.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1 := by
    rw [coe_reflect_val_apply]
    dsimp only
    rw [hcup]; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by have := i.isLt; omega : 1 ≤ n)
  set a : Fin (m + 1) := ⟨i.val, by have := i.isLt; omega⟩
  have hcomp : (diagGenTL (m + 1) i).comp (TLDiagram.mk Dv 0) = TLDiagram.mk Dv 1 := by
    have hDv : insertCap (removeCap Dv a) a = Dv := insertCap_removeCap hcap
    rw [← hDv]
    exact diagGenTL_comp_insertCap_self (removeCap Dv a) i
  rw [diagGenE_def, DiagramTL.basis_mul_basis, diagMul_def, ← diagGenTL_eq_mk, hcomp]
  simp

/-- **Lemma 3.1**: every element `x ∈ J_n` is annihilated by the map `h ↦ f^(n) e_n h` from
`TL_n ⊂ TL_{n + 1}` to `TL_{n + 1}` (when `[1], ..., [n]` are units, with `[2]` in particular a
unit for `n ≥ 2`). -/
theorem jwDiagram_mul_diagGenE_mul_of_mem_JSubmodule (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k))
    {x : DiagramTL R (-δ) (n + 1)} (hx : x ∈ JSubmodule R δ (n + 1)) :
    diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
      diagGenE (-δ) (n + 2) (Fin.last n) *
      diagStrandIncl (-δ) (n + 1) x = 0 := by
  have hbasis : ∀ D : PlanarMatching ((n + 1) + (n + 1)), IsJDiagram D →
      diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
        diagGenE (-δ) (n + 2) (Fin.last n) *
        diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D) = 0 := by
    intro D hJ
    obtain ⟨i, hcup⟩ := exists_innermost_top_cup_of_isJDiagram hJ
    have hi_lt : i.val < n := by have := i.isLt; omega
    have h2_unit : IsUnit (-δ) := by
      have hu := h 2 (by simp only [Finset.mem_Icc]; omega)
      rw [qInt_two] at hu
      exact hu.neg
    have hcup_mul := diagGenE_mul_basis_of_top_cup (δ := δ) ⟨i.val, hi_lt⟩ hcup
    have hmul : (-δ) • (diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
        diagGenE (-δ) (n + 2) (Fin.last n) *
        diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D)) = 0 := by
      rw [← mul_smul_comm, ← map_smul, ← hcup_mul, map_mul, diagStrandIncl_diagGenE]
      have hcomm : Commute (diagGenE (-δ) (n + 2) (Fin.last n))
          (diagGenE (-δ) (n + 2) ⟨i.val, by omega⟩) :=
        commute_diagGenE (-δ) (n + 2) (Or.inr (by have := i.isLt; dsimp; omega))
      calc
        diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
            diagGenE (-δ) (n + 2) (Fin.last n) *
            (diagGenE (-δ) (n + 2) ⟨i.val, by omega⟩ *
              diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D))
            = (diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
                (diagGenE (-δ) (n + 2) (Fin.last n) * diagGenE (-δ) (n + 2) ⟨i.val, by omega⟩)) *
                diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D) := by simp only [mul_assoc]
        _ = (diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
              diagGenE (-δ) (n + 2) ⟨i.val, by omega⟩) *
              diagGenE (-δ) (n + 2) (Fin.last n) *
              diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D) := by
              rw [hcomm.eq]; simp only [mul_assoc]
        _ = 0 := by
              rw [← diagStrandIncl_diagGenE (-δ) (n + 1) ⟨i.val, hi_lt⟩, ← map_mul,
                jwDiagram_mul_diagGenE δ (n + 1) h ⟨i.val, hi_lt⟩, map_zero, zero_mul, zero_mul]
    obtain ⟨u, hu⟩ := h2_unit
    have hmul' : (u : R) • (diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
        diagGenE (-δ) (n + 2) (Fin.last n) *
        diagStrandIncl (-δ) (n + 1) (DiagramTL.basis D)) = 0 := by
      rw [hu]; exact hmul
    have h' := congrArg ((u⁻¹ : Rˣ) • ·) hmul'
    rw [smul_zero, ← Units.smul_def, inv_smul_smul] at h'
    exact h'
  rw [mem_JSubmodule_iff] at hx
  rw [DiagramTL.eq_sum_basis x, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun D _ => ?_
  by_cases hK : IsKDiagram D
  · rw [hx D hK, zero_smul, map_zero, mul_zero]
  · rw [map_smul, mul_smul_comm, hbasis D hK, smul_zero]

/-- **Proposition 3.2 (Simplified recurrence formula, Eq. (3.1))**:
`f^(n+2) = f^(n+1) * (∑_{i=1}^{n+1} ([n+1]/[n+2]) coeff_{n+1}(g_{n+1, i}) g_{n+2, i}
  + g_{n+2, n+2})`. -/
theorem simplified_recurrence (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    jwDiagram δ (n + 2) =
      diagStrandIncl (-δ) (n + 1) (jwDiagram δ (n + 1)) *
        ((∑ i : Fin (n + 1),
          (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2)) *
            jwCoeff δ (n + 1) (singleRightCup (n + 1) i)) •
            DiagramTL.basis (singleRightCup (n + 2) i.castSucc)) +
          DiagramTL.basis (singleRightCup (n + 2) (Fin.last (n + 1)))) := by
  classical
  set f := jwDiagram δ (n + 1)
  let fJ : DiagramTL R (-δ) (n + 1) :=
    ∑ D ∈ Finset.univ.filter IsJDiagram, f.coeff D • DiagramTL.basis D
  let fK : DiagramTL R (-δ) (n + 1) :=
    ∑ i : Fin (n + 1), jwCoeff δ (n + 1) (singleRightCup (n + 1) i) •
      DiagramTL.basis (singleRightCup (n + 1) i)
  have hfJ : fJ ∈ JSubmodule R δ (n + 1) := fun D hK => by
    dsimp only [fJ]
    rw [DiagramTL.coeff_sum]
    refine Finset.sum_eq_zero fun D' hD' => ?_
    simp [DiagramTL.coeff_basis,
      show D' ≠ D from fun h => (Finset.mem_filter.mp hD').right (h ▸ hK)]
  have hf_eq : f = fJ + fK := by
    apply DiagramTL.ext_coeff; intro D
    rw [DiagramTL.coeff_add, DiagramTL.coeff_sum, DiagramTL.coeff_sum]
    simp only [DiagramTL.coeff_smul, DiagramTL.coeff_basis, mul_ite, mul_one, mul_zero]
    by_cases hK : IsKDiagram D
    · obtain ⟨i, rfl⟩ := (isKDiagram_iff_mem_range_singleRightCup n D).mp hK
      have h1 : ∑ D' ∈ Finset.univ.filter IsJDiagram,
          (if D' = singleRightCup (n + 1) i then f.coeff D' else 0) = 0 :=
        Finset.sum_eq_zero fun D' hD' => by
          simp [show D' ≠ singleRightCup (n + 1) i from
            fun h => (Finset.mem_filter.mp hD').right (h ▸ hK)]
      have h2 : ∑ j : Fin (n + 1),
          (if singleRightCup (n + 1) j = singleRightCup (n + 1) i then
            jwCoeff δ (n + 1) (singleRightCup (n + 1) j) else 0) =
          jwCoeff δ (n + 1) (singleRightCup (n + 1) i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          simp [show singleRightCup (n + 1) j ≠ singleRightCup (n + 1) i from
            fun h => hne (singleRightCup_injective n h)]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [h1, h2, zero_add]; rfl
    · have h2 : ∑ j : Fin (n + 1),
          (if singleRightCup (n + 1) j = D then
            jwCoeff δ (n + 1) (singleRightCup (n + 1) j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          simp [show singleRightCup (n + 1) j ≠ D from
            fun h => hK (h ▸ isKDiagram_singleRightCup n j)]
      rw [h2, Finset.sum_ite_eq']; simp [IsJDiagram, hK]
  rw [wenzl_recurrence δ n]
  conv_lhs =>
    arg 2; arg 2; arg 2
    rw [show jwDiagram δ (n + 1) = f from rfl, hf_eq, map_add]
  rw [mul_add, jwDiagram_mul_diagGenE_mul_of_mem_JSubmodule δ n h hfJ, zero_add]
  simp only [fK, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, mul_assoc,
    diagGenE_last_mul_singleRightCup]
  rw [singleRightCup_last, ← DiagramTL.one_def, mul_add, mul_one]
  conv_rhs => rw [add_comm]
  congr 1
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_smul_comm, mul_assoc]

/-- **Proposition 3.3, Eq. (3.4) (Further simplified recurrence formula)**:
`f^(n+1) = [n+1]⁻¹ • (f^(n) * ∑_{i=1}^{n+1} [i] g_{n+1, i})`. -/
theorem further_simplified_recurrence (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    jwDiagram δ (n + 1) =
      Ring.inverse (qInt R δ (n + 1)) •
        (diagStrandIncl (-δ) n (jwDiagram δ n) *
          ∑ i : Fin (n + 1),
            qInt R δ (i.val + 1) • DiagramTL.basis (singleRightCup (n + 1) i)) := by
  cases n with
  | zero =>
    have h0 : jwDiagram δ 0 = 1 := by
      unfold jwDiagram
      rw [TauCeti.TemperleyLieb.jonesWenzl_zero, map_one]
    rw [h0, jwDiagram_one, map_one, one_mul, Fin.sum_univ_one]
    have h0' : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0', singleRightCup_last]
    simp [DiagramTL.one_def]
  | succ m =>
    have hm : ∀ k ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R (-δ) k) :=
      fun k hk => (isUnit_qInt_neg_left_iff δ k).mpr
        (h k (by simp only [Finset.mem_Icc] at hk ⊢; omega))
    have hsc := congrArg (toDiagram (-δ) (m + 2))
      (TauCeti.TemperleyLieb.jonesWenzl_add_two_eq_strandIncl_mul m hm)
    simp only [map_mul, map_add, map_one, map_sum, map_smul, toDiagram_strandIncl,
      toDiagram_descendingWord] at hsc
    -- Fold `toDiagram (-δ) _ (jonesWenzl R (-δ) _)` into `jwDiagram δ _`.
    change jwDiagram δ (m + 2) = diagStrandIncl (-δ) (m + 1) (jwDiagram δ (m + 1)) * _ at hsc
    rw [hsc]
    conv_rhs => rw [Fin.sum_univ_castSucc, singleRightCup_last, ← DiagramTL.one_def, mul_add,
      smul_add, mul_smul_comm, smul_smul, Fin.val_last,
      Ring.inverse_mul_cancel _ (h (m + 2) (by simp)), one_smul, mul_one, add_comm]
    rw [mul_add, mul_one]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, smul_smul]
    congr 1
    rw [qInt_neg_left δ (i.val + 1), qInt_neg_left δ (m + 2), inverse_neg_one_pow_mul]
    have hp : (-1 : R) ^ (m + 1 - i.val) * (-1 : R) ^ (i.val + 1 + 1) *
        (-1 : R) ^ (m + 2 + 1) = 1 := by
      have hexp : m + 1 - i.val + (i.val + 1 + 1) + (m + 2 + 1) = 2 * (m + 3) := by omega
      rw [← pow_add, ← pow_add, hexp, pow_mul]
      norm_num
    simp only [Fin.val_castSucc]
    linear_combination (Ring.inverse (qInt R δ (m + 2)) * qInt R δ (i.val + 1)) * hp

/-- **Proposition 3.3, Eq. (3.3)**: The coefficients of the single-right-cup diagrams `g_{n+1, i+1}`
in `f^(n+1)` are `[i + 1] / [n + 1]`. -/
theorem jwCoeff_singleRightCup (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) (j : Fin (n + 1)) :
    jwCoeff δ (n + 1) (singleRightCup (n + 1) j) =
      qInt R δ (j.val + 1) * Ring.inverse (qInt R δ (n + 1)) := by
  unfold jwCoeff
  rw [further_simplified_recurrence δ n h, DiagramTL.coeff_smul]
  rw [DiagramTL.eq_sum_basis (jwDiagram δ n), map_sum, Finset.sum_mul]
  simp only [map_smul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    diagStrandIncl_basis_mul_singleRightCup, smul_smul]
  rw [DiagramTL.coeff_sum]
  have hsingle := singleRightCup_eq_insertCap_nested n j
  have huniq_cap : ∀ i : Fin (n + 1),
      ((insertCap (PlanarMatching.nested n) j).val.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1 →
      i = j := by
    intro i hi
    by_contra hne
    by_cases hlt : i.val < j.val
    · rw [insertCap_val_apply_lt (PlanarMatching.nested n) j hlt, coe_nested_val_apply] at hi
      dsimp only at hi; split_ifs at hi <;> omega
    · by_cases hi_eq : i.val = j.val + 1
      · have hsucc := insertCap_val_apply_succ (PlanarMatching.nested n) j
        have h4 : (⟨i.val, by omega⟩ : Fin ((n + 1) + (n + 1))) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext hi_eq
        rw [h4, hsucc] at hi; omega
      · rw [insertCap_val_apply_ge (PlanarMatching.nested n) j (by dsimp; omega),
          coe_nested_val_apply] at hi
        dsimp only at hi; split_ifs at hi <;> omega
  rw [Finset.sum_eq_single (PlanarMatching.nested n)]
  · rw [DiagramTL.coeff_sum, Finset.sum_eq_single j]
    · simp only [DiagramTL.coeff_smul, hsingle, DiagramTL.coeff_basis_self, mul_one]
      have hid : (jwDiagram δ n).coeff (PlanarMatching.nested n) = 1 := jwCoeff_id δ n
      rw [hid, mul_one, mul_comm]
    · intro i _ hne
      simp only [DiagramTL.coeff_smul, DiagramTL.coeff_basis, hsingle]
      have : insertCap (PlanarMatching.nested n) i ≠ insertCap (PlanarMatching.nested n) j :=
        fun heq => hne (huniq_cap i (insertCap_eq_iff.mp heq).left)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro H _ hne
    rw [DiagramTL.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [DiagramTL.coeff_smul, DiagramTL.coeff_basis, hsingle]
    have : insertCap H i ≠ insertCap (PlanarMatching.nested n) j := by
      intro heq
      obtain ⟨hcap, hH⟩ := insertCap_eq_iff.mp heq
      have hij := huniq_cap i hcap
      subst hij
      rw [removeCap_insertCap] at hH
      exact hne hH
    simp [this]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end Section3

end Papers.arxiv_1503_00384
