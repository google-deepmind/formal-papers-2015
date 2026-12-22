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
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# Specializations at `β = 1` and `β = 0` (Theorem 1.5)

Let `C` be a `GradedFreePolyComplex K`: a finite complex of free graded `K[β]`-modules whose
differential is homogeneous, where `β` has annular degree `2`. Section 1 of Hunt, Keese, Licata
and Morrison, *Computing annular Khovanov homology* (arXiv:1505.04484v1), attaches to `C` triply
graded vector spaces `W_i`, `i ≥ 0`, which appear here through their dimensions
`C.dimW i s q a`. Theorem 1.5 recovers from the `W_i` the homology of the two specializations of
`C`. This module defines the two specializations and proves both parts of the theorem.

## Main definitions

* `EvalOneCohom C s q`: the homology in bidegree `(s, q)` of the complex of `K`-vector spaces
  obtained from `C` by setting `β = 1`. The specialized differential does not preserve the annular
  grading, so only the homological and quantum gradings remain. For the complex of an annular
  link diagram this is the usual Khovanov homology.
* `EvalZeroCohom C s q a`: the homology in tridegree `(s, q, a)` of the complex obtained by
  setting `β = 0`, that is, by keeping only the part `d_Kh^0` of the differential that preserves
  the annular grading. For the complex of an annular link diagram this is the sutured annular
  Khovanov homology.
* `Hom.evalOneCohomMap`, `HomotopyEquiv.evalOneCohomEquiv` and `evalOneCohomDirectSumEquiv`, with
  their analogues `Hom.evalZeroCohomMap`, `HomotopyEquiv.evalZeroCohomEquiv` and
  `evalZeroCohomDirectSumEquiv`: both homologies are functorial for graded chain maps, invariant
  under graded homotopy equivalence, and additive for direct sums.
* `C.annularSupport`: the finite set of annular gradings in which `W_0` is nonzero. Together with
  `C.maxTorsionOrder`, the largest `i` with `W_i ≠ 0`, it makes the sums below finite.

## Main results

* `finrank_evalOneCohom_eq_sum_dimW_zero` (Theorem 1.5, first part):
  `dim H^{s, q}(C|_{β = 1}) = ∑_{a ∈ C.annularSupport} dim W_0^{s, q, a}`.
* `finrank_evalZeroCohom_eq_dimW` (Theorem 1.5, second part):
  `dim H^{s, q, a}(C|_{β = 0}) = dim W_0^{s, q, a} +
  ∑_{1 ≤ i ≤ C.maxTorsionOrder} (dim W_i^{s, q, a} + dim W_i^{s - 1, q, a + 2i})`.

## Outline of the proofs

Both parts follow the proof in the paper. By Corollary 1.3 the complex `C` is homotopy equivalent
to a direct sum of shifted copies of `0 → K[β] → 0` and of `0 → K[β] --(β^i)--> K[β] → 0` with
`i ≥ 1`, and `dim W_i` counts the summands of each kind. Both homologies are invariant under
homotopy equivalence and additive, so it suffices to compute them on a single summand.

* A summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` contributes a copy of `K` in bidegree
  `(s₀, q₀)` at `β = 1` and in tridegree `(s₀, q₀, a₀)` at `β = 0`
  (`finrank_evalOneCohom_elemZero`, `finrank_evalZeroCohom_elemZero`).
* For a summand `0 → K[β] --(β^i)--> K[β] → 0` the differential becomes an isomorphism at
  `β = 1`, so the summand contributes nothing (`finrank_evalOneCohom_elemStep`). At `β = 0` the
  differential vanishes, and the summand with source in tridegree `(s₀, q₀, a₀)` contributes a
  copy of `K` in tridegree `(s₀, q₀, a₀)` and another in tridegree `(s₀ + 1, q₀, a₀ - 2i)`
  (`finrank_evalZeroCohom_elemStep`).

Adding these contributions over the list of summands is bookkeeping with the multiplicities
`normalFormZeroCount` and `normalFormStepCount`; the only step that is not immediate is
`sum_normalFormStepCount_cons_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484.GradedFreePolyComplex

open Polynomial Matrix

/-! ### Auxiliary facts on finite sums and on homology of products -/

section Auxiliary

variable {ι M : Type*} [Fintype ι] [AddCommMonoid M]

/-- A sum over a subtype agrees with the sum over the whole type when the summand vanishes
outside the subtype. -/
private lemma sum_subtype_eq_sum_of_ne_zero {P : ι → Prop} [Fintype {i // P i}] {f : ι → M}
    (h : ∀ i, f i ≠ 0 → P i) : ∑ i : {i // P i}, f i = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)]
  exact Fintype.sum_subset (by simpa using h)

/-- A sum over a subtype of a disjoint union splits into the sums over the two parts. -/
private lemma sum_subtype_sumType {α β : Type*} (P : α ⊕ β → Prop)
    [Fintype {x // P x}] [Fintype {a // P (Sum.inl a)}] [Fintype {b // P (Sum.inr b)}]
    (f : {x // P x} → M) :
    ∑ x, f x = ∑ a : {a // P (Sum.inl a)}, f ⟨Sum.inl a.val, a.property⟩ +
      ∑ b : {b // P (Sum.inr b)}, f ⟨Sum.inr b.val, b.property⟩ := by
  rw [← Equiv.sum_comp Equiv.subtypeSum.symm, Fintype.sum_sum_type]
  rfl

variable {K : Type} [CommRing K] {V V' V₁ V₁' V₂ V₂' : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₁'] [Module K V₁']
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₂'] [Module K V₂']

/-- If `d` corresponds to `d₁ × d₂` under identifications of its source and target with products,
then the kernel of `d` corresponds to the product of the kernels. -/
private lemma mem_ker_iff_of_prod (e : V ≃ₗ[K] V₁ × V₂) (e' : V' ≃ₗ[K] V₁' × V₂')
    {d : V →ₗ[K] V'} {d₁ : V₁ →ₗ[K] V₁'} {d₂ : V₂ →ₗ[K] V₂'}
    (h : ∀ v, e' (d v) = (d₁ (e v).fst, d₂ (e v).snd)) (v : V) :
    v ∈ LinearMap.ker d ↔ (e v).fst ∈ LinearMap.ker d₁ ∧ (e v).snd ∈ LinearMap.ker d₂ := by
  simp only [LinearMap.mem_ker]
  rw [← e'.map_eq_zero_iff, h, Prod.mk_eq_zero]

/-- If `d` corresponds to `d₁ × d₂` under identifications of its source and target with products,
then the range of `d` corresponds to the product of the ranges. -/
private lemma mem_range_iff_of_prod (e : V ≃ₗ[K] V₁ × V₂) (e' : V' ≃ₗ[K] V₁' × V₂')
    {d : V →ₗ[K] V'} {d₁ : V₁ →ₗ[K] V₁'} {d₂ : V₂ →ₗ[K] V₂'}
    (h : ∀ v, e' (d v) = (d₁ (e v).fst, d₂ (e v).snd)) (w : V') :
    w ∈ LinearMap.range d ↔
      (e' w).fst ∈ LinearMap.range d₁ ∧ (e' w).snd ∈ LinearMap.range d₂ := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [h]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    refine ⟨e.symm (u₁, u₂), e'.injective ?_⟩
    rw [h, e.apply_symm_apply]
    exact Prod.ext hu₁ hu₂

/-- A linear equivalence with a product carries a submodule onto a product of submodules as soon
as membership can be tested on the two components. -/
theorem map_equiv_eq_prod (e : V ≃ₗ[K] V₁ × V₂) {p : Submodule K V}
    {p₁ : Submodule K V₁} {p₂ : Submodule K V₂}
    (h : ∀ v, v ∈ p ↔ (e v).fst ∈ p₁ ∧ (e v).snd ∈ p₂) :
    p.map (e : V →ₗ[K] V₁ × V₂) = p₁.prod p₂ := by
  ext x
  rw [Submodule.mem_map_equiv, h, e.apply_symm_apply, Submodule.mem_prod]

/-- When the differentials into and out of `V` both vanish, the homology at `V` is `V`. -/
private def quotKerEquivOfEqZero {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W]
    [Module K W] {dPrev : U →ₗ[K] V} {d : V →ₗ[K] W} (hd : d = 0) (hPrev : dPrev = 0) :
    (LinearMap.ker d ⧸ (LinearMap.range dPrev).comap (LinearMap.ker d).subtype) ≃ₗ[K] V :=
  (Submodule.quotEquivOfEqBot _ (by
      rw [hPrev, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
    ((LinearEquiv.ofEq _ _ (by rw [hd, LinearMap.ker_zero])).trans Submodule.topEquiv)

end Auxiliary

/-! ### Multiplicities of a normal form with one more summand -/

/-- Adding a summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` raises the multiplicity of
`0 → K[β] → 0` by one in that tridegree and leaves it unchanged elsewhere. -/
theorem normalFormZeroCount_cons_zero (L : List ElemSummand) (s₀ q₀ a₀ s q a : ℤ) :
    normalFormZeroCount (.zero s₀ q₀ a₀ :: L) s q a =
      (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) + normalFormZeroCount L s q a := by
  simp only [normalFormZeroCount, List.count_cons, beq_iff_eq, ElemSummand.zero.injEq]
  split_ifs <;> omega

/-- Adding a summand `0 → K[β] --(β^k)--> K[β] → 0` does not change the multiplicities of
`0 → K[β] → 0`. -/
theorem normalFormZeroCount_cons_step (L : List ElemSummand) (s₀ q₀ a₀ : ℤ) (k : ℕ)
    (s q a : ℤ) :
    normalFormZeroCount (.step s₀ q₀ a₀ k :: L) s q a = normalFormZeroCount L s q a := by
  simp [normalFormZeroCount]

/-- Adding a summand `0 → K[β] → 0` does not change the multiplicities of
`0 → K[β] --(β^i)--> K[β] → 0`. -/
theorem normalFormStepCount_cons_zero (L : List ElemSummand) (s₀ q₀ a₀ : ℤ) (i : ℕ)
    (s q a : ℤ) :
    normalFormStepCount (.zero s₀ q₀ a₀ :: L) i s q a = normalFormStepCount L i s q a := by
  simp [normalFormStepCount]

/-- Adding a summand `0 → K[β] --(β^k)--> K[β] → 0` with source in tridegree `(s₀, q₀, a₀)` raises
the multiplicity of `0 → K[β] --(β^i)--> K[β] → 0` by one when `i = k` and the tridegrees agree,
and leaves it unchanged otherwise. -/
theorem normalFormStepCount_cons_step (L : List ElemSummand) (s₀ q₀ a₀ : ℤ) (k i : ℕ)
    (s q a : ℤ) :
    normalFormStepCount (.step s₀ q₀ a₀ k :: L) i s q a =
      (if i = k ∧ s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) + normalFormStepCount L i s q a := by
  simp only [normalFormStepCount, List.count_cons, beq_iff_eq, ElemSummand.step.injEq]
  split_ifs <;> omega

/-- The contribution of one summand `0 → K[β] --(β^k)--> K[β] → 0` with source in tridegree
`(s₀, q₀, a₀)` to the sum `∑_{i ∈ S} (dim W_i^{s, q, a} + dim W_i^{s - 1, q, a + 2i})`: if
`k ∈ S` it is one in tridegree `(s₀, q₀, a₀)` plus one in tridegree `(s₀ + 1, q₀, a₀ - 2k)`, and
otherwise it is zero. -/
theorem sum_normalFormStepCount_cons_step (S : Finset ℕ) (L : List ElemSummand) (s₀ q₀ a₀ : ℤ)
    (k : ℕ) (s q a : ℤ) :
    ∑ i ∈ S, (normalFormStepCount (.step s₀ q₀ a₀ k :: L) i s q a +
        normalFormStepCount (.step s₀ q₀ a₀ k :: L) i (s - 1) q (a + 2 * (i : ℤ))) =
      (if k ∈ S then
        (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) +
        (if s = s₀ + 1 ∧ q = q₀ ∧ a = a₀ - 2 * (k : ℤ) then 1 else 0)
      else 0) +
      ∑ i ∈ S, (normalFormStepCount L i s q a +
        normalFormStepCount L i (s - 1) q (a + 2 * (i : ℤ))) := by
  -- Only the index `i = k` sees the new summand.
  have hterm : ∀ i : ℕ,
      normalFormStepCount (.step s₀ q₀ a₀ k :: L) i s q a +
        normalFormStepCount (.step s₀ q₀ a₀ k :: L) i (s - 1) q (a + 2 * (i : ℤ)) =
      (if i = k then
        (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) +
        (if s = s₀ + 1 ∧ q = q₀ ∧ a = a₀ - 2 * (k : ℤ) then 1 else 0)
      else 0) +
      (normalFormStepCount L i s q a +
        normalFormStepCount L i (s - 1) q (a + 2 * (i : ℤ))) := by
    intro i
    rw [normalFormStepCount_cons_step, normalFormStepCount_cons_step]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-! ### Specialization at `β = 1`: cochain groups and differential -/

section EvalOne

variable {K : Type} [CommRing K]

/-- Basis elements of `C` in bigrading `(s, q)` (forgetting the annular grading). -/
abbrev BidegIdx (C : GradedFreePolyComplex K) (s q : ℤ) : Type :=
  {b : C.Basis // C.hDeg b = s ∧ C.qDeg b = q}

/-- Cochain group of the `β = 1` specialization in bigrading `(s, q)`. -/
abbrev EvalOneGroup (C : GradedFreePolyComplex K) (s q : ℤ) : Type :=
  C.BidegIdx s q → K

/-- Evaluate a `K[β]`-matrix at `β = 1` and restrict to bigradings `(s₁, q) → (s₂, q)`. -/
@[expose] def evalOneMat {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q : ℤ) : Matrix (C₂.BidegIdx s₂ q) (C₁.BidegIdx s₁ q) K :=
  Matrix.of fun b₂ b₁ => (M b₂.val b₁.val).eval 1

/-- Linear map on `β = 1` cochain groups induced by a matrix. -/
@[expose] def evalOneLin {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q : ℤ) : C₁.EvalOneGroup s₁ q →ₗ[K] C₂.EvalOneGroup s₂ q :=
  Matrix.mulVecLin (evalOneMat M s₂ s₁ q)

/-- Evaluation at `β = 1` is multiplicative on homogeneous matrices: if `N` is homogeneous and
shifts the homological grading by `s₂ - s₁`, then the part of `M * N` from bidegree `(s₁, q)` to
bidegree `(s₃, q)` factors through bidegree `(s₂, q)`. -/
theorem evalOneMat_mul {C₁ C₂ C₃ : GradedFreePolyComplex K}
    {M : Matrix C₃.Basis C₂.Basis K[X]} {N : Matrix C₂.Basis C₁.Basis K[X]}
    (s₃ s₂ s₁ q : ℤ)
    (hN_h : ∀ b₂ b₁, N b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁ + (s₂ - s₁))
    (hN_hom : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (N b₂ b₁)) :
    evalOneMat (C₁ := C₁) (C₂ := C₃) (M * N) s₃ s₁ q =
      evalOneMat M s₃ s₂ q * evalOneMat N s₂ s₁ q := by
  ext b₃ b₁
  simp only [evalOneMat, Matrix.of_apply, Matrix.mul_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul]
  -- The entries `N x b₁` vanish unless `x` lies in bidegree `(s₂, q)`.
  refine (sum_subtype_eq_sum_of_ne_zero
    (f := fun x => (M b₃.val x).eval 1 * (N x b₁.val).eval 1) fun x hx => ?_).symm
  have hN : N x b₁.val ≠ 0 := fun h0 => hx (by simp [h0])
  have hh := hN_h x b₁.val hN
  have hq := ((hN_hom x b₁.val).deg_of_ne_zero hN).left
  exact ⟨by have := b₁.property.left; omega, by rw [← hq, b₁.property.right]⟩

/-- Evaluation at `β = 1` of the identity matrix is the identity matrix. -/
theorem evalOneMat_one (C : GradedFreePolyComplex K) (s q : ℤ) :
    evalOneMat (C₁ := C) (C₂ := C) 1 s s q = 1 := by
  ext b₂ b₁
  dsimp only [evalOneMat, Matrix.of_apply]
  by_cases hEq : b₂ = b₁
  · subst hEq; simp
  · have hv : b₂.val ≠ b₁.val := fun h => hEq (Subtype.ext h)
    simp [Matrix.one_apply_ne hEq, Matrix.one_apply_ne hv]

/-- Evaluation at `β = 1` of the zero matrix is the zero matrix. -/
theorem evalOneMat_zero (C₁ C₂ : GradedFreePolyComplex K) (s₂ s₁ q : ℤ) :
    evalOneMat (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q = 0 := by
  ext b₂ b₁; simp [evalOneMat]

/-- Evaluation at `β = 1` is additive. -/
theorem evalOneMat_add {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q : ℤ) :
    evalOneMat (M + N) s₂ s₁ q = evalOneMat M s₂ s₁ q + evalOneMat N s₂ s₁ q := by
  ext b₂ b₁; simp [evalOneMat]

/-- Evaluation at `β = 1` commutes with subtraction. -/
theorem evalOneMat_sub {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q : ℤ) :
    evalOneMat (M - N) s₂ s₁ q = evalOneMat M s₂ s₁ q - evalOneMat N s₂ s₁ q := by
  ext b₂ b₁; simp [evalOneMat]

/-- The zero matrix induces the zero map on `β = 1` cochain groups. -/
theorem evalOneLin_zero (C₁ C₂ : GradedFreePolyComplex K) (s₂ s₁ q : ℤ) :
    evalOneLin (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q = 0 := by
  rw [evalOneLin, evalOneMat_zero, Matrix.mulVecLin_zero]

/-- Differential of the `β = 1` specialization. -/
@[expose] def evalOneD (C : GradedFreePolyComplex K) (s q : ℤ) :
    C.EvalOneGroup s q →ₗ[K] C.EvalOneGroup (s + 1) q :=
  evalOneLin C.d (s + 1) s q

/-- Incoming differential of the `β = 1` specialization from `s - 1` to `s`. -/
@[expose] def evalOneDPrev (C : GradedFreePolyComplex K) (s q : ℤ) :
    C.EvalOneGroup (s - 1) q →ₗ[K] C.EvalOneGroup s q :=
  evalOneLin C.d s (s - 1) q

/-- The `β = 1` specialization is a complex: `d ∘ d = 0`. -/
theorem evalOneD_comp (C : GradedFreePolyComplex K) (s q : ℤ) :
    (C.evalOneD (s + 1) q).comp (C.evalOneD s q) = 0 := by
  apply LinearMap.ext; intro v
  -- Both differentials are multiplication by the matrix `evalOneMat C.d`.
  change evalOneMat C.d (s + 1 + 1) (s + 1) q *ᵥ (evalOneMat C.d (s + 1) s q *ᵥ v) = 0
  rw [Matrix.mulVec_mulVec, ← evalOneMat_mul (s₃ := s + 1 + 1) (s₂ := s + 1) (s₁ := s) q
    (fun x y h => by have := C.d_hDeg x y h; omega) C.d_homog, C.d_sq, evalOneMat_zero,
    Matrix.zero_mulVec]

/-! ### Specialization at `β = 1`: chain maps and homotopies on cochains -/

/-- The identity chain map induces the identity on `β = 1` cochain groups. -/
theorem Hom.evalOneLin_id (C : GradedFreePolyComplex K) (s q : ℤ) :
    evalOneLin (Hom.id C).mat s s q = LinearMap.id := by
  rw [Hom.id_mat, evalOneLin, evalOneMat_one, Matrix.mulVecLin_one]

/-- Composition of chain maps induces composition on `β = 1` cochain groups. -/
theorem Hom.evalOneLin_comp {C₁ C₂ C₃ : GradedFreePolyComplex K} (g : Hom C₂ C₃)
    (f : Hom C₁ C₂) (s q : ℤ) :
    evalOneLin (g.comp f).mat s s q =
      (evalOneLin g.mat s s q).comp (evalOneLin f.mat s s q) := by
  simp only [evalOneLin, Hom.comp_mat]
  rw [evalOneMat_mul (M := g.mat) (N := f.mat) s s s q
    (fun u v h => by have := f.hDeg_eq u v h; omega) f.homog, Matrix.mulVecLin_mul]

/-- A chain map commutes with the differentials of the `β = 1` specializations, in the form
`d (f v) = f (d v)` for the piece of the differential from homological degree `s₁` to
`s₂ = s₁ + 1`. -/
theorem Hom.evalOneLin_comm {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) {s₂ s₁ : ℤ}
    (hs : s₂ = s₁ + 1) (q : ℤ) (v : C₁.EvalOneGroup s₁ q) :
    evalOneLin C₂.d s₂ s₁ q (evalOneLin f.mat s₁ s₁ q v) =
      evalOneLin f.mat s₂ s₂ q (evalOneLin C₁.d s₂ s₁ q v) := by
  -- Both sides are iterated matrix-vector products.
  change evalOneMat C₂.d s₂ s₁ q *ᵥ (evalOneMat f.mat s₁ s₁ q *ᵥ v) =
    evalOneMat f.mat s₂ s₂ q *ᵥ (evalOneMat C₁.d s₂ s₁ q *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← evalOneMat_mul (M := C₂.d) (N := f.mat) s₂ s₁ s₁ q
      (fun u v h => by have := f.hDeg_eq u v h; omega) f.homog,
    ← evalOneMat_mul (M := f.mat) (N := C₁.d) s₂ s₂ s₁ q
      (fun u v h => by have := C₁.d_hDeg u v h; omega) C₁.d_homog, f.comm]

/-- A chain map commutes with the outgoing differential at `β = 1`. -/
theorem Hom.evalOneD_evalOneLin {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s q : ℤ)
    (v : C₁.EvalOneGroup s q) :
    C₂.evalOneD s q (evalOneLin f.mat s s q v) =
      evalOneLin f.mat (s + 1) (s + 1) q (C₁.evalOneD s q v) :=
  f.evalOneLin_comm rfl q v

/-- A chain map commutes with the incoming differential at `β = 1`. -/
theorem Hom.evalOneDPrev_evalOneLin {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s q : ℤ)
    (u : C₁.EvalOneGroup (s - 1) q) :
    C₂.evalOneDPrev s q (evalOneLin f.mat (s - 1) (s - 1) q u) =
      evalOneLin f.mat s s q (C₁.evalOneDPrev s q u) :=
  f.evalOneLin_comm (sub_add_cancel s 1).symm q u

/-- A chain homotopy `h` from `f` to `g` gives the relation `f - g = d h + h d` on `β = 1`
cochain groups. -/
theorem Homotopy.evalOneLin_sub {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (s q : ℤ) (v : C₁.EvalOneGroup s q) :
    evalOneLin f.mat s s q v - evalOneLin g.mat s s q v =
      C₂.evalOneDPrev s q (evalOneLin h.mat (s - 1) s q v) +
        evalOneLin h.mat s (s + 1) q (C₁.evalOneD s q v) := by
  have hmat : evalOneMat f.mat s s q - evalOneMat g.mat s s q =
      evalOneMat C₂.d s (s - 1) q * evalOneMat h.mat (s - 1) s q +
        evalOneMat h.mat s (s + 1) q * evalOneMat C₁.d (s + 1) s q := by
    rw [← evalOneMat_sub, h.eq_diff, evalOneMat_add,
      evalOneMat_mul (M := C₂.d) (N := h.mat) s (s - 1) s q
        (fun u v hne => by have := h.hDeg_eq u v hne; omega) h.homog,
      evalOneMat_mul (M := h.mat) (N := C₁.d) s (s + 1) s q
        (fun u v hne => by have := C₁.d_hDeg u v hne; omega) C₁.d_homog]
  -- All four maps are matrix-vector products.
  change evalOneMat f.mat s s q *ᵥ v - evalOneMat g.mat s s q *ᵥ v =
    evalOneMat C₂.d s (s - 1) q *ᵥ (evalOneMat h.mat (s - 1) s q *ᵥ v) +
      evalOneMat h.mat s (s + 1) q *ᵥ (evalOneMat C₁.d (s + 1) s q *ᵥ v)
  rw [← Matrix.sub_mulVec, hmat, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! ### Specialization at `β = 1`: homology and its homotopy invariance -/

/-- Cocycles of the `β = 1` specialization. -/
@[expose] def EvalOneCycles (C : GradedFreePolyComplex K) (s q : ℤ) :
    Submodule K (C.EvalOneGroup s q) :=
  LinearMap.ker (C.evalOneD s q)

/-- Coboundaries inside `EvalOneCycles`. -/
@[expose] def EvalOneBoundaries (C : GradedFreePolyComplex K) (s q : ℤ) :
    Submodule K (C.EvalOneCycles s q) :=
  (LinearMap.range (C.evalOneDPrev s q)).comap (C.EvalOneCycles s q).subtype

/-- Bigraded cohomology `H^{s, q}(C|_{β = 1})` of the `β = 1` specialization. -/
@[expose] def EvalOneCohom (C : GradedFreePolyComplex K) (s q : ℤ) : Type :=
  C.EvalOneCycles s q ⧸ C.EvalOneBoundaries s q

instance (C : GradedFreePolyComplex K) (s q : ℤ) : AddCommGroup (C.EvalOneCohom s q) :=
  inferInstanceAs (AddCommGroup (C.EvalOneCycles s q ⧸ C.EvalOneBoundaries s q))

instance (C : GradedFreePolyComplex K) (s q : ℤ) : Module K (C.EvalOneCohom s q) :=
  inferInstanceAs (Module K (C.EvalOneCycles s q ⧸ C.EvalOneBoundaries s q))

/-- Induced map on `EvalOneCohom` from a graded chain map `f : Hom C₁ C₂`. -/
def Hom.evalOneCohomMap {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s q : ℤ) :
    C₁.EvalOneCohom s q →ₗ[K] C₂.EvalOneCohom s q :=
  Submodule.mapQ (C₁.EvalOneBoundaries s q) (C₂.EvalOneBoundaries s q)
    (LinearMap.codRestrict (C₂.EvalOneCycles s q)
      ((evalOneLin f.mat s s q).comp (C₁.EvalOneCycles s q).subtype) fun x => by
        -- A cocycle `x` is sent to a cocycle: `d (f x) = f (d x) = 0`.
        have hx : C₁.evalOneD s q x.val = 0 := x.property
        rw [EvalOneCycles, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          f.evalOneD_evalOneLin, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      rw [Submodule.mem_comap, EvalOneBoundaries, Submodule.mem_comap]
      -- The cocycle `x` is sent to `f x`, and a coboundary `x = d u` to `f x = d (f u)`.
      change evalOneLin f.mat s s q x ∈ LinearMap.range (C₂.evalOneDPrev s q)
      have hu' : C₁.evalOneDPrev s q u = x := hu
      exact ⟨evalOneLin f.mat (s - 1) (s - 1) q u, by rw [f.evalOneDPrev_evalOneLin, hu']⟩)

/-- The identity chain map induces the identity on `EvalOneCohom`. -/
theorem Hom.evalOneCohomMap_id (C : GradedFreePolyComplex K) (s q : ℤ) :
    (Hom.id C).evalOneCohomMap s q = LinearMap.id := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalOneLin_id C s q) y.val

/-- The map induced on `EvalOneCohom` is compatible with composition of chain maps. -/
theorem Hom.evalOneCohomMap_comp {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (s q : ℤ) :
    (g.comp f).evalOneCohomMap s q = (g.evalOneCohomMap s q).comp (f.evalOneCohomMap s q) := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalOneLin_comp g f s q) y.val

/-- Chain homotopic maps induce the same map on `EvalOneCohom`. -/
theorem Homotopy.evalOneCohomMap_eq {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (s q : ℤ) :
    f.evalOneCohomMap s q = g.evalOneCohomMap s q := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, EvalOneBoundaries, Submodule.mem_comap]
    -- The two images of `y` differ by `f y - g y`.
    change evalOneLin f.mat s s q y.val - evalOneLin g.mat s s q y.val ∈
      LinearMap.range (C₂.evalOneDPrev s q)
    -- Since `d y = 0`, the homotopy relation gives `f y - g y = d (h y)`.
    have hy : C₁.evalOneD s q y.val = 0 := y.property
    rw [h.evalOneLin_sub, hy, map_zero, add_zero]
    exact LinearMap.mem_range_self _ _

/-- Graded homotopy equivalence induces a `K`-linear equivalence on `EvalOneCohom`. -/
def HomotopyEquiv.evalOneCohomEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : HomotopyEquiv C₁ C₂)
    (s q : ℤ) : C₁.EvalOneCohom s q ≃ₗ[K] C₂.EvalOneCohom s q :=
  LinearEquiv.ofLinearMap (e.hom.evalOneCohomMap s q) (e.inv.evalOneCohomMap s q)
    (by rw [← Hom.evalOneCohomMap_comp, e.rightInv.evalOneCohomMap_eq, Hom.evalOneCohomMap_id])
    (by rw [← Hom.evalOneCohomMap_comp, e.leftInv.evalOneCohomMap_eq, Hom.evalOneCohomMap_id])

/-! ### Specialization at `β = 1`: direct sums -/

/-- Direct-sum decomposition of the `β = 1` chain group `EvalOneGroup`. -/
@[expose] def evalOneDirectSumGroupEquiv (C₁ C₂ : GradedFreePolyComplex K) (t q : ℤ) :
    (C₁.directSum C₂).EvalOneGroup t q ≃ₗ[K] C₁.EvalOneGroup t q × C₂.EvalOneGroup t q where
  toFun := fun v => (fun b => v ⟨Sum.inl b.val, b.property⟩,
    fun b => v ⟨Sum.inr b.val, b.property⟩)
  invFun := fun p ⟨b, hb⟩ => match b with
    | Sum.inl b₁ => p.fst ⟨b₁, hb⟩
    | Sum.inr b₂ => p.snd ⟨b₂, hb⟩
  left_inv := fun v => by funext ⟨b, hb⟩; cases b <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- A sum over the basis of `C₁ ⊕ C₂` in bidegree `(t, q)` splits into the sums over the bases
of `C₁` and of `C₂` in that bidegree. -/
private lemma sum_bidegIdx_directSum (C₁ C₂ : GradedFreePolyComplex K) (t q : ℤ)
    (f : (C₁.directSum C₂).BidegIdx t q → K) :
    ∑ x, f x = (∑ x : C₁.BidegIdx t q, f ⟨Sum.inl x.val, x.property⟩) +
      (∑ x : C₂.BidegIdx t q, f ⟨Sum.inr x.val, x.property⟩) :=
  sum_subtype_sumType (α := C₁.Basis) (β := C₂.Basis)
    (fun b => Sum.elim C₁.hDeg C₂.hDeg b = t ∧ Sum.elim C₁.qDeg C₂.qDeg b = q) f

/-- Compatibility of `evalOneDirectSumGroupEquiv` with the `β = 1` differential `evalOneLin`. -/
lemma evalOneDirectSum_evalOneLin (C₁ C₂ : GradedFreePolyComplex K) (t₂ t₁ q : ℤ)
    (v : (C₁.directSum C₂).EvalOneGroup t₁ q) :
    evalOneDirectSumGroupEquiv C₁ C₂ t₂ q (evalOneLin (C₁.directSum C₂).d t₂ t₁ q v) =
      (evalOneLin C₁.d t₂ t₁ q (evalOneDirectSumGroupEquiv C₁ C₂ t₁ q v).fst,
       evalOneLin C₂.d t₂ t₁ q (evalOneDirectSumGroupEquiv C₁ C₂ t₁ q v).snd) := by
  ext b
  · -- Component in `C₁`: the block of the differential from `C₂` to `C₁` is zero.
    dsimp only [evalOneDirectSumGroupEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalOneLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalOneMat, Matrix.of_apply]
    have hz : ∑ x : C₂.BidegIdx t₁ q,
        ((C₁.directSum C₂).d (Sum.inl b.val) (Sum.inr x.val)).eval 1 *
          v ⟨Sum.inr x.val, x.property⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [directSum]
    rw [sum_bidegIdx_directSum, hz, add_zero]; rfl
  · -- Component in `C₂`: the block of the differential from `C₁` to `C₂` is zero.
    dsimp only [evalOneDirectSumGroupEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalOneLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalOneMat, Matrix.of_apply]
    have hz : ∑ x : C₁.BidegIdx t₁ q,
        ((C₁.directSum C₂).d (Sum.inr b.val) (Sum.inl x.val)).eval 1 *
          v ⟨Sum.inl x.val, x.property⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [directSum]
    rw [sum_bidegIdx_directSum, hz, zero_add]; rfl

/-- A cochain of `C₁ ⊕ C₂` at `β = 1` is a cocycle exactly when both of its components are. -/
private lemma evalOneDirectSum_mem_cycles (C₁ C₂ : GradedFreePolyComplex K) (s q : ℤ)
    (v : (C₁.directSum C₂).EvalOneGroup s q) :
    v ∈ (C₁.directSum C₂).EvalOneCycles s q ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).fst ∈ C₁.EvalOneCycles s q ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).snd ∈ C₂.EvalOneCycles s q :=
  mem_ker_iff_of_prod (evalOneDirectSumGroupEquiv C₁ C₂ s q)
    (evalOneDirectSumGroupEquiv C₁ C₂ (s + 1) q)
    (evalOneDirectSum_evalOneLin C₁ C₂ (s + 1) s q) v

/-- A cochain of `C₁ ⊕ C₂` at `β = 1` is a coboundary exactly when both of its components
are. -/
private lemma evalOneDirectSum_mem_range (C₁ C₂ : GradedFreePolyComplex K) (s q : ℤ)
    (v : (C₁.directSum C₂).EvalOneGroup s q) :
    v ∈ LinearMap.range ((C₁.directSum C₂).evalOneDPrev s q) ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).fst ∈ LinearMap.range (C₁.evalOneDPrev s q) ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).snd ∈ LinearMap.range (C₂.evalOneDPrev s q) :=
  mem_range_iff_of_prod (evalOneDirectSumGroupEquiv C₁ C₂ (s - 1) q)
    (evalOneDirectSumGroupEquiv C₁ C₂ s q)
    (evalOneDirectSum_evalOneLin C₁ C₂ s (s - 1) q) v

/-- Direct sum splitting of `EvalOneCohom`. -/
def evalOneCohomDirectSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (s q : ℤ) :
    (C₁.directSum C₂).EvalOneCohom s q ≃ₗ[K] C₁.EvalOneCohom s q × C₂.EvalOneCohom s q := by
  let pe := fun t => evalOneDirectSumGroupEquiv C₁ C₂ t q
  have hcyc : ∀ v, v ∈ (C₁.directSum C₂).EvalOneCycles s q ↔
      (pe s v).fst ∈ C₁.EvalOneCycles s q ∧ (pe s v).snd ∈ C₂.EvalOneCycles s q :=
    evalOneDirectSum_mem_cycles C₁ C₂ s q
  -- The cocycles of the direct sum are the pairs of cocycles.
  let cycEquiv : (C₁.directSum C₂).EvalOneCycles s q ≃ₗ[K]
      C₁.EvalOneCycles s q × C₂.EvalOneCycles s q :=
    { toFun := fun v =>
        (⟨(pe s v.val).fst, ((hcyc v.val).mp v.property).left⟩,
         ⟨(pe s v.val).snd, ((hcyc v.val).mp v.property).right⟩)
      invFun := fun p =>
        ⟨(pe s).symm (p.fst.val, p.snd.val),
         (hcyc _).mpr (by simp [p.fst.property, p.snd.property])⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun ⟨p₁, p₂⟩ => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (Submodule.quotEquivOfEq _ _ (rfl : _ = _) ≪≫ₗ
    Submodule.Quotient.equiv _ _ cycEquiv ?_).trans
    (quotProdEquivProdQuot (C₁.EvalOneBoundaries s q) (C₂.EvalOneBoundaries s q))
  -- Under this identification the coboundaries are the pairs of coboundaries.
  exact map_equiv_eq_prod cycEquiv fun v => evalOneDirectSum_mem_range C₁ C₂ s q v.val

end EvalOne

/-! ### Specialization at `β = 1`: the elementary summands -/

section EvalOneField

variable {K : Type} [Field K]

instance (C : GradedFreePolyComplex K) (s q : ℤ) : Module.Finite K (C.EvalOneCohom s q) :=
  Module.Finite.of_surjective (C.EvalOneBoundaries s q).mkQ (Submodule.mkQ_surjective _)

/-- If the only cocycle is zero, the homology at `β = 1` vanishes. -/
private lemma subsingleton_evalOneCohom_of_cycles (C : GradedFreePolyComplex K) (s q : ℤ)
    (h : ∀ v ∈ C.EvalOneCycles s q, v = 0) : Subsingleton (C.EvalOneCohom s q) := by
  have : Subsingleton (C.EvalOneCycles s q) :=
    ⟨fun x y => Subtype.ext ((h x x.property).trans (h y y.property).symm)⟩
  exact subsingleton_quotient_of_subsingleton _

/-- The homology at `β = 1` vanishes in a bidegree without basis elements. -/
private lemma subsingleton_evalOneCohom_of_isEmpty (C : GradedFreePolyComplex K) (s q : ℤ)
    (h : IsEmpty (C.BidegIdx s q)) : Subsingleton (C.EvalOneCohom s q) :=
  subsingleton_evalOneCohom_of_cycles C s q fun _ _ => funext fun b => h.elim b

/-- If the differentials of the `β = 1` specialization into and out of bidegree `(s, q)` vanish,
the dimension of the homology is the number of basis elements in that bidegree. -/
private lemma finrank_evalOneCohom_of_d_eq_zero (C : GradedFreePolyComplex K) (s q : ℤ)
    (hd : C.evalOneD s q = 0) (hPrev : C.evalOneDPrev s q = 0) :
    Module.finrank K (C.EvalOneCohom s q) = Fintype.card (C.BidegIdx s q) :=
  (LinearEquiv.finrank_eq (quotKerEquivOfEqZero hd hPrev)).trans
    (Module.finrank_fintype_fun_eq_card K)

/-- The zero complex has no homology at `β = 1`. -/
theorem finrank_evalOneCohom_zeroComplex (s q : ℤ) :
    Module.finrank K ((zeroComplex (K := K)).EvalOneCohom s q) = 0 := by
  have := subsingleton_evalOneCohom_of_isEmpty (zeroComplex (K := K)) s q
    ⟨fun x => PEmpty.elim x.val⟩
  exact Module.finrank_zero_of_subsingleton

/-- At `β = 1`, the summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` has one-dimensional
homology in bidegree `(s₀, q₀)` and none elsewhere. -/
theorem finrank_evalOneCohom_elemZero (s₀ q₀ a₀ s q : ℤ) :
    Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).EvalOneCohom s q) =
      if s = s₀ ∧ q = q₀ then 1 else 0 := by
  -- The differential is zero, so the homology is spanned by the basis in bidegree `(s, q)`.
  rw [finrank_evalOneCohom_of_d_eq_zero (elemZero (K := K) s₀ q₀ a₀) s q
    (evalOneLin_zero _ _ _ _ _) (evalOneLin_zero _ _ _ _ _)]
  split_ifs with h
  · have : Unique ((elemZero (K := K) s₀ q₀ a₀).BidegIdx s q) :=
      ⟨⟨⟨(), h.left.symm, h.right.symm⟩⟩, fun _ => Subtype.ext rfl⟩
    exact Fintype.card_unique
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h1, h2⟩ => h ⟨h1.symm, h2.symm⟩⟩

/-- At `β = 1` the differential of `0 → K[β] --(β^k)--> K[β] → 0` is the identity of `K`: the
value of `d v` on the generator `true` of the target is the value of `v` on the generator `false`
of the source. -/
theorem elemStep_evalOneLin_apply (s₀ q₀ a₀ : ℤ) (k : ℕ) {t₂ t₁ q : ℤ}
    (v : (elemStep (K := K) s₀ q₀ a₀ k).EvalOneGroup t₁ q)
    (hT : (elemStep (K := K) s₀ q₀ a₀ k).hDeg true = t₂ ∧
      (elemStep (K := K) s₀ q₀ a₀ k).qDeg true = q)
    (hF : (elemStep (K := K) s₀ q₀ a₀ k).hDeg false = t₁ ∧
      (elemStep (K := K) s₀ q₀ a₀ k).qDeg false = q) :
    evalOneLin (elemStep (K := K) s₀ q₀ a₀ k).d t₂ t₁ q v ⟨true, hT⟩ = v ⟨false, hF⟩ := by
  dsimp only [evalOneLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalOneMat,
    Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨false, hF⟩]
  · simp [elemStep]
  · rintro ⟨b, hb⟩ - hne
    cases b with
    | false => exact (hne rfl).elim
    | true =>
      -- The generators `true` and `false` lie in different homological degrees.
      have h1 : s₀ + 1 = t₁ := hb.left
      have h2 : s₀ = t₁ := hF.left
      omega
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- At `β = 1`, `elemStep s₀ q₀ a₀ k` has differential `1^k = 1`, hence zero cohomology. -/
theorem finrank_evalOneCohom_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q : ℤ) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).EvalOneCohom s q) = 0 := by
  let E := elemStep (K := K) s₀ q₀ a₀ k
  suffices h : Subsingleton (E.EvalOneCohom s q) from Module.finrank_zero_of_subsingleton
  by_cases hq : q = q₀
  swap
  · exact subsingleton_evalOneCohom_of_isEmpty E s q ⟨fun ⟨_, hb⟩ => hq hb.right.symm⟩
  rcases eq_or_ne s₀ s with rfl | hs
  · -- Degree `s₀`: the differential is injective, so the only cocycle is zero.
    refine subsingleton_evalOneCohom_of_cycles E s₀ q fun v hv => ?_
    have hdv : E.evalOneD s₀ q v = 0 := hv
    funext ⟨b, hb⟩
    cases b with
    | true =>
      have h1 : s₀ + 1 = s₀ := hb.left
      omega
    | false =>
      calc v ⟨false, hb⟩ = E.evalOneD s₀ q v ⟨true, rfl, hb.right⟩ :=
            (elemStep_evalOneLin_apply s₀ q₀ a₀ k v ⟨rfl, hb.right⟩ hb).symm
        _ = 0 := congrFun hdv _
  rcases eq_or_ne (s₀ + 1) s with rfl | hs1
  · -- Degree `s₀ + 1`: the differential is surjective, so every cochain is a coboundary.
    have hbnd : E.EvalOneBoundaries (s₀ + 1) q = ⊤ := by
      refine eq_top_iff.mpr fun v _ => ?_
      rw [EvalOneBoundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      have hF : E.hDeg false = s₀ + 1 - 1 ∧ E.qDeg false = q :=
        ⟨(add_sub_cancel_right s₀ 1).symm, hq.symm⟩
      refine ⟨fun _ => v.val ⟨true, rfl, hq.symm⟩, ?_⟩
      funext ⟨b, hb⟩
      cases b with
      | false =>
        have h1 : s₀ = s₀ + 1 := hb.left
        omega
      | true => exact elemStep_evalOneLin_apply s₀ q₀ a₀ k _ hb hF
    exact Submodule.Quotient.subsingleton_iff.mpr hbnd
  · -- Other degrees: there are no basis elements.
    refine subsingleton_evalOneCohom_of_isEmpty E s q ⟨fun ⟨b, hb⟩ => ?_⟩
    cases b with
    | false => exact hs hb.left
    | true => exact hs1 hb.left

/-! ### Theorem 1.5, first part -/

/-- All annular gradings appearing in `zero` summands of a normal form `L`. -/
def zeroAnnularSupport (L : List ElemSummand) : Finset ℤ :=
  (L.filterMap fun e => match e with
    | .zero _ _ a => some a
    | .step _ _ _ _ => none).toFinset

/-- The finite set of annular gradings `a` in which `W_0` is nonzero in some bidegree `(s, q)`.
Sums over the annular grading in the statements below are finite sums over this set. -/
abbrev annularSupport (C : GradedFreePolyComplex K) : Finset ℤ :=
  zeroAnnularSupport C.chosenReducedNormalForm

private lemma zeroAnnularSupport_cons_zero (L : List ElemSummand) (s₀ q₀ a₀ : ℤ) :
    zeroAnnularSupport (.zero s₀ q₀ a₀ :: L) = insert a₀ (zeroAnnularSupport L) := by
  simp [zeroAnnularSupport]

private lemma zeroAnnularSupport_cons_step (L : List ElemSummand) (s₀ q₀ a₀ : ℤ) (k : ℕ) :
    zeroAnnularSupport (.step s₀ q₀ a₀ k :: L) = zeroAnnularSupport L := by
  simp [zeroAnnularSupport]

/-- Summing the multiplicity of one summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` over a
set of annular gradings that contains `a₀` forgets the annular grading. -/
private lemma sum_zero_indicator {S : Finset ℤ} {a₀ : ℤ} (ha₀ : a₀ ∈ S) (s₀ q₀ s q : ℤ) :
    ∑ a ∈ S, (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) =
      if s = s₀ ∧ q = q₀ then 1 else 0 := by
  have h : ∀ a : ℤ, (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) =
      if a = a₀ then (if s = s₀ ∧ q = q₀ then 1 else 0) else 0 := fun a => by
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_eq']
  simp only [ha₀, ↓reduceIte]

/-- The homology at `β = 1` of the empty normal form vanishes. -/
private lemma finrank_evalOneCohom_normalForm_nil (s q : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) []).EvalOneCohom s q) = 0 := by
  rw [LinearEquiv.finrank_eq (normalFormComplexNilIso.toHomotopyEquiv.evalOneCohomEquiv s q),
    finrank_evalOneCohom_zeroComplex]

/-- The homology at `β = 1` of a normal form is the sum of the contributions of its summands. -/
private lemma finrank_evalOneCohom_normalForm_cons (x : ElemSummand) (L : List ElemSummand)
    (s q : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) (x :: L)).EvalOneCohom s q) =
      Module.finrank K ((x.toComplex (K := K)).EvalOneCohom s q) +
        Module.finrank K ((normalFormComplex (K := K) L).EvalOneCohom s q) := by
  rw [LinearEquiv.finrank_eq
      ((normalFormComplexConsIso x L).toHomotopyEquiv.evalOneCohomEquiv s q),
    LinearEquiv.finrank_eq (evalOneCohomDirectSumEquiv _ _ s q), Module.finrank_prod]

/-- The homology at `β = 1` of a normal form `L` in bidegree `(s, q)` counts the summands
`0 → K[β] → 0` of `L` in tridegrees `(s, q, a)`, for `a` in any finite set `S` that contains the
annular gradings of all such summands. -/
private lemma finrank_evalOneCohom_normalForm (L : List ElemSummand) (S : Finset ℤ)
    (hS : zeroAnnularSupport L ⊆ S) (s q : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) L).EvalOneCohom s q) =
      ∑ a ∈ S, normalFormZeroCount L s q a := by
  induction L with
  | nil =>
    rw [finrank_evalOneCohom_normalForm_nil]
    simp [normalFormZeroCount]
  | cons x L ih =>
    rw [finrank_evalOneCohom_normalForm_cons]
    cases x with
    | zero s₀ q₀ a₀ =>
      rw [zeroAnnularSupport_cons_zero, Finset.insert_subset_iff] at hS
      rw [ih hS.right]
      -- The head summand is `elemZero s₀ q₀ a₀`.
      change Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).EvalOneCohom s q) + _ = _
      rw [finrank_evalOneCohom_elemZero, Finset.sum_congr rfl fun a _ =>
        normalFormZeroCount_cons_zero L s₀ q₀ a₀ s q a, Finset.sum_add_distrib,
        sum_zero_indicator hS.left]
    | step s₀ q₀ a₀ k =>
      rw [zeroAnnularSupport_cons_step] at hS
      rw [ih hS]
      -- The head summand is `elemStep s₀ q₀ a₀ k`.
      change Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).EvalOneCohom s q) + _ = _
      rw [finrank_evalOneCohom_elemStep, zero_add]
      exact Finset.sum_congr rfl fun a _ => (normalFormZeroCount_cons_step L s₀ q₀ a₀ k s q a).symm

/-- **Theorem 1.5, first part**: forgetting the annular grading of `W_0` recovers the homology
of the complex at `β = 1`, which for the complex of a link diagram is the usual Khovanov homology
(see `finrank_khovanovHomology_eq_sum_dimW_zero`).

In bidegree `(s, q)`: `dim H^{s, q}(C|_{β = 1}) = ∑_a dim W_0^{s, q, a}`. -/
theorem finrank_evalOneCohom_eq_sum_dimW_zero (C : GradedFreePolyComplex K) (s q : ℤ) :
    Module.finrank K (C.EvalOneCohom s q) = ∑ a ∈ C.annularSupport, C.dimW 0 s q a := by
  obtain ⟨e⟩ := C.homotopyEquiv_chosenReducedNormalForm
  rw [LinearEquiv.finrank_eq (e.evalOneCohomEquiv s q)]
  exact finrank_evalOneCohom_normalForm C.chosenReducedNormalForm _ Finset.Subset.rfl s q

end EvalOneField

/-! ### Specialization at `β = 0`: cochain groups and differential -/

section EvalZero

variable {K : Type} [CommRing K]

/-- Basis elements of `C` in exact tridegree `(s, q, a)`. -/
abbrev TridegIdx (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  {b : C.Basis // C.hDeg b = s ∧ C.qDeg b = q ∧ C.aDeg b = a}

/-- Cochain group of the `β = 0` specialization in tridegree `(s, q, a)`. -/
abbrev EvalZeroGroup (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  C.TridegIdx s q a → K

/-- Evaluate a `K[β]`-matrix at `β = 0` (`coeff 0`) and restrict to `(s₁, q, a) → (s₂, q, a)`. -/
@[expose] def evalZeroMat {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) : Matrix (C₂.TridegIdx s₂ q a) (C₁.TridegIdx s₁ q a) K :=
  Matrix.of fun b₂ b₁ => (M b₂.val b₁.val).eval 0

/-- Linear map on `β = 0` cochain groups. -/
@[expose] def evalZeroLin {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) : C₁.EvalZeroGroup s₁ q a →ₗ[K] C₂.EvalZeroGroup s₂ q a :=
  Matrix.mulVecLin (evalZeroMat M s₂ s₁ q a)

/-- Evaluation at `β = 0` is multiplicative on homogeneous matrices: if `N` is homogeneous and
shifts the homological grading by `s₂ - s₁`, then the part of `M * N` from tridegree `(s₁, q, a)`
to tridegree `(s₃, q, a)` factors through tridegree `(s₂, q, a)`. -/
theorem evalZeroMat_mul {C₁ C₂ C₃ : GradedFreePolyComplex K}
    {M : Matrix C₃.Basis C₂.Basis K[X]} {N : Matrix C₂.Basis C₁.Basis K[X]}
    (s₃ s₂ s₁ q a : ℤ)
    (hN_h : ∀ b₂ b₁, N b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁ + (s₂ - s₁))
    (hN_hom : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (N b₂ b₁)) :
    evalZeroMat (C₁ := C₁) (C₂ := C₃) (M * N) s₃ s₁ q a =
      evalZeroMat M s₃ s₂ q a * evalZeroMat N s₂ s₁ q a := by
  ext b₃ b₁
  simp only [evalZeroMat, Matrix.of_apply, Matrix.mul_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul]
  -- The constant terms of the entries `N x b₁` vanish unless `x` lies in tridegree `(s₂, q, a)`.
  refine (sum_subtype_eq_sum_of_ne_zero
    (f := fun x => (M b₃.val x).eval 0 * (N x b₁.val).eval 0) fun x hx => ?_).symm
  have hc0 : (N x b₁.val).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact right_ne_zero_of_mul hx
  have hN : N x b₁.val ≠ 0 := fun h0 => hc0 (by rw [h0, Polynomial.coeff_zero])
  have hh := hN_h x b₁.val hN
  have hdeg := hN_hom x b₁.val 0 hc0
  exact ⟨by have := b₁.property.left; omega, by rw [← hdeg.left, b₁.property.right.left], by
    have := b₁.property.right.right; omega⟩

/-- Evaluation at `β = 0` of the identity matrix is the identity matrix. -/
theorem evalZeroMat_one (C : GradedFreePolyComplex K) (s q a : ℤ) :
    evalZeroMat (C₁ := C) (C₂ := C) 1 s s q a = 1 := by
  ext b₂ b₁
  dsimp only [evalZeroMat, Matrix.of_apply]
  by_cases hEq : b₂ = b₁
  · subst hEq; simp
  · have hv : b₂.val ≠ b₁.val := fun h => hEq (Subtype.ext h)
    simp [Matrix.one_apply_ne hEq, Matrix.one_apply_ne hv]

/-- Evaluation at `β = 0` is additive. -/
theorem evalZeroMat_add {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) :
    evalZeroMat (M + N) s₂ s₁ q a = evalZeroMat M s₂ s₁ q a + evalZeroMat N s₂ s₁ q a := by
  ext b₂ b₁; simp [evalZeroMat]

/-- Evaluation at `β = 0` commutes with subtraction. -/
theorem evalZeroMat_sub {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) :
    evalZeroMat (M - N) s₂ s₁ q a = evalZeroMat M s₂ s₁ q a - evalZeroMat N s₂ s₁ q a := by
  ext b₂ b₁; simp [evalZeroMat]

/-- The zero matrix induces the zero map on `β = 0` cochain groups. -/
private lemma evalZeroLin_zero (C₁ C₂ : GradedFreePolyComplex K) (s₂ s₁ q a : ℤ) :
    evalZeroLin (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q a = 0 := by
  have hM : evalZeroMat (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q a = 0 := by
    ext b₂ b₁; simp [evalZeroMat]
  rw [evalZeroLin, hM, Matrix.mulVecLin_zero]

/-- Differential of the `β = 0` specialization (`d^0`). -/
@[expose] def evalZeroD (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.EvalZeroGroup s q a →ₗ[K] C.EvalZeroGroup (s + 1) q a :=
  evalZeroLin C.d (s + 1) s q a

/-- Incoming differential of the `β = 0` specialization from `s - 1` to `s`. -/
@[expose] def evalZeroDPrev (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.EvalZeroGroup (s - 1) q a →ₗ[K] C.EvalZeroGroup s q a :=
  evalZeroLin C.d s (s - 1) q a

/-! ### Specialization at `β = 0`: chain maps and homotopies on cochains -/

/-- The identity chain map induces the identity on `β = 0` cochain groups. -/
private lemma Hom.evalZeroLin_id (C : GradedFreePolyComplex K) (s q a : ℤ) :
    evalZeroLin (Hom.id C).mat s s q a = LinearMap.id := by
  rw [Hom.id_mat, evalZeroLin, evalZeroMat_one, Matrix.mulVecLin_one]

/-- Composition of chain maps induces composition on `β = 0` cochain groups. -/
private lemma Hom.evalZeroLin_comp {C₁ C₂ C₃ : GradedFreePolyComplex K} (g : Hom C₂ C₃)
    (f : Hom C₁ C₂) (s q a : ℤ) :
    evalZeroLin (g.comp f).mat s s q a =
      (evalZeroLin g.mat s s q a).comp (evalZeroLin f.mat s s q a) := by
  simp only [evalZeroLin, Hom.comp_mat]
  rw [evalZeroMat_mul (M := g.mat) (N := f.mat) s s s q a
    (fun u v h => by have := f.hDeg_eq u v h; omega) f.homog, Matrix.mulVecLin_mul]

/-- A chain map commutes with the differentials of the `β = 0` specializations, in the form
`d (f v) = f (d v)` for the piece of the differential from homological degree `s₁` to
`s₂ = s₁ + 1`. -/
private lemma Hom.evalZeroLin_comm {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂)
    {s₂ s₁ : ℤ} (hs : s₂ = s₁ + 1) (q a : ℤ) (v : C₁.EvalZeroGroup s₁ q a) :
    evalZeroLin C₂.d s₂ s₁ q a (evalZeroLin f.mat s₁ s₁ q a v) =
      evalZeroLin f.mat s₂ s₂ q a (evalZeroLin C₁.d s₂ s₁ q a v) := by
  -- Both sides are iterated matrix-vector products.
  change evalZeroMat C₂.d s₂ s₁ q a *ᵥ (evalZeroMat f.mat s₁ s₁ q a *ᵥ v) =
    evalZeroMat f.mat s₂ s₂ q a *ᵥ (evalZeroMat C₁.d s₂ s₁ q a *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← evalZeroMat_mul (M := C₂.d) (N := f.mat) s₂ s₁ s₁ q a
      (fun u v h => by have := f.hDeg_eq u v h; omega) f.homog,
    ← evalZeroMat_mul (M := f.mat) (N := C₁.d) s₂ s₂ s₁ q a
      (fun u v h => by have := C₁.d_hDeg u v h; omega) C₁.d_homog, f.comm]

/-- A chain map commutes with the outgoing differential at `β = 0`. -/
private lemma Hom.evalZeroD_evalZeroLin {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂)
    (s q a : ℤ) (v : C₁.EvalZeroGroup s q a) :
    C₂.evalZeroD s q a (evalZeroLin f.mat s s q a v) =
      evalZeroLin f.mat (s + 1) (s + 1) q a (C₁.evalZeroD s q a v) :=
  f.evalZeroLin_comm rfl q a v

/-- A chain map commutes with the incoming differential at `β = 0`. -/
private lemma Hom.evalZeroDPrev_evalZeroLin {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂)
    (s q a : ℤ) (u : C₁.EvalZeroGroup (s - 1) q a) :
    C₂.evalZeroDPrev s q a (evalZeroLin f.mat (s - 1) (s - 1) q a u) =
      evalZeroLin f.mat s s q a (C₁.evalZeroDPrev s q a u) :=
  f.evalZeroLin_comm (sub_add_cancel s 1).symm q a u

/-- A chain homotopy `h` from `f` to `g` gives the relation `f - g = d h + h d` on `β = 0`
cochain groups. -/
private lemma Homotopy.evalZeroLin_sub {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (s q a : ℤ) (v : C₁.EvalZeroGroup s q a) :
    evalZeroLin f.mat s s q a v - evalZeroLin g.mat s s q a v =
      C₂.evalZeroDPrev s q a (evalZeroLin h.mat (s - 1) s q a v) +
        evalZeroLin h.mat s (s + 1) q a (C₁.evalZeroD s q a v) := by
  have hmat : evalZeroMat f.mat s s q a - evalZeroMat g.mat s s q a =
      evalZeroMat C₂.d s (s - 1) q a * evalZeroMat h.mat (s - 1) s q a +
        evalZeroMat h.mat s (s + 1) q a * evalZeroMat C₁.d (s + 1) s q a := by
    rw [← evalZeroMat_sub, h.eq_diff, evalZeroMat_add,
      evalZeroMat_mul (M := C₂.d) (N := h.mat) s (s - 1) s q a
        (fun u v hne => by have := h.hDeg_eq u v hne; omega) h.homog,
      evalZeroMat_mul (M := h.mat) (N := C₁.d) s (s + 1) s q a
        (fun u v hne => by have := C₁.d_hDeg u v hne; omega) C₁.d_homog]
  -- All four maps are matrix-vector products.
  change evalZeroMat f.mat s s q a *ᵥ v - evalZeroMat g.mat s s q a *ᵥ v =
    evalZeroMat C₂.d s (s - 1) q a *ᵥ (evalZeroMat h.mat (s - 1) s q a *ᵥ v) +
      evalZeroMat h.mat s (s + 1) q a *ᵥ (evalZeroMat C₁.d (s + 1) s q a *ᵥ v)
  rw [← Matrix.sub_mulVec, hmat, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! ### Specialization at `β = 0`: homology and its homotopy invariance -/

/-- Cocycles of the `β = 0` specialization. -/
@[expose] def EvalZeroCycles (C : GradedFreePolyComplex K) (s q a : ℤ) :
    Submodule K (C.EvalZeroGroup s q a) :=
  LinearMap.ker (C.evalZeroD s q a)

/-- Coboundaries inside `EvalZeroCycles`. -/
@[expose] def EvalZeroBoundaries (C : GradedFreePolyComplex K) (s q a : ℤ) :
    Submodule K (C.EvalZeroCycles s q a) :=
  (LinearMap.range (C.evalZeroDPrev s q a)).comap (C.EvalZeroCycles s q a).subtype

/-- Triply graded cohomology `H^{s, q, a}(C|_{β = 0})` (sutured annular Khovanov homology). -/
@[expose] def EvalZeroCohom (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  C.EvalZeroCycles s q a ⧸ C.EvalZeroBoundaries s q a

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : AddCommGroup (C.EvalZeroCohom s q a) :=
  inferInstanceAs (AddCommGroup (C.EvalZeroCycles s q a ⧸ C.EvalZeroBoundaries s q a))

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : Module K (C.EvalZeroCohom s q a) :=
  inferInstanceAs (Module K (C.EvalZeroCycles s q a ⧸ C.EvalZeroBoundaries s q a))

/-- Induced map on `EvalZeroCohom` from a graded chain map `f : Hom C₁ C₂`. -/
def Hom.evalZeroCohomMap {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s q a : ℤ) :
    C₁.EvalZeroCohom s q a →ₗ[K] C₂.EvalZeroCohom s q a :=
  Submodule.mapQ (C₁.EvalZeroBoundaries s q a) (C₂.EvalZeroBoundaries s q a)
    (LinearMap.codRestrict (C₂.EvalZeroCycles s q a)
      ((evalZeroLin f.mat s s q a).comp (C₁.EvalZeroCycles s q a).subtype) fun x => by
        -- A cocycle `x` is sent to a cocycle: `d (f x) = f (d x) = 0`.
        have hx : C₁.evalZeroD s q a x.val = 0 := x.property
        rw [EvalZeroCycles, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          f.evalZeroD_evalZeroLin, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      rw [Submodule.mem_comap, EvalZeroBoundaries, Submodule.mem_comap]
      -- The cocycle `x` is sent to `f x`, and a coboundary `x = d u` to `f x = d (f u)`.
      change evalZeroLin f.mat s s q a x ∈ LinearMap.range (C₂.evalZeroDPrev s q a)
      have hu' : C₁.evalZeroDPrev s q a u = x := hu
      exact ⟨evalZeroLin f.mat (s - 1) (s - 1) q a u, by
        rw [f.evalZeroDPrev_evalZeroLin, hu']⟩)

/-- The identity chain map induces the identity on `EvalZeroCohom`. -/
theorem Hom.evalZeroCohomMap_id (C : GradedFreePolyComplex K) (s q a : ℤ) :
    (Hom.id C).evalZeroCohomMap s q a = LinearMap.id := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalZeroLin_id C s q a) y.val

/-- The map induced on `EvalZeroCohom` is compatible with composition of chain maps. -/
theorem Hom.evalZeroCohomMap_comp {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (s q a : ℤ) :
    (g.comp f).evalZeroCohomMap s q a =
      (g.evalZeroCohomMap s q a).comp (f.evalZeroCohomMap s q a) := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalZeroLin_comp g f s q a) y.val

/-- Chain homotopic maps induce the same map on `EvalZeroCohom`. -/
theorem Homotopy.evalZeroCohomMap_eq {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (s q a : ℤ) :
    f.evalZeroCohomMap s q a = g.evalZeroCohomMap s q a := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of a cocycle `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, EvalZeroBoundaries, Submodule.mem_comap]
    -- The two images of `y` differ by `f y - g y`.
    change evalZeroLin f.mat s s q a y.val - evalZeroLin g.mat s s q a y.val ∈
      LinearMap.range (C₂.evalZeroDPrev s q a)
    -- Since `d y = 0`, the homotopy relation gives `f y - g y = d (h y)`.
    have hy : C₁.evalZeroD s q a y.val = 0 := y.property
    rw [h.evalZeroLin_sub, hy, map_zero, add_zero]
    exact LinearMap.mem_range_self _ _

/-- Graded homotopy equivalence induces a `K`-linear equivalence on `EvalZeroCohom`. -/
def HomotopyEquiv.evalZeroCohomEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : HomotopyEquiv C₁ C₂)
    (s q a : ℤ) : C₁.EvalZeroCohom s q a ≃ₗ[K] C₂.EvalZeroCohom s q a :=
  LinearEquiv.ofLinearMap (e.hom.evalZeroCohomMap s q a) (e.inv.evalZeroCohomMap s q a)
    (by rw [← Hom.evalZeroCohomMap_comp, e.rightInv.evalZeroCohomMap_eq, Hom.evalZeroCohomMap_id])
    (by rw [← Hom.evalZeroCohomMap_comp, e.leftInv.evalZeroCohomMap_eq, Hom.evalZeroCohomMap_id])

/-! ### Specialization at `β = 0`: direct sums -/

/-- Direct-sum decomposition of the `β = 0` chain group `EvalZeroGroup`. -/
private def evalZeroDirectSumGroupEquiv (C₁ C₂ : GradedFreePolyComplex K) (t q a : ℤ) :
    (C₁.directSum C₂).EvalZeroGroup t q a ≃ₗ[K]
      C₁.EvalZeroGroup t q a × C₂.EvalZeroGroup t q a where
  toFun := fun v => (fun b => v ⟨Sum.inl b.val, b.property⟩,
    fun b => v ⟨Sum.inr b.val, b.property⟩)
  invFun := fun p ⟨b, hb⟩ => match b with
    | Sum.inl b₁ => p.fst ⟨b₁, hb⟩
    | Sum.inr b₂ => p.snd ⟨b₂, hb⟩
  left_inv := fun v => by funext ⟨b, hb⟩; cases b <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- A sum over the basis of `C₁ ⊕ C₂` in tridegree `(t, q, a)` splits into the sums over the
bases of `C₁` and of `C₂` in that tridegree. -/
private lemma sum_tridegIdx_directSum (C₁ C₂ : GradedFreePolyComplex K) (t q a : ℤ)
    (f : (C₁.directSum C₂).TridegIdx t q a → K) :
    ∑ x, f x = (∑ x : C₁.TridegIdx t q a, f ⟨Sum.inl x.val, x.property⟩) +
      (∑ x : C₂.TridegIdx t q a, f ⟨Sum.inr x.val, x.property⟩) :=
  sum_subtype_sumType (α := C₁.Basis) (β := C₂.Basis)
    (fun b => Sum.elim C₁.hDeg C₂.hDeg b = t ∧ Sum.elim C₁.qDeg C₂.qDeg b = q ∧
      Sum.elim C₁.aDeg C₂.aDeg b = a) f

/-- Compatibility of `evalZeroDirectSumGroupEquiv` with the `β = 0` differential
`evalZeroLin`. -/
private lemma evalZeroDirectSum_evalZeroLin (C₁ C₂ : GradedFreePolyComplex K) (t₂ t₁ q a : ℤ)
    (v : (C₁.directSum C₂).EvalZeroGroup t₁ q a) :
    evalZeroDirectSumGroupEquiv C₁ C₂ t₂ q a (evalZeroLin (C₁.directSum C₂).d t₂ t₁ q a v) =
      (evalZeroLin C₁.d t₂ t₁ q a (evalZeroDirectSumGroupEquiv C₁ C₂ t₁ q a v).fst,
       evalZeroLin C₂.d t₂ t₁ q a (evalZeroDirectSumGroupEquiv C₁ C₂ t₁ q a v).snd) := by
  ext b
  · -- Component in `C₁`: the block of the differential from `C₂` to `C₁` is zero.
    dsimp only [evalZeroDirectSumGroupEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalZeroLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalZeroMat, Matrix.of_apply]
    have hz : ∑ x : C₂.TridegIdx t₁ q a,
        ((C₁.directSum C₂).d (Sum.inl b.val) (Sum.inr x.val)).eval 0 *
          v ⟨Sum.inr x.val, x.property⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [directSum]
    rw [sum_tridegIdx_directSum, hz, add_zero]; rfl
  · -- Component in `C₂`: the block of the differential from `C₁` to `C₂` is zero.
    dsimp only [evalZeroDirectSumGroupEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalZeroLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalZeroMat, Matrix.of_apply]
    have hz : ∑ x : C₁.TridegIdx t₁ q a,
        ((C₁.directSum C₂).d (Sum.inr b.val) (Sum.inl x.val)).eval 0 *
          v ⟨Sum.inl x.val, x.property⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [directSum]
    rw [sum_tridegIdx_directSum, hz, zero_add]; rfl

/-- A cochain of `C₁ ⊕ C₂` at `β = 0` is a cocycle exactly when both of its components are. -/
private lemma evalZeroDirectSum_mem_cycles (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (v : (C₁.directSum C₂).EvalZeroGroup s q a) :
    v ∈ (C₁.directSum C₂).EvalZeroCycles s q a ↔
      (evalZeroDirectSumGroupEquiv C₁ C₂ s q a v).fst ∈ C₁.EvalZeroCycles s q a ∧
      (evalZeroDirectSumGroupEquiv C₁ C₂ s q a v).snd ∈ C₂.EvalZeroCycles s q a :=
  mem_ker_iff_of_prod (evalZeroDirectSumGroupEquiv C₁ C₂ s q a)
    (evalZeroDirectSumGroupEquiv C₁ C₂ (s + 1) q a)
    (evalZeroDirectSum_evalZeroLin C₁ C₂ (s + 1) s q a) v

/-- A cochain of `C₁ ⊕ C₂` at `β = 0` is a coboundary exactly when both of its components
are. -/
private lemma evalZeroDirectSum_mem_range (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (v : (C₁.directSum C₂).EvalZeroGroup s q a) :
    v ∈ LinearMap.range ((C₁.directSum C₂).evalZeroDPrev s q a) ↔
      (evalZeroDirectSumGroupEquiv C₁ C₂ s q a v).fst ∈
        LinearMap.range (C₁.evalZeroDPrev s q a) ∧
      (evalZeroDirectSumGroupEquiv C₁ C₂ s q a v).snd ∈
        LinearMap.range (C₂.evalZeroDPrev s q a) :=
  mem_range_iff_of_prod (evalZeroDirectSumGroupEquiv C₁ C₂ (s - 1) q a)
    (evalZeroDirectSumGroupEquiv C₁ C₂ s q a)
    (evalZeroDirectSum_evalZeroLin C₁ C₂ s (s - 1) q a) v

/-- Direct sum splitting of `EvalZeroCohom`. -/
def evalZeroCohomDirectSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) :
    (C₁.directSum C₂).EvalZeroCohom s q a ≃ₗ[K]
      C₁.EvalZeroCohom s q a × C₂.EvalZeroCohom s q a := by
  let pe := fun t => evalZeroDirectSumGroupEquiv C₁ C₂ t q a
  have hcyc : ∀ v, v ∈ (C₁.directSum C₂).EvalZeroCycles s q a ↔
      (pe s v).fst ∈ C₁.EvalZeroCycles s q a ∧ (pe s v).snd ∈ C₂.EvalZeroCycles s q a :=
    evalZeroDirectSum_mem_cycles C₁ C₂ s q a
  -- The cocycles of the direct sum are the pairs of cocycles.
  let cycEquiv : (C₁.directSum C₂).EvalZeroCycles s q a ≃ₗ[K]
      C₁.EvalZeroCycles s q a × C₂.EvalZeroCycles s q a :=
    { toFun := fun v =>
        (⟨(pe s v.val).fst, ((hcyc v.val).mp v.property).left⟩,
         ⟨(pe s v.val).snd, ((hcyc v.val).mp v.property).right⟩)
      invFun := fun p =>
        ⟨(pe s).symm (p.fst.val, p.snd.val),
         (hcyc _).mpr (by simp [p.fst.property, p.snd.property])⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun ⟨p₁, p₂⟩ => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (Submodule.quotEquivOfEq _ _ (rfl : _ = _) ≪≫ₗ
    Submodule.Quotient.equiv _ _ cycEquiv ?_).trans
    (quotProdEquivProdQuot (C₁.EvalZeroBoundaries s q a) (C₂.EvalZeroBoundaries s q a))
  -- Under this identification the coboundaries are the pairs of coboundaries.
  exact map_equiv_eq_prod cycEquiv fun v => evalZeroDirectSum_mem_range C₁ C₂ s q a v.val

end EvalZero

/-! ### Specialization at `β = 0`: the elementary summands -/

section EvalZeroField

variable {K : Type} [Field K]

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : Module.Finite K (C.EvalZeroCohom s q a) :=
  Module.Finite.of_surjective (C.EvalZeroBoundaries s q a).mkQ (Submodule.mkQ_surjective _)

/-- If the differentials of the `β = 0` specialization into and out of tridegree `(s, q, a)`
vanish, the dimension of the homology is the number of basis elements in that tridegree. -/
private lemma finrank_evalZeroCohom_of_d_eq_zero (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hd : C.evalZeroD s q a = 0) (hPrev : C.evalZeroDPrev s q a = 0) :
    Module.finrank K (C.EvalZeroCohom s q a) = Fintype.card (C.TridegIdx s q a) :=
  (LinearEquiv.finrank_eq (quotKerEquivOfEqZero hd hPrev)).trans
    (Module.finrank_fintype_fun_eq_card K)

/-- The zero complex has no homology at `β = 0`. -/
theorem finrank_evalZeroCohom_zeroComplex (s q a : ℤ) :
    Module.finrank K ((zeroComplex (K := K)).EvalZeroCohom s q a) = 0 := by
  rw [finrank_evalZeroCohom_of_d_eq_zero (zeroComplex (K := K)) s q a
    (evalZeroLin_zero _ _ _ _ _ _) (evalZeroLin_zero _ _ _ _ _ _)]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun x => PEmpty.elim x.val⟩

/-- At `β = 0`, the summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` has one-dimensional
homology in tridegree `(s₀, q₀, a₀)` and none elsewhere. -/
theorem finrank_evalZeroCohom_elemZero (s₀ q₀ a₀ s q a : ℤ) :
    Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).EvalZeroCohom s q a) =
      if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0 := by
  -- The differential is zero, so the homology is spanned by the basis in tridegree `(s, q, a)`.
  rw [finrank_evalZeroCohom_of_d_eq_zero (elemZero (K := K) s₀ q₀ a₀) s q a
    (evalZeroLin_zero _ _ _ _ _ _) (evalZeroLin_zero _ _ _ _ _ _)]
  split_ifs with h
  · have : Unique ((elemZero (K := K) s₀ q₀ a₀).TridegIdx s q a) :=
      ⟨⟨⟨(), h.left.symm, h.right.left.symm, h.right.right.symm⟩⟩, fun _ => Subtype.ext rfl⟩
    exact Fintype.card_unique
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h1, h2, h3⟩ => h ⟨h1.symm, h2.symm, h3.symm⟩⟩

/-- For `k > 0` the differential `β^k` of `0 → K[β] --(β^k)--> K[β] → 0` vanishes at `β = 0`. -/
private lemma evalZeroLin_elemStep_d (s₀ q₀ a₀ : ℤ) {k : ℕ} (hk : 0 < k) (t₂ t₁ q a : ℤ) :
    evalZeroLin (elemStep (K := K) s₀ q₀ a₀ k).d t₂ t₁ q a = 0 := by
  -- Each entry of the differential is `β ^ k` or `0`, and both vanish at `β = 0`.
  have hentry : ∀ b₂ b₁ : Bool, ((elemStep (K := K) s₀ q₀ a₀ k).d b₂ b₁).eval 0 = 0 := by
    intro b₂ b₁
    dsimp only [elemStep]
    rw [Matrix.of_apply]
    split_ifs
    · rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow hk.ne']
    · exact Polynomial.eval_zero
  have hM : evalZeroMat (elemStep (K := K) s₀ q₀ a₀ k).d t₂ t₁ q a = 0 := by
    ext b₂ b₁
    exact hentry b₂.val b₁.val
  rw [evalZeroLin, hM, Matrix.mulVecLin_zero]

/-- At `β = 0`, `elemStep s₀ q₀ a₀ k` (`k > 0`) has zero differential (`0^k = 0`), contributing
`1` in `(s₀, q₀, a₀)` and `1` in `(s₀ + 1, q₀, a₀ - 2 k)`. -/
theorem finrank_evalZeroCohom_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (hk : 0 < k) (s q a : ℤ) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).EvalZeroCohom s q a) =
      (if s = s₀ ∧ q = q₀ ∧ a = a₀ then 1 else 0) +
      (if s = s₀ + 1 ∧ q = q₀ ∧ a = a₀ - 2 * (k : ℤ) then 1 else 0) := by
  classical
  let E := elemStep (K := K) s₀ q₀ a₀ k
  -- The differential is zero, so the homology is spanned by the basis in tridegree `(s, q, a)`.
  rw [finrank_evalZeroCohom_of_d_eq_zero E s q a (evalZeroLin_elemStep_d s₀ q₀ a₀ hk _ _ q a)
    (evalZeroLin_elemStep_d s₀ q₀ a₀ hk _ _ q a)]
  -- Count the generators `false`, in tridegree `(s₀, q₀, a₀)`, and `true`, in tridegree
  -- `(s₀ + 1, q₀, a₀ - 2 k)`.
  have hcard : Fintype.card (E.TridegIdx s q a) =
      (Finset.univ.filter fun b : Bool =>
        E.hDeg b = s ∧ E.qDeg b = q ∧ E.aDeg b = a).card := by
    rw [Fintype.card_subtype]
    exact Finset.card_bij (fun (x : E.Basis) _ => (x : Bool))
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right⟩)
      (fun _ _ _ _ h => h)
      (fun x hx => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right⟩,
        rfl⟩)
  rw [hcard, Finset.card_filter, Fintype.sum_bool]
  simp only [E, elemStep, Bool.cond_true, Bool.cond_false]
  rw [add_comm]
  congr 1
  · by_cases h : s = s₀ ∧ q = q₀ ∧ a = a₀
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬(s₀ = s ∧ q₀ = q ∧ a₀ = a) := fun hc => h (by omega)
      simp [h, h']
  · by_cases h : s = s₀ + 1 ∧ q = q₀ ∧ a = a₀ - 2 * (k : ℤ)
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬(s₀ + 1 = s ∧ q₀ = q ∧ a₀ - 2 * (k : ℤ) = a) := fun hc => h (by omega)
      simp [h, h']

/-! ### Theorem 1.5, second part -/

/-- The homology at `β = 0` of the empty normal form vanishes. -/
private lemma finrank_evalZeroCohom_normalForm_nil (s q a : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) []).EvalZeroCohom s q a) = 0 := by
  rw [LinearEquiv.finrank_eq (normalFormComplexNilIso.toHomotopyEquiv.evalZeroCohomEquiv s q a),
    finrank_evalZeroCohom_zeroComplex]

/-- The homology at `β = 0` of a normal form is the sum of the contributions of its summands. -/
private lemma finrank_evalZeroCohom_normalForm_cons (x : ElemSummand) (L : List ElemSummand)
    (s q a : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) (x :: L)).EvalZeroCohom s q a) =
      Module.finrank K ((x.toComplex (K := K)).EvalZeroCohom s q a) +
        Module.finrank K ((normalFormComplex (K := K) L).EvalZeroCohom s q a) := by
  rw [LinearEquiv.finrank_eq
      ((normalFormComplexConsIso x L).toHomotopyEquiv.evalZeroCohomEquiv s q a),
    LinearEquiv.finrank_eq (evalZeroCohomDirectSumEquiv _ _ s q a), Module.finrank_prod]

/-- The homology at `β = 0` of a reduced normal form `L` in terms of the multiplicities of its
summands, where `M` is any bound for the exponents `k` of the summands
`0 → K[β] --(β^k)--> K[β] → 0` of `L`. -/
private lemma finrank_evalZeroCohom_normalForm (L : List ElemSummand) (M : ℕ)
    (hL : IsReducedNormalForm L) (hM : maxStepDeg L ≤ M) (s q a : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) L).EvalZeroCohom s q a) =
      normalFormZeroCount L s q a +
        ∑ i ∈ Finset.Icc 1 M,
          (normalFormStepCount L i s q a +
            normalFormStepCount L i (s - 1) q (a + 2 * (i : ℤ))) := by
  induction L with
  | nil =>
    rw [finrank_evalZeroCohom_normalForm_nil]
    simp [normalFormZeroCount, normalFormStepCount]
  | cons x L ih =>
    have hL' : IsReducedNormalForm L := fun y hy => hL y (List.mem_cons_of_mem x hy)
    rw [finrank_evalZeroCohom_normalForm_cons]
    cases x with
    | zero s₀ q₀ a₀ =>
      rw [ih hL' hM]
      -- The head summand is `elemZero s₀ q₀ a₀`.
      change Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).EvalZeroCohom s q a) + _ = _
      rw [finrank_evalZeroCohom_elemZero, normalFormZeroCount_cons_zero]
      simp only [normalFormStepCount_cons_zero]
      omega
    | step s₀ q₀ a₀ k =>
      have hk : 0 < k := hL (.step s₀ q₀ a₀ k) List.mem_cons_self
      have hkM : k ≤ M := (le_max_left k (maxStepDeg L)).trans hM
      have hM' : maxStepDeg L ≤ M := (le_max_right k (maxStepDeg L)).trans hM
      rw [ih hL' hM']
      -- The head summand is `elemStep s₀ q₀ a₀ k`.
      change Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).EvalZeroCohom s q a) + _ = _
      rw [finrank_evalZeroCohom_elemStep s₀ q₀ a₀ k hk, normalFormZeroCount_cons_step,
        sum_normalFormStepCount_cons_step]
      simp only [Finset.mem_Icc.mpr ⟨hk, hkM⟩, ↓reduceIte]
      omega

/-- **Theorem 1.5, second part**: the direct sum `W_0 ⊕ ⨁_{i ≥ 1} (K ⊕ t z^{-2i} K) ⊗ W_i`
recovers the triply graded homology of the complex at `β = 0`, which for the complex of a link
diagram is the sutured annular Khovanov homology (see `finrank_suturedAnnular_eq_dimW`).

In tridegree `(s, q, a)`:
`dim H^{s, q, a}(C|_{β = 0}) = dim W_0^{s, q, a} + ∑_{i ≥ 1} (dim W_i^{s, q, a} +
dim W_i^{s - 1, q, a + 2i})`.

The paper writes `(Q ⊕ t Q) ⊗ W_i`. The second generator of `0 → K[β] --(β^i)--> K[β] → 0` lies
in annular degree `2i` below the first, which is the factor `z^{-2i}` here. -/
theorem finrank_evalZeroCohom_eq_dimW (C : GradedFreePolyComplex K) (s q a : ℤ) :
    Module.finrank K (C.EvalZeroCohom s q a) =
      C.dimW 0 s q a +
        ∑ i ∈ Finset.Icc 1 C.maxTorsionOrder,
          (C.dimW i s q a + C.dimW i (s - 1) q (a + 2 * (i : ℤ))) := by
  obtain ⟨e⟩ := C.homotopyEquiv_chosenReducedNormalForm
  rw [LinearEquiv.finrank_eq (e.evalZeroCohomEquiv s q a),
    finrank_evalZeroCohom_normalForm C.chosenReducedNormalForm
      (maxStepDeg C.chosenReducedNormalForm) C.isReducedNormalForm_chosen le_rfl s q a]
  -- For `i ≥ 1`, `C.dimW i` is the multiplicity `normalFormStepCount` by definition.
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).left
  rfl

end EvalZeroField

end Papers.arxiv_1505_04484.GradedFreePolyComplex
