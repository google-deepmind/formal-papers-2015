module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Ramprasad Saptharishi, "An
   exponential lower bound for homogeneous depth-5 circuits over finite fields",
   arXiv:1507.00177v1, https://arxiv.org/abs/1507.00177. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.Model
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Core definitions for homogeneous depth-5 circuit lower bounds over finite fields

This module defines the main objects of Kumar and Saptharishi (`arXiv:1507.00177v1`):
* Nisan--Wigderson polynomial families (`nwPoly`, Definition 2.1),
* multilinear polynomials and the multilinear projection (`IsMultilinear`, `multProj`),
* shifted partial derivative spaces, evaluation-space complexity measure $\Gamma_{k,\ell,S}$
  (`evalShiftedPartialMeasure`, Definition 3.1), and projected shifted partials
  $\Gamma^{\mathrm{PSD}}_{k,\ell}$ (`projectedShiftedPartialsMeasure`),
* vanishing multiplicity at a point (`VanishesWithMult`, `pointMult`, Definition 4.4),
* affine depth-5 ($\Sigma\Pi\Sigma\Pi\Sigma$) circuits with gate sharing (`DepthFiveCircuit`,
  `AffineProdTerm.rank`, Definition 4.2), embedding `Cslib.Circuits.DepthFive.Circuit` with
  identical size and polynomial,
* parameter constraints for the Goldilocks Zone (`GoldilocksParams`, Definition 6.2).
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset

/-! ### Multilinear polynomials and multilinear projection -/

section Multilinear

variable {σ K : Type*} [CommSemiring K]

/-- A multivariate polynomial is multilinear if every variable has degree at most `1` in every
monomial in its support. -/
def IsMultilinear (P : MvPolynomial σ K) : Prop :=
  ∀ m ∈ P.support, ∀ v, m v ≤ 1

/-- Semantic characterization of `IsMultilinear`. -/
theorem isMultilinear_iff {P : MvPolynomial σ K} :
    IsMultilinear P ↔ ∀ m ∈ P.support, ∀ v, m v ≤ 1 := Iff.rfl

theorem IsMultilinear.le_one {P : MvPolynomial σ K} (hP : IsMultilinear P)
    {m : σ →₀ ℕ} (hm : m ∈ P.support) (v : σ) : m v ≤ 1 := hP m hm v

/-- Equivalently, a polynomial is multilinear iff its degree in every variable is at most `1`. -/
theorem isMultilinear_iff_degreeOf_le_one (P : MvPolynomial σ K) :
    IsMultilinear P ↔ ∀ v, P.degreeOf v ≤ 1 := by
  classical
  constructor
  · intro h v
    rw [MvPolynomial.degreeOf_le_iff]
    exact fun m hm => h m hm v
  · intro h m hm v
    exact (MvPolynomial.monomial_le_degreeOf v hm).trans (h v)

/-- The zero polynomial is multilinear. -/
theorem isMultilinear_zero : IsMultilinear (0 : MvPolynomial σ K) := by
  intro m hm
  simp at hm

/-- A constant polynomial is multilinear. -/
theorem isMultilinear_C (c : K) : IsMultilinear (C c : MvPolynomial σ K) := by
  intro m hm v
  rw [C_apply] at hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp [hm0]

/-- A single variable is multilinear. -/
theorem isMultilinear_X (v : σ) : IsMultilinear (X v : MvPolynomial σ K) := by
  classical
  intro m hm w
  have hm' : m = Finsupp.single v 1 :=
    Finset.mem_singleton.mp (support_monomial_subset (show m ∈ (monomial (Finsupp.single v 1)
      (1 : K)).support from hm))
  subst hm'
  by_cases h : v = w <;> simp [h]

/-- Sum of multilinear polynomials is multilinear. -/
theorem IsMultilinear.add {P Q : MvPolynomial σ K} (hP : IsMultilinear P) (hQ : IsMultilinear Q) :
    IsMultilinear (P + Q) := by
  classical
  intro m hm v
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h v
  · exact hQ m h v

/-- Finite sum of multilinear polynomials is multilinear. -/
theorem isMultilinear_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ K}
    (hf : ∀ i ∈ s, IsMultilinear (f i)) : IsMultilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Scalar multiple of a multilinear polynomial is multilinear. -/
theorem IsMultilinear.smul {P : MvPolynomial σ K} (c : K) (hP : IsMultilinear P) :
    IsMultilinear (c • P) := by
  intro m hm v
  have hm' : m ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 => by
    have := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_smul, h0, smul_zero] at this
    exact this rfl
  exact hP m hm' v

/-- A monomial `monomial μ c` is multilinear iff every entry of `μ` is at most `1`. -/
theorem isMultilinear_monomial {μ : σ →₀ ℕ} {c : K} (hμ : ∀ v, μ v ≤ 1) :
    IsMultilinear (monomial μ c) := by
  intro m hm v
  have hm' : m = μ := Finset.mem_singleton.mp (support_monomial_subset hm)
  exact hm' ▸ hμ v

/-- Characteristic exponent vector of a `Finset σ`: `∑ v ∈ S, Finsupp.single v 1`. -/
noncomputable def finsetExp (S : Finset σ) : σ →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

theorem finsetExp_apply [DecidableEq σ] (S : Finset σ) (v : σ) :
    finsetExp S v = if v ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [finsetExp]
  | insert a s ha ih =>
    rw [finsetExp, Finset.sum_insert ha, Finsupp.add_apply, ← finsetExp, ih, Finsupp.single_apply]
    by_cases hva : a = v
    · subst hva
      simp [ha]
    · have hvne : v ≠ a := fun h => hva h.symm
      simp [hva, hvne]

theorem finsetExp_le_one (S : Finset σ) (v : σ) : finsetExp S v ≤ 1 := by
  classical
  rw [finsetExp_apply]
  split_ifs <;> omega

theorem finsetExp_sum (S : Finset σ) : (finsetExp S).sum (fun _ e => e) = S.card := by
  classical
  have hsub : (finsetExp S).support ⊆ S := by
    intro v hv
    rw [Finsupp.mem_support_iff, finsetExp_apply] at hv
    by_contra h
    simp [h] at hv
  rw [Finsupp.sum, Finset.sum_subset hsub]
  · calc ∑ v ∈ S, finsetExp S v = ∑ _v ∈ S, 1 :=
          Finset.sum_congr rfl fun v hv => by simp [finsetExp_apply, hv]
      _ = S.card := by simp
  · intro v _ hv
    exact Finsupp.notMem_support_iff.mp hv

theorem prod_X_eq_monomial_finsetExp (S : Finset σ) :
    (∏ v ∈ S, (X v : MvPolynomial σ K)) = monomial (finsetExp S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, finsetExp, Finset.sum_empty, monomial_zero']
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hexp : Finsupp.single a 1 + finsetExp s = finsetExp (insert a s) := by
      rw [finsetExp, finsetExp, Finset.sum_insert ha]
    rw [hexp]

/-- Product of variables over a finite set `S` is multilinear. -/
theorem isMultilinear_prod_X (S : Finset σ) :
    IsMultilinear (∏ v ∈ S, (X v : MvPolynomial σ K)) := by
  rw [prod_X_eq_monomial_finsetExp]
  exact isMultilinear_monomial (finsetExp_le_one S)

theorem finsetExp_injective : Function.Injective (finsetExp (σ := σ)) := by
  classical
  intro S T h
  ext v
  have hv := DFunLike.congr_fun h v
  rw [finsetExp_apply, finsetExp_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT] at hv ⊢

theorem eq_finsetExp_of_le_one {μ : σ →₀ ℕ} (hμ : ∀ v, μ v ≤ 1) :
    μ = finsetExp μ.support := by
  classical
  ext v
  rw [finsetExp_apply]
  have hv := hμ v
  by_cases hmem : v ∈ μ.support
  · simp only [hmem, ↓reduceIte]
    have hpos : μ v ≠ 0 := Finsupp.mem_support_iff.mp hmem
    omega
  · simp only [hmem, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hmem

private noncomputable def multProjFun (P : MvPolynomial σ K) : MvPolynomial σ K := by
  classical
  exact ∑ μ ∈ P.support, if ∀ v, μ v ≤ 1 then monomial μ (P.coeff μ) else 0

private theorem coeff_multProjFun_of_le_one (P : MvPolynomial σ K) {m : σ →₀ ℕ}
    (hm : ∀ v, m v ≤ 1) : (multProjFun P).coeff m = P.coeff m := by
  classical
  change (∑ μ ∈ P.support, if ∀ v, μ v ≤ 1 then monomial μ (P.coeff μ) else 0).coeff m = P.coeff m
  rw [MvPolynomial.coeff_sum]
  by_cases hms : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp [hm, MvPolynomial.coeff_monomial]
    · intro b _ hbm
      by_cases hb : ∀ v, b v ≤ 1
      · simp [hb, MvPolynomial.coeff_monomial, hbm]
      · simp [hb]
    · intro h; exact absurd hms h
  · rw [MvPolynomial.notMem_support_iff.mp hms]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun h => hms (h ▸ hb)
    by_cases hbl : ∀ v, b v ≤ 1
    · simp [hbl, MvPolynomial.coeff_monomial, hbm]
    · simp [hbl]

private theorem coeff_multProjFun_of_not_le_one (P : MvPolynomial σ K) {m : σ →₀ ℕ}
    (hm : ¬ ∀ v, m v ≤ 1) : (multProjFun P).coeff m = 0 := by
  classical
  change (∑ μ ∈ P.support, if ∀ v, μ v ≤ 1 then monomial μ (P.coeff μ) else 0).coeff m = 0
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hbl : ∀ v, b v ≤ 1
  · have hbm : b ≠ m := fun h => hm (h ▸ hbl)
    simp [hbl, MvPolynomial.coeff_monomial, hbm]
  · simp [hbl]

/-- The multilinear projection operator `mult(f)` (Appendix A), which keeps only multilinear
monomials of a polynomial and drops all non-multilinear ones. -/
noncomputable def multProj : MvPolynomial σ K →ₗ[K] MvPolynomial σ K where
  toFun := multProjFun
  map_add' P Q := by
    ext m
    change (multProjFun (P + Q)).coeff m = (multProjFun P + multProjFun Q).coeff m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases hm : ∀ v, m v ≤ 1
    · rw [coeff_multProjFun_of_le_one _ hm, coeff_multProjFun_of_le_one _ hm,
        coeff_multProjFun_of_le_one _ hm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    · rw [coeff_multProjFun_of_not_le_one _ hm, coeff_multProjFun_of_not_le_one _ hm,
        coeff_multProjFun_of_not_le_one _ hm, add_zero]
  map_smul' c P := by
    ext m
    change (multProjFun (c • P)).coeff m = (c • multProjFun P).coeff m
    rw [MvPolynomial.coeff_smul]
    by_cases hm : ∀ v, m v ≤ 1
    · rw [coeff_multProjFun_of_le_one _ hm, coeff_multProjFun_of_le_one _ hm,
        MvPolynomial.coeff_smul]
    · rw [coeff_multProjFun_of_not_le_one _ hm, coeff_multProjFun_of_not_le_one _ hm, smul_zero]

/-- Coefficient of a multilinear monomial under `multProj`. -/
theorem coeff_multProj_of_le_one (P : MvPolynomial σ K) {m : σ →₀ ℕ} (hm : ∀ v, m v ≤ 1) :
    (multProj P).coeff m = P.coeff m :=
  coeff_multProjFun_of_le_one P hm

/-- Coefficient of a non-multilinear monomial under `multProj` is `0`. -/
theorem coeff_multProj_of_not_le_one (P : MvPolynomial σ K) {m : σ →₀ ℕ}
    (hm : ¬ ∀ v, m v ≤ 1) :
    (multProj P).coeff m = 0 :=
  coeff_multProjFun_of_not_le_one P hm

/-- `multProj P` is always multilinear. -/
theorem isMultilinear_multProj (P : MvPolynomial σ K) : IsMultilinear (multProj P) := by
  intro m hm v
  by_contra h
  have hnot : ¬ ∀ w, m w ≤ 1 := fun hall => h (hall v)
  exact MvPolynomial.mem_support_iff.mp hm (coeff_multProj_of_not_le_one P hnot)

/-- `multProj` fixes every multilinear polynomial. -/
theorem multProj_eq_self {P : MvPolynomial σ K} (hP : IsMultilinear P) : multProj P = P := by
  ext m
  by_cases hm : ∀ v, m v ≤ 1
  · exact coeff_multProj_of_le_one P hm
  · rw [coeff_multProj_of_not_le_one P hm]
    symm
    by_contra hne
    exact hm (hP m (MvPolynomial.mem_support_iff.mpr hne))

/-- `multProj` does not increase total degree. -/
theorem totalDegree_multProj_le (P : MvPolynomial σ K) :
    (multProj P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_mono fun m hm => ?_
  have hne := MvPolynomial.mem_support_iff.mp hm
  have hm_mult : ∀ v, m v ≤ 1 := isMultilinear_multProj P m hm
  rw [coeff_multProj_of_le_one P hm_mult] at hne
  exact MvPolynomial.mem_support_iff.mpr hne

end Multilinear

/-! ### Nisan--Wigderson polynomial family (Definition 2.1) -/

section UnivariateCoeffs

variable {E : Type*} [Field E]

/-- Univariate polynomial in `E[t]` with coefficient vector `c : Fin e → E` (degree `< e`). -/
noncomputable def coeffToPoly {e : ℕ} (c : Fin e → E) : Polynomial E :=
  ∑ j : Fin e, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

theorem coeff_coeffToPoly {e : ℕ} (c : Fin e → E) (j : ℕ) :
    (coeffToPoly c).coeff j = if h : j < e then c ⟨j, h⟩ else 0 := by
  classical
  rw [coeffToPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : j ≠ (b : ℕ) := fun h => hj (h ▸ b.2)
    simp [hne]

theorem eval_coeffToPoly {e : ℕ} (c : Fin e → E) (a : E) :
    (coeffToPoly c).eval a = ∑ j : Fin e, c j * a ^ (j : ℕ) := by
  have hsum : ∀ (s : Finset (Fin e)) (f : Fin e → Polynomial E),
      (∑ j ∈ s, f j).eval a = ∑ j ∈ s, (f j).eval a := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [coeffToPoly, hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem coeffToPoly_injective {e : ℕ} : Function.Injective (coeffToPoly (E := E) (e := e)) := by
  intro c₁ c₂ h
  funext j
  have hc := congrArg (fun p => p.coeff (j : ℕ)) h
  simpa [coeff_coeffToPoly, j.2] using hc

theorem natDegree_coeffToPoly_lt {e : ℕ} (c : Fin e → E) (hc : coeffToPoly c ≠ 0) :
    (coeffToPoly c).natDegree < e := by
  by_contra h
  push Not at h
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hc
  rw [Polynomial.leadingCoeff, coeff_coeffToPoly, dite_eq_right (by omega)] at hlead
  exact hlead rfl

theorem coeffToPoly_sub {e : ℕ} (c₁ c₂ : Fin e → E) :
    coeffToPoly c₁ - coeffToPoly c₂ = coeffToPoly (fun j => c₁ j - c₂ j) := by
  ext j
  rw [Polynomial.coeff_sub, coeff_coeffToPoly, coeff_coeffToPoly, coeff_coeffToPoly]
  split_ifs <;> simp

/-- Number of evaluation points in `S` where two distinct degree-`< e` polynomials agree is
strictly less than `e`. -/
theorem card_agree_lt_of_ne [DecidableEq E] {e : ℕ} {c₁ c₂ : Fin e → E} (hne : c₁ ≠ c₂)
    (S : Finset E) :
    (S.filter fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a).card < e := by
  have hdiff : coeffToPoly (fun j => c₁ j - c₂ j) ≠ 0 := by
    rw [← coeffToPoly_sub]
    exact sub_ne_zero.mpr fun h => hne (coeffToPoly_injective h)
  have hsub : (S.filter fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a).val ⊆
      (coeffToPoly (fun j => c₁ j - c₂ j)).roots := by
    intro a ha
    rw [Finset.mem_val, Finset.mem_filter] at ha
    rw [Polynomial.mem_roots hdiff, Polynomial.IsRoot, ← coeffToPoly_sub, Polynomial.eval_sub,
      ha.2, sub_self]
  have hnodup : (S.filter fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a).val.Nodup :=
    Finset.nodup _
  have hle : (S.filter fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a).card ≤
      (coeffToPoly (fun j => c₁ j - c₂ j)).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
  exact hle.trans_lt ((Polynomial.card_roots' _).trans_lt (natDegree_coeffToPoly_lt _ hdiff))

/-- The graph-monomial of a univariate polynomial `coeffToPoly c` on points `ι : Fin d ↪ E`. -/
noncomputable def nwMonomial (K : Type*) [CommSemiring K] {d e : ℕ} (ι : Fin d ↪ E)
    (c : Fin e → E) : MvPolynomial (Fin d × E) K :=
  ∏ i : Fin d, X (i, (coeffToPoly c).eval (ι i))

/-- Exponent vector of `nwMonomial`. -/
noncomputable def nwExp {d e : ℕ} (ι : Fin d ↪ E) (c : Fin e → E) : (Fin d × E) →₀ ℕ := by
  classical
  exact finsetExp (Finset.univ.image fun i : Fin d => (i, (coeffToPoly c).eval (ι i)))

theorem nwMonomial_eq_monomial_nwExp (K : Type*) [CommSemiring K] {d e : ℕ} (ι : Fin d ↪ E)
    (c : Fin e → E) :
    nwMonomial K ι c = monomial (nwExp ι c) 1 := by
  classical
  rw [nwMonomial, nwExp, ← prod_X_eq_monomial_finsetExp]
  symm
  rw [Finset.prod_image]
  intro i _ j _ h
  exact (Prod.mk.inj h).1

theorem nwExp_apply [DecidableEq E] {d e : ℕ} (ι : Fin d ↪ E) (c : Fin e → E) (v : Fin d × E) :
    nwExp ι c v = if (coeffToPoly c).eval (ι v.1) = v.2 then 1 else 0 := by
  have heq : nwExp ι c = finsetExp (Finset.univ.image fun i : Fin d =>
      (i, (coeffToPoly c).eval (ι i))) := by
    unfold nwExp
    congr 1
    ext x
    simp
  rw [heq, finsetExp_apply]
  have hiff : v ∈ (Finset.univ.image fun i : Fin d => (i, (coeffToPoly c).eval (ι i))) ↔
      (coeffToPoly c).eval (ι v.1) = v.2 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, hi⟩
      rcases v with ⟨i', u⟩
      have h1 := (Prod.mk.inj hi).1
      have h2 := (Prod.mk.inj hi).2
      subst h1
      exact h2
    · intro h
      exact ⟨v.1, Finset.mem_univ _, Prod.ext rfl h⟩
  by_cases hp : (coeffToPoly c).eval (ι v.1) = v.2
  · simp [hiff, hp]
  · simp [hiff, hp]

theorem nwExp_injective {d e : ℕ} (ι : Fin d ↪ E) (hed : e ≤ d) :
    Function.Injective (nwExp (E := E) (d := d) (e := e) ι) := by
  classical
  intro c₁ c₂ h
  by_contra hne
  have hagree : ∀ i : Fin d, (coeffToPoly c₁).eval (ι i) = (coeffToPoly c₂).eval (ι i) := by
    intro i
    have hv := DFunLike.congr_fun h (i, (coeffToPoly c₁).eval (ι i))
    rw [nwExp_apply, nwExp_apply] at hv
    simp only [↓reduceIte] at hv
    by_contra hneq
    have hneq' : (coeffToPoly c₂).eval (ι i) ≠ (coeffToPoly c₁).eval (ι i) := Ne.symm hneq
    simp [hneq'] at hv
  have hcard := card_agree_lt_of_ne hne (Finset.univ.image ι)
  have hfilt : (Finset.univ.image ι).filter
      (fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a) = Finset.univ.image ι := by
    rw [Finset.filter_eq_self]
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hagree i
  rw [hfilt, Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
    Fintype.card_fin] at hcard
  omega

end UnivariateCoeffs

section NisanWigderson

variable (K : Type*) [CommSemiring K] {E : Type*} [Field E] [Fintype E]

/-- **Definition 2.1** (`main.tex:165-175`): the Nisan--Wigderson polynomial $\mathrm{NW}_{d,m,e}$
over `K` indexed by `ι : Fin d ↪ E` (`m = Fintype.card E`). -/
noncomputable def nwPoly {d : ℕ} (ι : Fin d ↪ E) (e : ℕ) : MvPolynomial (Fin d × E) K :=
  ∑ c : Fin e → E, nwMonomial K ι c

/-- $\mathrm{NW}_{d,m,e}$ is homogeneous of degree `d`. -/
theorem isHomogeneous_nwPoly {d : ℕ} (ι : Fin d ↪ E) (e : ℕ) :
    (nwPoly K ι e).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun c _ => ?_
  simpa [nwMonomial] using
    IsHomogeneous.prod Finset.univ (fun i : Fin d => (X (i, (coeffToPoly c).eval (ι i)) :
      MvPolynomial (Fin d × E) K)) (fun _ => 1) (fun _ _ => isHomogeneous_X K _)

/-- $\mathrm{NW}_{d,m,e}$ is multilinear. -/
theorem isMultilinear_nwPoly {d : ℕ} (ι : Fin d ↪ E) (e : ℕ) :
    IsMultilinear (nwPoly K ι e) := by
  refine isMultilinear_sum _ fun c _ => ?_
  rw [nwMonomial_eq_monomial_nwExp]
  exact isMultilinear_monomial fun v => finsetExp_le_one _ v

/-- When `e ≤ d`, the coefficient of `nwExp ι c` in `nwPoly K ι e` is `1`. -/
theorem coeff_nwPoly_of_eq {d e : ℕ} (ι : Fin d ↪ E) (hed : e ≤ d) (c : Fin e → E) :
    (nwPoly K ι e).coeff (nwExp ι c) = 1 := by
  classical
  simp only [nwPoly, coeff_sum, nwMonomial_eq_monomial_nwExp, coeff_monomial]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    exact ite_eq_right (fun heq => hne (nwExp_injective ι hed heq))
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- When `e ≤ d`, every exponent outside the range of `nwExp ι` has coefficient `0` in `nwPoly`. -/
theorem coeff_nwPoly_of_not_exists {d e : ℕ} (ι : Fin d ↪ E) {μ : (Fin d × E) →₀ ℕ}
    (h : ¬ ∃ c : Fin e → E, nwExp ι c = μ) :
    (nwPoly K ι e).coeff μ = 0 := by
  classical
  simp only [nwPoly, coeff_sum, nwMonomial_eq_monomial_nwExp, coeff_monomial]
  refine Finset.sum_eq_zero fun c _ => ?_
  exact ite_eq_right (fun heq => h ⟨c, heq⟩)

/-- When `e ≤ d` and `K` is nontrivial, `nwPoly K ι e` has exactly `m ^ e` monomials. -/
theorem card_support_nwPoly [Nontrivial K] {d e : ℕ} (ι : Fin d ↪ E) (hed : e ≤ d) :
    (nwPoly K ι e).support.card = (Fintype.card E) ^ e := by
  classical
  have hsupp : (nwPoly K ι e).support = Finset.univ.image (nwExp ι (e := e)) := by
    ext μ
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hnot
      exact hne (coeff_nwPoly_of_not_exists K ι hnot)
    · rintro ⟨c, rfl⟩
      rw [coeff_nwPoly_of_eq K ι hed c]
      exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective _ (nwExp_injective ι hed), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Setting variables in rows `i ≥ d'` to `1` projects `nwPoly K ι e` to `nwPoly K ι' e`. -/
theorem aeval_nwPoly_restrict {d d' e : ℕ} (ι : Fin d ↪ E) (hdd' : d' ≤ d) :
    MvPolynomial.aeval (fun v : Fin d × E =>
      if h : (v.1 : ℕ) < d' then (X (⟨v.1, h⟩, v.2) : MvPolynomial (Fin d' × E) K) else 1)
      (nwPoly K ι e) = nwPoly K ((Fin.castLEEmb hdd').trans ι) e := by
  classical
  simp only [nwPoly, map_sum, nwMonomial, map_prod, aeval_X]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsplit : (Finset.univ : Finset (Fin d)) =
      Finset.univ.filter (fun i : Fin d => (i : ℕ) < d') ∪
      Finset.univ.filter (fun i : Fin d => ¬ (i : ℕ) < d') :=
    (Finset.filter_union_filter_not_eq _ _).symm
  rw [hsplit, Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
  have hright : (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ (i : ℕ) < d'),
      if h : (i : ℕ) < d' then (X (⟨i, h⟩, (coeffToPoly c).eval (ι i)) :
        MvPolynomial (Fin d' × E) K) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact dite_eq_right hi.2
  rw [hright, mul_one]
  refine Finset.prod_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter fun j : Fin d =>
      (j : ℕ) < d') => (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin d')) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h
    exact Fin.ext (show (a₁ : ℕ) = (a₂ : ℕ) from congrArg (Fin.val (n := d')) h)
  · intro j _
    exact ⟨Fin.castLE hdd' j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro i hi
    have hlt : (i : ℕ) < d' := (Finset.mem_filter.mp hi).2
    simp [hlt, Function.Embedding.trans_apply, Fin.castLEEmb_apply]

end NisanWigderson

/-! ### Shifted partial derivatives and complexity measures -/

section ComplexityMeasure

variable {σ K : Type*}

/-- Linear map evaluating a polynomial on every point of a finite set `S ⊆ σ → K`. -/
@[expose] noncomputable def evalOnSet [CommSemiring K] (S : Finset (σ → K)) :
    MvPolynomial σ K →ₗ[K] (S → K) where
  toFun P a := MvPolynomial.eval a.1 P
  map_add' P Q := funext fun a => by simp
  map_smul' c P := funext fun a => by simp

@[simp] theorem evalOnSet_apply [CommSemiring K] (S : Finset (σ → K)) (P : MvPolynomial σ K)
    (a : S) : evalOnSet S P a = MvPolynomial.eval a.1 P := rfl

/-- The `K`-linear span of all `l`-shifted `k`-th order partial derivatives
$x^{=l} \partial^{=k}(P)$. -/
noncomputable def shiftedPartialsSpace [CommSemiring K] (k l : ℕ) (P : MvPolynomial σ K) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K {Q | ∃ (μ : σ →₀ ℕ) (α : Fin k → σ),
    μ.sum (fun _ e => e) = l ∧ Q = monomial μ 1 * iteratedPDeriv α P}

theorem shiftedPartialsSpace_eq_span [CommSemiring K] (k l : ℕ) (P : MvPolynomial σ K) :
    shiftedPartialsSpace k l P = Submodule.span K {Q | ∃ (μ : σ →₀ ℕ) (α : Fin k → σ),
      μ.sum (fun _ e => e) = l ∧ Q = monomial μ 1 * iteratedPDeriv α P} := by
  rfl

/-- The shifted-partials space is subadditive in `P`. -/
theorem shiftedPartialsSpace_add_le [CommSemiring K] (k l : ℕ) (P Q : MvPolynomial σ K) :
    shiftedPartialsSpace k l (P + Q) ≤
      shiftedPartialsSpace k l P ⊔ shiftedPartialsSpace k l Q := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨μ, α, hμ, rfl⟩
  rw [map_add, mul_add]
  exact Submodule.add_mem_sup
    (Submodule.subset_span ⟨μ, α, hμ, rfl⟩)
    (Submodule.subset_span ⟨μ, α, hμ, rfl⟩)

/-- Scaling a polynomial does not enlarge its shifted-partials space. -/
theorem shiftedPartialsSpace_smul_le [CommSemiring K] (k l : ℕ) (c : K) (P : MvPolynomial σ K) :
    shiftedPartialsSpace k l (c • P) ≤ shiftedPartialsSpace k l P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨μ, α, hμ, rfl⟩
  rw [map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨μ, α, hμ, rfl⟩)

theorem shiftedPartialsSpace_zero [CommSemiring K] (k l : ℕ) :
    shiftedPartialsSpace k l (0 : MvPolynomial σ K) = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨μ, α, _, rfl⟩
  simp

/-- **Definition 3.1** (`main.tex:213-218`, the complexity measure $\Gamma_{k,\ell,S}(P)$):
the dimension over `K` of $\mathrm{Eval}_S(x^{=\ell}\partial^{=k}(P))$. -/
noncomputable def evalShiftedPartialMeasure [Field K] (k l : ℕ) (S : Finset (σ → K))
    (P : MvPolynomial σ K) : ℕ :=
  Module.finrank K (Submodule.map (evalOnSet S) (shiftedPartialsSpace k l P))

theorem evalShiftedPartialMeasure_eq [Field K] (k l : ℕ) (S : Finset (σ → K))
    (P : MvPolynomial σ K) :
    evalShiftedPartialMeasure k l S P =
      Module.finrank K (Submodule.map (evalOnSet S) (shiftedPartialsSpace k l P)) := by
  rfl

theorem evalShiftedPartialMeasure_zero [Field K] (k l : ℕ) (S : Finset (σ → K)) :
    evalShiftedPartialMeasure k l S (0 : MvPolynomial σ K) = 0 := by
  simp [evalShiftedPartialMeasure, shiftedPartialsSpace_zero]

/-- Subadditivity of $\Gamma_{k,\ell,S}$. -/
theorem evalShiftedPartialMeasure_add_le [Field K] (k l : ℕ) (S : Finset (σ → K))
    (P Q : MvPolynomial σ K) :
    evalShiftedPartialMeasure k l S (P + Q) ≤
      evalShiftedPartialMeasure k l S P + evalShiftedPartialMeasure k l S Q := by
  unfold evalShiftedPartialMeasure
  set U := Submodule.map (evalOnSet S) (shiftedPartialsSpace k l P)
  set V := Submodule.map (evalOnSet S) (shiftedPartialsSpace k l Q)
  have h1 : Module.finrank K (Submodule.map (evalOnSet S) (shiftedPartialsSpace k l (P + Q))) ≤
      Module.finrank K ↥(U ⊔ V) := by
    have hle : Submodule.map (evalOnSet S) (shiftedPartialsSpace k l (P + Q)) ≤ U ⊔ V := by
      rw [← Submodule.map_sup]
      exact Submodule.map_mono (shiftedPartialsSpace_add_le k l P Q)
    exact Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

/-- Scaling a polynomial does not increase $\Gamma_{k,\ell,S}$. -/
theorem evalShiftedPartialMeasure_smul_le [Field K] (k l : ℕ) (S : Finset (σ → K))
    (c : K) (P : MvPolynomial σ K) :
    evalShiftedPartialMeasure k l S (c • P) ≤ evalShiftedPartialMeasure k l S P :=
  Submodule.finrank_mono (Submodule.map_mono (shiftedPartialsSpace_smul_le k l c P))

/-- Finite subadditivity of $\Gamma_{k,\ell,S}$. -/
theorem evalShiftedPartialMeasure_sum_le [Field K] {ι : Type*} (I : Finset ι) (k l : ℕ)
    (S : Finset (σ → K)) (f : ι → MvPolynomial σ K) :
    evalShiftedPartialMeasure k l S (∑ i ∈ I, f i) ≤
      ∑ i ∈ I, evalShiftedPartialMeasure k l S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [evalShiftedPartialMeasure_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (evalShiftedPartialMeasure_add_le k l S _ _).trans (Nat.add_le_add_left ih _)

/-- **Projected shifted partial derivatives measure $\Gamma^{\mathrm{PSD}}_{k,\ell}(P)$**
(Appendix A): the dimension over `K` of $\mathrm{mult}(x^{=\ell}\partial^{=k}(P))$. -/
noncomputable def projectedShiftedPartialsMeasure [Field K] (k l : ℕ) (P : MvPolynomial σ K) : ℕ :=
  Module.finrank K (Submodule.map (multProj (σ := σ) (K := K)) (shiftedPartialsSpace k l P))

theorem projectedShiftedPartialsMeasure_eq [Field K] (k l : ℕ) (P : MvPolynomial σ K) :
    projectedShiftedPartialsMeasure k l P =
      Module.finrank K (Submodule.map (multProj (σ := σ) (K := K))
        (shiftedPartialsSpace k l P)) := by
  rfl

/-- The range of `multProj` over finitely many variables is finite-dimensional. -/
theorem finiteDimensional_range_multProj [Field K] [Finite σ] :
    FiniteDimensional K (LinearMap.range (multProj (σ := σ) (K := K))) := by
  classical
  have := Fintype.ofFinite σ
  have hle : LinearMap.range (multProj (σ := σ) (K := K)) ≤
      Submodule.span K ((fun S : Finset σ => (monomial (finsetExp S) (1 : K))) '' Set.univ) := by
    rintro _ ⟨P, rfl⟩
    have hEq : multProj P = ∑ m ∈ (multProj P).support, (multProj P).coeff m • monomial m 1 := by
      conv_lhs => rw [as_sum (multProj P)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hEq]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have hm1 : ∀ v, m v ≤ 1 := isMultilinear_multProj P m hm
    rw [eq_finsetExp_of_le_one hm1]
    exact Submodule.subset_span ⟨m.support, Set.mem_univ _, rfl⟩
  have : FiniteDimensional K
      (Submodule.span K ((fun S : Finset σ => (monomial (finsetExp S) (1 : K))) '' Set.univ)) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  exact Submodule.finiteDimensional_of_le hle

end ComplexityMeasure

/-! ### Vanishing multiplicity at a point (Section 4) -/

section Multiplicity

variable {σ K : Type*} [CommSemiring K]

/-- A point `a : σ → K` vanishes with multiplicity at least `t` on `P` if `a` is a root of all
partial derivatives of `P` of order strictly less than `t`. -/
def VanishesWithMult (P : MvPolynomial σ K) (a : σ → K) (t : ℕ) : Prop :=
  ∀ j < t, ∀ α : Fin j → σ, MvPolynomial.eval a (iteratedPDeriv α P) = 0

theorem vanishesWithMult_iff {P : MvPolynomial σ K} {a : σ → K} {t : ℕ} :
    VanishesWithMult P a t ↔
      ∀ j < t, ∀ α : Fin j → σ, MvPolynomial.eval a (iteratedPDeriv α P) = 0 := Iff.rfl

/-- **Definition 4.4** (`main.tex:266-269`, multiplicity at a point): the vanishing multiplicity
$\mathrm{mult}(P, a) \in \mathbb{N}_\infty$ of `P` at `a`. -/
noncomputable def pointMult (P : MvPolynomial σ K) (a : σ → K) : ℕ∞ :=
  ⨆ (t : ℕ) (_ : VanishesWithMult P a t), (t : ℕ∞)

theorem vanishesWithMult_zero_order (P : MvPolynomial σ K) (a : σ → K) :
    VanishesWithMult P a 0 := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem vanishesWithMult_mono {P : MvPolynomial σ K} {a : σ → K} {s t : ℕ}
    (hst : s ≤ t) (ht : VanishesWithMult P a t) : VanishesWithMult P a s :=
  fun j hj α => ht j (hj.trans_le hst) α

theorem vanishesWithMult_zero_poly (a : σ → K) (t : ℕ) :
    VanishesWithMult (0 : MvPolynomial σ K) a t := by
  intro j _ α
  simp

theorem vanishesWithMult_iff_le_pointMult (P : MvPolynomial σ K) (a : σ → K) (t : ℕ) :
    VanishesWithMult P a t ↔ (t : ℕ∞) ≤ pointMult P a := by
  constructor
  · intro ht
    exact le_iSup₂_of_le t ht le_rfl
  · intro hle j hj α
    by_contra hne
    have hupper : pointMult P a ≤ (j : ℕ∞) := by
      refine iSup₂_le fun s hs => ?_
      exact_mod_cast (show s ≤ j by
        by_contra hlt
        exact hne (hs j (Nat.lt_of_not_ge hlt) α))
    have htj : (t : ℕ∞) ≤ (j : ℕ∞) := hle.trans hupper
    have : t ≤ j := by exact_mod_cast htj
    omega

theorem pointMult_zero (a : σ → K) : pointMult (0 : MvPolynomial σ K) a = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun x hx => ?_
  cases x with
  | top => exact absurd hx (lt_irrefl _)
  | coe n =>
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le
      ((vanishesWithMult_iff_le_pointMult 0 a (n + 1)).mp (vanishesWithMult_zero_poly a (n + 1)))

theorem vanishesWithMult_add {P Q : MvPolynomial σ K} {a : σ → K} {t : ℕ}
    (hP : VanishesWithMult P a t) (hQ : VanishesWithMult Q a t) :
    VanishesWithMult (P + Q) a t := by
  intro j hj α
  rw [map_add, map_add, hP j hj α, hQ j hj α, add_zero]

/-- Partial derivatives commute with iterated partial derivatives. -/
theorem pderiv_iteratedPDeriv_comm {m : ℕ} (β : Fin m → σ) (v : σ) (F : MvPolynomial σ K) :
    pderiv v (iteratedPDeriv β F) = iteratedPDeriv β (pderiv v F) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [iteratedPDeriv_succ_apply, iteratedPDeriv_succ_apply, ← ihm (Fin.tail β)]
    exact (MvPolynomial.pderiv_comm (i := β 0) (j := v) _).symm

/-- If `P` vanishes with multiplicity `t` at `a`, so does `P * Q`. -/
theorem vanishesWithMult_mul {P Q : MvPolynomial σ K} {a : σ → K} {t : ℕ}
    (hP : VanishesWithMult P a t) : VanishesWithMult (P * Q) a t := by
  have hmain : ∀ (j : ℕ) (P Q : MvPolynomial σ K), VanishesWithMult P a (j + 1) →
      ∀ α : Fin j → σ, MvPolynomial.eval a (iteratedPDeriv α (P * Q)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro P Q hP0 α
      simp only [iteratedPDeriv_zero, one_apply_eq_self, map_mul]
      have h0 := hP0 0 (Nat.zero_lt_succ 0) Fin.elim0
      simp only [iteratedPDeriv_zero, one_apply_eq_self] at h0
      rw [h0, zero_mul]
    | succ j ih =>
      intro P Q hPj α
      rw [iteratedPDeriv_succ_apply, pderiv_iteratedPDeriv_comm, Derivation.leibniz,
        map_add, map_add, smul_eq_mul, smul_eq_mul]
      have hP1 : VanishesWithMult (pderiv (α 0) P) a (j + 1) := by
        intro r hr γ
        have := hPj (r + 1) (by omega) (Fin.cons (α 0) γ)
        rw [iteratedPDeriv_succ_apply, Fin.cons_zero, Fin.tail_cons,
          pderiv_iteratedPDeriv_comm] at this
        exact this
      have hP2 : VanishesWithMult P a (j + 1) := vanishesWithMult_mono (by omega) hPj
      rw [ih P (pderiv (α 0) Q) hP2 (Fin.tail α), mul_comm Q (pderiv (α 0) P),
        ih (pderiv (α 0) P) Q hP1 (Fin.tail α), add_zero]
  intro j hj α
  exact hmain j P Q (vanishesWithMult_mono (Nat.succ_le_of_lt hj) hP) α

private theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial σ K) (v : σ) :
    pderiv v (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ k ∈ s.erase i, f k) * pderiv v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- A product of polynomials vanishes with multiplicity at least the number of factors that vanish
at `a`. -/
theorem vanishesWithMult_prod_of_card_vanish [DecidableEq K] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) (a : σ → K) :
    VanishesWithMult (∏ i ∈ s, f i) a (s.filter fun i => MvPolynomial.eval a (f i) = 0).card := by
  classical
  have hmain : ∀ (j : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ K),
      j < (s.filter fun i => MvPolynomial.eval a (f i) = 0).card →
      ∀ α : Fin j → σ, MvPolynomial.eval a (iteratedPDeriv α (∏ i ∈ s, f i)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro s f hcard α
      simp only [iteratedPDeriv_zero, one_apply_eq_self, map_prod]
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_filter] at hi
      exact Finset.prod_eq_zero hi.1 hi.2
    | succ j ih =>
      intro s f hcard α
      rw [iteratedPDeriv_succ_apply, pderiv_iteratedPDeriv_comm, pderiv_finset_prod,
        map_sum, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hprod : (∏ k ∈ s.erase i, f k) * pderiv (α 0) (f i) =
          ∏ k ∈ s, Function.update f i (pderiv (α 0) (f i)) k := by
        rw [← Finset.mul_prod_erase s _ hi, Function.update_self, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hprod]
      refine ih s (Function.update f i (pderiv (α 0) (f i))) ?_ (Fin.tail α)
      have hsub : (s.filter fun k => MvPolynomial.eval a (f k) = 0).erase i ⊆
          s.filter fun k =>
            MvPolynomial.eval a (Function.update f i (pderiv (α 0) (f i)) k) = 0 := by
        intro k hk
        rw [Finset.mem_erase, Finset.mem_filter] at hk
        rw [Finset.mem_filter, Function.update_of_ne hk.1]
        exact hk.2
      have hcard_le := Finset.card_le_card hsub
      have herase : (s.filter fun k => MvPolynomial.eval a (f k) = 0).card - 1 ≤
          ((s.filter fun k => MvPolynomial.eval a (f k) = 0).erase i).card :=
        Finset.pred_card_le_card_erase
      omega
  intro j hj α
  exact hmain j s f hj α

theorem card_vanishing_le_pointMult [DecidableEq K] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) (a : σ → K) :
    (((s.filter fun i => MvPolynomial.eval a (f i) = 0).card : ℕ) : ℕ∞) ≤
      pointMult (∏ i ∈ s, f i) a :=
  (vanishesWithMult_iff_le_pointMult _ a _).mp (vanishesWithMult_prod_of_card_vanish s f a)

end Multiplicity

/-! ### Depth-5 ($\Sigma\Pi\Sigma\Pi\Sigma$) arithmetic circuits, terms, and rank (Section 4) -/

section DepthFive

/-- An affine linear polynomial $\sum_v \ell_v x_v + c$ over `K` in variables `σ`. -/
@[ext]
structure AffineForm (K σ : Type*) where
  /-- Homogeneous linear coefficients. -/
  lin : σ → K
  /-- Constant term. -/
  const : K

/-- The polynomial represented by an `AffineForm`. -/
@[expose] noncomputable def AffineForm.polynomial {K σ : Type*} [CommSemiring K] [Fintype σ]
    (L : AffineForm K σ) : MvPolynomial σ K :=
  ∑ v, C (L.lin v) * X v + C L.const

theorem AffineForm.polynomial_eq_sum {K σ : Type*} [CommSemiring K] [Fintype σ]
    (L : AffineForm K σ) : L.polynomial = ∑ v, C (L.lin v) * X v + C L.const := rfl

theorem AffineForm.eval_polynomial {K σ : Type*} [CommSemiring K] [Fintype σ]
    (L : AffineForm K σ) (a : σ → K) :
    MvPolynomial.eval a L.polynomial = ∑ v, L.lin v * a v + L.const := by
  rw [L.polynomial_eq_sum]
  simp

/-- Restrict an `AffineForm` along a variable/constant substitution `ρ : σ → τ ⊕ K`. -/
def AffineForm.restrict {K σ τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (L : AffineForm K σ) : AffineForm K τ where
  lin w := ∑ v : σ, match ρ v with | Sum.inl w' => if w' = w then L.lin v else 0 | Sum.inr _ => 0
  const := L.const + ∑ v : σ, match ρ v with | Sum.inl _ => 0 | Sum.inr c => L.lin v * c

theorem AffineForm.polynomial_restrict {K σ τ : Type*} [CommSemiring K] [Fintype σ] [Fintype τ]
    [DecidableEq τ] (ρ : σ → τ ⊕ K) (L : AffineForm K σ) :
    (L.restrict ρ).polynomial =
      MvPolynomial.aeval (fun v => Sum.elim (X (R := K)) C (ρ v)) L.polynomial := by
  classical
  simp only [AffineForm.polynomial, AffineForm.restrict, map_add, map_sum, map_mul, aeval_C,
    aeval_X, algebraMap_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hlin : (∑ v : σ, ∑ w : τ,
      C (match ρ v with | Sum.inl w' => if w' = w then L.lin v else 0 | Sum.inr _ => 0) * X w) +
      (∑ v : σ, C (match ρ v with | Sum.inl _ => 0 | Sum.inr c => L.lin v * c)) =
      ∑ v : σ, C (L.lin v) * Sum.elim X C (ρ v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hρ : ρ v with
    | inl w =>
      simp only [Sum.elim_inl, map_zero, add_zero]
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ w) h
    | inr c =>
      simp [Sum.elim_inr, C_mul]
  calc (∑ v : σ, ∑ w : τ,
          C (match ρ v with | Sum.inl w' => if w' = w then L.lin v else 0 | Sum.inr _ => 0) * X w) +
        (C L.const + ∑ v : σ, C (match ρ v with | Sum.inl _ => 0 | Sum.inr c => L.lin v * c))
      = ((∑ v : σ, ∑ w : τ,
            C (match ρ v with | Sum.inl w' => if w' = w then L.lin v else 0 | Sum.inr _ => 0) *
              X w) +
          ∑ v : σ, C (match ρ v with | Sum.inl _ => 0 | Sum.inr c => L.lin v * c)) + C L.const := by
        abel
    _ = (∑ v : σ, C (L.lin v) * Sum.elim X C (ρ v)) + C L.const := by rw [hlin]

/-- A bottom-level product of `deg` affine linear forms: $T = \prod_{i=1}^{\mathrm{deg}} L_i$. -/
structure AffineProdTerm (K σ : Type*) where
  /-- Number of affine linear factors multiplied in this term. -/
  deg : ℕ
  /-- The affine linear factors of this product term. -/
  factors : Fin deg → AffineForm K σ

/-- The polynomial computed by an `AffineProdTerm`. -/
@[expose] noncomputable def AffineProdTerm.polynomial {K σ : Type*} [CommSemiring K] [Fintype σ]
    (T : AffineProdTerm K σ) : MvPolynomial σ K :=
  ∏ i : Fin T.deg, (T.factors i).polynomial

theorem AffineProdTerm.polynomial_eq_prod {K σ : Type*} [CommSemiring K] [Fintype σ]
    (T : AffineProdTerm K σ) : T.polynomial = ∏ i : Fin T.deg, (T.factors i).polynomial := rfl

/-- **Definition 4.2** (`main.tex:228-238`, terms of a circuit and rank): the rank of a product
of affine linear forms is the dimension over `K` of the span of the homogeneous linear parts of its
factors. -/
@[expose] noncomputable def AffineProdTerm.rank {K σ : Type*} [Field K]
    (T : AffineProdTerm K σ) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range fun i : Fin T.deg => (T.factors i).lin))

theorem AffineProdTerm.rank_eq_finrank {K σ : Type*} [Field K] (T : AffineProdTerm K σ) :
    T.rank =
      Module.finrank K (Submodule.span K (Set.range fun i : Fin T.deg => (T.factors i).lin)) := rfl

theorem AffineProdTerm.totalDegree_polynomial_le {K σ : Type*} [CommSemiring K] [Fintype σ]
    (T : AffineProdTerm K σ) : T.polynomial.totalDegree ≤ T.deg := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin T.deg, (T.factors i).polynomial.totalDegree
      ≤ ∑ _i : Fin T.deg, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
        refine MvPolynomial.totalDegree_finsetSum_le fun v _ => ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simpa using MvPolynomial.totalDegree_X_le (R := K) v)
    _ = T.deg := by simp

/-- Restrict an `AffineProdTerm` along `ρ : σ → τ ⊕ K`. -/
def AffineProdTerm.restrict {K σ τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (T : AffineProdTerm K σ) : AffineProdTerm K τ where
  deg := T.deg
  factors i := (T.factors i).restrict ρ

theorem AffineProdTerm.polynomial_restrict {K σ τ : Type*} [CommSemiring K] [Fintype σ]
    [Fintype τ] [DecidableEq τ] (ρ : σ → τ ⊕ K) (T : AffineProdTerm K σ) :
    (T.restrict ρ).polynomial =
      MvPolynomial.aeval (fun v => Sum.elim (X (R := K)) C (ρ v)) T.polynomial := by
  simp only [AffineProdTerm.polynomial, AffineProdTerm.restrict, map_prod]
  exact Finset.prod_congr rfl fun i _ => AffineForm.polynomial_restrict ρ (T.factors i)

/-- A general (possibly non-homogeneous, DAG-shared) depth-5 ($\Sigma\Pi\Sigma\Pi\Sigma$) circuit
over `K` in variables `σ`.

It directly generalizes `Cslib.Circuits.DepthFive.Circuit` by allowing affine linear forms and
non-homogeneous gates while preserving gate sharing and size `lower + middle + upper`. -/
structure DepthFiveCircuit (K σ : Type*) where
  /-- Number of bottom product gates (terms). -/
  lower : ℕ
  /-- Number of middle sum gates. -/
  middle : ℕ
  /-- Number of upper product gates. -/
  upper : ℕ
  /-- Each bottom product gate is a product of affine linear forms. -/
  lowerTerm : Fin lower → AffineProdTerm K σ
  /-- Wire coefficients from bottom product gates into middle sum gates. -/
  middleCoeff : Fin middle → Fin lower → K
  /-- Fan-in of each upper product gate. -/
  upperArity : Fin upper → ℕ
  /-- Inputs of each upper product gate from the middle sum layer. -/
  upperInputs : (t : Fin upper) → Fin (upperArity t) → Fin middle
  /-- Output wire coefficients from upper product gates into the top sum gate. -/
  outCoeff : Fin upper → K

namespace DepthFiveCircuit

variable {K σ : Type*}

/-- Gate count of the depth-5 circuit (`lower + middle + upper`), matching
`Cslib.Circuits.DepthFive.Circuit.size`. -/
@[expose] def size (c : DepthFiveCircuit K σ) : ℕ :=
  c.lower + c.middle + c.upper

theorem size_eq_add (c : DepthFiveCircuit K σ) : c.size = c.lower + c.middle + c.upper := rfl

/-- Polynomial computed by the `i`-th bottom product gate. -/
@[expose] noncomputable def lowerPoly [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (i : Fin c.lower) : MvPolynomial σ K :=
  (c.lowerTerm i).polynomial

theorem lowerPoly_eq_polynomial [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (i : Fin c.lower) : c.lowerPoly i = (c.lowerTerm i).polynomial := rfl

/-- Polynomial computed by the `j`-th middle sum gate. -/
@[expose] noncomputable def middlePoly [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (j : Fin c.middle) : MvPolynomial σ K :=
  ∑ i : Fin c.lower, C (c.middleCoeff j i) * c.lowerPoly i

theorem middlePoly_eq_sum [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (j : Fin c.middle) :
    c.middlePoly j = ∑ i : Fin c.lower, C (c.middleCoeff j i) * c.lowerPoly i := rfl

/-- Polynomial computed by the `t`-th upper product gate. -/
@[expose] noncomputable def upperPoly [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (t : Fin c.upper) : MvPolynomial σ K :=
  ∏ a : Fin (c.upperArity t), c.middlePoly (c.upperInputs t a)

theorem upperPoly_eq_prod [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ)
    (t : Fin c.upper) :
    c.upperPoly t = ∏ a : Fin (c.upperArity t), c.middlePoly (c.upperInputs t a) := rfl

/-- Output polynomial computed by the circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ) :
    MvPolynomial σ K :=
  ∑ t : Fin c.upper, C (c.outCoeff t) * c.upperPoly t

theorem polynomial_eq_sum [CommSemiring K] [Fintype σ] (c : DepthFiveCircuit K σ) :
    c.polynomial = ∑ t : Fin c.upper, C (c.outCoeff t) * c.upperPoly t := rfl

/-- Formal degree bound `≤ D`: every middle sum gate has an assigned degree bound bounding all its
nonzero bottom terms, and every active upper product gate has sum of input degree bounds `≤ D`. -/
@[expose] def HasFormalDegreeLe [Zero K] (c : DepthFiveCircuit K σ) (D : ℕ) : Prop :=
  ∃ degs : Fin c.middle → ℕ,
    (∀ j i, c.middleCoeff j i ≠ 0 → (c.lowerTerm i).deg ≤ degs j) ∧
    (∀ t, c.outCoeff t ≠ 0 → ∑ a : Fin (c.upperArity t), degs (c.upperInputs t a) ≤ D)

/-- Upper product fan-in bound `≤ M` (for $\Sigma\Pi^{[M]}\Sigma\Pi\Sigma$ circuits). -/
@[expose] def HasUpperArityLe (c : DepthFiveCircuit K σ) (M : ℕ) : Prop :=
  ∀ t : Fin c.upper, c.upperArity t ≤ M

/-- The circuit rank $\mathrm{Rank}(C) = \max_{T \in \mathrm{Terms}(C)} \mathrm{Rank}(T)$. -/
@[expose] noncomputable def circuitRank [Field K] (c : DepthFiveCircuit K σ) : ℕ :=
  Finset.univ.sup fun i : Fin c.lower => (c.lowerTerm i).rank

/-- High-rank bottom product gates $\mathrm{Terms}_{>\tau}(C)$. -/
@[expose] noncomputable def highRankTerms [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) :
    Finset (Fin c.lower) := by
  classical
  exact Finset.univ.filter fun i : Fin c.lower => τ < (c.lowerTerm i).rank

theorem mem_highRankTerms_iff [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) (i : Fin c.lower) :
    i ∈ c.highRankTerms τ ↔ τ < (c.lowerTerm i).rank := by
  classical
  change i ∈ Finset.univ.filter (fun j : Fin c.lower => τ < (c.lowerTerm j).rank) ↔ _
  simp

/-- Prune all bottom product gates of rank strictly greater than `τ` (forming $R_i^{\le \tau}$). -/
@[expose] noncomputable def prune [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) :
    DepthFiveCircuit K σ where
  lower := c.lower
  middle := c.middle
  upper := c.upper
  lowerTerm := c.lowerTerm
  middleCoeff j i := by
    classical
    exact if (c.lowerTerm i).rank ≤ τ then c.middleCoeff j i else 0
  upperArity := c.upperArity
  upperInputs := c.upperInputs
  outCoeff := c.outCoeff

theorem prune_lower [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) :
    (c.prune τ).lower = c.lower := rfl

theorem prune_middle [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) :
    (c.prune τ).middle = c.middle := rfl

theorem prune_upper [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) :
    (c.prune τ).upper = c.upper := rfl

theorem prune_lowerPoly [Field K] [Fintype σ] (c : DepthFiveCircuit K σ) (τ : ℕ)
    (i : Fin c.lower) : (c.prune τ).lowerPoly i = c.lowerPoly i := rfl

theorem prune_middleCoeff [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ)
    (j : Fin c.middle) (i : Fin c.lower) :
    (c.prune τ).middleCoeff j i =
      if (c.lowerTerm i).rank ≤ τ then c.middleCoeff j i else 0 := rfl

theorem prune_upperArity [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) (t : Fin c.upper) :
    (c.prune τ).upperArity t = c.upperArity t := rfl

theorem prune_upperInputs [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) (t : Fin c.upper)
    (a : Fin (c.upperArity t)) : (c.prune τ).upperInputs t a = c.upperInputs t a := rfl

theorem prune_outCoeff [Field K] (c : DepthFiveCircuit K σ) (τ : ℕ) (t : Fin c.upper) :
    (c.prune τ).outCoeff t = c.outCoeff t := rfl

theorem prune_middlePoly_eq_sum [Field K] [Fintype σ] (c : DepthFiveCircuit K σ) (τ : ℕ)
    (j : Fin c.middle) :
    (c.prune τ).middlePoly j =
      ∑ i : Fin c.lower,
        C (if (c.lowerTerm i).rank ≤ τ then c.middleCoeff j i else 0) * c.lowerPoly i := rfl

theorem prune_upperPoly_eq_prod [Field K] [Fintype σ] (c : DepthFiveCircuit K σ) (τ : ℕ)
    (t : Fin c.upper) :
    (c.prune τ).upperPoly t =
      ∏ a : Fin (c.upperArity t), (c.prune τ).middlePoly (c.upperInputs t a) := rfl

theorem prune_hasFormalDegreeLe [Field K] {c : DepthFiveCircuit K σ} {D : ℕ}
    (hD : c.HasFormalDegreeLe D) (τ : ℕ) : (c.prune τ).HasFormalDegreeLe D := by
  classical
  obtain ⟨degs, hmid, hout⟩ := hD
  refine ⟨degs, fun j i hij => ?_, hout⟩
  simp only [prune] at hij
  split_ifs at hij with hle
  · exact hmid j i hij
  · exact absurd rfl hij

theorem prune_hasUpperArityLe [Field K] {c : DepthFiveCircuit K σ} {M : ℕ}
    (hM : c.HasUpperArityLe M) (τ : ℕ) : (c.prune τ).HasUpperArityLe M := hM

/-- Restrict a depth-5 circuit along a variable/constant substitution `ρ : σ → τ ⊕ K`. -/
@[expose] def restrict {τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (c : DepthFiveCircuit K σ) : DepthFiveCircuit K τ where
  lower := c.lower
  middle := c.middle
  upper := c.upper
  lowerTerm i := (c.lowerTerm i).restrict ρ
  middleCoeff := c.middleCoeff
  upperArity := c.upperArity
  upperInputs := c.upperInputs
  outCoeff := c.outCoeff

theorem restrict_size {τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (c : DepthFiveCircuit K σ) : (c.restrict ρ).size = c.size := rfl

theorem restrict_hasFormalDegreeLe {τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) {c : DepthFiveCircuit K σ} {D : ℕ} (hD : c.HasFormalDegreeLe D) :
    (c.restrict ρ).HasFormalDegreeLe D := hD

theorem restrict_hasUpperArityLe {τ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) {c : DepthFiveCircuit K σ} {M : ℕ} (hM : c.HasUpperArityLe M) :
    (c.restrict ρ).HasUpperArityLe M := hM

theorem polynomial_restrict {τ : Type*} [CommSemiring K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (c : DepthFiveCircuit K σ) :
    (c.restrict ρ).polynomial =
      MvPolynomial.aeval (fun v => Sum.elim (X (R := K)) C (ρ v)) c.polynomial := by
  simp only [polynomial, upperPoly, middlePoly, lowerPoly, restrict, map_sum, map_mul, map_prod,
    aeval_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun t _ => congrArg (C (c.outCoeff t) * ·) ?_
  refine Finset.prod_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (C (c.middleCoeff _ i) * ·) ?_
  exact AffineProdTerm.polynomial_restrict ρ (c.lowerTerm i)

/-- Embed a syntactically homogeneous `Cslib.Circuits.DepthFive.Circuit` into `DepthFiveCircuit`,
preserving size, polynomial, and formal degree. -/
@[expose] def ofHomogeneous [Zero K] (c : Cslib.Circuits.DepthFive.Circuit K σ) :
    DepthFiveCircuit K σ where
  lower := c.lower
  middle := c.middle
  upper := c.upper
  lowerTerm i := ⟨c.lowerDeg i, fun a => ⟨c.lowerForms i a, 0⟩⟩
  middleCoeff := c.middleCoeff
  upperArity := c.upperArity
  upperInputs := c.upperInputs
  outCoeff := c.outCoeff

theorem ofHomogeneous_size [CommSemiring K]
    (c : Cslib.Circuits.DepthFive.Circuit K σ) :
    (ofHomogeneous c).size = c.size := rfl

theorem ofHomogeneous_polynomial [CommSemiring K] [Fintype σ]
    (c : Cslib.Circuits.DepthFive.Circuit K σ) :
    (ofHomogeneous c).polynomial = c.polynomial := by
  simp only [ofHomogeneous, polynomial, upperPoly, middlePoly, lowerPoly, AffineProdTerm.polynomial,
    AffineForm.polynomial, Cslib.Circuits.DepthFive.Circuit.polynomial,
    Cslib.Circuits.DepthFive.Circuit.upperPoly, Cslib.Circuits.DepthFive.Circuit.middlePoly,
    Cslib.Circuits.DepthFive.Circuit.lowerPoly, map_zero, add_zero]
  rfl

theorem ofHomogeneous_hasFormalDegreeLe [Zero K] (c : Cslib.Circuits.DepthFive.Circuit K σ) :
    (ofHomogeneous c).HasFormalDegreeLe c.degree :=
  ⟨c.middleDeg, fun j i h => (c.middle_hom j i h).le, fun t h => (c.out_hom t h).le⟩

end DepthFiveCircuit

end DepthFive

/-! ### Goldilocks Zone parameter constraints (Definition 6.2) -/

/-- **Definition 6.2** (`main.tex:639-645`, Goldilocks Zone): explicit quantitative parameters
$d, m, e, k, \ell \in \mathbb{N}$ and $\epsilon \in \mathbb{R}$ with $n = m d$,
$m^k \ge (1 + \epsilon)^{2(d-k)}$, and $m^{e-k}$ within a polynomial factor `slack` of
$(2 / (1 + \epsilon))^{d - k}$. -/
structure GoldilocksParams where
  /-- Degree parameter `d`. -/
  d : ℕ
  /-- Field cardinality parameter `m` (a prime power with `m ≥ d^2`). -/
  m : ℕ
  /-- Degree bound `e` of univariate polynomials in `NW_{d,m,e}`. -/
  e : ℕ
  /-- Derivative order `k`. -/
  k : ℕ
  /-- Shift degree `ℓ`. -/
  l : ℕ
  /-- Deviation parameter `ε ∈ (0, 1/4]`. -/
  eps : ℝ
  /-- Slack bound `M ≥ 1` on the ratio between $m^{e-k}$ and $(2 / (1 + \epsilon))^{d-k}$. -/
  slack : ℝ
  /-- Basic non-degeneracy: `16 ≤ d`, `d^2 ≤ m`, `4 * k ≤ e`, `e ≤ d`. -/
  hd : 16 ≤ d
  hdm : d ^ 2 ≤ m
  hke : 4 * k ≤ e
  hed : e ≤ d
  /-- `0 < eps ≤ 1 / 4`. -/
  heps_pos : 0 < eps
  heps_le : eps ≤ 1 / 4
  /-- `1 ≤ slack`. -/
  hslack : 1 ≤ slack
  /-- Shift parameter `l` satisfies `|l - (m * d / 2) * (1 - eps)| ≤ 1`. -/
  hl_lo : ((m * d : ℕ) : ℝ) / 2 * (1 - eps) - 1 ≤ (l : ℝ)
  hl_hi : (l : ℝ) ≤ ((m * d : ℕ) : ℝ) / 2 * (1 - eps) + 1
  /-- First Goldilocks constraint: $m^k \ge (1 + \epsilon)^{2(d-k)}$. -/
  hgold1 : (1 + eps) ^ (2 * (d - k)) ≤ (m : ℝ) ^ k
  /-- Second Goldilocks constraint (lower):
  $(2/(1+\epsilon))^{d-k} / \text{slack} \le m^{e-k}$. -/
  hgold2_lo : (2 / (1 + eps)) ^ (d - k) / slack ≤ (m : ℝ) ^ (e - k)
  /-- Second Goldilocks constraint (upper):
  $m^{e-k} \le \text{slack} \cdot (2/(1+\epsilon))^{d-k}$. -/
  hgold2_hi : (m : ℝ) ^ (e - k) ≤ slack * (2 / (1 + eps)) ^ (d - k)

end Papers.arxiv_1507_00177
