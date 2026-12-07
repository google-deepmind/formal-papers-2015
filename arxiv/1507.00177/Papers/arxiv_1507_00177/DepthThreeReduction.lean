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

public import Papers.arxiv_1507_00177.Defs
public import Papers.arxiv_1507_00177.HomDag
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-3 algebraic reduction tools over characteristic zero

This module provides the depth-3 algebraic reduction tools supporting **Lemma 7.2** (Section 7.5,
`main.tex:764-770`) of Kumar and Saptharishi (`arXiv:1507.00177v1`) unconditionally under standard
Lean axioms over every field `F` of characteristic zero:
* `DepthThreeRep` and `DepthFiveCircuit.ofDepthSix`: plugs depth-3 ($\Sigma\Pi\Sigma$) circuits for
  every middle sum gate of a `DepthSixCircuit` back into the upper two layers, yielding a
  `DepthFiveCircuit` with identical upper product fan-in.
* `prod_eq_sum_pow_fischer`: Fischer's identity expressing a product of `a` polynomials as a signed
  average of `2 ^ a` powers of degree `a`.
* `sum_pow_eq_finDiff_coeff_prod`: finite-difference extraction of `(∑ u, Y u) ^ a` from products
  `∏ u, (1 + t * Y u) ^ N`.
* `exists_depthThree_of_midSumPoly` (in `DepthFiveReduction.lean`): GKKS13b-style depth-4 to
  depth-3 reduction for bounded-product-fan-in $\Sigma\Pi^{[a]}\Sigma\Pi^{[b]}$ circuits over any
  characteristic-zero field `F`, obtained by adjoining a `(2 * b)`-th primitive root of unity
  `AdjoinRoot p` (`p ∣ Φ_{2b}`), factoring `1 ± (s * L) ^ b`, extracting `[s ^ (a * b)]` via
  Lagrange interpolation, and descending back to `F` via Lagrange interpolation over the base
  field.
* `depth_five_reduction_poly` (in `DepthFiveReduction.lean`): **Lemma 7.2**, yielding a depth-5
  circuit of size `exp(O(d^(1/3) log d))` and upper product fan-in `O(d^(1/3))` for any degree-`d`
  polynomial in `poly(d)` variables computed by a `poly(d)`-size arithmetic circuit over `F`.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Cslib.Circuits.Arithmetic

/-! ### Depth-3 ($\Sigma\Pi\Sigma$) representations and plugging into depth-6 circuits -/

section DepthThreeAndPlug

variable {K σ : Type*}

/-- A depth-3 ($\Sigma\Pi\Sigma$) representation as a `K`-linear combination of terms. -/
structure DepthThreeRep (K σ : Type*) where
  /-- Number of product terms in the top sum gate. -/
  numTerms : ℕ
  /-- Scalar coefficient of each product term. -/
  coeff : Fin numTerms → K
  /-- Each product term (a product of affine linear forms). -/
  terms : Fin numTerms → AffineProdTerm K σ

/-- Output polynomial computed by a `DepthThreeRep`. -/
@[expose] noncomputable def DepthThreeRep.polynomial [CommSemiring K] [Fintype σ]
    (D : DepthThreeRep K σ) : MvPolynomial σ K :=
  ∑ i : Fin D.numTerms, C (D.coeff i) * (D.terms i).polynomial

/-- Scale a `DepthThreeRep` by a scalar `c : K`. -/
@[expose] def DepthThreeRep.scale [Mul K] (c : K) (D : DepthThreeRep K σ) :
    DepthThreeRep K σ where
  numTerms := D.numTerms
  coeff i := c * D.coeff i
  terms := D.terms

theorem DepthThreeRep.polynomial_scale [CommSemiring K] [Fintype σ] (c : K)
    (D : DepthThreeRep K σ) : (D.scale c).polynomial = C c * D.polynomial := by
  change (∑ i : Fin D.numTerms, C (c * D.coeff i) * (D.terms i).polynomial) =
    C c * ∑ i : Fin D.numTerms, C (D.coeff i) * (D.terms i).polynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

/-- Sum of an indexed family of `DepthThreeRep`s by disjoint union of product terms. -/
@[expose] def DepthThreeRep.sum {M : ℕ} (D : Fin M → DepthThreeRep K σ) : DepthThreeRep K σ where
  numTerms := ∑ m : Fin M, (D m).numTerms
  coeff idx :=
    let p := finSigmaFinEquiv.symm idx
    (D p.1).coeff p.2
  terms idx :=
    let p := finSigmaFinEquiv.symm idx
    (D p.1).terms p.2

theorem DepthThreeRep.numTerms_sum {M : ℕ} (D : Fin M → DepthThreeRep K σ) :
    (DepthThreeRep.sum D).numTerms = ∑ m : Fin M, (D m).numTerms := rfl

theorem DepthThreeRep.terms_sum {M : ℕ} (D : Fin M → DepthThreeRep K σ)
    (idx : Fin (DepthThreeRep.sum D).numTerms) :
    (DepthThreeRep.sum D).terms idx =
      (D (finSigmaFinEquiv.symm idx).1).terms (finSigmaFinEquiv.symm idx).2 := rfl

theorem DepthThreeRep.polynomial_sum [CommSemiring K] [Fintype σ] {M : ℕ}
    (D : Fin M → DepthThreeRep K σ) :
    (DepthThreeRep.sum D).polynomial = ∑ m : Fin M, (D m).polynomial := by
  rw [DepthThreeRep.polynomial]
  let e : Fin (DepthThreeRep.sum D).numTerms ≃ Σ m : Fin M, Fin (D m).numTerms :=
    finSigmaFinEquiv.symm
  rw [Fintype.sum_equiv e _ (fun p => C ((D p.1).coeff p.2) * ((D p.1).terms p.2).polynomial)
    (fun idx => by dsimp only [DepthThreeRep.sum, e]; rfl)]
  rw [Fintype.sum_sigma]
  rfl

/-- Plug depth-3 circuits `D e` for every middle sum gate `e` of a `DepthSixCircuit` back into its
upper two layers, yielding a `DepthFiveCircuit` with the exact same upper product fan-in. -/
@[expose] def DepthFiveCircuit.ofDepthSix [Zero K] (c : DepthSixCircuit K σ)
    (D : Fin c.midSum → DepthThreeRep K σ) : DepthFiveCircuit K σ where
  lower := ∑ e : Fin c.midSum, (D e).numTerms
  middle := c.midSum
  upper := c.upperProd
  lowerTerm idx :=
    let p := finSigmaFinEquiv.symm idx
    (D p.1).terms p.2
  middleCoeff e idx :=
    let p := finSigmaFinEquiv.symm idx
    if p.1 = e then (D p.1).coeff p.2 else 0
  upperArity := c.upperArity
  upperInputs := c.upperInputs
  outCoeff := c.outCoeff

theorem DepthFiveCircuit.ofDepthSix_upperArity [Zero K] (c : DepthSixCircuit K σ)
    (D : Fin c.midSum → DepthThreeRep K σ) :
    (DepthFiveCircuit.ofDepthSix c D).upperArity = c.upperArity := rfl

theorem DepthFiveCircuit.ofDepthSix_size [Zero K] (c : DepthSixCircuit K σ)
    (D : Fin c.midSum → DepthThreeRep K σ) :
    (DepthFiveCircuit.ofDepthSix c D).size =
      (∑ e : Fin c.midSum, (D e).numTerms) + c.midSum + c.upperProd := rfl

theorem DepthFiveCircuit.ofDepthSix_polynomial [CommSemiring K] [Fintype σ]
    (c : DepthSixCircuit K σ) (D : Fin c.midSum → DepthThreeRep K σ)
    (hD : ∀ e : Fin c.midSum, (D e).polynomial = c.midSumPoly e) :
    (DepthFiveCircuit.ofDepthSix c D).polynomial = c.polynomial := by
  have hmid : ∀ e : Fin c.midSum,
      (DepthFiveCircuit.ofDepthSix c D).middlePoly e = c.midSumPoly e := by
    intro e
    rw [← hD e, DepthFiveCircuit.middlePoly_eq_sum (DepthFiveCircuit.ofDepthSix c D) e]
    unfold DepthThreeRep.polynomial
    let σEquiv : Fin (DepthFiveCircuit.ofDepthSix c D).lower ≃
        Σ e' : Fin c.midSum, Fin (D e').numTerms := finSigmaFinEquiv.symm
    have hsum : ∑ i : Fin (DepthFiveCircuit.ofDepthSix c D).lower,
        C ((DepthFiveCircuit.ofDepthSix c D).middleCoeff e i) *
          (DepthFiveCircuit.ofDepthSix c D).lowerPoly i =
        ∑ p : (Σ e' : Fin c.midSum, Fin (D e').numTerms),
          C (if p.1 = e then (D p.1).coeff p.2 else 0) * ((D p.1).terms p.2).polynomial :=
      Fintype.sum_equiv σEquiv _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ e) h
  simp only [DepthFiveCircuit.polynomial_eq_sum, DepthFiveCircuit.upperPoly_eq_prod,
    DepthSixCircuit.polynomial_eq_sum, DepthSixCircuit.upperProdPoly_eq_prod,
    DepthFiveCircuit.ofDepthSix]
  refine Finset.sum_congr rfl fun t _ => congrArg (C (c.outCoeff t) * ·) ?_
  exact Finset.prod_congr rfl fun a _ => hmid (c.upperInputs t a)

/-! #### Elementary operations on `AffineForm` -/

/-- Constant affine linear form `a`. -/
def affineConst [Zero K] (a : K) : AffineForm K σ where
  lin _ := 0
  const := a

theorem affineConst_polynomial [CommSemiring K] [Fintype σ] (a : K) :
    (affineConst (σ := σ) a).polynomial = C a := by
  simp [affineConst, AffineForm.polynomial_eq_sum]

/-- Single-variable affine linear form `a * X x`. -/
def affineVar [Zero K] [DecidableEq σ] (a : K) (x : σ) : AffineForm K σ where
  lin v := if v = x then a else 0
  const := 0

theorem affineVar_polynomial [CommSemiring K] [Fintype σ] [DecidableEq σ] (a : K) (x : σ) :
    (affineVar a x).polynomial = C a * X x := by
  simp only [affineVar, AffineForm.polynomial_eq_sum, map_zero, add_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Scalar multiple `c * L` of an affine linear form `L`. -/
def affineSmul [Mul K] (c : K) (L : AffineForm K σ) : AffineForm K σ where
  lin v := c * L.lin v
  const := c * L.const

theorem affineSmul_polynomial [CommSemiring K] [Fintype σ] (c : K) (L : AffineForm K σ) :
    (affineSmul c L).polynomial = C c * L.polynomial := by
  rw [AffineForm.polynomial_eq_sum, L.polynomial_eq_sum]
  simp only [affineSmul, mul_add, Finset.mul_sum, map_mul, mul_assoc]

/-- Finite sum `∑ i ∈ s, L i` of affine linear forms. -/
def affineSum {ι : Type*} [AddCommMonoid K] (s : Finset ι) (L : ι → AffineForm K σ) :
    AffineForm K σ where
  lin v := ∑ i ∈ s, (L i).lin v
  const := ∑ i ∈ s, (L i).const

theorem affineSum_polynomial {ι : Type*} [CommSemiring K] [Fintype σ]
    (s : Finset ι) (L : ι → AffineForm K σ) :
    (affineSum s L).polynomial = ∑ i ∈ s, (L i).polynomial := by
  simp only [affineSum, AffineForm.polynomial_eq_sum, map_sum, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Pointwise sum `L₁ + L₂` of two affine linear forms. -/
def affineAdd [Add K] (L₁ L₂ : AffineForm K σ) : AffineForm K σ where
  lin v := L₁.lin v + L₂.lin v
  const := L₁.const + L₂.const

theorem affineAdd_polynomial [CommSemiring K] [Fintype σ] (L₁ L₂ : AffineForm K σ) :
    (affineAdd L₁ L₂).polynomial = L₁.polynomial + L₂.polynomial := by
  simp only [affineAdd, AffineForm.polynomial_eq_sum, map_add, add_mul, Finset.sum_add_distrib]
  abel

/-- Base-change of an affine linear form along a ring homomorphism `f : K →+* K'`. -/
@[expose] def affineMap {K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (f : K →+* K') (L : AffineForm K σ) : AffineForm K' σ where
  lin v := f (L.lin v)
  const := f L.const

theorem affineMap_polynomial {K' : Type*} [CommSemiring K] [CommSemiring K'] [Fintype σ]
    (f : K →+* K') (L : AffineForm K σ) :
    (affineMap f L).polynomial = MvPolynomial.map f L.polynomial := by
  rw [AffineForm.polynomial_eq_sum, L.polynomial_eq_sum]
  simp only [affineMap, map_add, map_sum, map_mul, map_C, map_X]

end DepthThreeAndPlug

/-! ### Unified Lagrange linear-functional interpolation -/

section LagrangeFunctional

/-- Extract the univariate polynomial of coefficients of a fixed monomial `μ` inside
`H : Polynomial (MvPolynomial σ F)`. -/
private noncomputable def coeffPoly {F σ : Type*} [CommSemiring F]
    (H : Polynomial (MvPolynomial σ F)) (μ : σ →₀ ℕ) : Polynomial F :=
  ∑ k ∈ H.support, Polynomial.monomial k ((H.coeff k).coeff μ)

private theorem coeffPoly_coeff {F σ : Type*} [CommSemiring F]
    (H : Polynomial (MvPolynomial σ F)) (μ : σ →₀ ℕ) (k : ℕ) :
    (coeffPoly H μ).coeff k = (H.coeff k).coeff μ := by
  classical
  simp only [coeffPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ H.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have h0 : H.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [h0]
    · intro j hj
      have hne : j ≠ k := fun h => hk (h ▸ hj)
      simp [hne]

private theorem coeffPoly_natDegree_le {F σ : Type*} [CommSemiring F]
    (H : Polynomial (MvPolynomial σ F)) (μ : σ →₀ ℕ) :
    (coeffPoly H μ).natDegree ≤ H.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeffPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  simp

private theorem coeffPoly_eval {F σ : Type*} [CommSemiring F]
    (H : Polynomial (MvPolynomial σ F)) (μ : σ →₀ ℕ) (a : F) :
    (coeffPoly H μ).eval a = (H.eval (MvPolynomial.C a)).coeff μ := by
  conv_rhs => rw [Polynomial.eval_eq_sum]
  conv_lhs => rw [coeffPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, Polynomial.sum_def]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, mul_comm (H.coeff k), MvPolynomial.coeff_C_mul, mul_comm]

/-- For any `F`-linear functional `φ : Polynomial F →ₗ[F] F`, any degree bound `m`, and any
polynomial `h` of degree `≤ m`, `φ h` is a fixed `F`-linear combination of `h.eval (0 : F)`, ...,
`h.eval (m : F)`. -/
private theorem linearFunctional_eq_sum_eval {F : Type*} [Field F] [CharZero F]
    (φ : Polynomial F →ₗ[F] F) (m : ℕ) (h : Polynomial F) (hh : h.natDegree ≤ m) :
    φ h = ∑ i : Fin (m + 1),
      φ (Lagrange.basis Finset.univ (fun j : Fin (m + 1) => (j.1 : F)) i) * h.eval (i.1 : F) := by
  let v : Fin (m + 1) → F := fun j => (j.1 : F)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) := by
    intro i _ j _ hij
    exact Fin.ext (Nat.cast_injective hij)
  have hdeg : h.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hh))
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := v) hv hdeg
  conv_lhs => rw [hinterp, Lagrange.interpolate_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

/-- Multivariate specialization of `linearFunctional_eq_sum_eval`: if
`φ (coeffPoly H μ) = P.coeff μ`
for every monomial `μ` and `H.natDegree ≤ m`, then `P` is a fixed `F`-linear combination of
`H.eval (MvPolynomial.C (i : F))` for `i < m + 1`. -/
private theorem mvPoly_eq_sum_eval_of_linearFunctional {F σ : Type*} [Field F] [CharZero F]
    (φ : Polynomial F →ₗ[F] F) (m : ℕ) (H : Polynomial (MvPolynomial σ F))
    (hH : H.natDegree ≤ m) (P : MvPolynomial σ F)
    (hP : ∀ μ : σ →₀ ℕ, φ (coeffPoly H μ) = P.coeff μ) :
    P = ∑ i : Fin (m + 1),
      MvPolynomial.C
        (φ (Lagrange.basis Finset.univ (fun j : Fin (m + 1) => (j.1 : F)) i)) *
      H.eval (MvPolynomial.C (i.1 : F)) := by
  ext μ
  rw [← hP μ, linearFunctional_eq_sum_eval φ m (coeffPoly H μ)
    ((coeffPoly_natDegree_le H μ).trans hH), MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul, coeffPoly_eval]

/-- Extract coefficient `k` of `H : Polynomial (MvPolynomial σ K)` of degree `≤ m` as a linear
combination of `m + 1` evaluations `H.eval (MvPolynomial.C (i : K))`. -/
private theorem mvPoly_coeff_eq_sum_eval {K σ : Type*} [Field K] [CharZero K]
    (m k : ℕ) (H : Polynomial (MvPolynomial σ K)) (hH : H.natDegree ≤ m) :
    H.coeff k = ∑ i : Fin (m + 1),
      MvPolynomial.C
        ((Lagrange.basis Finset.univ (fun j : Fin (m + 1) => (j.1 : K)) i).coeff k) *
      H.eval (MvPolynomial.C (i.1 : K)) := by
  exact mvPoly_eq_sum_eval_of_linearFunctional (Polynomial.lcoeff K k) m H hH (H.coeff k)
    fun μ => coeffPoly_coeff H μ k

end LagrangeFunctional

/-! ### Fischer's identity -/

section FischerIdentity

/-- Sign `±1` indexed by a boolean. -/
@[expose] def boolSign (F : Type*) [Ring F] (b : Bool) : F :=
  if b then 1 else -1

theorem boolSign_true (F : Type*) [Ring F] : boolSign F true = 1 := rfl

theorem boolSign_false (F : Type*) [Ring F] : boolSign F false = -1 := rfl

/-- **Fischer's identity**: over any field of characteristic zero, the product of `a` polynomials
equals `((2^a * a!)⁻¹) * ∑ ε : Fin a → Bool, (∏ j, ±1) * (∑ j, ±Q j)^a`. -/
theorem prod_eq_sum_pow_fischer {F σ : Type*} [Field F] [CharZero F]
    (a : ℕ) (Q : Fin a → MvPolynomial σ F) :
    ∏ j : Fin a, Q j =
      MvPolynomial.C (((2 : F) ^ a * (a.factorial : F))⁻¹) *
        ∑ ε : Fin a → Bool,
          MvPolynomial.C (∏ j : Fin a, boolSign F (ε j)) *
            (∑ j : Fin a, MvPolynomial.C (boolSign F (ε j)) * Q j) ^ a := by
  have hden_ne : (2 : F) ^ a * (a.factorial : F) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero a two_ne_zero) ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  suffices hmain :
      ∑ ε : Fin a → Bool,
          MvPolynomial.C (∏ j : Fin a, boolSign F (ε j)) *
            (∑ j : Fin a, MvPolynomial.C (boolSign F (ε j)) * Q j) ^ a =
        MvPolynomial.C ((2 : F) ^ a * (a.factorial : F)) * ∏ j : Fin a, Q j by
    rw [hmain, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hden_ne, map_one, one_mul]
  -- Expand each `a`-th power via `Fintype.prod_sum`.
  have hexp : ∀ ε : Fin a → Bool,
      MvPolynomial.C (∏ j : Fin a, boolSign F (ε j)) *
        (∑ j : Fin a, MvPolynomial.C (boolSign F (ε j)) * Q j) ^ a =
      ∑ f : Fin a → Fin a,
        MvPolynomial.C ((∏ j : Fin a, boolSign F (ε j)) * ∏ i : Fin a, boolSign F (ε (f i))) *
          ∏ i : Fin a, Q (f i) := by
    intro ε
    have hpow : (∑ j : Fin a, MvPolynomial.C (boolSign F (ε j)) * Q j) ^ a =
        ∏ _i : Fin a, ∑ j : Fin a, MvPolynomial.C (boolSign F (ε j)) * Q j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  -- Evaluate the inner sign sum for each `f : Fin a → Fin a`.
  have hinner : ∀ f : Fin a → Fin a,
      (∑ ε : Fin a → Bool,
          MvPolynomial.C ((∏ j : Fin a, boolSign F (ε j)) * ∏ i : Fin a, boolSign F (ε (f i))) *
            ∏ i : Fin a, Q (f i)) =
        if Function.Bijective f then MvPolynomial.C ((2 : F) ^ a) * ∏ j : Fin a, Q j else 0 := by
    intro f
    rw [← Finset.sum_mul, ← map_sum]
    have hfiber : ∀ ε : Fin a → Bool,
        (∏ j : Fin a, boolSign F (ε j)) * (∏ i : Fin a, boolSign F (ε (f i))) =
          ∏ j : Fin a, boolSign F (ε j) ^ (1 + (Finset.univ.filter fun i => f i = j).card) := by
      intro ε
      have h1 : (∏ i : Fin a, boolSign F (ε (f i))) =
          ∏ j : Fin a, ∏ i ∈ Finset.univ.filter (fun i => f i = j), boolSign F (ε (f i)) := by
        symm
        exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h2 : (∏ i ∈ Finset.univ.filter (fun i => f i = j), boolSign F (ε (f i))) =
          boolSign F (ε j) ^ (Finset.univ.filter fun i => f i = j).card := by
        calc ∏ i ∈ Finset.univ.filter (fun i => f i = j), boolSign F (ε (f i))
            = ∏ _i ∈ Finset.univ.filter (fun i => f i = j), boolSign F (ε j) :=
              Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = boolSign F (ε j) ^ (Finset.univ.filter fun i => f i = j).card := Finset.prod_const _
      rw [h2, pow_add, pow_one]
    simp_rw [hfiber]
    have hswapF : (∑ ε : Fin a → Bool,
        ∏ j : Fin a, boolSign F (ε j) ^ (1 + (Finset.univ.filter fun i => f i = j).card)) =
        ∏ j : Fin a, ∑ b : Bool,
          boolSign F b ^ (1 + (Finset.univ.filter fun i => f i = j).card) :=
      (Fintype.prod_sum fun j b =>
        boolSign F b ^ (1 + (Finset.univ.filter fun i => f i = j).card)).symm
    rw [hswapF]
    by_cases hbij : Function.Bijective f
    · simp only [hbij, ↓reduceIte]
      have hprod_two :
          (∏ j : Fin a, ∑ b : Bool,
              boolSign F b ^ (1 + (Finset.univ.filter fun i => f i = j).card)) = (2 : F) ^ a := by
        calc (∏ j : Fin a, ∑ b : Bool,
                boolSign F b ^ (1 + (Finset.univ.filter fun i => f i = j).card))
            = ∏ _j : Fin a, (2 : F) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              obtain ⟨i₀, hi₀⟩ := hbij.2 j
              have hcard : (Finset.univ.filter fun i => f i = j).card = 1 := by
                rw [Finset.card_eq_one]
                refine ⟨i₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
                · intro i hi
                  exact hbij.1 ((Finset.mem_filter.mp hi).2.trans hi₀.symm)
              rw [hcard]
              norm_num [Fintype.sum_bool, boolSign]
          _ = (2 : F) ^ a := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_two,
        Fintype.prod_equiv (Equiv.ofBijective f hbij) (fun i => Q (f i)) Q fun _ => rfl]
    · simp only [hbij, ↓reduceIte]
      have hnot_surj : ¬ Function.Surjective f := fun hs =>
        hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      rw [Function.Surjective] at hnot_surj
      push Not at hnot_surj
      obtain ⟨j₀, hj₀⟩ := hnot_surj
      have hzero : (∏ j : Fin a, ∑ b : Bool,
          boolSign F b ^ (1 + (Finset.univ.filter fun i => f i = j).card)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hemp : (Finset.univ.filter fun i => f i = j₀) = ∅ := by
          ext i; simp [hj₀ i]
        rw [hemp, Finset.card_empty]
        norm_num [Fintype.sum_bool, boolSign]
      rw [hzero, map_zero, zero_mul]
  simp_rw [hinner]
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard_bij : (Finset.univ.filter fun f : Fin a → Fin a => Function.Bijective f).card =
      a.factorial := by
    let ePerm : Equiv.Perm (Fin a) ≃ {f : Fin a → Fin a // Function.Bijective f} :=
      { toFun := fun σ => ⟨σ, σ.bijective⟩
        invFun := fun f => Equiv.ofBijective f.1 f.2
        left_inv := fun σ => by ext x; rfl
        right_inv := fun f => by ext x; rfl }
    calc (Finset.univ.filter fun f : Fin a → Fin a => Function.Bijective f).card
        = Fintype.card {f : Fin a → Fin a // Function.Bijective f} := (Fintype.card_subtype _).symm
      _ = Fintype.card (Equiv.Perm (Fin a)) := (Fintype.card_congr ePerm).symm
      _ = a.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard_bij, nsmul_eq_mul, ← mul_assoc, ← map_natCast MvPolynomial.C, ← map_mul,
    mul_comm (a.factorial : F)]

end FischerIdentity

/-! ### Finite-difference power identity and `X^b` composition -/

section FiniteDifferenceIdentity

private theorem coeff_prod_one_add_X_mul_C {A ι : Type*} [CommRing A]
    (s : Finset ι) (Y : ι → A) :
    (∏ u ∈ s, (1 + Polynomial.X * Polynomial.C (Y u))).coeff 0 = 1 ∧
    (∏ u ∈ s, (1 + Polynomial.X * Polynomial.C (Y u))).coeff 1 = ∑ u ∈ s, Y u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    constructor
    · rw [Polynomial.mul_coeff_zero, ih.1]
      simp
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih.1, ih.2]
      simp [Polynomial.coeff_one, add_comm]

private theorem coeff_pow_of_coeff_zero_eq_zero {A : Type*} [CommRing A]
    {Q : Polynomial A} (hQ0 : Q.coeff 0 = 0) (k : ℕ) :
    (∀ m < k, (Q ^ k).coeff m = 0) ∧ (Q ^ k).coeff k = (Q.coeff 1) ^ k := by
  induction k with
  | zero => exact ⟨fun _ hm => absurd hm (Nat.not_lt_zero _), by simp⟩
  | succ k ih =>
    constructor
    · intro m hm
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp12 := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hQ0, mul_zero]
      · rw [ih.1 p.1 (by omega), zero_mul]
    · rw [pow_succ, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (k, 1)]
      · rw [ih.2, pow_succ]
      · intro p hp hne
        have hp12 := Finset.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hQ0, mul_zero]
        · have hp1 : p.1 < k := by
            by_contra hge
            have h1 : p.1 = k := by omega
            have h2 : p.2 = 1 := by omega
            exact hne (Prod.ext h1 h2)
          rw [ih.1 p.1 hp1, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hnot

private theorem sum_alt_choose_mul_choose {K : Type*} [CommRing K] {a k : ℕ} (hk : k ≤ a) :
    (∑ N ∈ Finset.Icc k a, (-1 : K) ^ (a - N) * (a.choose N : K) * (N.choose k : K)) =
      if k = a then 1 else 0 := by
  have hshift :
      (∑ N ∈ Finset.Icc k a, (-1 : K) ^ (a - N) * (a.choose N : K) * (N.choose k : K)) =
        (a.choose k : K) *
          ∑ j ∈ Finset.range (a - k + 1),
            ((a - k).choose j : K) * (1 : K) ^ j * (-1 : K) ^ ((a - k) - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun N _ => N - k) ?_ ?_ ?_ ?_
    · intro N hN
      have h := Finset.mem_Icc.mp hN
      exact Finset.mem_range.mpr (by omega)
    · intro N₁ h₁ N₂ h₂ heq
      have h1 := Finset.mem_Icc.mp h₁
      have h2 := Finset.mem_Icc.mp h₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro N hN
      have h := Finset.mem_Icc.mp hN
      have hnat : a.choose N * N.choose k = a.choose k * (a - k).choose (N - k) :=
        Nat.choose_mul h.1
      have hmul : (a.choose N : K) * (N.choose k : K) =
          (a.choose k : K) * ((a - k).choose (N - k) : K) := by
        simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hnat
      have hsub : a - N = a - k - (N - k) := by omega
      rw [hsub, mul_assoc, hmul, one_pow, mul_one]
      ring
  rw [hshift]
  have hbin :
      (∑ j ∈ Finset.range (a - k + 1),
          ((a - k).choose j : K) * (1 : K) ^ j * (-1 : K) ^ ((a - k) - j)) =
        ((1 : K) + (-1 : K)) ^ (a - k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hbin, add_neg_cancel]
  by_cases hka : k = a
  · subst hka; simp
  · simp only [hka, ↓reduceIte, zero_pow (show a - k ≠ 0 by omega), mul_zero]

/-- **Finite-difference power identity**: over any commutative ring `K`,
`(∑ u, Y u) ^ a = ∑_{N=0}^a (-1)^(a - N) * C(a, N) * [t^a] (∏ u, (1 + t * Y u)) ^ N`. -/
theorem sum_pow_eq_finDiff_coeff_prod {K σ : Type*} [CommRing K]
    (a R : ℕ) (Y : Fin R → MvPolynomial σ K) :
    (∑ u : Fin R, Y u) ^ a =
      ∑ N ∈ Finset.range (a + 1),
        MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K)) *
          ((∏ u : Fin R, (1 + Polynomial.X * Polynomial.C (Y u))) ^ N).coeff a := by
  let G : Polynomial (MvPolynomial σ K) := ∏ u : Fin R, (1 + Polynomial.X * Polynomial.C (Y u))
  let Q : Polynomial (MvPolynomial σ K) := G - 1
  have hG : G = 1 + Q := by simp [Q]
  have hG01 := coeff_prod_one_add_X_mul_C (Finset.univ : Finset (Fin R)) Y
  have hQ0 : Q.coeff 0 = 0 := by
    rw [show Q = G - 1 from rfl, Polynomial.coeff_sub, hG01.1, Polynomial.coeff_one]
    simp
  have hQ1 : Q.coeff 1 = ∑ u : Fin R, Y u := by
    rw [show Q = G - 1 from rfl, Polynomial.coeff_sub, hG01.2, Polynomial.coeff_one]
    simp
  have hexp : ∀ N : ℕ,
      (G ^ N).coeff a = ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.C (N.choose k : K) * (Q ^ k).coeff a := by
    intro N
    rw [hG, add_comm 1 Q, add_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    simp
  change (∑ u : Fin R, Y u) ^ a =
    ∑ N ∈ Finset.range (a + 1),
      MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K)) * (G ^ N).coeff a
  simp_rw [hexp, Finset.mul_sum]
  -- Swap the triangular double sum `∑ N ≤ a, ∑ k ≤ N` into `∑ k ≤ a, ∑ N ∈ Icc k a`.
  have hswap :
      (∑ N ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K)) *
            (MvPolynomial.C (N.choose k : K) * (Q ^ k).coeff a)) =
      ∑ k ∈ Finset.range (a + 1),
        MvPolynomial.C (∑ N ∈ Finset.Icc k a,
            (-1 : K) ^ (a - N) * (a.choose N : K) * (N.choose k : K)) *
          (Q ^ k).coeff a := by
    have hpad : ∀ N ∈ Finset.range (a + 1),
        (∑ k ∈ Finset.range (N + 1),
            MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K)) *
              (MvPolynomial.C (N.choose k : K) * (Q ^ k).coeff a)) =
        ∑ k ∈ Finset.range (a + 1),
          if k ≤ N then
            MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K) * (N.choose k : K)) *
              (Q ^ k).coeff a
          else 0 := by
      intro N hN
      have hNa : N ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hflt : (Finset.range (a + 1)).filter (fun k => k ≤ N) = Finset.range (N + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt]
      refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← map_mul]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← map_sum]
    have hflt : (Finset.range (a + 1)).filter (fun N => k ≤ N) = Finset.Icc k a := by
      ext N; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hflt]
  rw [hswap]
  rw [Finset.sum_eq_single a]
  · rw [sum_alt_choose_mul_choose le_rfl]
    simp only [↓reduceIte, map_one, one_mul, (coeff_pow_of_coeff_zero_eq_zero hQ0 a).2, hQ1]
  · intro k hk hne
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [sum_alt_choose_mul_choose hka]
    simp only [hne, ↓reduceIte, map_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot

private theorem coeff_comp_X_pow {A : Type*} [CommRing A] (f : Polynomial A) {b : ℕ}
    (hb : 1 ≤ b) (a : ℕ) : (f.comp (Polynomial.X ^ b)).coeff (a * b) = f.coeff a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← pow_mul, mul_comm b n,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    have hiff : a * b = n * b ↔ a = n := mul_left_inj' (by omega)
    by_cases h : a = n
    · subst h; simp
    · have h' : a * b ≠ n * b := fun heq => h (hiff.mp heq)
      simp [h, h']

end FiniteDifferenceIdentity

/-! ### Cyclotomic extension, factorization of `1 ± (s * L) ^ b`, and depth-3 over `AdjoinRoot p` -/

section CyclotomicFactorization

/-- Over any field `F` and `b ≥ 1`, there exists a monic irreducible polynomial
`p ∣ cyclotomic (2 * b) F` with `0 < p.natDegree ≤ 2 * b`. -/
theorem exists_monic_irreducible_dvd_cyclotomic (F : Type*) [Field F]
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ p : Polynomial F, p.Monic ∧ Irreducible p ∧ p ∣ Polynomial.cyclotomic (2 * b) F ∧
      0 < p.natDegree ∧ p.natDegree ≤ 2 * b := by
  have h2b_pos : 0 < 2 * b := by omega
  have hcyc_ne : Polynomial.cyclotomic (2 * b) F ≠ 0 := Polynomial.cyclotomic_ne_zero (2 * b) F
  have hcyc_deg : (Polynomial.cyclotomic (2 * b) F).natDegree = Nat.totient (2 * b) :=
    Polynomial.natDegree_cyclotomic (2 * b) F
  have htot_pos : 0 < Nat.totient (2 * b) := Nat.totient_pos.mpr h2b_pos
  have hcyc_not_unit : ¬ IsUnit (Polynomial.cyclotomic (2 * b) F) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hcyc_not_unit hcyc_ne
  let p : Polynomial F := q * Polynomial.C q.leadingCoeff⁻¹
  have hq_ne : q ≠ 0 := hq_irr.ne_zero
  have hp_monic : p.Monic := Polynomial.monic_mul_leadingCoeff_inv hq_ne
  have huC : IsUnit (Polynomial.C q.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)))
  have hp_irr : Irreducible p := Associated.irreducible ⟨huC.unit, rfl⟩ hq_irr
  have hp_dvd : p ∣ Polynomial.cyclotomic (2 * b) F := by
    obtain ⟨r, hr⟩ := hq_dvd
    refine ⟨Polynomial.C q.leadingCoeff * r, ?_⟩
    calc Polynomial.cyclotomic (2 * b) F = q * r := hr
      _ = q * (Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff) * r := by
          rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), map_one,
            mul_one]
      _ = p * (Polynomial.C q.leadingCoeff * r) := by dsimp only [p]; ring
  have hp_deg_pos : 0 < p.natDegree := hp_irr.natDegree_pos
  have hp_deg_le : p.natDegree ≤ 2 * b := by
    calc p.natDegree ≤ (Polynomial.cyclotomic (2 * b) F).natDegree :=
          Polynomial.natDegree_le_of_dvd hp_dvd hcyc_ne
      _ = Nat.totient (2 * b) := hcyc_deg
      _ ≤ 2 * b := Nat.totient_le (2 * b)
  exact ⟨p, hp_monic, hp_irr, hp_dvd, hp_deg_pos, hp_deg_le⟩

/-- Polynomial factorization `1 - c * X ^ b = ∏ j : Fin b, (1 - α j * X)` whenever `α : Fin b → K`
is injective and `(α j) ^ b = c ≠ 0`. -/
private theorem one_sub_C_mul_X_pow_eq_prod {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b)
    {c : K} (hc : c ≠ 0) (α : Fin b → K) (hinj : Function.Injective α)
    (hpow : ∀ j : Fin b, α j ^ b = c) :
    1 - Polynomial.C c * Polynomial.X ^ b =
      ∏ j : Fin b, (1 - Polynomial.C (α j) * Polynomial.X) := by
  classical
  let P₁ : Polynomial K := ∏ j : Fin b, (1 - Polynomial.C (α j) * Polynomial.X)
  let P₂ : Polynomial K := 1 - Polynomial.C c * Polynomial.X ^ b
  let g : Polynomial K := P₁ - P₂
  suffices hg0 : g = 0 by exact (sub_eq_zero.mp hg0).symm
  by_contra hne
  have hP1_deg : P₁.natDegree ≤ b := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j : Fin b, (1 - Polynomial.C (α j) * Polynomial.X).natDegree
        ≤ ∑ _j : Fin b, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = b := by simp
  have hP2_deg : P₂.natDegree ≤ b := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hg_deg : g.natDegree ≤ b := (Polynomial.natDegree_sub_le _ _).trans (max_le hP1_deg hP2_deg)
  have hα_ne : ∀ j : Fin b, α j ≠ 0 := fun j h0 => by
    have := hpow j
    rw [h0, zero_pow (by omega)] at this
    exact hc this.symm
  let Z : Finset K := insert 0 (Finset.univ.image fun j : Fin b => (α j)⁻¹)
  have h0_not : (0 : K) ∉ Finset.univ.image (fun j : Fin b => (α j)⁻¹) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j; exact inv_ne_zero (hα_ne j)
  have hZ_card : Z.card = b + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _
      (fun i j hij => hinj (inv_injective hij)), Finset.card_univ, Fintype.card_fin]
  have hZ_sub : Z.val ⊆ g.roots := by
    intro x hx
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hx' : x ∈ Z := hx
    rcases Finset.mem_insert.mp hx' with rfl | hx_im
    · simp [g, P₁, P₂, Polynomial.eval_prod, zero_pow (show b ≠ 0 by omega)]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx_im
      have hP1_eval : P₁.eval (α j)⁻¹ = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [mul_inv_cancel₀ (hα_ne j)]
      have hP2_eval : P₂.eval (α j)⁻¹ = 0 := by
        simp only [P₂, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow, hpow j]
        rw [mul_inv_cancel₀ hc, sub_self]
      simp [g, hP1_eval, hP2_eval]
  have hle := Polynomial.card_le_degree_of_subset_roots hZ_sub
  omega

/-- Over `K = AdjoinRoot p` where `p ∣ cyclotomic (2 * b) F` (`b ≥ 1`), every signed `b`-th power
sum `(∑ u, s_u * L_u ^ b) ^ a` lifts to a `DepthThreeRep K (Fin n)` with at most
`(a + 1) * (a * b * R + 1)` product terms, each of degree at most `a * b * R`. -/
theorem exists_depthThree_sum_pow_pow_adjoinRoot {F : Type*} [Field F] [CharZero F]
    {n a b R : ℕ} (hb : 1 ≤ b) {p : Polynomial F} (hp_irr : Irreducible p)
    (hp_dvd : p ∣ Polynomial.cyclotomic (2 * b) F)
    (s : Fin R → Bool) (L : Fin R → AffineForm F (Fin n)) :
    let _ : Fact (Irreducible p) := ⟨hp_irr⟩
    ∃ D : DepthThreeRep (AdjoinRoot p) (Fin n),
      D.polynomial = MvPolynomial.map (algebraMap F (AdjoinRoot p))
        ((∑ u : Fin R, MvPolynomial.C (boolSign F (s u)) * (L u).polynomial ^ b) ^ a) ∧
      D.numTerms ≤ (a + 1) * (a * b * R + 1) ∧
      ∀ i : Fin D.numTerms, (D.terms i).deg ≤ a * b * R := by
  let : Fact (Irreducible p) := ⟨hp_irr⟩
  let K := AdjoinRoot p
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let ζ : K := AdjoinRoot.root p
  have hζ_root : (Polynomial.cyclotomic (2 * b) K).IsRoot ζ := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic (2 * b) (algebraMap F K),
      Polynomial.eval_map, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
    exact (AdjoinRoot.mk_eq_zero).mpr hp_dvd
  have hζ : IsPrimitiveRoot ζ (2 * b) :=
    (Polynomial.isRoot_cyclotomic_iff_charZero (show 0 < 2 * b by omega)).mp hζ_root
  have hζb : ζ ^ b = -1 := by
    have hsq : (ζ ^ b) ^ 2 = 1 := by rw [← pow_mul, mul_comm b 2]; exact hζ.pow_eq_one
    have hne1 : ζ ^ b ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hfac : (ζ ^ b - 1) * (ζ ^ b + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne1
    · exact eq_neg_of_add_eq_zero_left h2
  -- Roots for `1 + X^b` (`s u = true`, `c = -1`) and `1 - X^b` (`s u = false`, `c = 1`).
  let rootOf (bval : Bool) (j : Fin b) : K := if bval then ζ ^ (2 * j.1 + 1) else ζ ^ (2 * j.1)
  have hfactor_poly : ∀ (bval : Bool) (Q : MvPolynomial (Fin n) K),
      1 + Polynomial.X ^ b * Polynomial.C (MvPolynomial.C (boolSign K bval) * Q ^ b) =
        ∏ j : Fin b, (1 - Polynomial.X * Polynomial.C (MvPolynomial.C (rootOf bval j) * Q)) := by
    intro bval Q
    have h1 : 1 - Polynomial.C (-boolSign K bval) * Polynomial.X ^ b =
        ∏ j : Fin b, (1 - Polynomial.C (rootOf bval j) * Polynomial.X) := by
      refine one_sub_C_mul_X_pow_eq_prod hb ?_ (rootOf bval) ?_ ?_
      · cases bval <;> simp [boolSign]
      · intro j₁ j₂ heq
        dsimp only [rootOf] at heq
        cases bval
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have := hζ.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 2 * j₁.1 < 2 * b)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 2 * j₂.1 < 2 * b))) heq
          exact Fin.ext (by omega)
        · simp only [↓reduceIte] at heq
          have := hζ.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 2 * j₁.1 + 1 < 2 * b)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 2 * j₂.1 + 1 < 2 * b))) heq
          exact Fin.ext (by omega)
      · intro j
        dsimp only [rootOf]
        cases bval
        · simp only [Bool.false_eq_true, ↓reduceIte, boolSign, neg_neg]
          rw [← pow_mul, show 2 * j.1 * b = (2 * b) * j.1 by ring, pow_mul, hζ.pow_eq_one,
            one_pow]
        · simp only [↓reduceIte, boolSign]
          rw [← pow_mul, show (2 * j.1 + 1) * b = (2 * b) * j.1 + b by ring, pow_add, pow_mul,
            hζ.pow_eq_one, one_pow, one_mul, hζb]
    -- Apply `Polynomial.eval₂RingHom` at `X * C Q`.
    let φ : Polynomial K →+* Polynomial (MvPolynomial (Fin n) K) :=
      Polynomial.eval₂RingHom (Polynomial.C.comp MvPolynomial.C) (Polynomial.X * Polynomial.C Q)
    have hφ := congrArg φ h1
    simp only [φ, map_sub, map_one, map_mul, map_pow, map_prod, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, map_neg] at hφ
    have hLHS : 1 - -(Polynomial.C (MvPolynomial.C (boolSign K bval))) *
        (Polynomial.X * Polynomial.C Q) ^ b =
        1 + Polynomial.X ^ b * Polynomial.C (MvPolynomial.C (boolSign K bval) * Q ^ b) := by
      rw [mul_pow, map_mul, map_pow]
      ring
    rw [← hLHS, hφ]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  -- Map `L u` to `K` and apply the finite-difference identity + `X^b` composition + Lagrange.
  let LK : Fin R → AffineForm K (Fin n) := fun u => affineMap (algebraMap F K) (L u)
  let YK : Fin R → MvPolynomial (Fin n) K := fun u =>
    MvPolynomial.C (boolSign K (s u)) * (LK u).polynomial ^ b
  have hmap_target : MvPolynomial.map (algebraMap F K)
      ((∑ u : Fin R, MvPolynomial.C (boolSign F (s u)) * (L u).polynomial ^ b) ^ a) =
      (∑ u : Fin R, YK u) ^ a := by
    simp only [map_pow, map_sum, map_mul, MvPolynomial.map_C, YK, LK]
    refine congrArg (· ^ a) (Finset.sum_congr rfl fun u _ => ?_)
    rw [affineMap_polynomial]
    cases s u <;> simp [boolSign]
  let G : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ u : Fin R, (1 + Polynomial.X * Polynomial.C (YK u))
  let H : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ u : Fin R, ∏ j : Fin b,
      (1 - Polynomial.X * Polynomial.C (MvPolynomial.C (rootOf (s u) j) * (LK u).polynomial))
  have hGcomp : G.comp (Polynomial.X ^ b) = H := by
    dsimp only [G, H, YK]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    exact hfactor_poly (s u) (LK u).polynomial
  have hH_deg : H.natDegree ≤ b * R := by
    dsimp only [H]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ u : Fin R,
          (∏ j : Fin b, (1 - Polynomial.X *
            Polynomial.C (MvPolynomial.C (rootOf (s u) j) * (LK u).polynomial))).natDegree
        ≤ ∑ _u : Fin R, b := by
          refine Finset.sum_le_sum fun u _ => (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ j : Fin b, (1 - Polynomial.X *
                Polynomial.C (MvPolynomial.C (rootOf (s u) j) * (LK u).polynomial)).natDegree
              ≤ ∑ _j : Fin b, 1 := by
                refine Finset.sum_le_sum fun j _ => (Polynomial.natDegree_sub_le _ _).trans
                  (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by
                    rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)))
            _ = b := by simp
      _ = b * R := by simp [mul_comm]
  -- Evaluate `H.eval (MvPolynomial.C c)` as a product of `b * R` affine linear forms over `K`.
  let evalFactor (c : K) (u : Fin R) (j : Fin b) : AffineForm K (Fin n) :=
    affineAdd (affineConst 1) (affineSmul (-(c * rootOf (s u) j)) (LK u))
  have hevalFactor_poly : ∀ (c : K) (u : Fin R) (j : Fin b),
      (evalFactor c u j).polynomial =
        1 - MvPolynomial.C c * (MvPolynomial.C (rootOf (s u) j) * (LK u).polynomial) := by
    intro c u j
    dsimp only [evalFactor]
    rw [affineAdd_polynomial, affineConst_polynomial, affineSmul_polynomial,
      map_one, map_neg, map_mul]
    ring
  let evalTerm (N : ℕ) (c : K) : AffineProdTerm K (Fin n) :=
    { deg := N * (R * b)
      factors := fun idx =>
        let p1 := finProdFinEquiv.symm idx
        let p2 := finProdFinEquiv.symm p1.2
        evalFactor c p2.1 p2.2 }
  have hevalTerm_poly : ∀ (N : ℕ) (c : K),
      (evalTerm N c).polynomial = (H ^ N).eval (MvPolynomial.C c) := by
    intro N c
    rw [Polynomial.eval_pow]
    have hH_eval : H.eval (MvPolynomial.C c) =
        ∏ u : Fin R, ∏ j : Fin b, (evalFactor c u j).polynomial := by
      dsimp only [H]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hevalFactor_poly]
    rw [hH_eval, AffineProdTerm.polynomial_eq_prod]
    let e1 : Fin (evalTerm N c).deg ≃ Fin N × Fin (R * b) := finProdFinEquiv.symm
    rw [Fintype.prod_equiv e1 _ (fun p =>
        (evalFactor c (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2).polynomial)
      (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    have hinner : ∀ _k : Fin N,
        (∏ idx : Fin (R * b),
          (evalFactor c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).polynomial) =
        ∏ u : Fin R, ∏ j : Fin b, (evalFactor c u j).polynomial := by
      intro _
      rw [Fintype.prod_equiv finProdFinEquiv.symm _ (fun p : Fin R × Fin b =>
          (evalFactor c p.1 p.2).polynomial) (fun _ => rfl)]
      exact Fintype.prod_prod_type _
    refine (Finset.prod_congr rfl fun k _ => hinner k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Assemble the `DepthThreeRep K (Fin n)` over `N : Fin (a + 1)` and `m : Fin (a * b * R + 1)`.
  let mDeg : ℕ := a * b * R
  let lagWeight (i : Fin (mDeg + 1)) : K :=
    (Lagrange.basis Finset.univ (fun j : Fin (mDeg + 1) => (j.1 : K)) i).coeff (a * b)
  let D : DepthThreeRep K (Fin n) :=
    { numTerms := (a + 1) * (mDeg + 1)
      coeff := fun idx =>
        let p := finProdFinEquiv.symm idx
        (-1 : K) ^ (a - p.1.1) * (a.choose p.1.1 : K) * lagWeight p.2
      terms := fun idx =>
        let p := finProdFinEquiv.symm idx
        evalTerm p.1.1 (p.2.1 : K) }
  refine ⟨D, ?_, le_rfl, fun idx => ?_⟩
  · rw [hmap_target, sum_pow_eq_finDiff_coeff_prod a R YK, DepthThreeRep.polynomial]
    let e : Fin D.numTerms ≃ Fin (a + 1) × Fin (mDeg + 1) := finProdFinEquiv.symm
    rw [Fintype.sum_equiv e _ (fun p =>
        MvPolynomial.C ((-1 : K) ^ (a - p.1.1) * (a.choose p.1.1 : K) * lagWeight p.2) *
          (evalTerm p.1.1 (p.2.1 : K)).polynomial) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun N =>
      ∑ i : Fin (mDeg + 1),
        MvPolynomial.C ((-1 : K) ^ (a - N) * (a.choose N : K) * lagWeight i) *
          (evalTerm N (i.1 : K)).polynomial)]
    refine Finset.sum_congr rfl fun N hN => ?_
    have hNa : N ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    have hdeg_HN : (H ^ N).natDegree ≤ mDeg := by
      calc (H ^ N).natDegree ≤ N * H.natDegree := Polynomial.natDegree_pow_le
        _ ≤ a * (b * R) := Nat.mul_le_mul hNa hH_deg
        _ = mDeg := by dsimp only [mDeg]; ring
    have hcoeff_eq : (G ^ N).coeff a = (H ^ N).coeff (a * b) := by
      rw [← hGcomp, ← Polynomial.pow_comp, coeff_comp_X_pow (G ^ N) hb a]
    rw [hcoeff_eq, mvPoly_coeff_eq_sum_eval mDeg (a * b) (H ^ N) hdeg_HN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hevalTerm_poly, map_mul, mul_assoc]
  · dsimp only [D, evalTerm, mDeg]
    have hNa : (finProdFinEquiv.symm idx).1.1 ≤ a :=
      Nat.lt_succ_iff.mp (finProdFinEquiv.symm idx).1.2
    calc (finProdFinEquiv.symm idx).1.1 * (R * b)
        ≤ a * (R * b) := Nat.mul_le_mul_right _ hNa
      _ = a * b * R := by ring

end CyclotomicFactorization

/-! ### Lagrange field descent from `AdjoinRoot p` back to `F` -/

section FieldDescent

/-- **Lagrange field descent**: any `DepthThreeRep (AdjoinRoot p) (Fin n)` computing the lift of a
polynomial `P : MvPolynomial (Fin n) F` (with `p` monic of degree `r ≥ 1` and term degrees `≤ M`)
descends to a `DepthThreeRep F (Fin n)` computing `P` with at most `((M + 1) * r + 1) * D.numTerms`
terms and term degrees `≤ M`. -/
theorem depthThree_descent_adjoinRoot {F : Type*} [Field F] [CharZero F]
    {n M : ℕ} {p : Polynomial F} (hp_monic : p.Monic) (hp_deg : 0 < p.natDegree)
    (P : MvPolynomial (Fin n) F) (D : DepthThreeRep (AdjoinRoot p) (Fin n))
    (hD_poly : D.polynomial = MvPolynomial.map (algebraMap F (AdjoinRoot p)) P)
    (hD_deg : ∀ i : Fin D.numTerms, (D.terms i).deg ≤ M) :
    ∃ D' : DepthThreeRep F (Fin n),
      D'.polynomial = P ∧
      D'.numTerms ≤ ((M + 1) * p.natDegree + 1) * D.numTerms ∧
      ∀ i : Fin D'.numTerms, (D'.terms i).deg ≤ M := by
  let K := AdjoinRoot p
  have hp_ne1 : p ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hp_deg; omega
  let r := p.natDegree
  -- Lift scalars `x : K` to polynomials of degree `< r` over `F`.
  let liftS (x : K) : Polynomial F := AdjoinRoot.modByMonicHom hp_monic x
  have hliftS_deg : ∀ x : K, (liftS x).natDegree < r := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      dsimp only [liftS, r]
      rw [AdjoinRoot.modByMonicHom_mk]
      exact Polynomial.natDegree_modByMonic_lt q hp_monic hp_ne1
  have hliftS_aeval : ∀ x : K, Polynomial.aeval (AdjoinRoot.root p) (liftS x) = x := by
    intro x
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_leftInverse hp_monic x
  -- Lift an affine form `L` over `K` to `Polynomial (MvPolynomial (Fin n) F)` of degree `< r`.
  let liftL (L : AffineForm K (Fin n)) : Polynomial (MvPolynomial (Fin n) F) :=
    ∑ v : Fin n, Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) (liftS (L.lin v)) *
        Polynomial.C (MvPolynomial.X v) +
      Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) (liftS L.const)
  have hliftL_deg : ∀ L : AffineForm K (Fin n), (liftL L).natDegree ≤ r := by
    intro L
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun v _ => ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact (Polynomial.natDegree_map_le).trans (hliftS_deg _).le
    · exact (Polynomial.natDegree_map_le).trans (hliftS_deg _).le
  -- Evaluation of `Polynomial.map MvPolynomial.C q` at `MvPolynomial.C a` equals `C (q.eval a)`.
  have hmapC_eval : ∀ (q : Polynomial F) (a : F),
      (Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) q).eval (MvPolynomial.C a) =
        MvPolynomial.C (q.eval a) := by
    intro q a
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ q (RingHom.id F) MvPolynomial.C a).symm
  -- Evaluation of `liftL L` at `z = (j : F)` is an affine form over `F`.
  let evalL (L : AffineForm K (Fin n)) (a : F) : AffineForm F (Fin n) :=
    { lin := fun v => (liftS (L.lin v)).eval a
      const := (liftS L.const).eval a }
  have hevalL_poly : ∀ (L : AffineForm K (Fin n)) (a : F),
      (evalL L a).polynomial = (liftL L).eval (MvPolynomial.C a) := by
    intro L a
    simp only [evalL, liftL, AffineForm.polynomial_eq_sum, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hmapC_eval]
  -- Total lifted polynomial `H(z) : Polynomial (MvPolynomial (Fin n) F)`.
  let H : Polynomial (MvPolynomial (Fin n) F) :=
    ∑ i : Fin D.numTerms,
      Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) (liftS (D.coeff i)) *
        ∏ k : Fin (D.terms i).deg, liftL ((D.terms i).factors k)
  let Ndeg : ℕ := (M + 1) * r
  have hH_deg : H.natDegree ≤ Ndeg := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (liftS (D.coeff i))).natDegree ≤ r :=
      (Polynomial.natDegree_map_le).trans (hliftS_deg _).le
    have h2 : (∏ k : Fin (D.terms i).deg, liftL ((D.terms i).factors k)).natDegree ≤ M * r := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ k : Fin (D.terms i).deg, (liftL ((D.terms i).factors k)).natDegree
          ≤ ∑ _k : Fin (D.terms i).deg, r := Finset.sum_le_sum fun k _ => hliftL_deg _
        _ = (D.terms i).deg * r := by simp
        _ ≤ M * r := Nat.mul_le_mul_right r (hD_deg i)
    calc _ ≤ r + M * r := Nat.add_le_add h1 h2
      _ = Ndeg := by dsimp only [Ndeg]; ring
  -- Evaluate `H` at `z = root p` inside `MvPolynomial (Fin n) K`.
  let evalRoot : Polynomial (MvPolynomial (Fin n) F) →+* MvPolynomial (Fin n) K :=
    Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap F K)) (MvPolynomial.C (AdjoinRoot.root p))
  have hevalRoot_mapC : ∀ q : Polynomial F,
      evalRoot (Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) q) =
        MvPolynomial.C (Polynomial.aeval (AdjoinRoot.root p) q) := by
    intro q
    dsimp only [evalRoot]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.aeval_def]
    have hcomp : (MvPolynomial.map (algebraMap F K)).comp MvPolynomial.C =
        (MvPolynomial.C : K →+* MvPolynomial (Fin n) K).comp (algebraMap F K) := by
      ext a; simp
    rw [hcomp, ← Polynomial.hom_eval₂]
  have hevalRoot_liftL : ∀ L : AffineForm K (Fin n), evalRoot (liftL L) = L.polynomial := by
    intro L
    simp only [liftL, map_add, map_sum, map_mul, hevalRoot_mapC, hliftS_aeval,
      AffineForm.polynomial_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [evalRoot]
  have hevalRoot_H : evalRoot H = MvPolynomial.map (algebraMap F K) P := by
    rw [← hD_poly]
    simp only [H, DepthThreeRep.polynomial, AffineProdTerm.polynomial_eq_prod, map_sum, map_mul,
      map_prod, hevalRoot_mapC, hliftS_aeval, hevalRoot_liftL]
  -- Relate `(evalRoot H).coeff μ` to `Polynomial.aeval (AdjoinRoot.root p) (coeffPoly H μ)`.
  have hcoeff_aeval : ∀ μ : Fin n →₀ ℕ,
      Polynomial.aeval (AdjoinRoot.root p) (coeffPoly H μ) = algebraMap F K (P.coeff μ) := by
    intro μ
    have h1 : (evalRoot H).coeff μ = (MvPolynomial.map (algebraMap F K) P).coeff μ :=
      congrArg (fun q => q.coeff μ) hevalRoot_H
    rw [MvPolynomial.coeff_map] at h1
    rw [← h1]
    dsimp only [evalRoot, coeffPoly]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.aeval_monomial, ← map_pow, mul_comm (MvPolynomial.map _ _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
  -- Define `φ : Polynomial F →ₗ[F] F` via `h ↦ (h %ₘ p).coeff 0`.
  let φ : Polynomial F →ₗ[F] F :=
    (Polynomial.lcoeff F 0).comp (Polynomial.modByMonicHom p)
  have hφ_coeff : ∀ μ : Fin n →₀ ℕ, φ (coeffPoly H μ) = P.coeff μ := by
    intro μ
    have hmk : AdjoinRoot.mk p (coeffPoly H μ) = AdjoinRoot.mk p (Polynomial.C (P.coeff μ)) := by
      rw [← AdjoinRoot.aeval_eq, hcoeff_aeval μ]
      rfl
    have hmod : (coeffPoly H μ) %ₘ p = Polynomial.C (P.coeff μ) %ₘ p := by
      simpa only [AdjoinRoot.modByMonicHom_mk] using
        congrArg (AdjoinRoot.modByMonicHom hp_monic) hmk
    have hCmod : Polynomial.C (P.coeff μ) %ₘ p = Polynomial.C (P.coeff μ) := by
      rw [Polynomial.modByMonic_eq_self_iff hp_monic]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by
        rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero]
        exact WithBot.coe_lt_coe.mpr hp_deg)
    change ((coeffPoly H μ) %ₘ p).coeff 0 = P.coeff μ
    rw [hmod, hCmod, Polynomial.coeff_C_zero]
  -- Apply unified Lagrange interpolation over `F`.
  have hP_lag := mvPoly_eq_sum_eval_of_linearFunctional φ Ndeg H hH_deg P hφ_coeff
  let w : Fin (Ndeg + 1) → F := fun j =>
    φ (Lagrange.basis Finset.univ (fun k : Fin (Ndeg + 1) => (k.1 : F)) j)
  let D' : DepthThreeRep F (Fin n) :=
    { numTerms := (Ndeg + 1) * D.numTerms
      coeff := fun idx =>
        let q := finProdFinEquiv.symm idx
        w q.1 * (liftS (D.coeff q.2)).eval (q.1.1 : F)
      terms := fun idx =>
        let q := finProdFinEquiv.symm idx
        { deg := (D.terms q.2).deg
          factors := fun k => evalL ((D.terms q.2).factors k) (q.1.1 : F) } }
  refine ⟨D', ?_, le_rfl, fun idx => hD_deg _⟩
  rw [hP_lag, DepthThreeRep.polynomial]
  have hD'_sum : (∑ idx : Fin D'.numTerms,
      MvPolynomial.C (D'.coeff idx) * (D'.terms idx).polynomial) =
      ∑ j : Fin (Ndeg + 1), ∑ i : Fin D.numTerms,
        MvPolynomial.C (w j * (liftS (D.coeff i)).eval (j.1 : F)) *
          ∏ k : Fin (D.terms i).deg, (evalL ((D.terms i).factors k) (j.1 : F)).polynomial := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun idx _ => finProdFinEquiv.symm idx) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
      (fun q _ => ⟨finProdFinEquiv q, Finset.mem_univ _, finProdFinEquiv.symm_apply_apply q⟩)
      (fun idx _ => rfl)
  rw [hD'_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hHeval : H.eval (MvPolynomial.C (j.1 : F)) =
      ∑ i : Fin D.numTerms,
        MvPolynomial.C ((liftS (D.coeff i)).eval (j.1 : F)) *
          ∏ k : Fin (D.terms i).deg, (evalL ((D.terms i).factors k) (j.1 : F)).polynomial := by
    simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      hmapC_eval, hevalL_poly]
  rw [hHeval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

end FieldDescent

end Papers.arxiv_1507_00177
