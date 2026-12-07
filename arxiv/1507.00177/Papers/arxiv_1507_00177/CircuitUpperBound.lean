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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1507_00177.Multilinearization

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_1507_00177.BinomialEstimates

/-!
# Complexity-measure upper bound for depth-5 circuits over finite fields

This module formalizes Section 4 of Kumar and Saptharishi (`arXiv:1507.00177v1`):
* Lemma 4.3: over a finite field $\mathbb{F}_q$, any product of affine linear forms of rank at
  most $\tau$ (and every partial derivative thereof) agrees on $\mathbb{F}_q^n$ with a polynomial
  of total degree at most $(q - 1) \tau$.
* Observation 4.5: a product term of rank at least $r$ vanishes with multiplicity at most
  $(1 - \delta) r / q$ on at most an $\exp(-\delta^2 r / (2 q))$ fraction of $\mathbb{F}_q^n$.
* Corollary 4.6: compiling counterexample to the literal inequality `<` at `main.tex:292-301`, and
  the repaired union bound under `2^(3√d/100) ≤ exp(τ/(8q))`.
* Claim 4.9: pruning high-rank terms preserves $\Gamma_{k,\ell,S}$ away from the bad set.
* Claim 4.10, Lemma 4.8, and Remark 4.11: upper bounds on $\Gamma_{k,\ell,S}(C)$ for depth-5
  circuits of formal degree $\le 2d$ or level-2 product fan-in $\le M$.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset

/-! ### Low-rank terms agree with low-degree polynomials (Lemma 4.3) -/

section LowRankToLowDegree

variable {σ K : Type*}

/-- Exponent reduction modulo `q - 1` keeping positive exponents in `{1, ..., q - 1}` and `0` at
`0`. -/
private def reduceExpFF (q e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (q - 1) + 1

private theorem reduceExpFF_zero (q : ℕ) : reduceExpFF q 0 = 0 := rfl

private theorem reduceExpFF_le {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : reduceExpFF q e ≤ q - 1 := by
  unfold reduceExpFF
  split_ifs with he
  · exact Nat.zero_le _
  · have hpos : 0 < q - 1 := by omega
    have hlt := Nat.mod_lt (e - 1) hpos
    omega

private theorem pow_reduceExpFF [Field K] [Fintype K] (x : K) (e : ℕ) :
    x ^ reduceExpFF (Fintype.card K) e = x ^ e := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  unfold reduceExpFF
  split_ifs with he
  · subst he; rfl
  · by_cases hx : x = 0
    · subst hx
      rw [zero_pow (Nat.succ_ne_zero _), zero_pow he]
    · have hdiv : e = (q - 1) * ((e - 1) / (q - 1)) + ((e - 1) % (q - 1) + 1) := by
        have hdm := Nat.div_add_mod (e - 1) (q - 1)
        omega
      conv_rhs => rw [hdiv, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow,
        one_mul]

private theorem totalDegree_aeval_le_of_le_one {τ : Type*} [CommSemiring K]
    (B : τ → MvPolynomial σ K) (hB : ∀ j, (B j).totalDegree ≤ 1) (P : MvPolynomial τ K) :
    (MvPolynomial.aeval B P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  rw [MvPolynomial.aeval_monomial, algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (μ.prod fun j e => B j ^ e).totalDegree ≤ μ.sum (fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (μ j) (hB j))
  exact hprod.trans (MvPolynomial.le_totalDegree hμ)

/-- **Lemma 4.3** (`main.tex:244-247`): over a finite field `K` of cardinality `q`, any product of
affine linear forms of rank at most `τ` agrees everywhere on `σ → K` with a polynomial of total
degree at most `(q - 1) * τ`. -/
theorem exists_totalDegree_le_eval_eq_of_rank_le [Field K] [Fintype K] [Fintype σ]
    (T : AffineProdTerm K σ) {τ : ℕ} (hrank : T.rank ≤ τ) :
    ∃ Q : MvPolynomial σ K,
      Q.totalDegree ≤ (Fintype.card K - 1) * τ ∧
      ∀ a : σ → K, MvPolynomial.eval a Q = MvPolynomial.eval a T.polynomial := by
  classical
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  set W : Submodule K (σ → K) :=
    Submodule.span K (Set.range fun i : Fin T.deg => (T.factors i).lin)
  have hfin : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  let b := Module.finBasis K W
  set r := Module.finrank K W
  have hr : r ≤ τ := hrank
  let B : Fin r → MvPolynomial σ K := fun j => ∑ v : σ, C ((b j).1 v) * X v
  have hB_deg : ∀ j, (B j).totalDegree ≤ 1 := fun j =>
    MvPolynomial.totalDegree_finsetSum_le fun v _ =>
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le v
  let coeffMat : Fin T.deg → Fin r → K := fun i =>
    b.repr ⟨(T.factors i).lin, Submodule.subset_span ⟨i, rfl⟩⟩
  have hfac_eq : ∀ i : Fin T.deg,
      (T.factors i).polynomial =
        ∑ j : Fin r, C (coeffMat i j) * B j + C ((T.factors i).const) := by
    intro i
    have hsum : ∑ j : Fin r, coeffMat i j • (b j).1 = (T.factors i).lin := by
      have hrepr := congrArg Subtype.val
        (b.sum_repr ⟨(T.factors i).lin, Submodule.subset_span ⟨i, rfl⟩⟩)
      rwa [Submodule.coe_sum] at hrepr
    rw [AffineForm.polynomial_eq_sum]; congr 1
    simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv := congrFun hsum v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
    rw [← hv, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
  -- Represent `T.polynomial` as `aeval B f` for `f : MvPolynomial (Fin r) K`.
  let f : MvPolynomial (Fin r) K :=
    ∏ i : Fin T.deg, (∑ j : Fin r, C (coeffMat i j) * X j + C ((T.factors i).const))
  have haeval_f : MvPolynomial.aeval B f = T.polynomial := by
    simp only [f, AffineProdTerm.polynomial_eq_prod, map_prod, map_add, map_sum, map_mul, aeval_C,
      aeval_X, algebraMap_eq]
    exact Finset.prod_congr rfl fun i _ => (hfac_eq i).symm
  -- Reduce exponents of `f` modulo `q - 1`.
  let f' : MvPolynomial (Fin r) K :=
    ∑ μ ∈ f.support, monomial (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)) (f.coeff μ)
  have hf'_deg : f'.totalDegree ≤ (q - 1) * τ := by
    refine MvPolynomial.totalDegree_finsetSum_le fun μ _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hsum_le : (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)).sum (fun _ e => e) ≤
        r * (q - 1) := by
      rw [Finsupp.sum]
      calc ∑ j ∈ (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)).support,
              (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)) j
          ≤ ∑ _j ∈ (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)).support, (q - 1) :=
            Finset.sum_le_sum fun j _ => by
              rw [Finsupp.mapRange_apply]
              exact reduceExpFF_le hq (μ j)
        _ = (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)).support.card * (q - 1) := by simp
        _ ≤ r * (q - 1) := Nat.mul_le_mul_right _
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin r))
    calc (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)).sum (fun _ e => e)
        ≤ r * (q - 1) := hsum_le
      _ = (q - 1) * r := Nat.mul_comm _ _
      _ ≤ (q - 1) * τ := Nat.mul_le_mul_left _ hr
  have hf'_eval : ∀ y : Fin r → K, MvPolynomial.eval y f' = MvPolynomial.eval y f := by
    intro y
    rw [show f' = ∑ μ ∈ f.support,
      monomial (μ.mapRange (reduceExpFF q) (reduceExpFF_zero q)) (f.coeff μ) from rfl, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum f, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [eval_monomial, eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finsupp.mapRange_apply]
    exact pow_reduceExpFF (y j) (μ j)
  have heval_aeval : ∀ (a : σ → K) (P : MvPolynomial (Fin r) K),
      MvPolynomial.eval a (MvPolynomial.aeval B P) =
        MvPolynomial.eval (fun j => MvPolynomial.eval a (B j)) P := by
    intro a P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp]
  refine ⟨MvPolynomial.aeval B f', (totalDegree_aeval_le_of_le_one B hB_deg f').trans hf'_deg, ?_⟩
  intro a
  rw [← haeval_f, heval_aeval a f', heval_aeval a f]
  exact hf'_eval (fun j => MvPolynomial.eval a (B j))

/-- A polynomial `P` satisfies `AgreesWithLowDegDerivs D P` if every partial derivative of `P`
(of any order `j`) agrees everywhere on `σ → K` with a polynomial of total degree at most `D`. -/
def AgreesWithLowDegDerivs [CommSemiring K] (D : ℕ) (P : MvPolynomial σ K) : Prop :=
  ∀ (j : ℕ) (α : Fin j → σ), ∃ Q : MvPolynomial σ K,
    Q.totalDegree ≤ D ∧
      ∀ a : σ → K, MvPolynomial.eval a Q = MvPolynomial.eval a (iteratedPDeriv α P)

private theorem agreesWithLowDegDerivs_zero [CommSemiring K] (D : ℕ) :
    AgreesWithLowDegDerivs D (0 : MvPolynomial σ K) := fun _ _ =>
  ⟨0, by simp, fun _ => by simp⟩

private theorem agreesWithLowDegDerivs_add [CommSemiring K] {D : ℕ} {P Q : MvPolynomial σ K}
    (hP : AgreesWithLowDegDerivs D P) (hQ : AgreesWithLowDegDerivs D Q) :
    AgreesWithLowDegDerivs D (P + Q) := by
  intro j α
  obtain ⟨P', hPdeg, hPeval⟩ := hP j α
  obtain ⟨Q', hQdeg, hQeval⟩ := hQ j α
  refine ⟨P' + Q', (MvPolynomial.totalDegree_add _ _).trans (max_le hPdeg hQdeg), fun a => ?_⟩
  simp [hPeval a, hQeval a]

private theorem agreesWithLowDegDerivs_C_mul [CommSemiring K] {D : ℕ} (c : K)
    {P : MvPolynomial σ K} (hP : AgreesWithLowDegDerivs D P) :
    AgreesWithLowDegDerivs D (C c * P) := by
  intro j α
  obtain ⟨P', hPdeg, hPeval⟩ := hP j α
  refine ⟨C c * P', (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hPdeg), fun a => ?_⟩
  have hsmul : C c * P = c • P := by rw [smul_eq_C_mul]
  rw [hsmul, map_smul, smul_eval, map_mul, eval_C, hPeval a]

private theorem agreesWithLowDegDerivs_sum [CommSemiring K] {ι : Type*} (s : Finset ι) {D : ℕ}
    {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, AgreesWithLowDegDerivs D (f i)) :
    AgreesWithLowDegDerivs D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using agreesWithLowDegDerivs_zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact agreesWithLowDegDerivs_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem totalDegree_pderiv_le [CommSemiring K] (v : σ) (P : MvPolynomial σ K) :
    (pderiv v P).totalDegree ≤ P.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hsum : m.sum (fun _ e => e) ≤ (m + Finsupp.single v 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hsum.trans hle

private theorem totalDegree_iteratedPDeriv_le [CommSemiring K] {j : ℕ} (α : Fin j → σ)
    (P : MvPolynomial σ K) : (iteratedPDeriv α P).totalDegree ≤ P.totalDegree := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedPDeriv_succ_apply]
    exact (totalDegree_pderiv_le (α 0) _).trans (ih (Fin.tail α))

/-- Any polynomial of total degree `≤ D` satisfies `AgreesWithLowDegDerivs D`. -/
theorem agreesWithLowDegDerivs_of_totalDegree_le [CommSemiring K] {D : ℕ}
    {P : MvPolynomial σ K} (hP : P.totalDegree ≤ D) : AgreesWithLowDegDerivs D P :=
  fun _ α => ⟨iteratedPDeriv α P, (totalDegree_iteratedPDeriv_le α P).trans hP, fun _ => rfl⟩

private theorem pderiv_affineForm_polynomial [CommSemiring K] [Fintype σ] (v : σ)
    (L : AffineForm K σ) : pderiv v L.polynomial = C (L.lin v) := by
  classical
  rw [AffineForm.polynomial_eq_sum, map_add, map_sum, pderiv_C, add_zero]
  rw [Finset.sum_eq_single v]
  · simp [Derivation.leibniz]
  · intro w _ hne
    simp [Derivation.leibniz, pderiv_X, hne]
  · intro h; exact absurd (Finset.mem_univ v) h

private theorem pderiv_finset_prod_local [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (v : σ) :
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

/-- Every `AffineProdTerm` of rank `≤ τ` over `𝔽_q` satisfies `AgreesWithLowDegDerivs ((q-1)*τ)`. -/
theorem agreesWithLowDegDerivs_affineProdTerm [Field K] [Fintype K] [Fintype σ]
    (T : AffineProdTerm K σ) {τ : ℕ} (hrank : T.rank ≤ τ) :
    AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) T.polynomial := by
  classical
  intro j
  induction j generalizing T with
  | zero =>
    intro α
    simpa [iteratedPDeriv_zero] using exists_totalDegree_le_eval_eq_of_rank_le T hrank
  | succ j ih =>
    intro α
    rw [iteratedPDeriv_succ_apply, pderiv_iteratedPDeriv_comm, AffineProdTerm.polynomial_eq_prod,
      pderiv_finset_prod_local]
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin T.deg)),
        ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ (Fintype.card K - 1) * τ ∧
          ∀ a, MvPolynomial.eval a Q = MvPolynomial.eval a
            (iteratedPDeriv (Fin.tail α)
              ((∏ k ∈ Finset.univ.erase i, (T.factors k).polynomial) *
                pderiv (α 0) (T.factors i).polynomial)) := by
      intro i _
      rw [pderiv_affineForm_polynomial]
      have hcard : (Finset.univ.erase i).card = T.deg - 1 := by
        simp [Finset.card_erase_of_mem]
      let e : Fin (T.deg - 1) ≃ (Finset.univ.erase i) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      let Ti : AffineProdTerm K σ := ⟨T.deg - 1, fun u => T.factors (e u).1⟩
      have hTi_poly : Ti.polynomial = ∏ k ∈ Finset.univ.erase i, (T.factors k).polynomial := by
        rw [AffineProdTerm.polynomial_eq_prod]
        refine Finset.prod_bij (fun u _ => (e u).1) ?_ ?_ ?_ ?_
        · intro u _; exact (e u).2
        · intro u₁ _ u₂ _ h; exact e.injective (Subtype.ext h)
        · intro k hk; exact ⟨e.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      have hTi_rank : Ti.rank ≤ τ := by
        refine (Submodule.finrank_mono ?_).trans hrank
        refine Submodule.span_mono ?_
        rintro _ ⟨u, rfl⟩
        exact ⟨(e u).1, rfl⟩
      rw [← hTi_poly]
      obtain ⟨Q', hQdeg, hQeval⟩ := ih Ti hTi_rank (Fin.tail α)
      refine ⟨C ((T.factors i).lin (α 0)) * Q',
        (MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hQdeg),
        fun a => ?_⟩
      have hsmul : C ((T.factors i).lin (α 0)) * Ti.polynomial =
          (T.factors i).lin (α 0) • Ti.polynomial := by rw [smul_eq_C_mul]
      rw [mul_comm Ti.polynomial, hsmul, map_smul, smul_eval, map_mul, eval_C, hQeval a]
    choose Qf hQdeg hQeval using hall
    refine ⟨∑ i : Fin T.deg, Qf i (Finset.mem_univ i),
      MvPolynomial.totalDegree_finsetSum_le fun i hi => hQdeg i hi, fun a => ?_⟩
    rw [map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => hQeval i hi a

/-- Every middle sum gate of a pruned circuit `c.prune τ` satisfies
`AgreesWithLowDegDerivs ((q - 1) * τ)`. -/
theorem agreesWithLowDegDerivs_prune_middlePoly [Field K] [Fintype K] [Fintype σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) (j : Fin c.middle) :
    AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) ((c.prune τ).middlePoly j) := by
  classical
  rw [DepthFiveCircuit.prune_middlePoly_eq_sum]
  refine agreesWithLowDegDerivs_sum Finset.univ fun i _ => ?_
  rw [DepthFiveCircuit.lowerPoly_eq_polynomial]
  by_cases hle : (c.lowerTerm i).rank ≤ τ
  · simp only [hle, ↓reduceIte]
    exact agreesWithLowDegDerivs_C_mul _ (agreesWithLowDegDerivs_affineProdTerm (c.lowerTerm i) hle)
  · simp only [hle, ↓reduceIte, map_zero, zero_mul]
    exact agreesWithLowDegDerivs_zero _

end LowRankToLowDegree

/-! ### High-rank terms vanish with high multiplicity (Observation 4.5) -/

section HighRankMultiplicity

variable {σ K : Type*}

/-- Predicate expressing $\mathrm{mult}(P, a) \le B$ for a real threshold `B`: `pointMult P a` is
finite and bounded by `B`. -/
@[expose] def HasLowPointMult [CommSemiring K] (P : MvPolynomial σ K) (a : σ → K) (B : ℝ) : Prop :=
  ∃ m : ℕ, pointMult P a = (m : ℕ∞) ∧ (m : ℝ) ≤ B

/-- The finite set of points `a ∈ K^σ` where `HasLowPointMult P a B` holds. -/
noncomputable def lowPointMultPoints [CommSemiring K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (B : ℝ) : Finset (σ → K) := by
  classical
  exact Finset.univ.filter fun a => HasLowPointMult P a B

theorem mem_lowPointMultPoints [CommSemiring K] [Fintype K] [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} {B : ℝ} {a : σ → K} :
    a ∈ lowPointMultPoints P B ↔ HasLowPointMult P a B := by
  classical
  simp [lowPointMultPoints]

theorem vanishesWithMult_of_not_hasLowPointMult [CommSemiring K] {P : MvPolynomial σ K}
    {a : σ → K} {k : ℕ} (h : ¬ HasLowPointMult P a (k : ℝ)) :
    VanishesWithMult P a (k + 1) := by
  rw [vanishesWithMult_iff_le_pointMult]
  cases hm : pointMult P a with
  | top => exact le_top
  | coe m =>
    have hgt : k < m := by
      by_contra hle
      push Not at hle
      exact h ⟨m, hm, by exact_mod_cast hle⟩
    exact_mod_cast (Nat.succ_le_of_lt hgt)

private theorem exists_linearIndependent_factors_of_rank_ge [Field K]
    (T : AffineProdTerm K σ) {r : ℕ} (hr : r ≤ T.rank) :
    ∃ idx : Fin r ↪ Fin T.deg, LinearIndependent K fun j : Fin r => (T.factors (idx j)).lin := by
  classical
  obtain ⟨κ, g, hg_inj, hg_span, hg_li⟩ :=
    exists_linearIndependent' K (fun i : Fin T.deg => (T.factors i).lin)
  have hfin : Finite κ := Finite.of_injective g hg_inj
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = T.rank := by
    rw [AffineProdTerm.rank_eq_finrank, ← hg_span, finrank_span_eq_card hg_li]
  have hrc : r ≤ Fintype.card κ := hcard.symm ▸ hr
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let idx : Fin r ↪ Fin T.deg :=
    ⟨fun j => g (e.symm (Fin.castLE hrc j)), fun j₁ j₂ h => by
      have h1 := e.symm.injective (hg_inj h)
      exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
  refine ⟨idx, ?_⟩
  exact hg_li.comp (fun j => e.symm (Fin.castLE hrc j)) fun j₁ j₂ h => by
    have h1 := e.symm.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h1)

private theorem surjective_evalLinearMap_of_linearIndependent [Field K] [Fintype σ] {r : ℕ}
    (v : Fin r → σ → K) (hv : LinearIndependent K v) :
    Function.Surjective (Matrix.mulVecLin (Matrix.of v)) := by
  have hrank : (Matrix.of v).rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Module.finrank K (Submodule.span K (Set.range v)) = r
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hrange : Module.finrank K (LinearMap.range (Matrix.mulVecLin (Matrix.of v))) =
      Module.finrank K (Fin r → K) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hrank
  have htop : LinearMap.range (Matrix.mulVecLin (Matrix.of v)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange
  intro y
  have hy : y ∈ LinearMap.range (Matrix.mulVecLin (Matrix.of v)) := htop.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

private theorem card_filter_affine_eq [Field K] [Fintype K] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (L : (σ → K) →ₗ[K] (Fin r → K)) (hsurj : Function.Surjective L) (b : Fin r → K)
    (P : (Fin r → K) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a : σ → K => P (fun j => L a j + b j)).card *
      Fintype.card (Fin r → K) =
      (Finset.univ.filter P).card * Fintype.card (σ → K) := by
  classical
  let A : (σ → K) → (Fin r → K) := fun a j => L a j + b j
  have hfiber : ∀ y : Fin r → K,
      (Finset.univ.filter fun a : σ → K => A a = y).card = Fintype.card (LinearMap.ker L) := by
    intro y
    obtain ⟨a₀, ha₀⟩ := hsurj (y - b)
    have hAa₀ : A a₀ = y := funext fun j => by
      have hj := congrFun ha₀ j
      simp only [Pi.sub_apply] at hj
      simp [A, hj]
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun a ha => (⟨a - a₀, by
      rw [LinearMap.mem_ker, map_sub]
      have hAa : A a = y := (Finset.mem_filter.mp ha).2
      funext j
      have h1 := congrFun hAa j
      have h2 := congrFun hAa₀ j
      simp only [A] at h1 h2
      have hL : L a j = L a₀ j := add_right_cancel (h1.trans h2.symm)
      simp [hL]⟩ : LinearMap.ker L)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact sub_left_injective (congrArg Subtype.val h)
    · intro k _
      refine ⟨a₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by simp)⟩
      funext j
      have hk : L k.1 j = 0 := congrFun (LinearMap.mem_ker.mp k.2) j
      simp [A, map_add, congrFun hAa₀ j]
  have hpart : ∀ (T : Finset (Fin r → K)),
      (Finset.univ.filter fun a : σ → K => A a ∈ T).card =
        T.card * Fintype.card (LinearMap.ker L) := by
    intro T
    have hmap : ∀ a ∈ Finset.univ.filter (fun a : σ → K => A a ∈ T), A a ∈ T :=
      fun _ ha => (Finset.mem_filter.mp ha).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hterm : ∀ y ∈ T,
        (Finset.filter (fun a => A a = y)
          (Finset.filter (fun a : σ → K => A a ∈ T) Finset.univ)).card =
          Fintype.card (LinearMap.ker L) := by
      intro y hy
      have heq : Finset.filter (fun a => A a = y)
          (Finset.filter (fun a : σ → K => A a ∈ T) Finset.univ) =
          Finset.univ.filter (fun a : σ → K => A a = y) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [heq, hfiber y]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have htot : Fintype.card (σ → K) =
      Fintype.card (Fin r → K) * Fintype.card (LinearMap.ker L) := by
    have := hpart Finset.univ
    simpa using this
  have hP : (Finset.univ.filter fun a : σ → K => P (A a)).card =
      (Finset.univ.filter P).card * Fintype.card (LinearMap.ker L) := by
    have := hpart (Finset.univ.filter P)
    simpa [Finset.mem_filter] using this
  rw [hP, htot]
  ring

private theorem pi_uniform_toOuterMeasure_toReal [Field K] [Fintype K] (r : ℕ)
    (P : (Fin r → K) → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.pi
        (fun _ : Fin r => Cslib.Probability.PMF.uniformOfFintype K)).toOuterMeasure
      {y | P y}).toReal =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin r → K) : ℝ) := by
  set p := Cslib.Probability.PMF.pi (fun _ : Fin r => Cslib.Probability.PMF.uniformOfFintype K)
  have htsum : p.toOuterMeasure {y | P y} =
      ∑ y ∈ Finset.univ.filter P, p y := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [Set.indicator, Set.mem_ofPred_eq]
    convert (Finset.sum_filter (s := Finset.univ) (p := P) (f := fun y => p y)).symm
  have hval : ∀ y : Fin r → K, p y = ((Fintype.card (Fin r → K) : ℕ) : ENNReal)⁻¹ := by
    intro y
    simp only [p, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow,
      ENNReal.inv_pow]
  rw [htsum, Finset.sum_congr rfl (fun y _ => hval y), Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- **Observation 4.5** (`main.tex:273-279`): if `T` is an `AffineProdTerm` of rank at least `r`
over a finite field `K` of size `q`, then for every `δ ≥ 0`, at most an `exp(-δ^2 * r / (2 * q))`
fraction of points `a ∈ K^σ` have `mult(T, a) ≤ (1 - δ) * r / q`. -/
theorem card_hasLowPointMult_le_of_rank_ge [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (T : AffineProdTerm K σ) {r : ℕ} (hr : r ≤ T.rank) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((lowPointMultPoints T.polynomial ((1 - δ) * (r : ℝ) / (Fintype.card K : ℝ))).card : ℝ) /
      (Fintype.card (σ → K) : ℝ) ≤
      Real.exp (-(δ ^ 2 * (r : ℝ) / (2 * (Fintype.card K : ℝ)))) := by
  classical
  set q := Fintype.card K
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨idx, hli⟩ := exists_linearIndependent_factors_of_rank_ge T hr
  let M : Matrix (Fin r) σ K := Matrix.of fun j => (T.factors (idx j)).lin
  let L : (σ → K) →ₗ[K] (Fin r → K) := Matrix.mulVecLin M
  have hsurj : Function.Surjective L := surjective_evalLinearMap_of_linearIndependent _ hli
  let b : Fin r → K := fun j => (T.factors (idx j)).const
  -- Compare `HasLowPointMult` with the zero-count among the `r` independent factors.
  let score : Fin r → K → ℝ := fun _ x => if x = 0 then 1 else 0
  let P : (Fin r → K) → Prop :=
    fun y => ∑ j : Fin r, score j (y j) ≤ (1 - δ) * ((r : ℝ) / (q : ℝ))
  have hsub : lowPointMultPoints T.polynomial ((1 - δ) * (r : ℝ) / (q : ℝ)) ⊆
      Finset.univ.filter (fun a : σ → K => P (fun j => L a j + b j)) := by
    intro a ha
    rw [mem_lowPointMultPoints] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    obtain ⟨m, hm_eq, hm_le⟩ := ha
    -- Every `j : Fin r` with `L a j + b j = 0` gives a vanishing factor `idx j` of `T`.
    have heval_j : ∀ j : Fin r,
        L a j + b j = MvPolynomial.eval a (T.factors (idx j)).polynomial := by
      intro j
      rw [AffineForm.eval_polynomial]
      simp [L, M, b, Matrix.mulVec, dotProduct]
    have hsum_card : ∑ j : Fin r, score j (L a j + b j) =
        ((Finset.univ.filter fun j : Fin r =>
          MvPolynomial.eval a (T.factors (idx j)).polynomial = 0).card : ℝ) := by
      simp only [score, heval_j]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : (Finset.univ.filter fun j : Fin r =>
        MvPolynomial.eval a (T.factors (idx j)).polynomial = 0).card ≤
        (Finset.univ.filter fun i : Fin T.deg =>
          MvPolynomial.eval a (T.factors i).polynomial = 0).card := by
      refine Finset.card_le_card_of_injOn idx ?_ (fun _ _ _ _ h => idx.injective h)
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    have hmult_le : (Finset.univ.filter fun i : Fin T.deg =>
        MvPolynomial.eval a (T.factors i).polynomial = 0).card ≤ m := by
      have h1 := card_vanishing_le_pointMult Finset.univ (fun i => (T.factors i).polynomial) a
      rw [← AffineProdTerm.polynomial_eq_prod, hm_eq] at h1
      exact_mod_cast h1
    have hle_m : ∑ j : Fin r, score j (L a j + b j) ≤ (m : ℝ) := by
      rw [hsum_card]
      exact_mod_cast hcard_le.trans hmult_le
    calc ∑ j : Fin r, score j (L a j + b j) ≤ (m : ℝ) := hle_m
      _ ≤ (1 - δ) * (r : ℝ) / (q : ℝ) := hm_le
      _ = (1 - δ) * ((r : ℝ) / (q : ℝ)) := by ring
  have hcard_mono : ((lowPointMultPoints T.polynomial ((1 - δ) * (r : ℝ) / (q : ℝ))).card : ℝ) /
      (Fintype.card (σ → K) : ℝ) ≤
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin r → K) : ℝ) := by
    have hle1 : ((lowPointMultPoints T.polynomial ((1 - δ) * (r : ℝ) / (q : ℝ))).card : ℝ) ≤
        ((Finset.univ.filter fun a : σ → K => P (fun j => L a j + b j)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hpos1 : (0 : ℝ) < (Fintype.card (σ → K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos2 : (0 : ℝ) < (Fintype.card (Fin r → K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hEqR : ((Finset.univ.filter fun a : σ → K => P (fun j => L a j + b j)).card : ℝ) *
        (Fintype.card (Fin r → K) : ℝ) =
        ((Finset.univ.filter P).card : ℝ) * (Fintype.card (σ → K) : ℝ) := by
      exact_mod_cast card_filter_affine_eq L hsurj b P
    calc ((lowPointMultPoints T.polynomial ((1 - δ) * (r : ℝ) / (q : ℝ))).card : ℝ) /
          (Fintype.card (σ → K) : ℝ)
        ≤ ((Finset.univ.filter fun a : σ → K => P (fun j => L a j + b j)).card : ℝ) /
          (Fintype.card (σ → K) : ℝ) := div_le_div_of_nonneg_right hle1 hpos1.le
      _ = ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin r → K) : ℝ) := by
          rw [div_eq_div_iff hpos1.ne' hpos2.ne']
          exact hEqR
  refine hcard_mono.trans ?_
  rw [← pi_uniform_toOuterMeasure_toReal r P]
  have hscore : ∀ (j : Fin r) (x : K),
      x ∈ (Cslib.Probability.PMF.uniformOfFintype K).support →
      score j x ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ x _
    dsimp [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : ((r : ℝ) / (q : ℝ)) ≤
      ∑ j : Fin r, ∑ x : K,
        ((Cslib.Probability.PMF.uniformOfFintype K) x).toReal * score j x := by
    have hinner : ∀ j : Fin r,
        ∑ x : K, ((Cslib.Probability.PMF.uniformOfFintype K) x).toReal * score j x = (q : ℝ)⁻¹ := by
      intro j
      rw [Finset.sum_eq_single (0 : K)]
      · simp [score, Cslib.Probability.PMF.uniformOfFintype_apply, q]
      · intro x _ hx; simp [score, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (fun _ : Fin r => Cslib.Probability.PMF.uniformOfFintype K) score hscore hmean hδ
  have hexp_eq : -(δ ^ 2 * ((r : ℝ) / (q : ℝ)) / 2) = -(δ ^ 2 * (r : ℝ) / (2 * (q : ℝ))) := by
    ring
  rwa [hexp_eq] at hch

/-- The "bad set" $\mathcal{E}(C)$ of points `a ∈ K^σ` at which some high-rank term
(`rank > τ`) of `c` vanishes with multiplicity at most `B`. -/
@[expose] noncomputable def badPoints [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) (B : ℝ) : Finset (σ → K) := by
  classical
  exact Finset.univ.filter fun a =>
    ∃ i ∈ c.highRankTerms τ, HasLowPointMult (c.lowerPoly i) a B

theorem mem_badPoints_iff [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) (B : ℝ) (a : σ → K) :
    a ∈ badPoints c τ B ↔ ∃ i ∈ c.highRankTerms τ, HasLowPointMult (c.lowerPoly i) a B := by
  classical
  change a ∈ Finset.univ.filter (fun x =>
    ∃ i ∈ c.highRankTerms τ, HasLowPointMult (c.lowerPoly i) x B) ↔ _
  simp

/-- Union bound for `badPoints` at threshold `τ / (2 * q)`. -/
theorem card_badPoints_le [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) :
    ((badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ) ≤
      (c.lower : ℝ) * Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) *
        (Fintype.card (σ → K) : ℝ) := by
  classical
  set q := Fintype.card K
  set B := (τ : ℝ) / (2 * (q : ℝ))
  have hsub : badPoints c τ B ⊆
      (c.highRankTerms τ).biUnion fun i => lowPointMultPoints (c.lowerPoly i) B := by
    intro a ha
    rw [badPoints, Finset.mem_filter] at ha
    obtain ⟨i, hi, hlow⟩ := ha.2
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_lowPointMultPoints.mpr hlow⟩
  have hbi : ((badPoints c τ B).card : ℝ) ≤
      ∑ i ∈ c.highRankTerms τ, ((lowPointMultPoints (c.lowerPoly i) B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hposN : (0 : ℝ) < (Fintype.card (σ → K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i ∈ c.highRankTerms τ,
      ((lowPointMultPoints (c.lowerPoly i) B).card : ℝ) ≤
        Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * (Fintype.card (σ → K) : ℝ) := by
    intro i hi
    have hr : τ ≤ (c.lowerTerm i).rank := by
      have hgt := (DepthFiveCircuit.mem_highRankTerms_iff c τ i).mp hi
      omega
    have hobs := card_hasLowPointMult_le_of_rank_ge (c.lowerTerm i) hr (δ := (1 / 2 : ℝ))
      (by norm_num)
    have hB_eq : (1 - (1 / 2 : ℝ)) * (τ : ℝ) / (q : ℝ) = B := by
      simp only [B]; ring
    have hexp_eq : -((1 / 2 : ℝ) ^ 2 * (τ : ℝ) / (2 * (q : ℝ))) =
        -((τ : ℝ) / (8 * (q : ℝ))) := by ring
    rw [hB_eq, hexp_eq] at hobs
    exact (div_le_iff₀ hposN).mp hobs
  calc ((badPoints c τ B).card : ℝ)
      ≤ ∑ i ∈ c.highRankTerms τ, ((lowPointMultPoints (c.lowerPoly i) B).card : ℝ) := hbi
    _ ≤ ∑ _i ∈ c.highRankTerms τ,
          Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * (Fintype.card (σ → K) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((c.highRankTerms τ).card : ℝ) *
          (Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * (Fintype.card (σ → K) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c.lower : ℝ) * (Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * (Fintype.card (σ → K) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr <| (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) (by positivity)
    _ = (c.lower : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * (Fintype.card (σ → K) : ℝ) := by
        ring

/-- **Counterexample to the literal inequality in Corollary 4.6** (`main.tex:292-301`),
which reverses `<` in $\exp(\tau/(8q)) < 2^{\sqrt{d}/50}$: over any field `K` of size `2`,
`d = 40000`, `τ = 1`, the term `x₀ x₁` has size `3 ≤ 4`, `exp(1/16) < 16`, yet bad fraction
`≥ 1/4 > 1/16 = 2^(-√d/50)`. -/
theorem cor_corollarywp_literal_counterexample (K : Type*) [Field K] [Fintype K]
    (hq : Fintype.card K = 2) :
    ∃ (c : DepthFiveCircuit K (Fin 2)),
      let d : ℕ := 40000
      let τ : ℕ := 1
      let q : ℕ := Fintype.card K
      (c.size : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100) ∧
      Real.exp ((τ : ℝ) / (8 * (q : ℝ))) < (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 50) ∧
      (2 : ℝ) ^ (-(Real.sqrt (d : ℝ) / 50)) <
        ((badPoints c τ ((τ : ℝ) / (2 * (q : ℝ)))).card : ℝ) /
          (Fintype.card (Fin 2 → K) : ℝ) := by
  classical
  -- Construct `c` with `lower = 1, middle = 1, upper = 1`, single bottom term `x_0 * x_1`.
  let T0 : AffineProdTerm K (Fin 2) :=
    ⟨2, fun i => ⟨fun v => if v = i then 1 else 0, 0⟩⟩
  let c : DepthFiveCircuit K (Fin 2) :=
    { lower := 1
      middle := 1
      upper := 1
      lowerTerm := fun _ => T0
      middleCoeff := fun _ _ => 1
      upperArity := fun _ => 1
      upperInputs := fun _ _ => 0
      outCoeff := fun _ => 1 }
  have hsqrt : Real.sqrt (40000 : ℝ) = 200 := by
    rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrank : T0.rank = 2 := by
    rw [AffineProdTerm.rank_eq_finrank]
    have hli : LinearIndependent K fun i : Fin 2 => (T0.factors i).lin := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, T0] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨c, ?_, ?_, ?_⟩
  · -- `c.size = 3 ≤ 4 = 2^2`
    simp only [Nat.cast_ofNat]
    rw [hsqrt]
    have hsize : (c.size : ℝ) = 3 := by norm_num [DepthFiveCircuit.size_eq_add, c]
    rw [hsize, show (200 : ℝ) / 100 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  · -- `exp (1 / 16) < 16 = 2^4`
    simp only [Nat.cast_ofNat, Nat.cast_one, hq]
    rw [hsqrt, show (200 : ℝ) / 50 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hneg : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    have hpos : Real.exp ((1 : ℝ) / (8 * (2 : ℝ))) ≤ (16 / 15 : ℝ) := by
      rw [show (1 : ℝ) / (8 * (2 : ℝ)) = -(-(1 / 16 : ℝ)) by norm_num, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 15 / 16) hneg
      linarith [show (15 / 16 : ℝ)⁻¹ = 16 / 15 by norm_num]
    linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
  · -- At `a = fun _ => 1`, `T0(a) = 1 ≠ 0`, so `pointMult T0 a = 0 ≤ 1/4`, hence `|badPoints| ≥ 1`.
    simp only [Nat.cast_ofNat, Nat.cast_one, hq]
    rw [hsqrt]
    have hpow : (2 : ℝ) ^ (-((200 : ℝ) / 50)) = (1 / 16 : ℝ) := by
      rw [show -((200 : ℝ) / 50) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hpow]
    let a1 : Fin 2 → K := fun _ => 1
    have ha1 : a1 ∈ badPoints c 1 ((1 : ℝ) / (2 * (2 : ℝ))) := by
      rw [badPoints, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨0, ?_, ?_⟩⟩
      · rw [DepthFiveCircuit.mem_highRankTerms_iff]; simp [c, hrank]
      · refine ⟨0, ?_, by norm_num⟩
        have hne : MvPolynomial.eval a1 (c.lowerPoly 0) ≠ 0 := by
          simp only [DepthFiveCircuit.lowerPoly_eq_polynomial, c, AffineProdTerm.polynomial_eq_prod,
            AffineForm.polynomial_eq_sum, T0, a1, map_add, map_mul, eval_C, eval_X,
            Fin.prod_univ_two, Fin.sum_univ_two]
          simp
        have hle0 : pointMult (c.lowerPoly 0) a1 ≤ (0 : ℕ∞) := by
          by_contra hgt
          have h1 : (1 : ℕ∞) ≤ pointMult (c.lowerPoly 0) a1 := by
            cases hpm : pointMult (c.lowerPoly 0) a1 with
            | top => exact le_top
            | coe m =>
              rw [hpm] at hgt
              have hm : 0 < m := by
                by_contra h0
                exact hgt (by exact_mod_cast Nat.le_of_not_lt h0)
              exact_mod_cast hm
          have hv := vanishesWithMult_iff.mp
            ((vanishesWithMult_iff_le_pointMult _ a1 1).mpr h1) 0 (Nat.zero_lt_one) Fin.elim0
          simp only [iteratedPDeriv_zero, one_apply_eq_self] at hv
          exact hne hv
        exact eq_bot_iff.mpr hle0
    have hcard_ge : 1 ≤ (badPoints c 1 ((1 : ℝ) / (2 * (2 : ℝ)))).card :=
      Finset.card_pos.mpr ⟨a1, ha1⟩
    have hcard_tot : (Fintype.card (Fin 2 → K) : ℝ) = 4 := by
      rw [Fintype.card_fun, hq, Fintype.card_fin]
      norm_num
    rw [hcard_tot]
    have hR : (1 : ℝ) ≤ ((badPoints c 1 ((1 : ℝ) / (2 * (2 : ℝ)))).card : ℝ) := by
      exact_mod_cast hcard_ge
    linarith

/-- **Repaired Corollary 4.6** (`main.tex:292-301`): under the corrected lower bound
$2^{3\sqrt{d}/100} \le \exp(\tau / (8 q))$ and $\mathrm{size}(C) \le 2^{\sqrt{d}/100}$, we have
$|\mathcal{E}(C)| \le 2^{-\sqrt{d}/50} \cdot q^n$. -/
theorem card_badPoints_le_of_exp_ge [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) {d τ : ℕ}
    (hsize : (c.size : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100))
    (hexp : (2 : ℝ) ^ (3 * Real.sqrt (d : ℝ) / 100) ≤
      Real.exp ((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) :
    ((badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ) ≤
      (2 : ℝ) ^ (-(Real.sqrt (d : ℝ) / 50)) * (Fintype.card (σ → K) : ℝ) := by
  have h1 := card_badPoints_le c τ
  have hlow : (c.lower : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100) := by
    have hnat : c.lower ≤ c.size := by rw [DepthFiveCircuit.size_eq_add]; omega
    exact (Nat.cast_le.mpr hnat).trans hsize
  have hinv : Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) ≤
      (2 : ℝ) ^ (-(3 * Real.sqrt (d : ℝ) / 100)) := by
    rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hexp
  have hmul : (c.lower : ℝ) * Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) ≤
      (2 : ℝ) ^ (-(Real.sqrt (d : ℝ) / 50)) := by
    calc (c.lower : ℝ) * Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ))))
        ≤ (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100) * (2 : ℝ) ^ (-(3 * Real.sqrt (d : ℝ) / 100)) :=
          mul_le_mul hlow hinv (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100 + -(3 * Real.sqrt (d : ℝ) / 100)) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-(Real.sqrt (d : ℝ) / 50)) := by congr 1; ring
  exact h1.trans (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _))

end HighRankMultiplicity

/-! ### Pruning (Claim 4.9) and complexity upper bound (Claim 4.10, Lemma 4.8, Remark 4.11) -/

section CircuitUpperBound

variable {σ K : Type*}

private theorem vanishesWithMult_prod_sub [CommRing K] {ι : Type*} (s : Finset ι)
    (f g : ι → MvPolynomial σ K) {a : σ → K} {t : ℕ}
    (hdiff : ∀ i ∈ s, VanishesWithMult (f i - g i) a t) :
    VanishesWithMult (∏ i ∈ s, f i - ∏ i ∈ s, g i) a t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self]
    exact vanishesWithMult_zero_poly a t
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hsplit : f x * ∏ i ∈ s, f i - g x * ∏ i ∈ s, g i =
        (f x - g x) * (∏ i ∈ s, f i) + (∏ i ∈ s, f i - ∏ i ∈ s, g i) * g x := by ring
    rw [hsplit]
    exact vanishesWithMult_add
      (vanishesWithMult_mul (hdiff x (Finset.mem_insert_self x s)))
      (vanishesWithMult_mul (ih fun i hi => hdiff i (Finset.mem_insert_of_mem hi)))

private theorem vanishesWithMult_sum [CommSemiring K] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) {a : σ → K} {t : ℕ}
    (hf : ∀ i ∈ s, VanishesWithMult (f i) a t) :
    VanishesWithMult (∑ i ∈ s, f i) a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesWithMult_zero_poly a t
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact vanishesWithMult_add (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Claim 4.9** (`main.tex:353-355`): if every point of `S` lies outside `badPoints c τ (k : ℝ)`
(so every high-rank term vanishes with multiplicity `> k` on `S`), then pruning high-rank terms
does not change the complexity measure of any upper product gate `c.upperPoly t`. -/
theorem evalShiftedPartialMeasure_prune_eq [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) {τ k l : ℕ} {S : Finset (σ → K)}
    (hS : Disjoint S (badPoints c τ (k : ℝ))) (t : Fin c.upper) :
    evalShiftedPartialMeasure k l S (c.upperPoly t) =
      evalShiftedPartialMeasure k l S ((c.prune τ).upperPoly t) := by
  classical
  have hvan_upper : ∀ a ∈ S,
      VanishesWithMult (c.upperPoly t - (c.prune τ).upperPoly t) a (k + 1) := by
    intro a ha
    rw [DepthFiveCircuit.upperPoly_eq_prod, DepthFiveCircuit.prune_upperPoly_eq_prod]
    refine vanishesWithMult_prod_sub Finset.univ _ _ fun u _ => ?_
    rw [DepthFiveCircuit.middlePoly_eq_sum, DepthFiveCircuit.prune_middlePoly_eq_sum,
      ← Finset.sum_sub_distrib]
    refine vanishesWithMult_sum Finset.univ _ fun i _ => ?_
    by_cases hle : (c.lowerTerm i).rank ≤ τ
    · simp only [hle, ↓reduceIte, sub_self]
      exact vanishesWithMult_zero_poly a (k + 1)
    · simp only [hle, ↓reduceIte, map_zero, zero_mul, sub_zero]
      rw [mul_comm]
      refine vanishesWithMult_mul ?_
      refine vanishesWithMult_of_not_hasLowPointMult ?_
      intro hlow
      have ha_bad : a ∈ badPoints c τ (k : ℝ) :=
        (mem_badPoints_iff c τ (k : ℝ) a).mpr
          ⟨i, (DepthFiveCircuit.mem_highRankTerms_iff c τ i).mpr (Nat.lt_of_not_ge hle), hlow⟩
      exact Finset.disjoint_left.mp hS ha ha_bad
  -- Hence `evalOnSet S` agrees on all `l`-shifted `k`-th partial derivatives of `c.upperPoly t`
  -- and `(c.prune τ).upperPoly t`.
  have heq_sub : Submodule.map (evalOnSet S) (shiftedPartialsSpace k l (c.upperPoly t)) =
      Submodule.map (evalOnSet S) (shiftedPartialsSpace k l ((c.prune τ).upperPoly t)) := by
    rw [shiftedPartialsSpace_eq_span, shiftedPartialsSpace_eq_span, Submodule.map_span,
      Submodule.map_span]
    congr 1
    ext v
    have hgen : ∀ (μ : σ →₀ ℕ) (α : Fin k → σ),
        evalOnSet S (monomial μ 1 * iteratedPDeriv α (c.upperPoly t)) =
          evalOnSet S (monomial μ 1 * iteratedPDeriv α ((c.prune τ).upperPoly t)) := by
      intro μ α
      funext a
      simp only [evalOnSet_apply, map_mul]
      congr 1
      have h0 := vanishesWithMult_iff.mp (hvan_upper a.1 a.2) k (Nat.lt_succ_self k) α
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact h0
    constructor
    · rintro ⟨_, ⟨μ, α, hμ, rfl⟩, rfl⟩
      exact ⟨_, ⟨μ, α, hμ, rfl⟩, (hgen μ α).symm⟩
    · rintro ⟨_, ⟨μ, α, hμ, rfl⟩, rfl⟩
      exact ⟨_, ⟨μ, α, hμ, rfl⟩, hgen μ α⟩
  rw [evalShiftedPartialMeasure_eq, evalShiftedPartialMeasure_eq, heq_sub]

/-- **Factor-merging lemma** (first half of Claim 4.10): given `u` factors `F i` with formal
degree bounds `degs i` summing to `≤ D`, where every factor satisfies
`AgreesWithLowDegDerivs ((q-1)*τ)` whenever `degs i > τ` and `totalDegree ≤ degs i` whenever
`degs i ≤ τ`, we can merge pairs of factors with `degs ≤ τ/2` to rewrite `∏ F` as a product of
`M ≤ 2*D/τ + 1` factors, each satisfying `AgreesWithLowDegDerivs ((q-1)*τ)`. -/
private theorem merge_factors_low_deg [Field K] [Fintype K] {τ D : ℕ} (hτ : 0 < τ) :
    ∀ (u : ℕ) (F : Fin u → MvPolynomial σ K) (degs : Fin u → ℕ),
      (∑ i : Fin u, degs i ≤ D) →
      (∀ i, degs i ≤ τ → (F i).totalDegree ≤ degs i) →
      (∀ i, AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) (F i)) →
      ∃ (M : ℕ) (G : Fin M → MvPolynomial σ K),
        M ≤ 2 * D / τ + 1 ∧
        (∏ i : Fin u, F i = ∏ j : Fin M, G j) ∧
        (∀ j, AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) (G j)) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro F degs hsum hdeg hlow
    -- Check if there exist two distinct indices with `degs ≤ τ / 2`.
    by_cases hex : ∃ i j : Fin u, i ≠ j ∧ degs i ≤ τ / 2 ∧ degs j ≤ τ / 2
    · obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hex
      have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i₀
      -- Build an equivalence from `Fin (u - 1)` to `Finset.univ.erase j₀` (keeping `i₀`,
      -- replacing `F i₀` by `F i₀ * F j₀` and `degs i₀` by `degs i₀ + degs j₀`).
      have hcard : (Finset.univ.erase j₀).card = u - 1 := by simp [Finset.card_erase_of_mem]
      let e : Fin (u - 1) ≃ (Finset.univ.erase j₀) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      let F' : Fin (u - 1) → MvPolynomial σ K := fun x =>
        if (e x).1 = i₀ then F i₀ * F j₀ else F (e x).1
      let degs' : Fin (u - 1) → ℕ := fun x =>
        if (e x).1 = i₀ then degs i₀ + degs j₀ else degs (e x).1
      have hi₀_mem : i₀ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
      let x₀ : Fin (u - 1) := e.symm ⟨i₀, hi₀_mem⟩
      have hx₀ : (e x₀).1 = i₀ := by simp [x₀]
      have hbij_mem : ∀ x ∈ Finset.univ.erase x₀, (e x).1 ∈ (Finset.univ.erase j₀).erase i₀ := by
        intro x hx
        have hne : (e x).1 ≠ i₀ := fun heq =>
          (Finset.mem_erase.mp hx).1 (e.injective (Subtype.ext (heq.trans hx₀.symm)))
        exact Finset.mem_erase.mpr ⟨hne, (e x).2⟩
      have hbij_surj : ∀ k ∈ (Finset.univ.erase j₀).erase i₀,
          ∃ x, ∃ (_ : x ∈ Finset.univ.erase x₀), (e x).1 = k := by
        intro k hk
        have hk' := Finset.mem_erase.mp hk
        refine ⟨e.symm ⟨k, hk'.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
        intro h
        have hval : (e (e.symm ⟨k, hk'.2⟩)).1 = (e x₀).1 := congrArg (fun x => (e x).1) h
        rw [Equiv.apply_symm_apply, hx₀] at hval
        exact hk'.1 hval
      have hsum' : ∑ x : Fin (u - 1), degs' x ≤ D := by
        have hEq : ∑ x : Fin (u - 1), degs' x = ∑ i : Fin u, degs i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
          have h1 : degs' x₀ = degs i₀ + degs j₀ := by simp [degs', hx₀]
          have h2 : ∑ x ∈ Finset.univ.erase x₀, degs' x =
              ∑ i ∈ (Finset.univ.erase j₀).erase i₀, degs i :=
            Finset.sum_bij (fun x _ => (e x).1) hbij_mem
              (fun _ _ _ _ h => e.injective (Subtype.ext h)) hbij_surj
              (fun x hx => by
                have hne := (Finset.mem_erase.mp (hbij_mem x hx)).1
                simp [degs', hne])
          rw [h1, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ hi₀_mem]
          omega
        exact hEq.le.trans hsum
      have hprod' : ∏ x : Fin (u - 1), F' x = ∏ i : Fin u, F i := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)]
        have h1 : F' x₀ = F i₀ * F j₀ := by simp [F', hx₀]
        have h2 : ∏ x ∈ Finset.univ.erase x₀, F' x =
            ∏ i ∈ (Finset.univ.erase j₀).erase i₀, F i :=
          Finset.prod_bij (fun x _ => (e x).1) hbij_mem
            (fun _ _ _ _ h => e.injective (Subtype.ext h)) hbij_surj
            (fun x hx => by
              have hne := (Finset.mem_erase.mp (hbij_mem x hx)).1
              simp [F', hne])
        rw [h1, h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ hi₀_mem]
        ring
      have hdeg' : ∀ x : Fin (u - 1), degs' x ≤ τ → (F' x).totalDegree ≤ degs' x := by
        intro x hx
        simp only [F', degs'] at hx ⊢
        split_ifs at hx ⊢ with heq
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          exact add_le_add (hdeg i₀ (by omega)) (hdeg j₀ (by omega))
        · exact hdeg (e x).1 hx
      have hlow' : ∀ x : Fin (u - 1), AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) (F' x) := by
        intro x
        simp only [F']
        split_ifs with heq
        · refine agreesWithLowDegDerivs_of_totalDegree_le ?_
          have hmul : (F i₀ * F j₀).totalDegree ≤ τ :=
            (MvPolynomial.totalDegree_mul _ _).trans
              ((add_le_add (hdeg i₀ (by omega)) (hdeg j₀ (by omega))).trans (by omega))
          exact hmul.trans (Nat.le_mul_of_pos_left τ (by omega))
        · exact hlow (e x).1
      obtain ⟨M, G, hM, hprodG, hlowG⟩ := ih (u - 1) (by omega) F' degs' hsum' hdeg' hlow'
      exact ⟨M, G, hM, hprod'.symm.trans hprodG, hlowG⟩
    · -- At most one index has `degs i ≤ τ / 2`, so `u ≤ 2 * D / τ + 1`.
      push Not at hex
      have hsmall : (Finset.univ.filter fun i : Fin u => degs i ≤ τ / 2).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hne
        exact absurd (Finset.mem_filter.mp hj).2
          (not_le.mpr (hex i j hne (Finset.mem_filter.mp hi).2))
      have hbig : u - 1 ≤ (Finset.univ.filter fun i : Fin u => ¬ degs i ≤ τ / 2).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin u)))
          (fun i => degs i ≤ τ / 2)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        omega
      have hsum_big : (u - 1) * (τ / 2 + 1) ≤ D := by
        calc (u - 1) * (τ / 2 + 1)
            ≤ (Finset.univ.filter fun i : Fin u => ¬ degs i ≤ τ / 2).card * (τ / 2 + 1) :=
              Nat.mul_le_mul_right _ hbig
          _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin u => ¬ degs i ≤ τ / 2), (τ / 2 + 1) := by
              simp
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin u => ¬ degs i ≤ τ / 2), degs i := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnot := (Finset.mem_filter.mp hi).2
              omega
          _ ≤ ∑ i : Fin u, degs i :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ D := hsum
      have hu_bound : u ≤ 2 * D / τ + 1 := by
        have hmul : (u - 1) * τ ≤ 2 * D := by
          have h2 : τ ≤ 2 * (τ / 2 + 1) := by omega
          calc (u - 1) * τ ≤ (u - 1) * (2 * (τ / 2 + 1)) := Nat.mul_le_mul_left _ h2
            _ = 2 * ((u - 1) * (τ / 2 + 1)) := by ring
            _ ≤ 2 * D := Nat.mul_le_mul_left 2 hsum_big
        have hdiv : u - 1 ≤ 2 * D / τ := (Nat.le_div_iff_mul_le hτ).mpr hmul
        omega
      exact ⟨u, F, hu_bound, rfl, hlow⟩

private noncomputable def applyListDeriv [CommSemiring K] :
    List σ → MvPolynomial σ K → MvPolynomial σ K
  | [], P => P
  | v :: vs, P => pderiv v (applyListDeriv vs P)

private theorem applyListDeriv_eq_iteratedPDeriv [CommSemiring K] (l : List σ)
    (P : MvPolynomial σ K) :
    applyListDeriv l P = iteratedPDeriv (fun j : Fin l.length => l.get j) P := by
  induction l with
  | nil => simp [applyListDeriv, iteratedPDeriv_zero]
  | cons v vs ih =>
    simp only [applyListDeriv, List.length_cons, iteratedPDeriv_succ_apply, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero]
    rw [ih]
    rfl

private theorem exists_lowDeg_of_agreesWithLowDegDerivs_list [CommSemiring K] {D : ℕ}
    {P : MvPolynomial σ K} (hP : AgreesWithLowDegDerivs D P) (l : List σ) :
    ∃ Q : MvPolynomial σ K,
      Q.totalDegree ≤ D ∧
        ∀ a : σ → K, MvPolynomial.eval a Q = MvPolynomial.eval a (applyListDeriv l P) := by
  rw [applyListDeriv_eq_iteratedPDeriv]
  exact hP l.length (fun j => l.get j)

private def derivListOfFun {k M : ℕ} (α : Fin k → σ) (φ : Fin k → Fin M) (i : Fin M) : List σ :=
  (List.finRange k).filterMap fun j => if φ j = i then some (α j) else none

private theorem derivListOfFun_nil {M : ℕ} (α : Fin 0 → σ) (φ : Fin 0 → Fin M) (i : Fin M) :
    derivListOfFun α φ i = [] := rfl

private theorem derivListOfFun_cons {k M : ℕ} (α : Fin (k + 1) → σ) (i₀ : Fin M)
    (ψ : Fin k → Fin M) (i : Fin M) :
    derivListOfFun α (Fin.cons (α := fun _ => Fin M) i₀ ψ) i =
      if i₀ = i then α 0 :: derivListOfFun (Fin.tail α) ψ i
      else derivListOfFun (Fin.tail α) ψ i := by
  unfold derivListOfFun
  rw [List.finRange_succ, List.filterMap_cons, Fin.cons_zero]
  have hmap : List.filterMap
      (fun j : Fin (k + 1) =>
        if Fin.cons (α := fun _ => Fin M) i₀ ψ j = i then some (α j) else none)
      (List.map Fin.succ (List.finRange k)) =
      List.filterMap (fun j : Fin k => if ψ j = i then some (Fin.tail α j) else none)
        (List.finRange k) := by
    rw [List.filterMap_map]
    congr 1
  rw [hmap]
  by_cases h : i₀ = i <;> simp [h]

private theorem derivListOfFun_eq_nil_of_not_mem {k M : ℕ} (α : Fin k → σ) (φ : Fin k → Fin M)
    {i : Fin M} (hi : i ∉ Finset.univ.image φ) : derivListOfFun α φ i = [] := by
  unfold derivListOfFun
  rw [List.filterMap_eq_nil_iff]
  intro j _
  have hne : φ j ≠ i := fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
  simp [hne]

private theorem iteratedPDeriv_prod_eq_sum_fun [CommSemiring K] {M : ℕ}
    (G : Fin M → MvPolynomial σ K) :
    ∀ (k : ℕ) (α : Fin k → σ),
      iteratedPDeriv α (∏ i : Fin M, G i) =
        ∑ φ : Fin k → Fin M, ∏ i : Fin M, applyListDeriv (derivListOfFun α φ i) (G i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro α
    rw [iteratedPDeriv_zero, one_apply_eq_self]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin M)) = {Fin.elim0} := by
      ext φ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    rfl
  | succ k ih =>
    intro α
    rw [iteratedPDeriv_succ_apply, ih (Fin.tail α), map_sum]
    have hstep : ∀ ψ : Fin k → Fin M,
        pderiv (α 0) (∏ i : Fin M, applyListDeriv (derivListOfFun (Fin.tail α) ψ i) (G i)) =
          ∑ i₀ : Fin M, ∏ i : Fin M,
            applyListDeriv (derivListOfFun α (Fin.cons (α := fun _ => Fin M) i₀ ψ) i) (G i) := by
      intro ψ
      rw [pderiv_finset_prod_local]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), mul_comm]
      congr 1
      · rw [derivListOfFun_cons]
        simp [applyListDeriv]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i₀ ≠ i := Ne.symm (Finset.ne_of_mem_erase hi)
        rw [derivListOfFun_cons]
        simp [hne]
    simp_rw [hstep]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun (φ : Fin (k + 1) → Fin M) _ => (φ 0, Fin.tail φ)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro φ₁ _ φ₂ _ h
      have h0 : φ₁ 0 = φ₂ 0 := (Prod.mk.inj h).1
      have ht : Fin.tail φ₁ = Fin.tail φ₂ := (Prod.mk.inj h).2
      funext j
      refine Fin.cases h0 (fun j' => congrFun ht j') j
    · rintro ⟨i₀, ψ⟩ _
      exact ⟨Fin.cons (α := fun _ => Fin M) i₀ ψ, Finset.mem_univ _, by simp⟩
    · intro φ _
      have hcons : Fin.cons (α := fun _ => Fin M) (φ 0) (Fin.tail φ) = φ := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rw [hcons]

/-- Iterated Leibniz rule with low-degree replacement on `σ → K`: every `k`-th order partial
derivative of `∏ i : Fin M, G i` agrees everywhere on `σ → K` with
`∑ A ∈ powersetCard (min k M) univ, c A * ∏ i ∈ univ \ A, G i` where each `c A` has total degree
at most `k * D`. -/
private theorem iteratedPDeriv_prod_agrees_sum [CommSemiring K] {M D : ℕ}
    (G : Fin M → MvPolynomial σ K) (hG : ∀ i, AgreesWithLowDegDerivs D (G i))
    {k : ℕ} (α : Fin k → σ) :
    ∃ (c : Finset (Fin M) → MvPolynomial σ K),
      (∀ A ∈ (Finset.univ : Finset (Fin M)).powersetCard (min k M), (c A).totalDegree ≤ k * D) ∧
      ∀ a : σ → K, MvPolynomial.eval a (iteratedPDeriv α (∏ i : Fin M, G i)) =
        MvPolynomial.eval a
          (∑ A ∈ (Finset.univ : Finset (Fin M)).powersetCard (min k M),
            c A * ∏ i ∈ Finset.univ \ A, G i) := by
  classical
  -- For each `φ : Fin k → Fin M`, pad `A₀ = univ.image φ` to `pad φ ∈ powersetCard (min k M) univ`.
  have hpad_ex : ∀ φ : Fin k → Fin M,
      ∃ A ∈ (Finset.univ : Finset (Fin M)).powersetCard (min k M), Finset.univ.image φ ⊆ A := by
    intro φ
    set A₀ := Finset.univ.image φ
    have hA₀_le : A₀.card ≤ min k M := le_min
      (Finset.card_image_le.trans (by simp))
      (by simpa using Finset.card_le_univ A₀)
    have hcomp : min k M - A₀.card ≤ (Finset.univ \ A₀).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have : min k M ≤ M := Nat.min_le_right k M
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
    have hdisj : Disjoint A₀ B := Disjoint.mono_right hBsub Finset.disjoint_sdiff
    refine ⟨A₀ ∪ B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
    omega
  choose pad hpad_mem hpad_sub using hpad_ex
  -- For each `φ`, replace `∏ i ∈ pad φ, applyListDeriv (derivListOfFun α φ i) (G i)` by `Q φ`
  -- of degree `≤ k * D`.
  have hQ_ex : ∀ φ : Fin k → Fin M,
      ∃ Q : MvPolynomial σ K,
        Q.totalDegree ≤ k * D ∧
        ∀ a : σ → K, MvPolynomial.eval a Q =
          MvPolynomial.eval a
            (∏ i ∈ pad φ, applyListDeriv (derivListOfFun α φ i) (G i)) := by
    intro φ
    have hfac : ∀ i ∈ pad φ, ∃ q : MvPolynomial σ K, q.totalDegree ≤ D ∧
        ∀ a : σ → K, MvPolynomial.eval a q =
          MvPolynomial.eval a (applyListDeriv (derivListOfFun α φ i) (G i)) :=
      fun i _ => exists_lowDeg_of_agreesWithLowDegDerivs_list (hG i) (derivListOfFun α φ i)
    choose q hqdeg hqeval using hfac
    refine ⟨∏ i ∈ (pad φ).attach, q i.1 i.2, ?_, fun a => ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ (pad φ).attach, (q i.1 i.2).totalDegree
          ≤ ∑ _i ∈ (pad φ).attach, D := Finset.sum_le_sum fun i _ => hqdeg i.1 i.2
        _ = (pad φ).card * D := by simp
        _ = min k M * D := by rw [(Finset.mem_powersetCard.mp (hpad_mem φ)).2]
        _ ≤ k * D := Nat.mul_le_mul_right D (Nat.min_le_left k M)
    · rw [map_prod, map_prod, ← Finset.prod_attach (pad φ)]
      exact Finset.prod_congr rfl fun i _ => hqeval i.1 i.2 a
  choose Q hQdeg hQeval using hQ_ex
  let c : Finset (Fin M) → MvPolynomial σ K := fun A =>
    ∑ φ ∈ Finset.univ.filter (fun φ => pad φ = A), Q φ
  refine ⟨c, ?_, ?_⟩
  · intro A _
    exact MvPolynomial.totalDegree_finsetSum_le fun φ _ => hQdeg φ
  · intro a
    rw [iteratedPDeriv_prod_eq_sum_fun G k α, map_sum, map_sum]
    -- Partition `univ : Finset (Fin k → Fin M)` by `pad φ`.
    have hpart : ∀ φ : Fin k → Fin M,
        MvPolynomial.eval a (∏ i : Fin M, applyListDeriv (derivListOfFun α φ i) (G i)) =
          MvPolynomial.eval a (Q φ * ∏ i ∈ Finset.univ \ pad φ, G i) := by
      intro φ
      have hsplit : (Finset.univ : Finset (Fin M)) = pad φ ∪ (Finset.univ \ pad φ) := by
        ext i; simp
      have hdisj : Disjoint (pad φ) (Finset.univ \ pad φ) := Finset.disjoint_sdiff
      conv_lhs => rw [hsplit, Finset.prod_union hdisj, map_mul]
      rw [map_mul, hQeval φ]
      congr 1
      refine congrArg (MvPolynomial.eval a) (Finset.prod_congr rfl fun i hi => ?_)
      have hnot : i ∉ Finset.univ.image φ := fun hmem =>
        (Finset.mem_sdiff.mp hi).2 (hpad_sub φ hmem)
      rw [derivListOfFun_eq_nil_of_not_mem α φ hnot]
      rfl
    simp_rw [hpart]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k → Fin M)))
      (t := (Finset.univ : Finset (Fin M)).powersetCard (min k M))
      (g := pad)
      (f := fun φ => MvPolynomial.eval a (Q φ * ∏ i ∈ Finset.univ \ pad φ, G i))
      (fun φ _ => hpad_mem φ)
    rw [← hfib]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [c, map_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [(Finset.mem_filter.mp hφ).2]

/-- Core complexity upper bound for a single product `∏ i : Fin M, G i` of `M` polynomials each
satisfying `AgreesWithLowDegDerivs D` on any `S ⊆ c + {0, 1}^σ`. -/
theorem evalShiftedPartialMeasure_prod_le [Field K] [Fintype σ] {M D k l : ℕ}
    (G : Fin M → MvPolynomial σ K) (hG : ∀ i, AgreesWithLowDegDerivs D (G i))
    {c : σ → K} {S : Finset (σ → K)} (hS : ∀ a ∈ S, InCubeTranslate c a) :
    evalShiftedPartialMeasure k l S (∏ i : Fin M, G i) ≤
      M.choose (min k M) * (multilinSetsLe σ (l + k * D)).card := by
  classical
  set Psets := (Finset.univ : Finset (Fin M)).powersetCard (min k M)
  set Msets := multilinSetsLe σ (l + k * D)
  let gen : Finset (Fin M) × Finset σ → (S → K) := fun p =>
    evalOnSet S ((∏ v ∈ p.2, (X v : MvPolynomial σ K)) * ∏ i ∈ Finset.univ \ p.1, G i)
  have hle : Submodule.map (evalOnSet S) (shiftedPartialsSpace k l (∏ i : Fin M, G i)) ≤
      Submodule.span K (gen '' ((Psets ×ˢ Msets : Finset _) : Set _)) := by
    rw [shiftedPartialsSpace_eq_span, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨μ, α, hμ, rfl⟩, rfl⟩
    obtain ⟨cf, hcf_deg, hcf_eval⟩ := iteratedPDeriv_prod_agrees_sum G hG α
    have heq : evalOnSet S (monomial μ 1 * iteratedPDeriv α (∏ i : Fin M, G i)) =
        ∑ A ∈ Psets, ∑ B ∈ Msets,
          (multilinCube c (monomial μ 1 * cf A)).coeff (finsetExp B) • gen (A, B) := by
      funext a
      simp only [evalOnSet_apply, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
      rw [hcf_eval a.1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [map_mul, ← mul_assoc, ← map_mul, ← eval_multilinCube_eq_on_cube c a.1 (hS a.1 a.2)]
      set H := multilinCube c (monomial μ 1 * cf A)
      have hH_mult : IsMultilinear H := isMultilinear_multilinCube c _
      have hH_deg : H.totalDegree ≤ l + k * D := by
        refine (totalDegree_multilinCube_le c _).trans ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ (hcf_deg A hA))
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq hμ
      -- Expand `H` in the multilinear monomial basis `Msets`.
      have hH_eval : MvPolynomial.eval a.1 H =
          ∑ B ∈ Msets, H.coeff (finsetExp B) *
            MvPolynomial.eval a.1 (∏ v ∈ B, (X v : MvPolynomial σ K)) := by
        conv_lhs => rw [MvPolynomial.as_sum H, map_sum]
        have hsub : H.support ⊆ Msets.image finsetExp := by
          intro ν hν
          refine Finset.mem_image.mpr
            ⟨ν.support, ?_, (eq_finsetExp_of_le_one (hH_mult.le_one hν)).symm⟩
          rw [mem_multilinSetsLe]
          have h1 := (MvPolynomial.le_totalDegree hν).trans hH_deg
          have h2 : ν.support.card = ν.sum (fun _ e => e) := by
            have := finsetExp_sum ν.support
            rw [← eq_finsetExp_of_le_one (hH_mult.le_one hν)] at this
            exact this.symm
          omega
        rw [Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun x _ y _ h => finsetExp_injective h)]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [prod_X_eq_monomial_finsetExp, eval_monomial, eval_monomial, one_mul]
        · intro ν _ hν
          rw [MvPolynomial.notMem_support_iff.mp hν, map_zero, map_zero]
      rw [hH_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [mul_assoc]
    rw [heq]
    refine Submodule.sum_mem _ fun A hA => Submodule.sum_mem _ fun B hB =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(A, B), ?_, rfl⟩)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hA, hB⟩)
  rw [evalShiftedPartialMeasure_eq]
  have hcard : (Psets ×ˢ Msets).card = M.choose (min k M) * Msets.card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc Module.finrank K (Submodule.map (evalOnSet S) (shiftedPartialsSpace k l (∏ i : Fin M, G i)))
      ≤ Module.finrank K (Submodule.span K (gen '' ((Psets ×ˢ Msets : Finset _) : Set _))) :=
        Submodule.finrank_mono hle
    _ ≤ ((Psets ×ˢ Msets).image gen).card := by
        rw [← Finset.coe_image]
        have hfin := finrank_span_le_card (R := K)
          ((((Psets ×ˢ Msets).image gen : Finset (S → K)) : Set (S → K)))
        have htf : ((((Psets ×ˢ Msets).image gen : Finset (S → K)) : Set (S → K))).toFinset =
            (Psets ×ˢ Msets).image gen := by ext x; simp
        rwa [htf] at hfin
    _ ≤ (Psets ×ˢ Msets).card := Finset.card_image_le
    _ = M.choose (min k M) * Msets.card := hcard

private theorem choose_min_le_choose {M Mmax k : ℕ} (hM : M ≤ Mmax) (hk : k ≤ Mmax) :
    M.choose (min k M) ≤ Mmax.choose k := by
  by_cases h : k ≤ M
  · rw [min_eq_left h]
    exact Nat.choose_le_choose k hM
  · rw [min_eq_right (Nat.le_of_not_ge h), Nat.choose_self]
    exact Nat.choose_pos hk

private theorem card_multilinSetsLe_le_mul_choose (σ : Type*) [Fintype σ] {t : ℕ}
    (ht : t ≤ Fintype.card σ / 2) :
    (multilinSetsLe σ t).card ≤ (Fintype.card σ + 1) * (Fintype.card σ).choose t := by
  rw [card_multilinSetsLe]
  refine (sum_choose_le_mul_choose (by omega)).trans ?_
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Claim 4.10** (`main.tex:356-359`): for any active upper product gate `t` (`c.outCoeff t ≠ 0`)
of a circuit of formal degree `≤ 2 * d`, after pruning high-rank terms we have
`Γ_{k,ℓ,S}((c.prune τ).upperPoly t) ≤ choose (4d/τ + 1) k * (n + 1) * choose n (l + k * τ * q)`.
-/
theorem evalShiftedPartialMeasure_prune_upperPoly_le [Field K] [Fintype K] [Fintype σ]
    (c : DepthFiveCircuit K σ) {d τ k l : ℕ} (hτ : 0 < τ)
    (hdeg : c.HasFormalDegreeLe (2 * d))
    (hk : k ≤ 4 * d / τ + 1)
    (hl : l + k * τ * Fintype.card K ≤ Fintype.card σ / 2)
    {center : σ → K} {S : Finset (σ → K)} (hS : ∀ a ∈ S, InCubeTranslate center a)
    {t : Fin c.upper} (ht : c.outCoeff t ≠ 0) :
    evalShiftedPartialMeasure k l S ((c.prune τ).upperPoly t) ≤
      (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
        (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
  classical
  obtain ⟨degs, hmid, hout⟩ := c.prune_hasFormalDegreeLe hdeg τ
  let F : Fin (c.upperArity t) → MvPolynomial σ K :=
    fun a => (c.prune τ).middlePoly (c.upperInputs t a)
  let dF : Fin (c.upperArity t) → ℕ := fun a => degs (c.upperInputs t a)
  have hsum : ∑ a : Fin (c.upperArity t), dF a ≤ 2 * d := hout t ht
  have hFdeg : ∀ a, dF a ≤ τ → (F a).totalDegree ≤ dF a := by
    intro a _
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    by_cases hcoeff : (c.prune τ).middleCoeff (c.upperInputs t a) i = 0
    · simp [hcoeff]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact ((c.lowerTerm i).totalDegree_polynomial_le).trans (hmid (c.upperInputs t a) i hcoeff)
  have hFlow : ∀ a, AgreesWithLowDegDerivs ((Fintype.card K - 1) * τ) (F a) :=
    fun a => agreesWithLowDegDerivs_prune_middlePoly c τ (c.upperInputs t a)
  obtain ⟨M, G, hM, hprod, hGlow⟩ := merge_factors_low_deg hτ (c.upperArity t) F dF hsum hFdeg hFlow
  have hM' : M ≤ 4 * d / τ + 1 := by
    simpa [show 2 * (2 * d) = 4 * d by ring] using hM
  have hmeas := evalShiftedPartialMeasure_prod_le G hGlow hS (k := k) (l := l)
  have hup : (c.prune τ).upperPoly t = ∏ j : Fin M, G j := hprod
  rw [hup]
  have hmono_deg : l + k * ((Fintype.card K - 1) * τ) ≤ l + k * τ * Fintype.card K := by
    have : k * ((Fintype.card K - 1) * τ) ≤ k * τ * Fintype.card K := by
      calc k * ((Fintype.card K - 1) * τ) = k * τ * (Fintype.card K - 1) := by ring
        _ ≤ k * τ * Fintype.card K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have hmono_card : (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card ≤
      (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
    Finset.card_le_card fun A hA => by
      rw [mem_multilinSetsLe] at hA ⊢
      exact hA.trans hmono_deg
  calc evalShiftedPartialMeasure k l S (∏ j : Fin M, G j)
      ≤ M.choose (min k M) * (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card := hmeas
    _ ≤ (4 * d / τ + 1).choose k * (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
        Nat.mul_le_mul (choose_min_le_choose hM' hk) hmono_card
    _ ≤ (4 * d / τ + 1).choose k *
          ((Fintype.card σ + 1) * (Fintype.card σ).choose (l + k * τ * Fintype.card K)) :=
        Nat.mul_le_mul_left _ (card_multilinSetsLe_le_mul_choose σ hl)
    _ = (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by ring

/-- **Lemma 4.8** (`main.tex:335-340`): for a depth-5 circuit `c` of formal degree `≤ 2 * d` over
`𝔽_q`, if `S ⊆ (center + {0, 1}^σ) \ badPoints c τ k`, `k ≤ 4d/τ + 1`, and `l + k * τ * q ≤ n / 2`,
then `Γ_{k,ℓ,S}(c) ≤ c.size * choose (4d/τ + 1) k * (n + 1) * choose n (l + k * τ * q)`. -/
theorem evalShiftedPartialMeasure_circuit_le [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) {d τ k l : ℕ} (hτ : 0 < τ)
    (hdeg : c.HasFormalDegreeLe (2 * d))
    (hk : k ≤ 4 * d / τ + 1)
    (hl : l + k * τ * Fintype.card K ≤ Fintype.card σ / 2)
    {center : σ → K} {S : Finset (σ → K)}
    (hScube : ∀ a ∈ S, InCubeTranslate center a)
    (hSdisj : Disjoint S (badPoints c τ (k : ℝ))) :
    evalShiftedPartialMeasure k l S c.polynomial ≤
      c.size * (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
        (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
  rw [DepthFiveCircuit.polynomial_eq_sum]
  refine (evalShiftedPartialMeasure_sum_le Finset.univ k l S _).trans ?_
  have hterm : ∀ t : Fin c.upper,
      evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t) ≤
        (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
    intro t
    by_cases ht : c.outCoeff t = 0
    · simp [ht, evalShiftedPartialMeasure_zero]
    · have hsmul : C (c.outCoeff t) * c.upperPoly t = c.outCoeff t • c.upperPoly t := by
        rw [smul_eq_C_mul]
      rw [hsmul]
      refine (evalShiftedPartialMeasure_smul_le k l S _ _).trans ?_
      rw [evalShiftedPartialMeasure_prune_eq c hSdisj t]
      exact evalShiftedPartialMeasure_prune_upperPoly_le c hτ hdeg hk hl hScube ht
  calc ∑ t : Fin c.upper, evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t)
      ≤ ∑ _t : Fin c.upper, (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = c.upper * ((4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K)) := by simp
    _ ≤ c.size * ((4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K)) :=
        Nat.mul_le_mul_right _ (show c.upper ≤ c.lower + c.middle + c.upper by omega)
    _ = c.size * (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by ring

/-- **Remark 4.11** (`main.tex:416-427`): for a (possibly non-homogeneous) depth-5 circuit `c`
whose level-2 product fan-ins are all at most `M` (`c.HasUpperArityLe M`), without any
formal-degree assumption, we have
`Γ_{k,ℓ,S}(c) ≤ c.size * choose M k * (n + 1) * choose n (l + k * τ * q)`. -/
theorem evalShiftedPartialMeasure_circuit_le_of_upperArityLe [Field K] [Fintype K] [Fintype σ]
    [DecidableEq σ] (c : DepthFiveCircuit K σ) {M τ k l : ℕ}
    (hM : c.HasUpperArityLe M) (hk : k ≤ M)
    (hl : l + k * τ * Fintype.card K ≤ Fintype.card σ / 2)
    {center : σ → K} {S : Finset (σ → K)}
    (hScube : ∀ a ∈ S, InCubeTranslate center a)
    (hSdisj : Disjoint S (badPoints c τ (k : ℝ))) :
    evalShiftedPartialMeasure k l S c.polynomial ≤
      c.size * M.choose k * (Fintype.card σ + 1) *
        (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
  rw [DepthFiveCircuit.polynomial_eq_sum]
  refine (evalShiftedPartialMeasure_sum_le Finset.univ k l S _).trans ?_
  have hterm : ∀ t : Fin c.upper,
      evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t) ≤
        M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
    intro t
    have hsmul : C (c.outCoeff t) * c.upperPoly t = c.outCoeff t • c.upperPoly t := by
      rw [smul_eq_C_mul]
    rw [hsmul]
    refine (evalShiftedPartialMeasure_smul_le k l S _ _).trans ?_
    rw [evalShiftedPartialMeasure_prune_eq c hSdisj t]
    have hmeas := evalShiftedPartialMeasure_prod_le
      (fun a : Fin (c.upperArity t) => (c.prune τ).middlePoly (c.upperInputs t a))
      (fun a => agreesWithLowDegDerivs_prune_middlePoly c τ (c.upperInputs t a))
      hScube (k := k) (l := l)
    have hmono_deg : l + k * ((Fintype.card K - 1) * τ) ≤ l + k * τ * Fintype.card K := by
      have : k * ((Fintype.card K - 1) * τ) ≤ k * τ * Fintype.card K := by
        calc k * ((Fintype.card K - 1) * τ) = k * τ * (Fintype.card K - 1) := by ring
          _ ≤ k * τ * Fintype.card K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have hmono_card : (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card ≤
        (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
      Finset.card_le_card fun A hA => by
        rw [mem_multilinSetsLe] at hA ⊢
        exact hA.trans hmono_deg
    calc evalShiftedPartialMeasure k l S
            (∏ a : Fin (c.upperArity t), (c.prune τ).middlePoly (c.upperInputs t a))
        ≤ (c.upperArity t).choose (min k (c.upperArity t)) *
            (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card := hmeas
      _ ≤ M.choose k * (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
          Nat.mul_le_mul (choose_min_le_choose (hM t) hk) hmono_card
      _ ≤ M.choose k *
            ((Fintype.card σ + 1) * (Fintype.card σ).choose (l + k * τ * Fintype.card K)) :=
          Nat.mul_le_mul_left _ (card_multilinSetsLe_le_mul_choose σ hl)
      _ = M.choose k * (Fintype.card σ + 1) *
            (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by ring
  calc ∑ t : Fin c.upper, evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t)
      ≤ ∑ _t : Fin c.upper, M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = c.upper * (M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K)) := by simp
    _ ≤ c.size * (M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K)) :=
        Nat.mul_le_mul_right _ (show c.upper ≤ c.lower + c.middle + c.upper by omega)
    _ = c.size * M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by ring

end CircuitUpperBound

end Papers.arxiv_1507_00177
