module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511 (v2), https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.Ex10Kernel
public import Papers.arxiv_1508_05511.ExampleKernels
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

import PaperLib.RingTheory.MvPowerSeries.Flatness
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.FinCases
import Papers.arxiv_1508_05511.DimOneDomains
import Papers.arxiv_1508_05511.Examples
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Intended-Domain Power Series Witness for Example 11 (`arXiv:1508.05511` `v1`)

Formalizes the formal power series target ring `A' = K⟦x₁, x₂⟧ / (x₁² - x₂³)` for
Example 11 (`main.tex:365-370`):

* `ex10LocalToPowerSeries`, `ex10LocalToPowerSeries_regularAlgebraMap`: embeds `ex10LocalRing`
  into `ex10PowerSeriesRing K` and proves the morphism is regular (`RegularAlgebraMap A A'`).
* `ex10PowerSeriesToPS`, `ex10PowerSeriesToPS_injective`, `ex10PowerSeriesRing_isDomain`:
  embeds `K⟦x₁, x₂⟧ / (x₁² - x₂³)` into `K⟦T⟧` via `(x₁, x₂) ↦ (T³, T²)`, proving it is a
  domain.
* `ex10PowerSeries_θ_algIndep`, `ex10_intended_domain_witness`: proves `θ₃ = 1 + a₁ x₂` and
  `θ₄ = 1 + a₂ x₂²` are algebraically independent units over `ex10LocalRing`, witnessing
  injectivity of `v : ex10B →ₐ[A] A'` and its extension `v₁ : ex10B₁ →ₐ[A] A'`.
* `ex10_printed_vM_ne_x2sq_y5_intended`: concrete intended-domain disproof of `v(M) = x₂² y₅`.

## Formalization notes

* `main.tex:369` (Example 11): prints `v(M) = x₂² y₅`, whereas on the intended power
  series target `A' = ℚ(a₁, a₂)⟦x₁, x₂⟧ / (x₁² - x₂³)` with `u₃ = 1 + a₁ x₂` and
  `u₄ = 1 + a₂ x₂²`, one has `v(M) ≠ x₂² y₅` (`ex10_printed_vM_ne_x2sq_y5_intended`).
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Ex10IntendedDomainWitness

private noncomputable def ex10ToPowerSeriesBase (K : Type*) [Field K] [CharZero K] :
    ex10CoordRing →+* ex10PowerSeriesRing K :=
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
  let toPS : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) K :=
    eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X
  Ideal.Quotient.lift ex10RelIdeal ((Ideal.Quotient.mk I).comp toPS) fun p hp ↦ by
    have hrel : ex10RelIdeal = Ideal.span {X 0 ^ 2 - X 1 ^ 3} := rfl
    rw [hrel, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    change Ideal.Quotient.mk I (toPS ((X 0 ^ 2 - X 1 ^ 3) * q)) = 0
    rw [map_mul, map_sub, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X',
      Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right _ (Ideal.subset_span rfl)

/-- Canonical ring map `ex10LocalRing →+* ex10PowerSeriesRing K` for any char-0 field `K`
(`main.tex:365`). -/
noncomputable def ex10LocalToPowerSeries (K : Type*) [Field K] [CharZero K] :
    ex10LocalRing →+* ex10PowerSeriesRing K :=
  IsLocalization.lift (M := ex10MaxIdeal.primeCompl) (g := ex10ToPowerSeriesBase K)
    fun ⟨s, hs⟩ ↦ by
      let I : Ideal (MvPowerSeries (Fin 2) K) :=
        Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
      let toPS : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) K :=
        eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex10RelIdeal) s
      let sw := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
      have hnot : Ideal.Quotient.mk cuspRelIdeal (sw p) ∉ cuspMaxIdeal := fun h ↦ hs h
      have hp0 : aeval (0 : Fin 2 → ℚ) (sw p) ≠ 0 := fun h0 ↦ hnot <| by
        change cuspEvalZeroHom (Ideal.Quotient.mk cuspRelIdeal (sw p)) = 0
        change aeval (0 : Fin 2 → ℚ) (sw p) = 0; exact h0
      have hp0' : aeval (0 : Fin 2 → ℚ) p ≠ 0 := fun h0 ↦ hp0 <| by
        change aeval (0 : Fin 2 → ℚ) (rename (Equiv.swap (0 : Fin 2) 1) p) = 0
        rw [aeval_rename]
        simpa [show (0 : Fin 2 → ℚ) ∘ Equiv.swap (0 : Fin 2) 1 = 0 from rfl] using h0
      have hcc (q : MvPolynomial (Fin 2) ℚ) :
          MvPowerSeries.constantCoeff (toPS q) = algebraMap ℚ K (aeval (0 : Fin 2 → ℚ) q) := by
        induction q using MvPolynomial.induction_on with
        | C _ => simp [toPS]
        | add _ _ ha hb => simp [map_add, ha, hb]
        | mul_X _ _ _ => simp [toPS, map_mul]
      change IsUnit (Ideal.Quotient.mk I (toPS p))
      exact (Ideal.Quotient.mk I).isUnit_map (MvPowerSeries.isUnit_iff_constantCoeff.mpr <|
        Ne.isUnit (by rw [hcc p]; simpa using (RingHom.injective (algebraMap ℚ K)).ne hp0'))

private lemma ex10LocalToPowerSeries_algebraMap (K : Type*) [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) ℚ) :
    ex10LocalToPowerSeries K (algebraMap ex10CoordRing ex10LocalRing
        (Ideal.Quotient.mk ex10RelIdeal p : ex10CoordRing)) =
      Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3 : MvPowerSeries (Fin 2) K)})
        (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X p) := by
  let x : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal p
  change (IsLocalization.lift (M := ex10MaxIdeal.primeCompl)
      (g := ex10ToPowerSeriesBase K) _) (algebraMap ex10CoordRing ex10LocalRing x) = _
  rw [IsLocalization.lift_eq]; rfl

/-- `ex10LocalToPowerSeries K` maps `ex10LocalX1` and `ex10LocalX2` to `x₁` and `x₂`. -/
theorem ex10LocalToPowerSeries_x (K : Type*) [Field K] [CharZero K] :
    ex10LocalToPowerSeries K ex10LocalX1 =
        Ideal.Quotient.mk
          (Ideal.span {(MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3 :
            MvPowerSeries (Fin 2) K)})
          (MvPowerSeries.X 0) ∧
      ex10LocalToPowerSeries K ex10LocalX2 =
        Ideal.Quotient.mk
          (Ideal.span {(MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3 :
            MvPowerSeries (Fin 2) K)})
          (MvPowerSeries.X 1) := by
  have hx1 : ex10LocalX1 =
      algebraMap ex10CoordRing ex10LocalRing (Ideal.Quotient.mk ex10RelIdeal (X 0)) := rfl
  have hx2 : ex10LocalX2 =
      algebraMap ex10CoordRing ex10LocalRing (Ideal.Quotient.mk ex10RelIdeal (X 1)) := rfl
  refine ⟨?_, ?_⟩
  · rw [hx1, ex10LocalToPowerSeries_algebraMap, eval₂Hom_X']
  · rw [hx2, ex10LocalToPowerSeries_algebraMap, eval₂Hom_X']

private noncomputable def ex10MvPStoPS (K : Type*) [Field K] :
    MvPowerSeries (Fin 2) K →ₐ[K] PowerSeries K :=
  MvPowerSeries.substAlgHom (a := ![(PowerSeries.X : PowerSeries K) ^ 3, PowerSeries.X ^ 2])
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i
      · change PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries K) = 0
        simp [PowerSeries.constantCoeff_X]
      · change PowerSeries.constantCoeff (PowerSeries.X ^ 2 : PowerSeries K) = 0
        simp [PowerSeries.constantCoeff_X])

private lemma ex10MvPStoPS_X (K : Type*) [Field K] (i : Fin 2) :
    ex10MvPStoPS K (MvPowerSeries.X i) = ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] i :=
  MvPowerSeries.substAlgHom_X _ i

private lemma ex10MvPStoPS_ker_eq (K : Type*) [Field K] :
    RingHom.ker (ex10MvPStoPS K).toRingHom =
      Ideal.span {(MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3 : MvPowerSeries (Fin 2) K)} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
  · intro g hg
    change ex10MvPStoPS K g = 0 at hg
    let q : MvPowerSeries (Fin 2) K := fun e ↦
      ∑ s ∈ Finset.range (e 1 / 3 + 1),
        MvPowerSeries.coeff (Finsupp.single 0 (e 0 + 2 * (s + 1)) +
          Finsupp.single 1 (e 1 - 3 * s)) g
    let r : MvPowerSeries (Fin 2) K := g - (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3) * q
    have hr_ge : ∀ e : Fin 2 →₀ ℕ, 2 ≤ e 0 → MvPowerSeries.coeff e r = 0 := fun e he ↦ by
      classical
      have hx0 : MvPowerSeries.coeff e (q * MvPowerSeries.X 0 ^ 2) =
          MvPowerSeries.coeff (e - Finsupp.single 0 2) q := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial,
          ite_eq_left (Finsupp.le_def.mpr fun i ↦ by fin_cases i <;> simp [he]), mul_one]
      have hx1 : MvPowerSeries.coeff e (q * MvPowerSeries.X 1 ^ 3) =
          if 3 ≤ e 1 then MvPowerSeries.coeff (e - Finsupp.single 1 3) q else 0 := by
        have hle : Finsupp.single (1 : Fin 2) 3 ≤ e ↔ 3 ≤ e 1 :=
          ⟨fun h ↦ by simpa using h 1,
            fun h ↦ Finsupp.le_def.mpr fun i ↦ by fin_cases i <;> simp [h]⟩
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, mul_one]
        simp only [hle]
      have hq0 : MvPowerSeries.coeff (e - Finsupp.single 0 2) q =
          MvPowerSeries.coeff e g + ∑ s ∈ Finset.range (e 1 / 3),
            MvPowerSeries.coeff (Finsupp.single 0 (e 0 + 2 * (s + 1)) +
              Finsupp.single 1 (e 1 - 3 * (s + 1))) g := by
        rw [MvPowerSeries.coeff_apply]; dsimp only [q]
        have he1 : (e - Finsupp.single 0 2 : Fin 2 →₀ ℕ) 1 = e 1 := by simp
        rw [he1, Finset.sum_range_succ']
        have hg0 : Finsupp.single 0 ((e - Finsupp.single 0 2 : Fin 2 →₀ ℕ) 0 + 2 * (0 + 1)) +
            Finsupp.single 1 (e 1 - 3 * 0) = e := Finsupp.ext fun i ↦ by
          fin_cases i <;> simp; omega
        rw [hg0, add_comm]; congr 1
        refine Finset.sum_congr rfl fun s _ ↦ congrArg (fun x ↦ MvPowerSeries.coeff x g) ?_
        exact Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega
      have hq1 : (if 3 ≤ e 1 then MvPowerSeries.coeff (e - Finsupp.single 1 3) q else 0) =
          ∑ s ∈ Finset.range (e 1 / 3),
            MvPowerSeries.coeff (Finsupp.single 0 (e 0 + 2 * (s + 1)) +
              Finsupp.single 1 (e 1 - 3 * (s + 1))) g := by
        by_cases h3 : 3 ≤ e 1
        · rw [ite_eq_left h3, MvPowerSeries.coeff_apply]; dsimp only [q]
          have hdiv : (e - Finsupp.single 1 3 : Fin 2 →₀ ℕ) 1 / 3 + 1 = e 1 / 3 := by simp; omega
          have he0' : (e - Finsupp.single 1 3 : Fin 2 →₀ ℕ) 0 = e 0 := by simp
          rw [hdiv, he0']
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (fun x ↦ MvPowerSeries.coeff x g) ?_
          exact Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega
        · rw [ite_eq_right h3, show e 1 / 3 = 0 by omega, Finset.range_zero, Finset.sum_empty]
      have hsub : MvPowerSeries.coeff e r = MvPowerSeries.coeff e g -
          (MvPowerSeries.coeff e (q * MvPowerSeries.X 0 ^ 2) -
            MvPowerSeries.coeff e (q * MvPowerSeries.X 1 ^ 3)) := by
        simp only [r, mul_comm _ q, map_sub, mul_sub]
      rw [hsub, hx0, hx1, hq0, hq1]; ring
    have hr_ker : ex10MvPStoPS K r = 0 := by
      have hk0 : ex10MvPStoPS K (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3) = 0 := by
        simp only [map_sub, map_pow, ex10MvPStoPS_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      dsimp only [r]; rw [map_sub, map_mul, hk0, zero_mul, sub_zero, hg]
    have hr_coeff (n : ℕ) : MvPowerSeries.coeff (Finsupp.single () n) (ex10MvPStoPS K r) = 0 := by
      rw [hr_ker, map_zero]
    have hcoeff_ev (n : ℕ) : MvPowerSeries.coeff (Finsupp.single () n) (ex10MvPStoPS K r) =
        finsum (fun d : Fin 2 →₀ ℕ ↦
          MvPowerSeries.coeff d r * (if 3 * d 0 + 2 * d 1 = n then (1 : K) else 0)) := by
      dsimp only [ex10MvPStoPS]
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
          fin_cases i
          · change PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries K) = 0
            simp [PowerSeries.constantCoeff_X]
          · change PowerSeries.constantCoeff (PowerSeries.X ^ 2 : PowerSeries K) = 0
            simp [PowerSeries.constantCoeff_X])]
      refine finsum_congr fun d ↦ ?_
      have hprod : (d.prod fun s m ↦
          (![PowerSeries.X ^ 3, PowerSeries.X ^ 2] s : PowerSeries K) ^ m) =
          PowerSeries.X ^ (3 * d 0 + 2 * d 1) := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [← pow_mul, ← pow_add, mul_comm, add_comm]
      have hcpow : MvPowerSeries.coeff (Finsupp.single () n)
          (PowerSeries.X ^ (3 * d 0 + 2 * d 1) : PowerSeries K) =
          if 3 * d 0 + 2 * d 1 = n then (1 : K) else 0 := by
        change PowerSeries.coeff n (PowerSeries.X ^ (3 * d 0 + 2 * d 1) : PowerSeries K) = _
        rw [PowerSeries.coeff_X_pow]
        split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
      rw [hprod, smul_eq_mul, hcpow]
    have hr_zero : r = 0 := by
      ext e
      by_cases he : 2 ≤ e 0
      · rw [hr_ge e he, map_zero]
      · have h01 : e 0 = 0 ∨ e 0 = 1 := by omega
        rcases h01 with h0 | h0
        · have heq : e = Finsupp.single 1 (e 1) :=
            Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0]
          have hfin := hr_coeff (2 * e 1)
          rw [hcoeff_ev, finsum_eq_single _ e] at hfin
          · simp only [h0, mul_zero, zero_add, ↓reduceIte, mul_one] at hfin; simpa using hfin
          · intro d hd; by_cases h2d : 2 ≤ d 0
            · rw [hr_ge d h2d, zero_mul]
            · rw [ite_eq_right
                  (fun h32 ↦ hd (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)),
                mul_zero]
        · have heq : e = Finsupp.single 0 1 + Finsupp.single 1 (e 1) :=
            Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0]
          have hfin := hr_coeff (2 * e 1 + 3)
          rw [hcoeff_ev, finsum_eq_single _ e] at hfin
          · simp only [h0, mul_one, add_comm 3 (2 * e 1), ↓reduceIte, mul_one] at hfin
            simpa using hfin
          · intro d hd; by_cases h2d : 2 ≤ d 0
            · rw [hr_ge d h2d, zero_mul]
            · rw [ite_eq_right
                  (fun h32 ↦ hd (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)),
                mul_zero]
    rw [Ideal.mem_span_singleton]
    exact ⟨q, sub_eq_zero.mp hr_zero⟩
  · change ex10MvPStoPS K (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3) = 0
    simp only [map_sub, map_pow, ex10MvPStoPS_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Embedding `ex10PowerSeriesRing K →ₐ[K] PowerSeries K` sending `(x₁, x₂) ↦ (T³, T²)`. -/
noncomputable def ex10PowerSeriesToPS (K : Type*) [Field K] :
    ex10PowerSeriesRing K →ₐ[K] PowerSeries K :=
  Ideal.Quotient.liftₐ _ (ex10MvPStoPS K) (ex10MvPStoPS_ker_eq K).ge

private lemma ex10PowerSeriesToPS_mk (K : Type*) [Field K] (g : MvPowerSeries (Fin 2) K) :
    ex10PowerSeriesToPS K (Ideal.Quotient.mk _ g) = ex10MvPStoPS K g := rfl

/-- `ex10PowerSeriesToPS K` is injective for every field `K`. -/
theorem ex10PowerSeriesToPS_injective (K : Type*) [Field K] :
    Function.Injective (ex10PowerSeriesToPS K) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, ← ex10MvPStoPS_ker_eq K]
  exact hx

/-- Integral domain property of `ex10PowerSeriesRing K` for every field `K` (`main.tex:365`). -/
theorem ex10PowerSeriesRing_isDomain (K : Type*) [Field K] :
    IsDomain (ex10PowerSeriesRing K) :=
  (ex10PowerSeriesToPS_injective K).isDomain (ex10PowerSeriesToPS K).toRingHom

private lemma ex10LocalRing_ringKrullDim : ringKrullDim ex10LocalRing = 1 := by
  let _ : Algebra cuspCoordRing (Polynomial ℚ) := cuspParamHom.toRingHom.toAlgebra
  have _ : FaithfulSMul cuspCoordRing (Polynomial ℚ) :=
    (faithfulSMul_iff_algebraMap_injective cuspCoordRing (Polynomial ℚ)).mpr cuspParamHom_injective
  have hx_int : IsIntegral cuspCoordRing (Polynomial.X : Polynomial ℚ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C cuspX1,
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have hcx : algebraMap cuspCoordRing (Polynomial ℚ) cuspX1 = Polynomial.X ^ 2 := by
      change cuspParamHom (Ideal.Quotient.mk cuspRelIdeal (X 0)) = _
      change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (X 0) = _; simp
    rw [hcx, sub_self]
  have _ : Algebra.IsIntegral cuspCoordRing (Polynomial ℚ) := ⟨fun p ↦ by
    induction p using Polynomial.induction_on with
    | C a =>
      have hc : Polynomial.C a = algebraMap cuspCoordRing (Polynomial ℚ)
          (algebraMap ℚ cuspCoordRing a) := by
        change Polynomial.C a = cuspParamHom (algebraMap ℚ cuspCoordRing a)
        rw [cuspParamHom.commutes]; rfl
      rw [hc]
      exact isIntegral_algebraMap
    | add _ _ hp hq => exact hp.add hq
    | monomial _ _ hp => rw [pow_succ, ← mul_assoc]; exact hp.mul hx_int⟩
  have hdim_poly : ringKrullDim (Polynomial ℚ) = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial ℚ) (Polynomial.not_isField ℚ)
  have hdim_cusp : ringKrullDim cuspCoordRing = 1 := by
    rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := cuspCoordRing)
      (S := Polynomial ℚ), hdim_poly]
  have hdim_coord : ringKrullDim ex10CoordRing = 1 :=
    (ringKrullDim_eq_of_ringEquiv ex10EquivCusp.toRingEquiv).trans hdim_cusp
  let x₁ : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (X 1)
  have hx1_ne : x₁ ≠ 0 := by
    intro h0
    apply ex10LocalX2_ne_zero
    change algebraMap ex10CoordRing ex10LocalRing x₁ = 0
    rw [h0, map_zero]
  have hx1_mem : x₁ ∈ ex10MaxIdeal := by
    change ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal (X 1)) ∈ cuspMaxIdeal
    change Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) (X 1)) ∈
      cuspMaxIdeal
    rw [renameEquiv_apply, rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
    exact cuspX_mem_cuspMaxIdeal.1
  have hbot_lt : (⊥ : Ideal ex10CoordRing) < ex10MaxIdeal :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ hx1_ne ((Ideal.mem_bot (R := ex10CoordRing)).mp (h0 ▸ hx1_mem))
  have hht_ge : 1 ≤ ex10MaxIdeal.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    simpa [Ideal.height_bot] using h
  have hht_le : (ex10MaxIdeal.height : WithBot ℕ∞) ≤ 1 := by
    rw [← hdim_coord]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  have hht_eq : ex10MaxIdeal.height = 1 :=
    le_antisymm (WithBot.coe_le_coe.mp hht_le) hht_ge
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height ex10MaxIdeal ex10LocalRing, hht_eq]
  rfl

private lemma ex10MvPStoPS_coeff (K : Type*) [Field K] (r : MvPowerSeries (Fin 2) K) (n : ℕ) :
    PowerSeries.coeff n (ex10MvPStoPS K r) =
      finsum (fun d : Fin 2 →₀ ℕ ↦
        MvPowerSeries.coeff d r * (if 3 * d 0 + 2 * d 1 = n then (1 : K) else 0)) := by
  change MvPowerSeries.coeff (Finsupp.single () n) (ex10MvPStoPS K r) = _
  dsimp only [ex10MvPStoPS]
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i
      · change PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries K) = 0
        simp [PowerSeries.constantCoeff_X]
      · change PowerSeries.constantCoeff (PowerSeries.X ^ 2 : PowerSeries K) = 0
        simp [PowerSeries.constantCoeff_X])]
  refine finsum_congr fun d ↦ ?_
  have hprod : (d.prod fun s m ↦
      (![PowerSeries.X ^ 3, PowerSeries.X ^ 2] s : PowerSeries K) ^ m) =
      PowerSeries.X ^ (3 * d 0 + 2 * d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp [← pow_mul, ← pow_add, mul_comm, add_comm]
  have hcpow : MvPowerSeries.coeff (Finsupp.single () n)
      (PowerSeries.X ^ (3 * d 0 + 2 * d 1) : PowerSeries K) =
      if 3 * d 0 + 2 * d 1 = n then (1 : K) else 0 := by
    change PowerSeries.coeff n (PowerSeries.X ^ (3 * d 0 + 2 * d 1) : PowerSeries K) = _
    rw [PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
  rw [hprod, smul_eq_mul, hcpow]

private lemma ex10PowerSeriesRing_ringKrullDim (K : Type*) [Field K] :
    ringKrullDim (ex10PowerSeriesRing K) = 1 := by
  let _ : Algebra (ex10PowerSeriesRing K) (PowerSeries K) :=
    (ex10PowerSeriesToPS K).toRingHom.toAlgebra
  have _ : FaithfulSMul (ex10PowerSeriesRing K) (PowerSeries K) :=
    (faithfulSMul_iff_algebraMap_injective (ex10PowerSeriesRing K) (PowerSeries K)).mpr
      (ex10PowerSeriesToPS_injective K)
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
  let liftEven (h : PowerSeries K) : MvPowerSeries (Fin 2) K :=
    fun e ↦ if e 0 = 0 then PowerSeries.coeff (e 1) h else 0
  have hcoeff_liftEven (h : PowerSeries K) (n : ℕ) :
      PowerSeries.coeff n (ex10MvPStoPS K (liftEven h)) =
        if Even n then PowerSeries.coeff (n / 2) h else 0 := by
    rw [ex10MvPStoPS_coeff]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : Even (m + m) := ⟨m, rfl⟩
      rw [ite_eq_left hev, finsum_eq_single _ (Finsupp.single 1 m)]
      · have h0 : (Finsupp.single (1 : Fin 2) m) 0 = 0 := by simp
        have h1 : (Finsupp.single (1 : Fin 2) m) 1 = m := by simp
        have h32 : 3 * (Finsupp.single (1 : Fin 2) m) 0 +
            2 * (Finsupp.single (1 : Fin 2) m) 1 = m + m := by
          rw [h0, h1]; omega
        rw [MvPowerSeries.coeff_apply, ite_eq_left h32, mul_one]
        simp [liftEven, show m + m = 2 * m by omega]
      · intro d hd
        by_cases hd0 : d 0 = 0
        · have hne : 3 * d 0 + 2 * d 1 ≠ m + m := fun h32 ↦ hd (Finsupp.ext fun i ↦ by
            fin_cases i <;> simp <;> omega)
          rw [ite_eq_right hne, mul_zero]
        · have hc0 : MvPowerSeries.coeff d (liftEven h) = 0 := by
            change liftEven h d = 0
            simp [liftEven, hd0]
          rw [hc0, zero_mul]
    · have hodd : ¬ Even (2 * m + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      by_cases hd0 : d 0 = 0
      · have hne : 3 * d 0 + 2 * d 1 ≠ 2 * m + 1 := by omega
        rw [ite_eq_right hne, mul_zero]
      · have hc0 : MvPowerSeries.coeff d (liftEven h) = 0 := by
          change liftEven h d = 0
          simp [liftEven, hd0]
        rw [hc0, zero_mul]
  have hX_int : IsIntegral (ex10PowerSeriesRing K) (PowerSeries.X : PowerSeries K) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk I (MvPowerSeries.X 1)),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change PowerSeries.X ^ 2 -
        ex10PowerSeriesToPS K (Ideal.Quotient.mk I (MvPowerSeries.X 1)) = 0
    rw [ex10PowerSeriesToPS_mk, ex10MvPStoPS_X]
    simp
  have _ : Algebra.IsIntegral (ex10PowerSeriesRing K) (PowerSeries K) := ⟨fun f ↦ by
    let f₀ : PowerSeries K := PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) f
    let f₁ : PowerSeries K := PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m + 1) f
    have hdecomp : f =
        algebraMap (ex10PowerSeriesRing K) (PowerSeries K) (Ideal.Quotient.mk I (liftEven f₀)) +
          PowerSeries.X * algebraMap (ex10PowerSeriesRing K) (PowerSeries K)
            (Ideal.Quotient.mk I (liftEven f₁)) := by
      ext n
      change PowerSeries.coeff n f = PowerSeries.coeff n
        (ex10MvPStoPS K (liftEven f₀) + PowerSeries.X * ex10MvPStoPS K (liftEven f₁))
      rw [map_add, hcoeff_liftEven]
      rcases n with _ | n
      · simp [f₀, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X]
      · rw [PowerSeries.coeff_succ_X_mul, hcoeff_liftEven]
        rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hev1 : Even (n + 1) := ⟨m, hm⟩
          have hodd0 : ¬ Even n := by rintro ⟨t, ht⟩; omega
          have hm2 : (n + 1) / 2 = m := by omega
          rw [ite_eq_left hev1, ite_eq_right hodd0, add_zero, hm2]
          dsimp only [f₀]
          rw [PowerSeries.coeff_mk, show 2 * m = n + 1 by omega]
        · have hodd1 : ¬ Even (n + 1) := by rintro ⟨t, ht⟩; omega
          have hev0 : Even n := ⟨m, by omega⟩
          have hm2 : n / 2 = m := by omega
          rw [ite_eq_right hodd1, ite_eq_left hev0, zero_add, hm2]
          dsimp only [f₁]
          rw [PowerSeries.coeff_mk, ← hm]
    rw [hdecomp]
    exact isIntegral_algebraMap.add (hX_int.mul isIntegral_algebraMap)⟩
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := ex10PowerSeriesRing K)
    (S := PowerSeries K)]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries K)

private lemma ex10LocalToPowerSeries_map_maximalIdeal (K : Type*) [Field K] [CharZero K] :
    let _ : IsDomain (ex10PowerSeriesRing K) := ex10PowerSeriesRing_isDomain K
    let _ : IsLocalRing (ex10PowerSeriesRing K) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    (IsLocalRing.maximalIdeal ex10LocalRing).map (ex10LocalToPowerSeries K) =
      IsLocalRing.maximalIdeal (ex10PowerSeriesRing K) := by
  intro _ _
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
  let x₀ : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (X 0)
  let x₁ : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (X 1)
  have hex10_max : ex10MaxIdeal = Ideal.span {x₀, x₁} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro y hy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex10RelIdeal) y
      let sw := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
      have hp0 : aeval (0 : Fin 2 → ℚ) (sw p) = 0 := by
        change cuspEvalZeroHom (Ideal.Quotient.mk cuspRelIdeal (sw p)) = 0
        exact hy
      have hp0' : aeval (0 : Fin 2 → ℚ) p = 0 := by
        change aeval (0 : Fin 2 → ℚ) (rename (Equiv.swap (0 : Fin 2) 1) p) = 0 at hp0
        rw [aeval_rename] at hp0
        simpa [show (0 : Fin 2 → ℚ) ∘ Equiv.swap (0 : Fin 2) 1 = 0 from rfl] using hp0
      have hc0 : p.coeff 0 = 0 := by
        have ha : ∀ q : MvPolynomial (Fin 2) ℚ, aeval (0 : Fin 2 → ℚ) q = q.coeff 0 := fun q ↦ by
          induction q using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb => rw [map_add, ha, hb]; simp [AddMonoidAlgebra.coeff_add]
          | mul_X a k _ => simp [map_mul, MvPolynomial.coeff_mul_X']
        exact (ha p).symm.trans hp0'
      have hp_mem : p ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ), X 1} := by
        rw [p.as_sum]
        refine Ideal.sum_mem _ fun d hd ↦ ?_
        have hd0 : d ≠ 0 := fun h0 ↦ Finsupp.mem_support_iff.mp hd (h0 ▸ hc0)
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
        have hi0 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (by simpa using hi)
        have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hi0
        have hmon : monomial d (p.coeff d) =
            X i * monomial (d - Finsupp.single i 1) (p.coeff d) := by
          rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
        rw [hmon]
        refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
        fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk ex10RelIdeal) hp_mem
      rw [Ideal.map_span, Set.image_pair] at hmap
      exact hmap
    · rintro y (rfl | rfl)
      · change ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal (X 0)) ∈ cuspMaxIdeal
        change Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) (X 0)) ∈
          cuspMaxIdeal
        rw [renameEquiv_apply, rename_X, show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide]
        exact cuspX_mem_cuspMaxIdeal.2
      · change ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal (X 1)) ∈ cuspMaxIdeal
        change Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) (X 1)) ∈
          cuspMaxIdeal
        rw [renameEquiv_apply, rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
        exact cuspX_mem_cuspMaxIdeal.1
  have hloc_max : IsLocalRing.maximalIdeal ex10LocalRing =
      Ideal.span {ex10LocalX1, ex10LocalX2} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal ex10MaxIdeal ex10LocalRing, hex10_max,
      Ideal.map_span, Set.image_pair]
    rfl
  have hlhs : (IsLocalRing.maximalIdeal ex10LocalRing).map (ex10LocalToPowerSeries K) =
      Ideal.span {Ideal.Quotient.mk I (MvPowerSeries.X 0),
        Ideal.Quotient.mk I (MvPowerSeries.X 1)} := by
    rw [hloc_max, Ideal.map_span, Set.image_pair, (ex10LocalToPowerSeries_x K).1,
      (ex10LocalToPowerSeries_x K).2]
  have hmv_max : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) K) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K), MvPowerSeries.X 1} := by
    have hrange : Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) K) =
        {MvPowerSeries.X 0, MvPowerSeries.X 1} := by
      ext y; simp [Fin.exists_fin_two, eq_comm]
    rw [← hrange]
    ext f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not, ← pow_one (Ideal.span _),
      MvPowerSeries.mem_span_range_X_pow_iff]
    refine ⟨fun hf α hα ↦ ?_, fun hf ↦ ?_⟩
    · have hα0 : α = 0 := Finsupp.ext fun i ↦ by
        by_contra hi
        have hpos : 1 ≤ α i := Nat.pos_of_ne_zero (by simpa using hi)
        have hle : α i ≤ ∑ j ∈ α.support, α j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by simpa using hi))
        have hdeg : ∑ j ∈ α.support, α j = α.degree := rfl
        omega
      subst hα0
      rwa [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact hf 0 (by simp)
  have hrhs : IsLocalRing.maximalIdeal (ex10PowerSeriesRing K) =
      Ideal.span {Ideal.Quotient.mk I (MvPowerSeries.X 0),
        Ideal.Quotient.mk I (MvPowerSeries.X 1)} := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective, hmv_max, Ideal.map_span, Set.image_pair]
  exact hlhs.trans hrhs.symm

private lemma ex10ToPowerSeriesBase_flat (K : Type*) [Field K] [CharZero K] :
    let Q := MvPolynomial (Fin 2) ℚ ⧸ ex10RelIdeal
    let _ : Algebra Q (ex10PowerSeriesRing K) := (ex10ToPowerSeriesBase K).toAlgebra
    Module.Flat Q (ex10PowerSeriesRing K) := by
  intro Q _
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
  have _ : IsScalarTower (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
      (MvPowerSeries (Fin 2) K) :=
    IsScalarTower.of_algebraMap_eq fun p ↦ by
      rw [MvPowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply'',
        MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply]
  have _ : Module.Flat (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ) :=
    Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) ℚ).toLinearEquiv
  have _ : Module.Flat (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.flat_of_field_extension (F := ℚ) (K := K) (Fin 2)
  have _ : Module.Flat (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) K) :=
    Module.Flat.trans (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
      (MvPowerSeries (Fin 2) K)
  have _ : Module.Flat Q
      (TensorProduct (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K)) :=
    Module.Flat.baseChange (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K)
  let toPS : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) K :=
    eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X
  have htoPS : toPS = algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) K) := by
    refine MvPolynomial.ringHom_ext (fun q ↦ ?_) fun i ↦ ?_
    · simp [toPS, MvPowerSeries.algebraMap_apply']
    · simp [toPS, MvPowerSeries.algebraMap_apply']
  let I_map : Ideal (MvPowerSeries (Fin 2) K) :=
    ex10RelIdeal.map (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) K))
  have hI_eq : I_map = I := by
    have hrel : ex10RelIdeal = Ideal.span {X 0 ^ 2 - X 1 ^ 3} := rfl
    dsimp only [I_map]
    rw [hrel, Ideal.map_span, Set.image_singleton,
      map_sub, map_pow, map_pow, MvPowerSeries.algebraMap_apply',
      MvPowerSeries.algebraMap_apply']
    simp [I]
  let e₁ : ex10PowerSeriesRing K ≃+* (MvPowerSeries (Fin 2) K ⧸ I_map) :=
    Ideal.quotEquivOfEq hI_eq.symm
  let e₂ : (MvPowerSeries (Fin 2) K ⧸ I_map) ≃ₐ[Q]
      TensorProduct (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K) :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPowerSeries (Fin 2) K) ex10RelIdeal
  let e_ring : ex10PowerSeriesRing K ≃+*
      TensorProduct (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K) :=
    e₁.trans e₂.toRingEquiv
  have he_alg (r : Q) :
      e_ring (algebraMap Q (ex10PowerSeriesRing K) r) =
        algebraMap Q
          (TensorProduct (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K)) r := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex10RelIdeal) r
    change e₂ (e₁ (Ideal.Quotient.mk I (toPS p))) = _
    rw [htoPS, show e₁ (Ideal.Quotient.mk I
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) K) p)) =
      Ideal.Quotient.mk I_map (algebraMap _ _ p) from rfl]
    change Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPowerSeries (Fin 2) K) ex10RelIdeal
      (Ideal.Quotient.mk I_map (algebraMap _ _ p)) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    calc (1 : Q) ⊗ₜ[MvPolynomial (Fin 2) ℚ]
          algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) K) p
        = (1 : Q) ⊗ₜ[MvPolynomial (Fin 2) ℚ] (p • (1 : MvPowerSeries (Fin 2) K)) := by
          rw [Algebra.smul_def, mul_one]
      _ = (p • (1 : Q)) ⊗ₜ[MvPolynomial (Fin 2) ℚ] 1 := TensorProduct.tmul_smul p (1 : Q) 1
      _ = (Ideal.Quotient.mk ex10RelIdeal p : Q) ⊗ₜ[MvPolynomial (Fin 2) ℚ] 1 := by
          rw [Algebra.smul_def, mul_one]; rfl
      _ = algebraMap Q _ (Ideal.Quotient.mk ex10RelIdeal p) := rfl
  let e_lin : ex10PowerSeriesRing K ≃ₗ[Q]
      TensorProduct (MvPolynomial (Fin 2) ℚ) Q (MvPowerSeries (Fin 2) K) :=
    { e_ring with
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply]
        change e_ring (algebraMap Q (ex10PowerSeriesRing K) r * x) =
          algebraMap Q _ r * e_ring x
        rw [map_mul, he_alg r] }
  exact Module.Flat.of_linearEquiv e_lin

/-- Regularity of `ex10LocalToPowerSeries K : ex10LocalRing →+* ex10PowerSeriesRing K` for every
characteristic-zero field `K` (`main.tex:365`). -/
theorem ex10LocalToPowerSeries_regularAlgebraMap (K : Type*) [Field K] [CharZero K] :
    let _ : Algebra ex10LocalRing (ex10PowerSeriesRing K) :=
      (ex10LocalToPowerSeries K).toAlgebra
    TauCeti.Excellence.RegularAlgebraMap ex10LocalRing (ex10PowerSeriesRing K) := by
  intro _
  have _ : IsDomain (ex10PowerSeriesRing K) := ex10PowerSeriesRing_isDomain K
  have _ : IsLocalRing (ex10PowerSeriesRing K) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have _ : Module.Flat ex10LocalRing (ex10PowerSeriesRing K) := by
    let _ : Algebra ex10CoordRing (ex10PowerSeriesRing K) := (ex10ToPowerSeriesBase K).toAlgebra
    have _ : IsScalarTower ex10CoordRing ex10LocalRing (ex10PowerSeriesRing K) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change ex10ToPowerSeriesBase K r =
          ex10LocalToPowerSeries K (algebraMap ex10CoordRing ex10LocalRing r)
        exact (IsLocalization.lift_eq _ r).symm
    exact (Module.flat_iff_of_isLocalization ex10LocalRing ex10MaxIdeal.primeCompl
      (ex10PowerSeriesRing K)).mpr (ex10ToPowerSeriesBase_flat K)
  exact regularAlgebraMap_of_dim_one_local_domain ex10LocalRing_ringKrullDim
    (ex10PowerSeriesRing_ringKrullDim K) (ex10LocalToPowerSeries_map_maximalIdeal K)

private noncomputable def polyRatToPS : Polynomial ℚ →+* PowerSeries ℚ where
  toFun := Polynomial.toPowerSeries
  map_one' := Polynomial.coe_one
  map_mul' _ _ := Polynomial.coe_mul _ _
  map_zero' := Polynomial.coe_zero
  map_add' _ _ := Polynomial.coe_add _ _

/-- Algebraic independence of `θ₃ = 1 + a₁ x₂` and `θ₄ = 1 + a₂ x₂²` over `ex10LocalRing`
inside `ex10PowerSeriesRing ex4BaseField` (`main.tex:368`). -/
theorem ex10PowerSeries_θ_algIndep :
    let K := ex4BaseField
    let A' := ex10PowerSeriesRing K
    let _ : Algebra ex10LocalRing A' := (ex10LocalToPowerSeries K).toAlgebra
    let I : Ideal (MvPowerSeries (Fin 2) K) :=
      Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
    let x₂ : A' := Ideal.Quotient.mk I (MvPowerSeries.X 1)
    let a₁ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    let a₂ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    let θ₃ : A' := 1 + a₁ * x₂
    let θ₄ : A' := 1 + a₂ * x₂ ^ 2
    ∃ (u₃ u₄ : A'ˣ), (u₃ : A') = θ₃ ∧ (u₄ : A') = θ₄ ∧
      FaithfulSMul ex10LocalRing A' ∧
      AlgebraicIndependent ex10LocalRing ![(u₃ : A'), (u₄ : A')] := by
  intro K A' _ I x₂ a₁ a₂ θ₃ θ₄
  have hu₃s : IsUnit (1 + MvPowerSeries.C (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0)) *
      MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu₄s : IsUnit (1 + MvPowerSeries.C (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) *
      MvPowerSeries.X 1 ^ 2 : MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu₃ : IsUnit θ₃ := (Ideal.Quotient.mk I).isUnit_map hu₃s
  have hu₄ : IsUnit θ₄ := (Ideal.Quotient.mk I).isUnit_map hu₄s
  let u₃ := hu₃.unit; let u₄ := hu₄.unit
  let φQ0 : ex10CoordRing →+* PowerSeries ℚ :=
    polyRatToPS.comp (cuspParamHom.toRingHom.comp ex10EquivCusp.toRingHom)
  have hφQ0_inj : Function.Injective φQ0 :=
    (Polynomial.coe_injective ℚ).comp (cuspParamHom_injective.comp ex10EquivCusp.injective)
  let φQ : ex10LocalRing →+* PowerSeries ℚ :=
    IsLocalization.lift (M := ex10MaxIdeal.primeCompl) (g := φQ0) fun ⟨s, hs⟩ ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex10RelIdeal) s
      let sw := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
      have hnot : Ideal.Quotient.mk cuspRelIdeal (sw p) ∉ cuspMaxIdeal := fun h ↦ hs h
      have hconst : aeval (0 : Fin 2 → ℚ) (sw p) ≠ 0 := fun h0 ↦ hnot <| by
        change cuspEvalZeroHom (Ideal.Quotient.mk cuspRelIdeal (sw p)) = 0
        change aeval (0 : Fin 2 → ℚ) (sw p) = 0; exact h0
      have hqconst : PowerSeries.constantCoeff (φQ0 (Ideal.Quotient.mk ex10RelIdeal p)) =
          aeval (0 : Fin 2 → ℚ) (sw p) := by
        let f₁ : MvPolynomial (Fin 2) ℚ →+* ℚ :=
          PowerSeries.constantCoeff.comp <|
            polyRatToPS.comp (aeval (R := ℚ) ![Polynomial.X ^ 2, Polynomial.X ^ 3]).toRingHom
        let f₂ : MvPolynomial (Fin 2) ℚ →+* ℚ :=
          (aeval (R := ℚ) (0 : Fin 2 → ℚ)).toRingHom
        change f₁ (sw p) = f₂ (sw p)
        suffices hf : f₁ = f₂ from RingHom.congr_fun hf (sw p)
        refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun k ↦ ?_
        · simp only [f₁, f₂, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, aeval_C]
          change PowerSeries.constantCoeff ((Polynomial.C c : Polynomial ℚ) : PowerSeries ℚ) = c
          rw [Polynomial.coe_C, PowerSeries.constantCoeff_C]
        · fin_cases k <;>
            simp only [f₁, f₂, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, aeval_X]
          · change PowerSeries.constantCoeff
              (((Polynomial.X : Polynomial ℚ) ^ 2 : Polynomial ℚ) : PowerSeries ℚ) = 0
            rw [Polynomial.coe_pow, Polynomial.coe_X, map_pow, PowerSeries.constantCoeff_X,
              zero_pow (by norm_num)]
          · change PowerSeries.constantCoeff
              (((Polynomial.X : Polynomial ℚ) ^ 3 : Polynomial ℚ) : PowerSeries ℚ) = 0
            rw [Polynomial.coe_pow, Polynomial.coe_X, map_pow, PowerSeries.constantCoeff_X,
              zero_pow (by norm_num)]
      exact PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit (by rw [hqconst]; exact hconst))
  have hφQ_inj : Function.Injective φQ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro z hz
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective ex10MaxIdeal.primeCompl z
    have hmul : φQ (algebraMap ex10CoordRing ex10LocalRing r) = 0 := by
      change φQ (IsLocalization.mk' ex10LocalRing r s) = 0 at hz
      rw [← IsLocalization.mk'_spec' ex10LocalRing r s, map_mul, hz, mul_zero]
    rw [show φQ (algebraMap ex10CoordRing ex10LocalRing r) = φQ0 r from
      IsLocalization.lift_eq _ _] at hmul
    rw [hφQ0_inj (hmul.trans (map_zero φQ0).symm)]
    exact IsLocalization.mk'_zero _
  let incK : PowerSeries ℚ →+* PowerSeries K := PowerSeries.map (algebraMap ℚ K)
  have hcompat : (ex10PowerSeriesToPS K).toRingHom.comp (ex10LocalToPowerSeries K) =
      incK.comp φQ := by
    apply IsLocalization.ringHom_ext ex10MaxIdeal.primeCompl; apply Ideal.Quotient.ringHom_ext
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · let xr : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (C r)
      have hl : (ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing xr) =
          algebraMap K A' (algebraMap ℚ K r) := by
        change (ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing
          (Ideal.Quotient.mk ex10RelIdeal (C r))) = _
        rw [ex10LocalToPowerSeries_algebraMap]; simp; rfl
      change (ex10PowerSeriesToPS K)
          ((ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing xr)) =
        incK (φQ (algebraMap ex10CoordRing ex10LocalRing xr))
      rw [hl, (ex10PowerSeriesToPS K).commutes, IsLocalization.lift_eq]
      change PowerSeries.C (algebraMap ℚ K r) =
        incK (polyRatToPS (cuspParamHom (ex10EquivCusp xr)))
      have hcusp : cuspParamHom (ex10EquivCusp xr) = Polynomial.C r := by
        change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (rename _ (C r)) = _; simp
      rw [hcusp]; simp [incK, polyRatToPS]
    · let xi : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (X i)
      have hl : (ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing xi) =
          Ideal.Quotient.mk I (MvPowerSeries.X i) := by
        change (ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing
          (Ideal.Quotient.mk ex10RelIdeal (X i))) = _
        rw [ex10LocalToPowerSeries_algebraMap]; simp [I]
      change (ex10PowerSeriesToPS K)
          ((ex10LocalToPowerSeries K) (algebraMap ex10CoordRing ex10LocalRing xi)) =
        incK (φQ (algebraMap ex10CoordRing ex10LocalRing xi))
      rw [hl, IsLocalization.lift_eq, ex10PowerSeriesToPS_mk, ex10MvPStoPS_X]
      change _ = incK (polyRatToPS (cuspParamHom (ex10EquivCusp xi)))
      fin_cases i
      · have hcusp : cuspParamHom (ex10EquivCusp xi) = Polynomial.X ^ 3 := by
          change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (rename _ (X 0)) = _; simp
        rw [hcusp]; simp [incK, polyRatToPS]
      · have hcusp : cuspParamHom (ex10EquivCusp xi) = Polynomial.X ^ 2 := by
          change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (rename _ (X 1)) = _; simp
        rw [hcusp]; simp [incK, polyRatToPS]
  have hfaith : FaithfulSMul ex10LocalRing A' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have hinj : Function.Injective ((ex10PowerSeriesToPS K).toRingHom.comp
        (ex10LocalToPowerSeries K)) := by
      rw [hcompat]
      exact (PowerSeries.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective).comp hφQ_inj
    exact Function.Injective.of_comp (f := ex10PowerSeriesToPS K)
      (g := algebraMap ex10LocalRing A') hinj
  refine ⟨u₃, u₄, rfl, rfl, hfaith, ?_⟩
  rw [algebraicIndependent_iff_injective_aeval, RingHom.injective_iff_ker_eq_bot,
    RingHom.ker_eq_bot_iff_eq_zero]
  intro P hP
  have hP' : ex10PowerSeriesToPS K (aeval ![(u₃ : A'), (u₄ : A')] P) = 0 := by
    rw [hP, map_zero]
  let Q : MvPolynomial (Fin 2) (PowerSeries ℚ) := MvPolynomial.map φQ P
  let Qs : MvPolynomial (Fin 2) (PowerSeries ℚ) := aeval ![1 + X 0, 1 + X 1] Q
  let k₁ : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0)
  let k₂ : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)
  have hQs_ev : (eval₂Hom incK ![PowerSeries.C k₁ * PowerSeries.X ^ 2,
      PowerSeries.C k₂ * PowerSeries.X ^ 4] Qs : PowerSeries K) = 0 := by
    have hx2_ps : ex10PowerSeriesToPS K x₂ = PowerSeries.X ^ 2 := by
      dsimp only [x₂]; rw [ex10PowerSeriesToPS_mk, ex10MvPStoPS_X]; rfl
    have hu3_ps : ex10PowerSeriesToPS K (u₃ : A') = 1 + PowerSeries.C k₁ * PowerSeries.X ^ 2 := by
      change ex10PowerSeriesToPS K (1 + algebraMap K A' k₁ * x₂) = _
      rw [map_add, map_one, map_mul, (ex10PowerSeriesToPS K).commutes, hx2_ps]; rfl
    have hu4_ps : ex10PowerSeriesToPS K (u₄ : A') = 1 + PowerSeries.C k₂ * PowerSeries.X ^ 4 := by
      change ex10PowerSeriesToPS K (1 + algebraMap K A' k₂ * x₂ ^ 2) = _
      rw [map_add, map_one, map_mul, map_pow, (ex10PowerSeriesToPS K).commutes, hx2_ps]
      simp [k₂, ← pow_mul]
    have hstep1 : ex10PowerSeriesToPS K (aeval ![(u₃ : A'), (u₄ : A')] P) =
        eval₂Hom incK ![1 + PowerSeries.C k₁ * PowerSeries.X ^ 2,
          1 + PowerSeries.C k₂ * PowerSeries.X ^ 4] Q := by
      let φ₁ : MvPolynomial (Fin 2) ex10LocalRing →+* PowerSeries K :=
        (ex10PowerSeriesToPS K).toRingHom.comp (aeval ![(u₃ : A'), (u₄ : A')]).toRingHom
      let φ₂ : MvPolynomial (Fin 2) ex10LocalRing →+* PowerSeries K :=
        (eval₂Hom incK ![1 + PowerSeries.C k₁ * PowerSeries.X ^ 2,
          1 + PowerSeries.C k₂ * PowerSeries.X ^ 4]).comp (MvPolynomial.map φQ)
      change φ₁ P = φ₂ P
      suffices hφ : φ₁ = φ₂ from RingHom.congr_fun hφ P
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun k ↦ ?_
      · have hcc : algebraMap ex10LocalRing A' c = ex10LocalToPowerSeries K c := rfl
        simpa [φ₁, φ₂, hcc] using RingHom.congr_fun hcompat c
      · fin_cases k
        · simp [φ₁, φ₂, hu3_ps]
        · simp [φ₁, φ₂, hu4_ps]
    have hstep2 : eval₂Hom incK ![1 + PowerSeries.C k₁ * PowerSeries.X ^ 2,
          1 + PowerSeries.C k₂ * PowerSeries.X ^ 4] Q =
        eval₂Hom incK ![PowerSeries.C k₁ * PowerSeries.X ^ 2,
          PowerSeries.C k₂ * PowerSeries.X ^ 4] Qs := by
      let f₁ : MvPolynomial (Fin 2) (PowerSeries ℚ) →+* PowerSeries K :=
        eval₂Hom incK ![1 + PowerSeries.C k₁ * PowerSeries.X ^ 2,
          1 + PowerSeries.C k₂ * PowerSeries.X ^ 4]
      let f₂ : MvPolynomial (Fin 2) (PowerSeries ℚ) →+* PowerSeries K :=
        (eval₂Hom incK ![PowerSeries.C k₁ * PowerSeries.X ^ 2,
          PowerSeries.C k₂ * PowerSeries.X ^ 4]).comp
          (aeval (R := PowerSeries ℚ) ![1 + X 0, 1 + X 1]).toRingHom
      change f₁ Q = f₂ Q
      suffices hf : f₁ = f₂ from RingHom.congr_fun hf Q
      refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [f₁, f₂]) fun k ↦ ?_
      fin_cases k <;> simp [f₁, f₂]
    rw [← hstep2, ← hstep1]; exact hP'
  have hQs0 : Qs = 0 := by
    by_contra hne
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hne
    have hzero_coeff (n : ℕ) (d : Fin 2 →₀ ℕ) (hd : d ∈ Qs.support) :
        PowerSeries.coeff n (Qs.coeff d * PowerSeries.X ^ (2 * d 0 + 4 * d 1)) = 0 := by
      let polyQ : MvPolynomial (Fin 2) ℚ :=
        ∑ e ∈ Qs.support, monomial e
          (PowerSeries.coeff n (Qs.coeff e * PowerSeries.X ^ (2 * e 0 + 4 * e 1)))
      have hev : algebraMap (MvPolynomial (Fin 2) ℚ) K polyQ = 0 := by
        have hc := congrArg (PowerSeries.coeff n) hQs_ev
        rw [map_zero] at hc
        have hexp : PowerSeries.coeff n (eval₂Hom incK ![PowerSeries.C k₁ * PowerSeries.X ^ 2,
            PowerSeries.C k₂ * PowerSeries.X ^ 4] Qs) =
            algebraMap (MvPolynomial (Fin 2) ℚ) K polyQ := by
          conv_lhs => rw [Qs.as_sum, map_sum]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hpow : (PowerSeries.C k₁ * PowerSeries.X ^ 2) ^ e 0 *
              (PowerSeries.C k₂ * PowerSeries.X ^ 4) ^ e 1 =
              PowerSeries.C (k₁ ^ e 0 * k₂ ^ e 1) *
                PowerSeries.X ^ (2 * e 0 + 4 * e 1) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
              ← (PowerSeries.C : K →+* PowerSeries K).map_pow,
              ← (PowerSeries.C : K →+* PowerSeries K).map_pow,
              mul_mul_mul_comm, ← (PowerSeries.C : K →+* PowerSeries K).map_mul, ← pow_add]
          rw [hpow, ← mul_assoc]
          have hmulC : (incK (Qs.coeff e) * PowerSeries.C (k₁ ^ e 0 * k₂ ^ e 1)) *
              PowerSeries.X ^ (2 * e 0 + 4 * e 1) =
              PowerSeries.C (k₁ ^ e 0 * k₂ ^ e 1) *
                incK (Qs.coeff e * PowerSeries.X ^ (2 * e 0 + 4 * e 1)) := by
            dsimp only [incK]
            conv_rhs => rhs; rw [map_mul, map_pow, PowerSeries.map_X]
            ring
          rw [hmulC, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
          have halg_mon : algebraMap (MvPolynomial (Fin 2) ℚ) K
              (monomial e
                (PowerSeries.coeff n (Qs.coeff e * PowerSeries.X ^ (2 * e 0 + 4 * e 1)))) =
              k₁ ^ e 0 * k₂ ^ e 1 * algebraMap ℚ K
                (PowerSeries.coeff n (Qs.coeff e * PowerSeries.X ^ (2 * e 0 + 4 * e 1))) := by
            have hpow_alg : algebraMap (MvPolynomial (Fin 2) ℚ) K
                (e.prod fun i m ↦ X i ^ m) = k₁ ^ e 0 * k₂ ^ e 1 := by
              rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
                map_mul, map_pow, map_pow]
            rw [monomial_eq, map_mul, ← algebraMap_eq,
              ← IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) K, hpow_alg,
              mul_comm (algebraMap ℚ K _)]
          exact halg_mon.symm
        exact hexp.symm.trans hc
      have hpoly0 : polyQ = 0 := (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K)
        (hev.trans (map_zero (algebraMap (MvPolynomial (Fin 2) ℚ) K)).symm)
      have hcd := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff d) hpoly0
      rw [coeff_sum, Finset.sum_eq_single d
          (fun e _ hne ↦ by rw [coeff_monomial, ite_eq_right (fun h ↦ absurd h hne)])
        (fun h ↦ absurd hd h), coeff_monomial, ite_eq_left rfl,
        AddMonoidAlgebra.coeff_zero] at hcd
      exact hcd
    have hprod0 : Qs.coeff d₀ * PowerSeries.X ^ (2 * d₀ 0 + 4 * d₀ 1) = 0 :=
      PowerSeries.ext fun n ↦ hzero_coeff n d₀ hd₀
    have hc0 : Qs.coeff d₀ = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right (pow_ne_zero _ PowerSeries.X_ne_zero)
    exact Finsupp.mem_support_iff.mp hd₀ hc0
  have hQ0 : Q = 0 := by
    have hid : aeval ![X 0 - 1, X 1 - 1] Qs = Q := by
      let g : MvPolynomial (Fin 2) (PowerSeries ℚ) →ₐ[PowerSeries ℚ]
          MvPolynomial (Fin 2) (PowerSeries ℚ) :=
        (aeval ![X 0 - 1, X 1 - 1]).comp (aeval ![1 + X 0, 1 + X 1])
      change g Q = Q
      suffices hg : g = AlgHom.id (PowerSeries ℚ) _ from AlgHom.congr_fun hg Q
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      fin_cases k <;> simp [g]
    rw [hQs0, map_zero] at hid; exact hid.symm
  exact MvPolynomial.map_injective φQ hφQ_inj (hQ0.trans (map_zero _).symm)

/-- Complete intended-domain witness for Example 11 (`main.tex:365-370`) on
`A' = ℚ(a₁, a₂)⟦x₁, x₂⟧ / (x₁² - x₂³)`: verifies injectivity of `v : B →ₐ[A] A'`,
extension to `v₁ : B₁ →ₐ[A] A'`, and `0 ≠ x₂⁴ = v₁(M² Y₅²) ∈ A`. -/
theorem ex10_intended_domain_witness :
    let K := ex4BaseField
    let A' := ex10PowerSeriesRing K
    let _ : Algebra ex10LocalRing A' := (ex10LocalToPowerSeries K).toAlgebra
    let I : Ideal (MvPowerSeries (Fin 2) K) :=
      Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
    let x₂ : A' := Ideal.Quotient.mk I (MvPowerSeries.X 1)
    let a₁ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    let a₂ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    ∃ (u₃ u₄ : A'ˣ), (u₃ : A') = 1 + a₁ * x₂ ∧ (u₄ : A') = 1 + a₂ * x₂ ^ 2 ∧
      Function.Injective (ex10BV u₃ u₄) ∧
      (ex10V₁ u₃ u₄).comp ex10BToB₁ = ex10BV u₃ u₄ ∧
      ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal ((4 * X 2 * X 3) ^ 2 * X 4 ^ 2)) =
        algebraMap ex10LocalRing A' (ex10LocalX2 ^ 4) ∧
      algebraMap ex10LocalRing A' (ex10LocalX2 ^ 4) ≠ 0 := by
  intro K A' _ I x₂ a₁ a₂
  obtain ⟨u₃, u₄, hu₃, hu₄, hfaith, halg⟩ := ex10PowerSeries_θ_algIndep
  have hP := ex10B₁_P_mem_elkikIdeal (A' := A') u₃ u₄
  have hx2_4 : algebraMap ex10LocalRing A' (ex10LocalX2 ^ 4) ≠ 0 := by
    intro h0
    have h4 : ex10LocalX2 ^ 4 = 0 :=
      (FaithfulSMul.algebraMap_injective ex10LocalRing A') (h0.trans (map_zero _).symm)
    exact ex10LocalX2_ne_zero (eq_zero_of_pow_eq_zero h4)
  exact ⟨u₃, u₄, hu₃, hu₄, ex10BV_injective u₃ u₄ halg, ex10V₁_comp_ex10BToB₁ u₃ u₄,
    hP.2.2, hx2_4⟩

/-- Concrete intended-domain disproof of the printed identity `v(M) = x₂² y₅` at `main.tex:369`
(Example 11) on `A' = ℚ(a₁, a₂)⟦x₁, x₂⟧ / (x₁² - x₂³)` with `u₃ = 1 + a₁ x₂` and
`u₄ = 1 + a₂ x₂²`. -/
theorem ex10_printed_vM_ne_x2sq_y5_intended :
    let A' := ex10PowerSeriesRing ex4BaseField
    let _ : Algebra ex10LocalRing A' := (ex10LocalToPowerSeries ex4BaseField).toAlgebra
    let x₂ : A' := Ideal.Quotient.mk
      (Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}) (MvPowerSeries.X 1)
    let a₁ : A' :=
      algebraMap ex4BaseField A' (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0))
    let a₂ : A' :=
      algebraMap ex4BaseField A' (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1))
    ∃ (u₃ u₄ : A'ˣ), (u₃ : A') = 1 + a₁ * x₂ ∧ (u₄ : A') = 1 + a₂ * x₂ ^ 2 ∧
      ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) ≠
        algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) *
          ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) := by
  intro A' _ x₂ a₁ a₂
  obtain ⟨u₃, u₄, hu₃, hu₄, _, _⟩ := ex10PowerSeries_θ_algIndep
  have hne : ((4 * (u₃ : A') * (u₄ : A')) ^ 2 - 1) *
      algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) ≠ 0 := by
    intro h0
    have hps := congrArg (ex10PowerSeriesToPS ex4BaseField) h0
    have hx2_ps : ex10PowerSeriesToPS ex4BaseField x₂ = PowerSeries.X ^ 2 := by
      dsimp only [x₂]; rw [ex10PowerSeriesToPS_mk, ex10MvPStoPS_X]; rfl
    have hx2_alg : algebraMap ex10LocalRing A' ex10LocalX2 = x₂ :=
      (ex10LocalToPowerSeries_x ex4BaseField).2
    have hu3_ps : ex10PowerSeriesToPS ex4BaseField (u₃ : A') =
        1 + PowerSeries.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
          PowerSeries.X ^ 2 := by
      rw [hu₃, map_add, map_one, map_mul, (ex10PowerSeriesToPS ex4BaseField).commutes, hx2_ps]
      rfl
    have hu4_ps : ex10PowerSeriesToPS ex4BaseField (u₄ : A') =
        1 + PowerSeries.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) *
          PowerSeries.X ^ 4 := by
      rw [hu₄, map_add, map_one, map_mul, map_pow, (ex10PowerSeriesToPS ex4BaseField).commutes,
        hx2_ps, ← pow_mul]
      rfl
    have hx2sq_ps :
        ex10PowerSeriesToPS ex4BaseField (algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2)) =
          PowerSeries.X ^ 4 := by
      rw [map_pow, map_pow, hx2_alg, hx2_ps, ← pow_mul]
    rw [map_mul, map_sub, map_one, map_pow, map_mul, map_mul, map_ofNat, hu3_ps, hu4_ps,
      hx2sq_ps, map_zero] at hps
    have hc4 := congrArg (PowerSeries.coeff 4) hps
    have hadd : (4 : ℕ) = 0 + 4 := rfl
    rw [hadd, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_zero_eq_constantCoeff, map_zero] at hc4
    simp only [map_sub, map_one, map_pow, map_mul, map_add, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at hc4
    norm_num at hc4
  exact ⟨u₃, u₄, hu₃, hu₄, (ex10_printed_vM_ne_x2sq_y5 u₃ u₄).2.2 hne⟩

end Ex10IntendedDomainWitness

end Papers.arxiv_1508_05511
