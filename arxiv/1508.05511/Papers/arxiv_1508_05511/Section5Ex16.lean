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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.Section5Elim
public import Papers.arxiv_1508_05511.SmoothExtension

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_1508_05511.JacobianTaylor

/-!
# Section 5 Worked Computations and Statement Discrepancies: `ex 16` (`arXiv:1508.05511` `v1`)

Formalizes the complete Section 5 `s, y', h, Q, g` equations, elimination isomorphism
`D₁₆[Y, T] / (h, g) ≃ₐ[D₁₆] D₁₆[T] / (g)` over `D₁₆ = (ex10LocalRing[a₁, a₂])_s`,
localization invariance, comparisons with `main.tex:911-991`, and statement-discrepancy disproofs
for Example 27 (continuing Examples 11 and 19, `main.tex:894-1033`):

* `sec5Ex16YPoly`, `sec5Ex16YPrime`, `sec5Ex16S`, `sec5Ex16B`: degree-11 polynomial lift `y'`,
  unit multiplier `s ≡ 1 (mod x₂¹²)`, and exact remainders `b₀, b₁, b₂ ∈ (x₂⁴)` with
  `P(y') = x₂⁴ s` and `f_i(y') = x₂⁸ b_i`.
* `sec5Ex16_computation`: verifies `(∂f/∂Y) * G = P diag(T₁, T₂, T₅)`, the scaled Taylor
  congruences `s³ f_i(Y) - x₂⁸ g_i(T) ∈ (h)` over `A[a₁, a₂]`, `I_s(Y) ⊆ (h, g)`, and the
  elimination and localization isomorphisms over `(A[a₁, a₂])_s`.
* `sec5Ex16_printed_formula_checks`: verifies `s_tex` factorization and leading `T₁²`/`T₂²`
  terms `-x₂⁶/(4 t₄²)` and `-x₂⁶/(4 t₃²)` of `Q₁, Q₂`.
* `sec5Ex16_printed_errata`: disproves the printed `y'₅` sign typo (`main.tex:931`), nonzero `f₃`
  modulo `x₂⁸` on the degree-4 lift, `g₂` constant term not in `(x₂⁴)` (`main.tex:987-988`),
  and `g₃` using `T₃` instead of `T₅` (`main.tex:990`).

## Formalization notes

* `main.tex:931` (`ex 16`): prints `-(a₁³ + a₁ a₂)/4 · x₂³` instead of `-(a₁³ - a₁ a₂)/4 · x₂³`
  in `y'₅`, and truncating `y'₅` at `x₂⁴` leaves `4 y'₃ y'₄ y'₅ - x₂² ∉ (x₂⁸)`.
* `main.tex:987-988` (`ex 16`): `g₂` prints constant term `-a₁² + ... ∉ (x₂⁴)` (with nonzero
  residue `-1` at `a₁ = a₂ = 1`, derived from the `x₁²` typo at `main.tex:899, 1004`),
  contradicting `b₁ ∈ (x₂⁴)`.
* `main.tex:990` (`ex 16`): `g₃` prints `s³ T₃` instead of `s³ T₅`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Section5Ex16

private noncomputable def truncDeg11 {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range 12, Polynomial.C (p.coeff k) * Polynomial.X ^ k

private lemma x_pow_12_dvd_sub_truncDeg11 {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial.X ^ 12 ∣ p - truncDeg11 p := by
  rw [Polynomial.X_pow_dvd_iff]; intro k hk
  rw [Polynomial.coeff_sub, sub_eq_zero]
  change p.coeff k =
    Polynomial.lcoeff R k (∑ j ∈ Finset.range 12, Polynomial.C (p.coeff j) * Polynomial.X ^ j)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Ne.symm hbk])
    (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_eq_left rfl]

private noncomputable def sec5Ex16ToD :
    Polynomial (MvPolynomial (Fin 2) ℚ) →+* MvPolynomial (Fin 2) ex10LocalRing :=
  Polynomial.eval₂RingHom
    (eval₂Hom (C.comp (algebraMap ℚ ex10LocalRing)) ![X 0, X 1]) (C ex10LocalX2)

private lemma sec5Ex16ToD_X : sec5Ex16ToD Polynomial.X = C ex10LocalX2 := by
  simp only [sec5Ex16ToD, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private lemma sec5Ex16ToD_C_X0 : sec5Ex16ToD (Polynomial.C (X 0)) = X 0 := by
  simp only [sec5Ex16ToD, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval₂Hom_X',
    Matrix.cons_val_zero]

private lemma sec5Ex16ToD_C_X1 : sec5Ex16ToD (Polynomial.C (X 1)) = X 1 := by
  simp only [sec5Ex16ToD, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval₂Hom_X',
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Degree-11 polynomial lift `y'_poly ∈ (ℚ[a₁, a₂])[x₂]^5` for `ex 16` (`main.tex:924-931,
1026-1029`). -/
noncomputable def sec5Ex16YPoly : Fin 5 → Polynomial (MvPolynomial (Fin 2) ℚ) :=
  let R₀ := MvPolynomial (Fin 2) ℚ
  let x2p : Polynomial R₀ := Polynomial.X
  let t3p : Polynomial R₀ := 1 + Polynomial.C (X 0) * x2p
  let t4p : Polynomial R₀ := 1 + Polynomial.C (X 1) * x2p ^ 2
  let inv3p : Polynomial R₀ := ∑ j ∈ Finset.range 12, (-(Polynomial.C (X 0 : R₀)) * x2p) ^ j
  let inv4p : Polynomial R₀ := ∑ j ∈ Finset.range 6, (1 - t4p) ^ j
  let inv4sqp : Polynomial R₀ := ∑ j ∈ Finset.range 6, (1 - t4p ^ 2) ^ j
  let q14p : Polynomial R₀ := Polynomial.C (algebraMap ℚ R₀ (1 / 4))
  ![truncDeg11 (t3p ^ 3 * inv4sqp), truncDeg11 (t4p ^ 2 * inv3p), x2p * t3p, x2p * t4p,
    truncDeg11 (q14p * inv3p * inv4p)]

/-- Polynomial lift `y' : Fin 5 → ex10LocalRing[a₁, a₂]` for `ex 16`. -/
noncomputable def sec5Ex16YPrime : Fin 5 → MvPolynomial (Fin 2) ex10LocalRing :=
  fun k ↦ sec5Ex16ToD (sec5Ex16YPoly k)

/-- Unit multiplier `s = (4 (1 + a₁ x₂) (1 + a₂ x₂²) y'₅)²` for `ex 16` (`main.tex:911-915`). -/
noncomputable def sec5Ex16S : MvPolynomial (Fin 2) ex10LocalRing :=
  let x₂ : MvPolynomial (Fin 2) ex10LocalRing := C ex10LocalX2
  (4 * (1 + X 0 * x₂) * (1 + X 1 * x₂ ^ 2) * sec5Ex16YPrime 4) ^ 2

private lemma sec5Ex16_poly_identities :
    let R₀ := MvPolynomial (Fin 2) ℚ
    let x2p : Polynomial R₀ := Polynomial.X
    let t3p : Polynomial R₀ := 1 + Polynomial.C (X 0) * x2p
    let t4p : Polynomial R₀ := 1 + Polynomial.C (X 1) * x2p ^ 2
    let f1p := -(sec5Ex16YPoly 3 ^ 2 - x2p * sec5Ex16YPoly 1 * sec5Ex16YPoly 2)
    let f2p := -(sec5Ex16YPoly 2 ^ 2 - x2p ^ 2 * sec5Ex16YPoly 0 * sec5Ex16YPoly 1)
    let f3p := 4 * sec5Ex16YPoly 2 * sec5Ex16YPoly 3 * sec5Ex16YPoly 4 - x2p ^ 2
    let sp : Polynomial R₀ := (4 * t3p * t4p * sec5Ex16YPoly 4) ^ 2
    Polynomial.X ^ 12 ∣ (sp - 1) ∧ Polynomial.X ^ 12 ∣ f1p ∧ Polynomial.X ^ 12 ∣ f2p ∧
      Polynomial.X ^ 12 ∣ f3p := by
  intro R₀ x2p t3p t4p f1p f2p f3p sp
  let inv3p : Polynomial R₀ := ∑ j ∈ Finset.range 12, (-(Polynomial.C (X 0 : R₀)) * x2p) ^ j
  let inv4p : Polynomial R₀ := ∑ j ∈ Finset.range 6, (1 - t4p) ^ j
  let inv4sqp : Polynomial R₀ := ∑ j ∈ Finset.range 6, (1 - t4p ^ 2) ^ j
  let q14p : Polynomial R₀ := Polynomial.C (algebraMap ℚ R₀ (1 / 4))
  have ht3_inv : x2p ^ 12 ∣ t3p * inv3p - 1 := by
    have h1 := mul_neg_geom_sum (-(Polynomial.C (X 0 : R₀)) * x2p) 12
    rw [show (1 - (-(Polynomial.C (X 0 : R₀)) * x2p) : Polynomial R₀) = t3p by
      simp [t3p]] at h1
    change x2p ^ 12 ∣ t3p * inv3p - 1
    rw [h1, mul_pow, show (1 - (-(Polynomial.C (X 0 : R₀))) ^ 12 * x2p ^ 12 - 1 :
      Polynomial R₀) = -((-(Polynomial.C (X 0 : R₀))) ^ 12) * x2p ^ 12 by ring]
    exact dvd_mul_left _ _
  have ht4_inv1 : x2p ^ 12 ∣ t4p * inv4p - 1 := by
    have h1 := mul_neg_geom_sum (1 - t4p) 6
    rw [show (1 - (1 - t4p) : Polynomial R₀) = t4p by ring] at h1
    change x2p ^ 12 ∣ t4p * inv4p - 1
    rw [h1]
    have hfac : 1 - t4p = (-(Polynomial.C (X 1 : R₀))) * x2p ^ 2 := by dsimp only [t4p]; ring
    rw [hfac, mul_pow, ← pow_mul, show 2 * 6 = 12 by norm_num]
    exact ⟨-((-(Polynomial.C (X 1 : R₀))) ^ 6), by ring⟩
  have ht4_inv : x2p ^ 12 ∣ t4p ^ 2 * inv4sqp - 1 := by
    have h1 := mul_neg_geom_sum (1 - t4p ^ 2) 6
    rw [show (1 - (1 - t4p ^ 2) : Polynomial R₀) = t4p ^ 2 by ring] at h1
    change x2p ^ 12 ∣ t4p ^ 2 * inv4sqp - 1
    rw [h1]
    have hfac : 1 - t4p ^ 2 = -(Polynomial.C (X 1) * (2 + Polynomial.C (X 1) * x2p ^ 2)) *
        x2p ^ 2 := by dsimp only [t4p]; ring
    rw [hfac, mul_pow, ← pow_mul, show 2 * 6 = 12 by norm_num]
    exact ⟨-((-((Polynomial.C (X 1) * (2 + Polynomial.C (X 1) * x2p ^ 2)))) ^ 6), by ring⟩
  have hy0_mod : x2p ^ 12 ∣ sec5Ex16YPoly 0 - t3p ^ 3 * inv4sqp := by
    have h0 : sec5Ex16YPoly 0 = truncDeg11 (t3p ^ 3 * inv4sqp) := rfl
    rw [h0, ← neg_sub]
    exact dvd_neg.mpr (x_pow_12_dvd_sub_truncDeg11 _)
  have hy1_mod : x2p ^ 12 ∣ sec5Ex16YPoly 1 - t4p ^ 2 * inv3p := by
    have h1 : sec5Ex16YPoly 1 = truncDeg11 (t4p ^ 2 * inv3p) := rfl
    rw [h1, ← neg_sub]
    exact dvd_neg.mpr (x_pow_12_dvd_sub_truncDeg11 _)
  have hy4_mod : x2p ^ 12 ∣ sec5Ex16YPoly 4 - q14p * inv3p * inv4p := by
    have h4 : sec5Ex16YPoly 4 = truncDeg11 (q14p * inv3p * inv4p) := rfl
    rw [h4, ← neg_sub]
    exact dvd_neg.mpr (x_pow_12_dvd_sub_truncDeg11 _)
  have h4q : (4 : Polynomial R₀) * q14p = 1 := by
    dsimp only [q14p]
    rw [show (4 : Polynomial R₀) = Polynomial.C (algebraMap ℚ R₀ 4) from
        (map_ofNat ((Polynomial.C : R₀ →+* _).comp (algebraMap ℚ R₀)) 4).symm,
      ← Polynomial.C_mul, ← map_mul]
    norm_num
  have hs_lin : x2p ^ 12 ∣ 4 * t3p * t4p * sec5Ex16YPoly 4 - 1 := by
    have hid : 4 * t3p * t4p * sec5Ex16YPoly 4 - 1 =
        4 * t3p * t4p * (sec5Ex16YPoly 4 - q14p * inv3p * inv4p) +
          (4 * q14p - 1) * (t3p * inv3p) * (t4p * inv4p) +
          ((t3p * inv3p - 1) * (t4p * inv4p) + (t4p * inv4p - 1)) := by ring
    rw [hid, h4q, sub_self]; simp only [zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right hy4_mod _)
      (dvd_add (dvd_mul_of_dvd_left ht3_inv _) ht4_inv1)
  have hs_div : x2p ^ 12 ∣ sp - 1 := by
    rw [show sp - 1 = (4 * t3p * t4p * sec5Ex16YPoly 4 - 1) *
      (4 * t3p * t4p * sec5Ex16YPoly 4 + 1) by simp [sp]; ring]
    exact dvd_mul_of_dvd_left hs_lin _
  have hy2 : sec5Ex16YPoly 2 = x2p * t3p := rfl
  have hy3 : sec5Ex16YPoly 3 = x2p * t4p := rfl
  have hf1_div : x2p ^ 12 ∣ f1p := by
    have hid : f1p = x2p ^ 2 * t3p * (sec5Ex16YPoly 1 - t4p ^ 2 * inv3p) +
        x2p ^ 2 * t4p ^ 2 * (t3p * inv3p - 1) := by
      dsimp only [f1p]; rw [hy2, hy3]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hy1_mod _) (dvd_mul_of_dvd_right ht3_inv _)
  have hf2_div : x2p ^ 12 ∣ f2p := by
    have hid : f2p = x2p ^ 2 * ((sec5Ex16YPoly 0 - t3p ^ 3 * inv4sqp) * sec5Ex16YPoly 1 +
          t3p ^ 3 * inv4sqp * (sec5Ex16YPoly 1 - t4p ^ 2 * inv3p)) +
        x2p ^ 2 * t3p ^ 2 * ((t4p ^ 2 * inv4sqp - 1) * (t3p * inv3p) + (t3p * inv3p - 1)) := by
      dsimp only [f2p]; rw [hy2]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hy0_mod _)
        (dvd_mul_of_dvd_right hy1_mod _)) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left ht4_inv _) ht3_inv) _)
  have hf3_div : x2p ^ 12 ∣ f3p := by
    have hid : f3p = x2p ^ 2 * (4 * t3p * t4p * sec5Ex16YPoly 4 - 1) := by
      dsimp only [f3p]; rw [hy2, hy3]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hs_lin _
  exact ⟨hs_div, hf1_div, hf2_div, hf3_div⟩

/-- Exact remainder vector `b : Fin 3 → ex10LocalRing[a₁, a₂]` with `f_ord i (y') = x₂⁸ · b_i`
and `b_i ∈ (x₂⁴)`. -/
noncomputable def sec5Ex16B : Fin 3 → MvPolynomial (Fin 2) ex10LocalRing :=
  let x₂ : MvPolynomial (Fin 2) ex10LocalRing := C ex10LocalX2
  ![x₂ ^ 4 * sec5Ex16ToD sec5Ex16_poly_identities.2.1.choose,
    x₂ ^ 4 * sec5Ex16ToD sec5Ex16_poly_identities.2.2.1.choose,
    x₂ ^ 4 * sec5Ex16ToD sec5Ex16_poly_identities.2.2.2.choose]

@[elab_as_elim]
private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i <;> assumption

private lemma sec5Ex16_eval_facts :
    let x₂ : MvPolynomial (Fin 2) ex10LocalRing := C ex10LocalX2
    let f₀ : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ex10LocalRing) :=
      -(X 3 ^ 2 - C x₂ * X 1 * X 2)
    let f₁ : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ex10LocalRing) :=
      -(X 2 ^ 2 - C (x₂ ^ 2) * X 0 * X 1)
    let f₂ : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ex10LocalRing) :=
      4 * X 2 * X 3 * X 4 - C (x₂ ^ 2)
    let f : Fin 3 → MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ex10LocalRing) := ![f₀, f₁, f₂]
    let P : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ex10LocalRing) :=
      16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2
    eval sec5Ex16YPrime P = x₂ ^ 4 * sec5Ex16S ∧
      (∀ i : Fin 3, eval sec5Ex16YPrime (f i) = x₂ ^ 8 * sec5Ex16B i) ∧
      (sec5Ex16S - 1 ∈ Ideal.span {x₂ ^ 12}) ∧
      (∀ i : Fin 3, sec5Ex16B i ∈ Ideal.span {x₂ ^ 4}) := by
  intro x₂ f₀ f₁ f₂ f P
  have hy2 : sec5Ex16YPrime 2 = x₂ * (1 + X 0 * x₂) := by
    change sec5Ex16ToD (Polynomial.X * (1 + Polynomial.C (X 0) * Polynomial.X)) = _
    rw [map_mul, map_add, map_one, map_mul, sec5Ex16ToD_X, sec5Ex16ToD_C_X0]
  have hy3 : sec5Ex16YPrime 3 = x₂ * (1 + X 1 * x₂ ^ 2) := by
    change sec5Ex16ToD (Polynomial.X * (1 + Polynomial.C (X 1) * Polynomial.X ^ 2)) = _
    rw [map_mul, map_add, map_one, map_mul, map_pow, sec5Ex16ToD_X, sec5Ex16ToD_C_X1]
  have hP : eval sec5Ex16YPrime P = x₂ ^ 4 * sec5Ex16S := by
    simp only [P, map_mul, map_pow, map_ofNat, eval_X, hy2, hy3, sec5Ex16S]; ring
  have hdiv := sec5Ex16_poly_identities
  have hs_mem : sec5Ex16S - 1 ∈ Ideal.span {x₂ ^ 12} := by
    obtain ⟨q, hq⟩ := hdiv.1
    have hsp : sec5Ex16ToD ((4 * (1 + Polynomial.C (X 0) * Polynomial.X) *
        (1 + Polynomial.C (X 1) * Polynomial.X ^ 2) * sec5Ex16YPoly 4) ^ 2) = sec5Ex16S := by
      simp only [sec5Ex16S, sec5Ex16YPrime, map_pow, map_mul, map_add, map_one, map_ofNat,
        sec5Ex16ToD_C_X0, sec5Ex16ToD_C_X1, sec5Ex16ToD_X]
    have hsub := congrArg sec5Ex16ToD hq
    simp only [map_sub, map_one, map_mul, map_pow, sec5Ex16ToD_X, hsp] at hsub
    rw [hsub]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hf_eq : ∀ i : Fin 3, eval sec5Ex16YPrime (f i) = x₂ ^ 8 * sec5Ex16B i := fun i ↦ by
    induction i using fin3_elim
    · have h0 := congrArg sec5Ex16ToD hdiv.2.1.choose_spec
      simp only [map_neg, map_sub, map_pow, map_mul, sec5Ex16ToD_X] at h0
      have hlhs : eval sec5Ex16YPrime f₀ =
          -(sec5Ex16ToD (sec5Ex16YPoly 3) ^ 2 -
            x₂ * sec5Ex16ToD (sec5Ex16YPoly 1) * sec5Ex16ToD (sec5Ex16YPoly 2)) := by
        simp [f₀, sec5Ex16YPrime]
      change eval sec5Ex16YPrime f₀ = x₂ ^ 8 * sec5Ex16B 0
      rw [hlhs, h0]
      change _ = x₂ ^ 8 * (x₂ ^ 4 * sec5Ex16ToD _)
      ring
    · have h1 := congrArg sec5Ex16ToD hdiv.2.2.1.choose_spec
      simp only [map_neg, map_sub, map_pow, map_mul, sec5Ex16ToD_X] at h1
      have hlhs : eval sec5Ex16YPrime f₁ =
          -(sec5Ex16ToD (sec5Ex16YPoly 2) ^ 2 -
            x₂ ^ 2 * sec5Ex16ToD (sec5Ex16YPoly 0) * sec5Ex16ToD (sec5Ex16YPoly 1)) := by
        simp [f₁, sec5Ex16YPrime]
      change eval sec5Ex16YPrime f₁ = x₂ ^ 8 * sec5Ex16B 1
      rw [hlhs, h1]
      change _ = x₂ ^ 8 * (x₂ ^ 4 * sec5Ex16ToD _)
      ring
    · have h2 := congrArg sec5Ex16ToD hdiv.2.2.2.choose_spec
      simp only [map_sub, map_mul, map_ofNat, map_pow, sec5Ex16ToD_X] at h2
      have hlhs : eval sec5Ex16YPrime f₂ =
          4 * sec5Ex16ToD (sec5Ex16YPoly 2) * sec5Ex16ToD (sec5Ex16YPoly 3) *
            sec5Ex16ToD (sec5Ex16YPoly 4) - x₂ ^ 2 := by
        simp [f₂, sec5Ex16YPrime]
      change eval sec5Ex16YPrime f₂ = x₂ ^ 8 * sec5Ex16B 2
      rw [hlhs, h2]
      change _ = x₂ ^ 8 * (x₂ ^ 4 * sec5Ex16ToD _)
      ring
  have hb_mem : ∀ i : Fin 3, sec5Ex16B i ∈ Ideal.span {x₂ ^ 4} := fun i ↦ by
    induction i using fin3_elim <;> exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  exact ⟨hP, hf_eq, hs_mem, hb_mem⟩

private lemma sec5Ex16_jac_pderiv {R : Type*} [CommRing R] (x₂ : R) :
    let f₀ : MvPolynomial (Fin 5) R := -(X 3 ^ 2 - C x₂ * X 1 * X 2)
    let f₁ : MvPolynomial (Fin 5) R := -(X 2 ^ 2 - C (x₂ ^ 2) * X 0 * X 1)
    let f₂ : MvPolynomial (Fin 5) R := 4 * X 2 * X 3 * X 4 - C (x₂ ^ 2)
    let f : Fin 3 → MvPolynomial (Fin 5) R := ![f₀, f₁, f₂]
    let P : MvPolynomial (Fin 5) R := 16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2
    ∀ (i : Fin 3) (j : Fin 5),
      ∑ k : Fin 5, pderiv k (f i) * sec5Ex16G x₂ x₂ k j =
        if ![0, 1, 4] i = j then P else 0 := by
  intro f₀ f₁ f₂ f P i j
  have hid := (sec5Ex16_identities x₂ x₂).2.2.2
  have hH : sec5Ex16H x₂ x₂ = Matrix.of
      ![![0, C x₂ * X 2, C x₂ * X 1, -2 * X 3, 0],
        ![C (x₂ ^ 2) * X 1, C (x₂ ^ 2) * X 0, -2 * X 2, 0, 0],
        ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0],
        ![0, 0, 4 * X 3 * X 4, 4 * X 2 * X 4, 4 * X 2 * X 3]] := rfl
  have hrow0 : ∀ k : Fin 5, pderiv k f₀ = sec5Ex16H x₂ x₂ 0 k := fun k ↦ by
    fin_cases k <;> simp [f₀, hH, pderiv_X]; ring
  have hrow1 : ∀ k : Fin 5, pderiv k f₁ = sec5Ex16H x₂ x₂ 1 k := fun k ↦ by
    fin_cases k <;> simp [f₁, hH, pderiv_X]; ring
  have hrow2 : ∀ k : Fin 5, pderiv k f₂ = sec5Ex16H x₂ x₂ 4 k := fun k ↦ by
    have h4 (m : Fin 5) : pderiv m (4 : MvPolynomial (Fin 5) R) = 0 := by
      rw [← map_ofNat C 4, pderiv_C]
    fin_cases k
    · simp [f₂, hH, pderiv_X, h4]
    · simp [f₂, hH, pderiv_X, h4]
    · simp [f₂, hH, pderiv_X, h4]; ring
    · simp [f₂, hH, pderiv_X, h4]; ring
    · simp [f₂, hH, pderiv_X, h4]
  have hentry (a : Fin 5) :
      ∑ k : Fin 5, sec5Ex16H x₂ x₂ a k * sec5Ex16G x₂ x₂ k j = if a = j then P else 0 := by
    have hm := congrFun (congrFun hid a) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at hm
    simpa [P] using hm
  induction i using fin3_elim
  · have hs : ∑ k : Fin 5, pderiv k (f 0) * sec5Ex16G x₂ x₂ k j =
        ∑ k : Fin 5, sec5Ex16H x₂ x₂ 0 k * sec5Ex16G x₂ x₂ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show f 0 = f₀ from rfl, hrow0 k]
    rw [hs]; exact hentry 0
  · have hs : ∑ k : Fin 5, pderiv k (f 1) * sec5Ex16G x₂ x₂ k j =
        ∑ k : Fin 5, sec5Ex16H x₂ x₂ 1 k * sec5Ex16G x₂ x₂ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show f 1 = f₁ from rfl, hrow1 k]
    rw [hs]; exact hentry 1
  · have hs : ∑ k : Fin 5, pderiv k (f 2) * sec5Ex16G x₂ x₂ k j =
        ∑ k : Fin 5, sec5Ex16H x₂ x₂ 4 k * sec5Ex16G x₂ x₂ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show f 2 = f₂ from rfl, hrow2 k]
    rw [hs]; exact hentry 4

private lemma sec5Ex16_hcong :
    let D₁₆ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂ : D₁₆ := C ex10LocalX2
    let f₀ : MvPolynomial (Fin 5) D₁₆ := -(X 3 ^ 2 - C x₂ * X 1 * X 2)
    let f₁ : MvPolynomial (Fin 5) D₁₆ := -(X 2 ^ 2 - C (x₂ ^ 2) * X 0 * X 1)
    let f₂ : MvPolynomial (Fin 5) D₁₆ := 4 * X 2 * X 3 * X 4 - C (x₂ ^ 2)
    let f : Fin 3 → MvPolynomial (Fin 5) D₁₆ := ![f₀, f₁, f₂]
    let G₀ : Matrix (Fin 5) (Fin 5) D₁₆ := (sec5Ex16G x₂ x₂).map (eval sec5Ex16YPrime)
    let h := scaledTaylorH sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀
    let Q := fun i : Fin 3 ↦ taylorScaledQuadRemainder sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀ 3 (f i)
    let g := fun i : Fin 3 ↦ C (sec5Ex16S ^ 3) * (C (sec5Ex16B i) + X (![0, 1, 4] i)) + Q i
    ∀ i : Fin 3, C (sec5Ex16S ^ 3) * rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i) ∈
      Ideal.span (Set.range h) := by
  intro D₁₆ x₂ f₀ f₁ f₂ f G₀ h Q g
  have hev := sec5Ex16_eval_facts
  have hP_0 : eval sec5Ex16YPrime (16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2) = x₂ ^ 4 * sec5Ex16S := hev.1
  have hjac := sec5Ex16_jac_pderiv x₂
  have hdeg (i : Fin 3) : (f i).totalDegree ≤ 3 := by
    induction i using fin3_elim
    · rw [show f 0 = -(X 3 ^ 2 - C x₂ * X 1 * X 2) from rfl, totalDegree_neg]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_X_pow_le 2 3).trans (by omega))
        ((totalDegree_mul _ _).trans ?_))
      have h1 : (C x₂ * X 1 : MvPolynomial (Fin 5) D₁₆).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one 1)
      exact (Nat.add_le_add h1 (totalDegree_X_le_one 2)).trans (by omega)
    · rw [show f 1 = -(X 2 ^ 2 - C (x₂ ^ 2) * X 0 * X 1) from rfl, totalDegree_neg]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_X_pow_le 2 2).trans (by omega))
        ((totalDegree_mul _ _).trans ?_))
      have h1 : (C (x₂ ^ 2) * X 0 : MvPolynomial (Fin 5) D₁₆).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one 0)
      exact (Nat.add_le_add h1 (totalDegree_X_le_one 1)).trans (by omega)
    · rw [show f 2 = 4 * X 2 * X 3 * X 4 - C (x₂ ^ 2) from rfl]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
        (by rw [totalDegree_C]; exact Nat.zero_le 3))
      have h4 : (4 * X 2 : MvPolynomial (Fin 5) D₁₆).totalDegree ≤ 1 := by
        rw [show (4 : MvPolynomial (Fin 5) D₁₆) = C 4 by rw [map_ofNat]]
        exact (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one 2)
      have h43 : (4 * X 2 * X 3 : MvPolynomial (Fin 5) D₁₆).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add h4 (totalDegree_X_le_one 3))
      exact Nat.add_le_add h43 (totalDegree_X_le_one 4)
  have hlin (i : Fin 3) :
      (∑ k : Fin 5, C (eval sec5Ex16YPrime (pderiv k (f i))) *
        ∑ j : Fin 5, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 5 ⊕ Fin 5) D₁₆)) =
        C (x₂ ^ 4 * sec5Ex16S) * X (Sum.inr (![0, 1, 4] i)) := by
    calc (∑ k : Fin 5, C (eval sec5Ex16YPrime (pderiv k (f i))) *
          ∑ j : Fin 5, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 5 ⊕ Fin 5) D₁₆))
        = ∑ j : Fin 5, C (∑ k : Fin 5, eval sec5Ex16YPrime (pderiv k (f i)) * G₀ k j) *
            X (Sum.inr j) := by
          trans ∑ j : Fin 5, (∑ k : Fin 5, C (eval sec5Ex16YPrime (pderiv k (f i))) *
              C (G₀ k j)) * X (Sum.inr j)
          · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [map_sum, map_mul]
      _ = ∑ j : Fin 5, C (eval sec5Ex16YPrime (if ![0, 1, 4] i = j then
            (16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 : MvPolynomial (Fin 5) D₁₆) else 0)) *
            X (Sum.inr j) := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
          have hg : ∀ k, G₀ k j = eval sec5Ex16YPrime (sec5Ex16G x₂ x₂ k j) := fun _ ↦ rfl
          simp_rw [hg, ← map_mul, ← map_sum]
          exact congrArg (eval sec5Ex16YPrime) (hjac i j)
      _ = C (x₂ ^ 4 * sec5Ex16S) * X (Sum.inr (![0, 1, 4] i)) := by
          induction i using fin3_elim <;>
            simp [Fin.sum_univ_five, hP_0]
  intro i
  have hst := scaled_taylor_congruence sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀ (hdeg i)
  have hcoeff : C (sec5Ex16S ^ 3 * eval sec5Ex16YPrime (f i)) +
        (C (sec5Ex16S ^ (3 - 1) * x₂ ^ 4) *
            (C (x₂ ^ 4 * sec5Ex16S) * (X (Sum.inr (![0, 1, 4] i)) :
              MvPolynomial (Fin 5 ⊕ Fin 5) D₁₆)) +
          C ((x₂ ^ 4) ^ 2) * (rename Sum.inr (Q i) : MvPolynomial (Fin 5 ⊕ Fin 5) D₁₆)) =
        C (x₂ ^ 8) * (rename Sum.inr (g i) : MvPolynomial (Fin 5 ⊕ Fin 5) D₁₆) := by
    have hfi : eval sec5Ex16YPrime (f i) = x₂ ^ 8 * sec5Ex16B i := hev.2.1 i
    simp only [g, hfi, map_add, map_mul, map_pow, rename_C, rename_X,
      show (3 - 1 : ℕ) = 2 by rfl]
    ring
  have hsum_set : Set.range (fun k : Fin 5 ↦ C sec5Ex16S * (X (Sum.inl k) -
      C (sec5Ex16YPrime k)) - C (x₂ ^ 4) * ∑ j : Fin 5, C (G₀ k j) * X (Sum.inr j)) =
      Set.range h := by
    congr 1; funext k; exact (scaledTaylorH_def sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀ k).symm
  dsimp only at hst
  rw [hsum_set, hlin i, sub_sub, hcoeff] at hst
  exact hst

/-- Exact Section 5 computation for `ex 16` (`main.tex:894-1033`): verifies `P(y') = x₂⁴ s` with
`s ≡ 1 (mod x₂¹²)`, `f_i(y') = x₂⁸ b_i` with `b_i ∈ (x₂⁴)`, `(∂f/∂Y) * G = P diag(T₁, T₂, T₅)`,
the congruence `s³ f_i(Y) - x₂⁸ g_i(T) ∈ (h)` over `A[a₁, a₂]`, and over `D = (A[a₁, a₂])_s`
the inclusion `I(Y) ⊆ (h, g)` and elimination / localization isomorphisms
`D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)`. -/
theorem sec5Ex16_computation :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂ : D₀ := C ex10LocalX2
    let f₀ : MvPolynomial (Fin 5) D₀ := -(X 3 ^ 2 - C x₂ * X 1 * X 2)
    let f₁ : MvPolynomial (Fin 5) D₀ := -(X 2 ^ 2 - C (x₂ ^ 2) * X 0 * X 1)
    let f₂ : MvPolynomial (Fin 5) D₀ := 4 * X 2 * X 3 * X 4 - C (x₂ ^ 2)
    let f : Fin 3 → MvPolynomial (Fin 5) D₀ := ![f₀, f₁, f₂]
    let P : MvPolynomial (Fin 5) D₀ := 16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2
    let G₀ : Matrix (Fin 5) (Fin 5) D₀ := (sec5Ex16G x₂ x₂).map (eval sec5Ex16YPrime)
    let h := scaledTaylorH sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀
    let Q := fun i : Fin 3 ↦ taylorScaledQuadRemainder sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀ 3 (f i)
    let g := fun i : Fin 3 ↦ C (sec5Ex16S ^ 3) * (C (sec5Ex16B i) + X (![0, 1, 4] i)) + Q i
    let D := Localization.Away sec5Ex16S
    let φ : D₀ →+* D := algebraMap D₀ D
    let I_fD : Ideal (MvPolynomial (Fin 5) D) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map φ (f i))
    let hD := fun k : Fin 5 ↦ MvPolynomial.map φ (h k)
    let gD := fun i : Fin 3 ↦ MvPolynomial.map φ (g i)
    let I_hg : Ideal (MvPolynomial (Fin 5 ⊕ Fin 5) D) :=
      Ideal.span (Set.range (Sum.elim hD fun i ↦ rename Sum.inr (gD i)))
    let I_g : Ideal (MvPolynomial (Fin 5) D) := Ideal.span (Set.range gD)
    eval sec5Ex16YPrime P = x₂ ^ 4 * sec5Ex16S ∧
      (sec5Ex16S - 1 ∈ Ideal.span {x₂ ^ 12}) ∧
      (∀ i : Fin 3, eval sec5Ex16YPrime (f i) = x₂ ^ 8 * sec5Ex16B i) ∧
      (∀ i : Fin 3, sec5Ex16B i ∈ Ideal.span {x₂ ^ 4}) ∧
      (∀ (i : Fin 3) (j : Fin 5),
        ∑ k : Fin 5, pderiv k (f i) * sec5Ex16G x₂ x₂ k j =
          if ![0, 1, 4] i = j then P else 0) ∧
      (∀ i : Fin 3, C (sec5Ex16S ^ 3) * rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i) ∈
        Ideal.span (Set.range h)) ∧
      Ideal.map (rename Sum.inl) I_fD ≤ I_hg ∧
      ∃ e : (MvPolynomial (Fin 5 ⊕ Fin 5) D ⧸ I_hg) ≃ₐ[D] (MvPolynomial (Fin 5) D ⧸ I_g),
        ∀ u, Nonempty (Localization.Away u ≃ₐ[D] Localization.Away (e u)) := by
  intro D₀ x₂ f₀ f₁ f₂ f P G₀ h Q g D φ I_fD hD gD I_hg I_g
  have hev := sec5Ex16_eval_facts
  have hcong := sec5Ex16_hcong
  have hs_unit : IsUnit (φ sec5Ex16S) := IsLocalization.Away.algebraMap_isUnit sec5Ex16S
  have hI_le : Ideal.map (rename Sum.inl) I_fD ≤ I_hg := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    intro i
    have hmap : MvPolynomial.map φ
        (C (sec5Ex16S ^ 3) * rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i)) ∈ I_hg := by
      have hsub : Ideal.span (Set.range h) ≤ I_hg.comap (MvPolynomial.map φ) := by
        rw [Ideal.span_le, Set.range_subset_iff]
        intro k; exact Ideal.subset_span ⟨Sum.inl k, rfl⟩
      exact hsub (hcong i)
    have hsimp : MvPolynomial.map φ
        (C (sec5Ex16S ^ 3) * rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i)) =
        C (φ sec5Ex16S ^ 3) * rename Sum.inl (MvPolynomial.map φ (f i)) -
          C (φ (x₂ ^ 8)) * rename Sum.inr (gD i) := by
      simp only [map_sub, map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_rename, gD]
    rw [hsimp] at hmap
    have h1 : C (φ sec5Ex16S ^ 3) * rename Sum.inl (MvPolynomial.map φ (f i)) ∈ I_hg := by
      have h2 : C (φ (x₂ ^ 8)) * rename Sum.inr (gD i) ∈ I_hg :=
        I_hg.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩)
      simpa using I_hg.add_mem hmap h2
    have hu : IsUnit (C (φ sec5Ex16S ^ 3) : MvPolynomial (Fin 5 ⊕ Fin 5) D) :=
      IsUnit.map C (hs_unit.pow 3)
    have hm := I_hg.mul_mem_left (↑hu.unit⁻¹ : MvPolynomial (Fin 5 ⊕ Fin 5) D) h1
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at hm
  let p : Fin 5 → MvPolynomial (Fin 5) D := fun k ↦
    C (φ sec5Ex16S * φ (sec5Ex16YPrime k)) + C (φ (x₂ ^ 4)) * ∑ j : Fin 5, C (φ (G₀ k j)) * X j
  have hp_eq : ∀ k : Fin 5, hD k = C (φ sec5Ex16S) * X (Sum.inl k) - rename Sum.inr (p k) := by
    intro k
    have hk : h k = C sec5Ex16S * (X (Sum.inl k) - C (sec5Ex16YPrime k)) -
        C (x₂ ^ 4) * ∑ j : Fin 5, C (G₀ k j) * X (Sum.inr j) := scaledTaylorH_def _ _ _ _ k
    dsimp only [hD]; rw [hk]
    simp only [p, map_sub, map_mul, map_add, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
      rename_C, rename_X]
    ring
  have hI_hg_eq : I_hg = Ideal.span (Set.range (Sum.elim
      (fun k ↦ C (φ sec5Ex16S) * X (Sum.inl k) - rename Sum.inr (p k))
      fun i ↦ rename Sum.inr (gD i))) := by
    refine congrArg Ideal.span <| by
      ext z; constructor <;> rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl a, (hp_eq a).symm⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl a, hp_eq a⟩
      · exact ⟨Sum.inr i, rfl⟩
  let e : (MvPolynomial (Fin 5 ⊕ Fin 5) D ⧸ I_hg) ≃ₐ[D] (MvPolynomial (Fin 5) D ⧸ I_g) :=
    (Ideal.quotientEquivAlgOfEq D hI_hg_eq).trans
      (sec5_linearElimAlgEquiv (φ sec5Ex16S) hs_unit p gD)
  exact ⟨hev.1, hev.2.2.1, hev.2.1, hev.2.2.2, sec5Ex16_jac_pderiv x₂, hcong, hI_le, e,
    fun u ↦ ⟨algEquiv_localizationAway e u⟩⟩

private lemma sec5Ex16YPrime_two :
    sec5Ex16YPrime 2 =
      (C ex10LocalX2 : MvPolynomial (Fin 2) ex10LocalRing) *
        (1 + X 0 * (C ex10LocalX2 : MvPolynomial (Fin 2) ex10LocalRing)) := by
  change sec5Ex16ToD (Polynomial.X * (1 + Polynomial.C (X 0) * Polynomial.X)) = _
  rw [map_mul, map_add, map_one, map_mul, sec5Ex16ToD_X, sec5Ex16ToD_C_X0]

private lemma sec5Ex16YPrime_three :
    sec5Ex16YPrime 3 =
      (C ex10LocalX2 : MvPolynomial (Fin 2) ex10LocalRing) *
        (1 + X 1 * (C ex10LocalX2 : MvPolynomial (Fin 2) ex10LocalRing) ^ 2) := by
  change sec5Ex16ToD (Polynomial.X * (1 + Polynomial.C (X 1) * Polynomial.X ^ 2)) = _
  rw [map_mul, map_add, map_one, map_mul, map_pow, sec5Ex16ToD_X, sec5Ex16ToD_C_X1]

private lemma sec5Ex16_G₀_10 :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    ((sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)) 1 0 = 0 := by
  intro D₀ x₂D
  have h : sec5Ex16G x₂D x₂D 1 0 = (X 4 ^ 2 : MvPolynomial (Fin 5) D₀) * 0 := rfl
  rw [Matrix.map_apply, h, mul_zero, map_zero]

private lemma sec5Ex16_G₀_30 :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    ((sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)) 3 0 =
      -8 * sec5Ex16YPrime 2 ^ 2 * sec5Ex16YPrime 3 * sec5Ex16YPrime 4 ^ 2 := by
  intro D₀ x₂D
  have h : sec5Ex16G x₂D x₂D 3 0 =
      (X 4 ^ 2 : MvPolynomial (Fin 5) D₀) * (-8 * X 2 ^ 2 * X 3) := rfl
  rw [Matrix.map_apply, h]
  simp only [map_mul, map_neg, map_pow, map_ofNat, eval_X]; ring

private lemma sec5Ex16_G₀_01 :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    ((sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)) 0 1 = 0 := by
  intro D₀ x₂D
  have h : sec5Ex16G x₂D x₂D 0 1 = (X 4 ^ 2 : MvPolynomial (Fin 5) D₀) * 0 := rfl
  rw [Matrix.map_apply, h, mul_zero, map_zero]

private lemma sec5Ex16_G₀_21 :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    ((sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)) 2 1 =
      -8 * sec5Ex16YPrime 2 * sec5Ex16YPrime 3 ^ 2 * sec5Ex16YPrime 4 ^ 2 := by
  intro D₀ x₂D
  have h : sec5Ex16G x₂D x₂D 2 1 =
      (X 4 ^ 2 : MvPolynomial (Fin 5) D₀) * (-8 * X 2 * X 3 ^ 2) := rfl
  rw [Matrix.map_apply, h]
  simp only [map_mul, map_neg, map_pow, map_ofNat, eval_X]; ring

private lemma sec5Ex16_Q0_lead :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    let G₀ : Matrix (Fin 5) (Fin 5) D₀ := (sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)
    let Q₀ := taylorScaledQuadRemainder sec5Ex16S (x₂D ^ 4) sec5Ex16YPrime G₀ 3
      (-(X 3 ^ 2 - C x₂D * X 1 * X 2))
    (4 * (1 + X 1 * x₂D ^ 2) ^ 2) * eval ![1, 0, 0, 0, 0] Q₀ = -(x₂D ^ 6 * sec5Ex16S ^ 3) := by
  intro D₀ x₂D G₀ Q₀
  have hsum12 : (Finsupp.single (1 : Fin 5) 1 + Finsupp.single 2 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htf : taylor sec5Ex16YPrime (-(X 3 ^ 2 - C x₂D * X 1 * X 2) :
        MvPolynomial (Fin 5) D₀) =
      (C (-(sec5Ex16YPrime 3 ^ 2 - x₂D * sec5Ex16YPrime 1 * sec5Ex16YPrime 2)) +
        ∑ k : Fin 5, C (![0, x₂D * sec5Ex16YPrime 2, x₂D * sec5Ex16YPrime 1,
          -(2 * sec5Ex16YPrime 3), 0] k) * X k) +
        (monomial (Finsupp.single 3 2) (-1) +
          monomial (Finsupp.single 1 1 + Finsupp.single 2 1) x₂D) := by
    have hv1 : (![0, x₂D * sec5Ex16YPrime 2, x₂D * sec5Ex16YPrime 1,
        -(2 * sec5Ex16YPrime 3), 0] : Fin 5 → D₀) 1 = x₂D * sec5Ex16YPrime 2 := rfl
    have hv2 : (![0, x₂D * sec5Ex16YPrime 2, x₂D * sec5Ex16YPrime 1,
        -(2 * sec5Ex16YPrime 3), 0] : Fin 5 → D₀) 2 = x₂D * sec5Ex16YPrime 1 := rfl
    have hv3 : (![0, x₂D * sec5Ex16YPrime 2, x₂D * sec5Ex16YPrime 1,
        -(2 * sec5Ex16YPrime 3), 0] : Fin 5 → D₀) 3 = -(2 * sec5Ex16YPrime 3) := rfl
    have hv4 : (![0, x₂D * sec5Ex16YPrime 2, x₂D * sec5Ex16YPrime 1,
        -(2 * sec5Ex16YPrime 3), 0] : Fin 5 → D₀) 4 = 0 := rfl
    have hm32 : monomial (Finsupp.single (3 : Fin 5) 2) (-1 : D₀) = -(X 3 ^ 2) := by
      rw [← C_mul_X_pow_eq_monomial, map_neg, map_one, neg_one_mul]
    have hm12 : monomial (Finsupp.single (1 : Fin 5) 1 + Finsupp.single 2 1) x₂D =
        C x₂D * X 1 * X 2 := by
      rw [mul_assoc, X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    simp only [map_neg, map_sub, map_pow, map_mul, map_ofNat, taylor_X, taylor_C,
      Fin.sum_univ_five, Matrix.cons_val_zero, hv1, hv2, hv3, hv4, C_0, zero_mul, zero_add,
      add_zero, hm32, hm12]
    ring
  have hQ0_eq : Q₀ = C (-sec5Ex16S) * (∑ j : Fin 5, C (G₀ 3 j) * X j) ^ 2 +
      C (x₂D * sec5Ex16S) * ((∑ j : Fin 5, C (G₀ 1 j) * X j) *
        (∑ j : Fin 5, C (G₀ 2 j) * X j)) := by
    dsimp only [Q₀]
    rw [taylorScaledQuadRemainder_eq_quadTrunc, htf, taylorQuadTrunc_add,
      taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
      taylorQuadTrunc_add, taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
      taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum12]), hsum12]
    simp only [Finsupp.sum_single_index, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Fin.prod_univ_five, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
      pow_zero, mul_one, pow_one, Nat.sub_self, show 3 - 2 = 1 by rfl]
    ring_nf
  have hG10 : G₀ 1 0 = 0 := sec5Ex16_G₀_10
  have hG30 : G₀ 3 0 = -8 * sec5Ex16YPrime 2 ^ 2 * sec5Ex16YPrime 3 * sec5Ex16YPrime 4 ^ 2 :=
    sec5Ex16_G₀_30
  have hev0 : eval ![1, 0, 0, 0, 0] Q₀ = -sec5Ex16S * G₀ 3 0 ^ 2 := by
    rw [hQ0_eq]
    simp [Fin.sum_univ_five, hG10]
  rw [hev0, hG30, sec5Ex16YPrime_two, sec5Ex16YPrime_three]
  dsimp only [sec5Ex16S]; ring

private lemma sec5Ex16_Q1_lead :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    let G₀ : Matrix (Fin 5) (Fin 5) D₀ := (sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)
    let Q₁ := taylorScaledQuadRemainder sec5Ex16S (x₂D ^ 4) sec5Ex16YPrime G₀ 3
      (-(X 2 ^ 2 - C (x₂D ^ 2) * X 0 * X 1))
    (4 * (1 + X 0 * x₂D) ^ 2) * eval ![0, 1, 0, 0, 0] Q₁ = -(x₂D ^ 6 * sec5Ex16S ^ 3) := by
  intro D₀ x₂D G₀ Q₁
  have hsum01 : (Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htf : taylor sec5Ex16YPrime (-(X 2 ^ 2 - C (x₂D ^ 2) * X 0 * X 1) :
        MvPolynomial (Fin 5) D₀) =
      (C (-(sec5Ex16YPrime 2 ^ 2 - x₂D ^ 2 * sec5Ex16YPrime 0 * sec5Ex16YPrime 1)) +
        ∑ k : Fin 5, C (![x₂D ^ 2 * sec5Ex16YPrime 1, x₂D ^ 2 * sec5Ex16YPrime 0,
          -(2 * sec5Ex16YPrime 2), 0, 0] k) * X k) +
        (monomial (Finsupp.single 2 2) (-1) +
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (x₂D ^ 2)) := by
    have hv2 : (![x₂D ^ 2 * sec5Ex16YPrime 1, x₂D ^ 2 * sec5Ex16YPrime 0,
        -(2 * sec5Ex16YPrime 2), 0, 0] : Fin 5 → D₀) 2 = -(2 * sec5Ex16YPrime 2) := rfl
    have hv3 : (![x₂D ^ 2 * sec5Ex16YPrime 1, x₂D ^ 2 * sec5Ex16YPrime 0,
        -(2 * sec5Ex16YPrime 2), 0, 0] : Fin 5 → D₀) 3 = 0 := rfl
    have hv4 : (![x₂D ^ 2 * sec5Ex16YPrime 1, x₂D ^ 2 * sec5Ex16YPrime 0,
        -(2 * sec5Ex16YPrime 2), 0, 0] : Fin 5 → D₀) 4 = 0 := rfl
    have hm22 : monomial (Finsupp.single (2 : Fin 5) 2) (-1 : D₀) = -(X 2 ^ 2) := by
      rw [← C_mul_X_pow_eq_monomial, map_neg, map_one, neg_one_mul]
    have hm01 : monomial (Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1) (x₂D ^ 2) =
        C (x₂D ^ 2) * X 0 * X 1 := by
      rw [mul_assoc, X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    simp only [map_neg, map_sub, map_pow, map_mul, map_ofNat, taylor_X, taylor_C,
      Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, hv4, C_0, zero_mul,
      add_zero, hm22, hm01]
    ring
  have hQ1_eq : Q₁ = C (-sec5Ex16S) * (∑ j : Fin 5, C (G₀ 2 j) * X j) ^ 2 +
      C (x₂D ^ 2 * sec5Ex16S) * ((∑ j : Fin 5, C (G₀ 0 j) * X j) *
        (∑ j : Fin 5, C (G₀ 1 j) * X j)) := by
    dsimp only [Q₁]
    rw [taylorScaledQuadRemainder_eq_quadTrunc, htf, taylorQuadTrunc_add,
      taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
      taylorQuadTrunc_add, taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
      taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum01]), hsum01]
    simp only [Finsupp.sum_single_index, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Fin.prod_univ_five, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
      pow_zero, mul_one, pow_one, Nat.sub_self, show 3 - 2 = 1 by rfl]
    ring_nf
  have hG01 : G₀ 0 1 = 0 := sec5Ex16_G₀_01
  have hG21 : G₀ 2 1 = -8 * sec5Ex16YPrime 2 * sec5Ex16YPrime 3 ^ 2 * sec5Ex16YPrime 4 ^ 2 :=
    sec5Ex16_G₀_21
  have hev1 : eval ![0, 1, 0, 0, 0] Q₁ = -sec5Ex16S * G₀ 2 1 ^ 2 := by
    rw [hQ1_eq]
    simp [Fin.sum_univ_five, hG01]
  rw [hev1, hG21, sec5Ex16YPrime_two, sec5Ex16YPrime_three]
  dsimp only [sec5Ex16S]; ring

/-- Exact verification of the printed `s` factorization (`main.tex:911-915`) and the `T₁²`/`T₂²`
leading coefficients `-x₂⁶ / (4 t₄²)` and `-x₂⁶ / (4 t₃²)` of `Q₁, Q₂` (`main.tex:941, 950`). -/
theorem sec5Ex16_printed_formula_checks {R : Type*} [CommRing R] (a₁ a₂ x₂ : R) :
    let t₃ := 1 + a₁ * x₂
    let t₄ := 1 + a₂ * x₂ ^ 2
    let s_tex := a₁ ^ 8 * a₂ ^ 2 * x₂ ^ 12 - 2 * a₁ ^ 5 * a₂ ^ 4 * x₂ ^ 13 +
      a₁ ^ 2 * a₂ ^ 6 * x₂ ^ 14 - 2 * a₁ ^ 6 * a₂ ^ 3 * x₂ ^ 12 +
      2 * a₁ ^ 3 * a₂ ^ 5 * x₂ ^ 13 - a₁ ^ 4 * a₂ ^ 4 * x₂ ^ 12 +
      2 * a₁ * a₂ ^ 6 * x₂ ^ 13 + 2 * a₁ ^ 8 * a₂ * x₂ ^ 10 -
      4 * a₁ ^ 5 * a₂ ^ 3 * x₂ ^ 11 + 4 * a₁ ^ 2 * a₂ ^ 5 * x₂ ^ 12 -
      4 * a₁ ^ 6 * a₂ ^ 2 * x₂ ^ 10 + 4 * a₁ ^ 3 * a₂ ^ 4 * x₂ ^ 11 + a₂ ^ 6 * x₂ ^ 12 +
      2 * a₁ * a₂ ^ 5 * x₂ ^ 11 + a₁ ^ 8 * x₂ ^ 8 - 2 * a₁ ^ 5 * a₂ ^ 2 * x₂ ^ 9 +
      3 * a₁ ^ 2 * a₂ ^ 4 * x₂ ^ 10 - 2 * a₁ ^ 6 * a₂ * x₂ ^ 8 +
      2 * a₁ ^ 3 * a₂ ^ 3 * x₂ ^ 9 + a₁ ^ 4 * a₂ ^ 2 * x₂ ^ 8 - 2 * a₁ ^ 4 * a₂ * x₂ ^ 6 +
      2 * a₁ * a₂ ^ 3 * x₂ ^ 7 + 2 * a₁ ^ 2 * a₂ ^ 2 * x₂ ^ 6 + 2 * a₂ ^ 3 * x₂ ^ 6 -
      2 * a₁ ^ 4 * x₂ ^ 4 + 2 * a₁ * a₂ ^ 2 * x₂ ^ 5 + 2 * a₁ ^ 2 * a₂ * x₂ ^ 4 + 1
    let w₅ := 1 - a₁ * x₂ + (a₁ ^ 2 - a₂) * x₂ ^ 2 + (-a₁ ^ 3 + a₁ * a₂) * x₂ ^ 3 + a₂ ^ 2 * x₂ ^ 4
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂D : D₀ := C ex10LocalX2
    let G₀ : Matrix (Fin 5) (Fin 5) D₀ := (sec5Ex16G x₂D x₂D).map (eval sec5Ex16YPrime)
    let Q₀ := taylorScaledQuadRemainder sec5Ex16S (x₂D ^ 4) sec5Ex16YPrime G₀ 3
      (-(X 3 ^ 2 - C x₂D * X 1 * X 2))
    let Q₁ := taylorScaledQuadRemainder sec5Ex16S (x₂D ^ 4) sec5Ex16YPrime G₀ 3
      (-(X 2 ^ 2 - C (x₂D ^ 2) * X 0 * X 1))
    s_tex = (t₃ * t₄ * w₅) ^ 2 ∧
      (4 * (1 + X 1 * x₂D ^ 2) ^ 2) * eval ![1, 0, 0, 0, 0] Q₀ = -(x₂D ^ 6 * sec5Ex16S ^ 3) ∧
      (4 * (1 + X 0 * x₂D) ^ 2) * eval ![0, 1, 0, 0, 0] Q₁ = -(x₂D ^ 6 * sec5Ex16S ^ 3) := by
  intro t₃ t₄ s_tex w₅ D₀ x₂D G₀ Q₀ Q₁
  exact ⟨by simp only [s_tex, t₃, t₄, w₅]; ring, sec5Ex16_Q0_lead, sec5Ex16_Q1_lead⟩

private noncomputable def sec5Ex16ToPSBase : ex10CoordRing →+* PowerSeries ℚ :=
  Ideal.Quotient.lift ex10RelIdeal
    (eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2]) fun p hp ↦ by
      have hrel : ex10RelIdeal = Ideal.span {X 0 ^ 2 - X 1 ^ 3} := rfl
      rw [hrel, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring

private lemma sec5Ex16ToPS_constantCoeff (q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.constantCoeff
      (eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] q) =
      aeval (0 : Fin 2 → ℚ) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂Hom_C, PowerSeries.constantCoeff_C, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
  | mul_X a k _ =>
    rw [map_mul, map_mul, map_mul, eval₂Hom_X', aeval_X, Pi.zero_apply, mul_zero]
    fin_cases k
    · change PowerSeries.constantCoeff
          (eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] a) *
          PowerSeries.constantCoeff (PowerSeries.X ^ 3) = 0
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), mul_zero]
    · change PowerSeries.constantCoeff
          (eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] a) *
          PowerSeries.constantCoeff (PowerSeries.X ^ 2) = 0
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), mul_zero]

private lemma sec5Ex16ToPSBase_isUnit (s : ex10MaxIdeal.primeCompl) :
    IsUnit (sec5Ex16ToPSBase (s : ex10CoordRing)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (s : ex10CoordRing)
  have hmem : ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal p) ∉ cuspMaxIdeal := by
    rw [hp]; exact s.2
  have hz : cuspEvalZeroHom (Ideal.Quotient.mk cuspRelIdeal
      (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) p)) ≠ 0 := hmem
  have hp0 : aeval (0 : Fin 2 → ℚ) p ≠ 0 := fun h0 ↦ hz <| by
    change aeval (0 : Fin 2 → ℚ) (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) p) = 0
    rw [renameEquiv_apply, aeval_rename, show (0 : Fin 2 → ℚ) ∘ Equiv.swap 0 1 = 0 from rfl, h0]
  have hmk : sec5Ex16ToPSBase (Ideal.Quotient.mk ex10RelIdeal p) =
      eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] p := rfl
  rw [← hp, hmk, PowerSeries.isUnit_iff_constantCoeff, sec5Ex16ToPS_constantCoeff]
  exact Ne.isUnit hp0

private noncomputable def sec5Ex16LocalToPS : ex10LocalRing →+* PowerSeries ℚ :=
  IsLocalization.lift (M := ex10MaxIdeal.primeCompl) (g := sec5Ex16ToPSBase)
    sec5Ex16ToPSBase_isUnit

private lemma sec5Ex16LocalToPS_x2 : sec5Ex16LocalToPS ex10LocalX2 = PowerSeries.X ^ 2 := by
  let x2c : ex10CoordRing := Ideal.Quotient.mk ex10RelIdeal (X 1)
  have hx2 : ex10LocalX2 = algebraMap ex10CoordRing ex10LocalRing x2c := rfl
  have hl : sec5Ex16LocalToPS (algebraMap ex10CoordRing ex10LocalRing x2c) =
      sec5Ex16ToPSBase x2c :=
    IsLocalization.lift_eq (M := ex10MaxIdeal.primeCompl) sec5Ex16ToPSBase_isUnit x2c
  have hb : sec5Ex16ToPSBase x2c =
      eval₂Hom PowerSeries.C ![PowerSeries.X ^ 3, PowerSeries.X ^ 2] (X 1) := rfl
  rw [hx2, hl, hb]
  simp only [eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **Disproof of `main.tex:931, 987-990` (Example 27)**:
1. Over `ex10LocalRing[a₁, a₂]`, printed `y'₅` (`main.tex:931`, with `-(a₁³ + a₁ a₂)/4`) makes
   `(4 t₃ t₄ y'₅_printed)² ≠ s_tex` (`-2 a₁ a₂ x₂³` discrepancy), and even the sign-corrected
   degree-4 `y'₅_fac` fails `4 y'₃ y'₄ y'₅_fac - x₂² ∈ (x₂⁸)`;
2. Printed `g₂`'s constant term `g2_const_printed` (`main.tex:987-988`) does not lie in `(x₂⁴)`
   and reduces modulo `maximalIdeal ex10LocalRing` at `(a₁ = 1, a₂ = 1)` to `-1 ≠ 0`, whereas
   the true remainder `b₂ ∈ (x₂⁴)` (Lean `sec5Ex16B 1`) maps to `0` for every `(a₁, a₂)`;
3. Printed `g₃` (`main.tex:990`) pairs `s³` with `T₃` (`X 2`), whereas `((∂f₃/∂Y) * G)` (for
   `f₃ = 4 Y₃ Y₄ Y₅ - x₂²` in Example 11, Lean 0-indexed `f₂`) vanishes at column `2` (`T₃`)
   and equals `P` at column `4` (`T₅`), causing `g₃_printed` and true `g₃` to differ at
   `T = (0, 0, 1, 0, 0)` by `-s³ ≠ 0`. -/
theorem sec5Ex16_printed_errata :
    let D₀ := MvPolynomial (Fin 2) ex10LocalRing
    let x₂ : D₀ := C ex10LocalX2
    let t₃ : D₀ := 1 + X 0 * x₂
    let t₄ : D₀ := 1 + X 1 * x₂ ^ 2
    let inv4 : D₀ := C (algebraMap ℚ ex10LocalRing (1 / 4))
    let y5_fac : D₀ := inv4 * (1 - X 0 * x₂ + (X 0 ^ 2 - X 1) * x₂ ^ 2 +
      (-X 0 ^ 3 + X 0 * X 1) * x₂ ^ 3 + X 1 ^ 2 * x₂ ^ 4)
    let y5_printed : D₀ := inv4 * (1 - X 0 * x₂ + (X 0 ^ 2 - X 1) * x₂ ^ 2 -
      (X 0 ^ 3 + X 0 * X 1) * x₂ ^ 3 + X 1 ^ 2 * x₂ ^ 4)
    let s_tex : D₀ := (4 * t₃ * t₄ * y5_fac) ^ 2
    let g2_const_printed : D₀ := -(X 0 ^ 2) + 6 * X 0 ^ 6 * x₂ ^ 4 -
      30 * X 0 ^ 5 * X 1 ^ 3 * x₂ ^ 9 - 45 * X 0 ^ 4 * X 1 ^ 4 * x₂ ^ 10 -
      6 * X 0 ^ 4 * X 1 ^ 2 * x₂ ^ 6 - 6 * X 0 ^ 4 * X 1 * x₂ ^ 4 -
      6 * X 0 ^ 3 * X 1 ^ 3 * x₂ ^ 7 - 6 * X 0 ^ 3 * X 1 ^ 2 * x₂ ^ 5 -
      6 * X 0 ^ 2 * X 1 ^ 3 * x₂ ^ 6
    let f₂ : MvPolynomial (Fin 5) D₀ := 4 * X 2 * X 3 * X 4 - C (x₂ ^ 2)
    let G₀ : Matrix (Fin 5) (Fin 5) D₀ := (sec5Ex16G x₂ x₂).map (eval sec5Ex16YPrime)
    let Q₂ := taylorScaledQuadRemainder sec5Ex16S (x₂ ^ 4) sec5Ex16YPrime G₀ 3 f₂
    (4 * t₃ * t₄ * y5_printed) ^ 2 ≠ s_tex ∧
      4 * (x₂ * t₃) * (x₂ * t₄) * y5_fac - x₂ ^ 2 ∉ Ideal.span {x₂ ^ 8} ∧
      g2_const_printed ∉ Ideal.span {x₂ ^ 4} ∧
      (IsLocalRing.residue ex10LocalRing (eval ![1, 1] g2_const_printed) = -1 ∧
        (-1 : IsLocalRing.ResidueField ex10LocalRing) ≠ 0) ∧
      (∀ a : Fin 2 → ex10LocalRing, IsLocalRing.residue ex10LocalRing (eval a (sec5Ex16B 1)) = 0) ∧
      ∑ k : Fin 5, pderiv k f₂ * sec5Ex16G x₂ x₂ k 2 = 0 ∧
      ∑ k : Fin 5, pderiv k f₂ * sec5Ex16G x₂ x₂ k 4 = 16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 ∧
      (aeval ![0, 0, 1, 0, 0] (C (sec5Ex16S ^ 3) * (C (sec5Ex16B 2) + X 4) + Q₂) -
        aeval ![0, 0, 1, 0, 0] (C (sec5Ex16S ^ 3) * (C (sec5Ex16B 2) + X 2) + Q₂) =
        -(sec5Ex16S ^ 3) ∧ -(sec5Ex16S ^ 3) ≠ 0) := by
  intro D₀ x₂ t₃ t₄ inv4 y5_fac y5_printed s_tex g2_const_printed f₂ G₀ Q₂
  have h4inv : (4 : D₀) * inv4 = 1 := by
    have hq : (4 : ex10LocalRing) * algebraMap ℚ ex10LocalRing (1 / 4) = 1 := by
      rw [← map_ofNat (algebraMap ℚ ex10LocalRing) 4, ← map_mul]; norm_num
    dsimp only [inv4]; rw [← map_ofNat C 4, ← map_mul, hq, map_one]
  have h4y_diff : 4 * t₃ * t₄ * (y5_fac - y5_printed) =
      2 * X 0 * X 1 * x₂ ^ 3 * (1 + X 0 * x₂ + X 1 * x₂ ^ 2 + X 0 * X 1 * x₂ ^ 3) := by
    calc 4 * t₃ * t₄ * (y5_fac - y5_printed)
        = (4 * inv4) * t₃ * t₄ * (2 * X 0 * X 1 * x₂ ^ 3) := by
          dsimp only [y5_fac, y5_printed]; ring
      _ = 2 * X 0 * X 1 * x₂ ^ 3 * (1 + X 0 * x₂ + X 1 * x₂ ^ 2 + X 0 * X 1 * x₂ ^ 3) := by
          rw [h4inv, one_mul]; dsimp only [t₃, t₄]; ring
  have hs_ne : (4 * t₃ * t₄ * y5_printed) ^ 2 ≠ s_tex := by
    intro heq
    have hsub0 : (4 * t₃ * t₄ * y5_printed) ^ 2 - s_tex = 0 := sub_eq_zero.mpr heq
    have hval := congrArg (eval ![1, 1]) hsub0
    have hlhs : eval ![1, 1] ((4 * t₃ * t₄ * y5_printed) ^ 2 - s_tex) =
        -(eval ![1, 1] (4 * t₃ * t₄ * (y5_fac - y5_printed)) *
          eval ![1, 1] (4 * t₃ * t₄ * (y5_fac + y5_printed))) := by
      have hsq : (4 * t₃ * t₄ * y5_printed) ^ 2 - s_tex =
          -(4 * t₃ * t₄ * (y5_fac - y5_printed) * (4 * t₃ * t₄ * (y5_fac + y5_printed))) := by
        dsimp only [s_tex]; ring
      rw [hsq, map_neg, map_mul]
    rw [hlhs, h4y_diff, map_zero] at hval
    have hfac1 : eval ![1, 1] (2 * X 0 * X 1 * x₂ ^ 3 *
        (1 + X 0 * x₂ + X 1 * x₂ ^ 2 + X 0 * X 1 * x₂ ^ 3) : D₀) =
        2 * ex10LocalX2 ^ 3 * (1 + ex10LocalX2 + ex10LocalX2 ^ 2 + ex10LocalX2 ^ 3) := by
      simp [x₂]
    have hfac2 : eval ![1, 1] (4 * t₃ * t₄ * (y5_fac + y5_printed)) =
        2 - 2 * ex10LocalX2 ^ 3 - 2 * ex10LocalX2 ^ 4 + 2 * ex10LocalX2 ^ 7 := by
      have hid : 4 * t₃ * t₄ * (y5_fac + y5_printed) = (4 * inv4) * (t₃ * t₄ *
          (2 - 2 * X 0 * x₂ + 2 * (X 0 ^ 2 - X 1) * x₂ ^ 2 - 2 * X 0 ^ 3 * x₂ ^ 3 +
            2 * X 1 ^ 2 * x₂ ^ 4)) := by
        dsimp only [y5_fac, y5_printed]; ring
      rw [hid, map_mul, show eval ![1, 1] (4 * inv4) = 1 from by
        simpa using congrArg (eval ![1, 1]) h4inv, one_mul]
      simp [t₃, t₄, x₂]; ring
    rw [hfac1, hfac2] at hval
    have hps := congrArg sec5Ex16LocalToPS hval
    simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_zero,
      sec5Ex16LocalToPS_x2] at hps
    have hc := congrArg (PowerSeries.coeff 6) hps
    have hp : (-(2 * (PowerSeries.X ^ 2 : PowerSeries ℚ) ^ 3 *
        (1 + PowerSeries.X ^ 2 + (PowerSeries.X ^ 2) ^ 2 + (PowerSeries.X ^ 2) ^ 3) *
        (2 - 2 * (PowerSeries.X ^ 2) ^ 3 - 2 * (PowerSeries.X ^ 2) ^ 4 +
          2 * (PowerSeries.X ^ 2) ^ 7))).coeff 6 = -4 := by
      have hpoly : -(2 * (PowerSeries.X ^ 2 : PowerSeries ℚ) ^ 3 *
          (1 + PowerSeries.X ^ 2 + (PowerSeries.X ^ 2) ^ 2 + (PowerSeries.X ^ 2) ^ 3) *
          (2 - 2 * (PowerSeries.X ^ 2) ^ 3 - 2 * (PowerSeries.X ^ 2) ^ 4 +
            2 * (PowerSeries.X ^ 2) ^ 7)) =
          PowerSeries.C (-4 : ℚ) * PowerSeries.X ^ 6 +
            PowerSeries.X ^ 8 * (-4 - 4 * PowerSeries.X ^ 2 +
              8 * PowerSeries.X ^ 6 + 8 * PowerSeries.X ^ 8 + 8 * PowerSeries.X ^ 10 -
              4 * PowerSeries.X ^ 14 - 4 * PowerSeries.X ^ 16 - 4 * PowerSeries.X ^ 18) := by
        rw [show PowerSeries.C (-4 : ℚ) = -4 from by rw [map_neg, map_ofNat]]; ring
      rw [hpoly, map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
      have hz : PowerSeries.coeff 6 (PowerSeries.X ^ 8 * ((-4 : PowerSeries ℚ) -
          4 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 6 + 8 * PowerSeries.X ^ 8 +
          8 * PowerSeries.X ^ 10 - 4 * PowerSeries.X ^ 14 - 4 * PowerSeries.X ^ 16 -
          4 * PowerSeries.X ^ 18)) = 0 := by
        rw [show (8 : ℕ) = 7 + 1 by rfl, pow_add, mul_assoc]
        exact PowerSeries.coeff_X_pow_mul' _ 7 _
      rw [hz, add_zero]
    rw [hp] at hc
    exact (by norm_num : (-4 : ℚ) ≠ 0) hc
  have hf3_not_mem : 4 * (x₂ * t₃) * (x₂ * t₄) * y5_fac - x₂ ^ 2 ∉ Ideal.span {x₂ ^ 8} := by
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem; obtain ⟨q, hq⟩ := hmem
    have hid : 4 * (x₂ * t₃) * (x₂ * t₄) * y5_fac - x₂ ^ 2 =
        x₂ ^ 6 * (X 0 ^ 2 * X 1 - X 0 ^ 4 + X 0 ^ 2 * X 1 ^ 2 * x₂ ^ 2 -
          X 0 ^ 4 * X 1 * x₂ ^ 2 + X 0 * X 1 ^ 2 * x₂ + X 0 * X 1 ^ 3 * x₂ ^ 3 +
          X 1 ^ 3 * x₂ ^ 2) := by
      calc 4 * (x₂ * t₃) * (x₂ * t₄) * y5_fac - x₂ ^ 2
          = x₂ ^ 2 * ((4 * inv4) * (t₃ * t₄ * (1 - X 0 * x₂ + (X 0 ^ 2 - X 1) * x₂ ^ 2 +
              (-X 0 ^ 3 + X 0 * X 1) * x₂ ^ 3 + X 1 ^ 2 * x₂ ^ 4)) - 1) := by
            dsimp only [y5_fac]; ring
        _ = x₂ ^ 2 * (t₃ * t₄ * (1 - X 0 * x₂ + (X 0 ^ 2 - X 1) * x₂ ^ 2 +
              (-X 0 ^ 3 + X 0 * X 1) * x₂ ^ 3 + X 1 ^ 2 * x₂ ^ 4) - 1) := by
            rw [h4inv, one_mul]
        _ = x₂ ^ 6 * (X 0 ^ 2 * X 1 - X 0 ^ 4 + X 0 ^ 2 * X 1 ^ 2 * x₂ ^ 2 -
              X 0 ^ 4 * X 1 * x₂ ^ 2 + X 0 * X 1 ^ 2 * x₂ + X 0 * X 1 ^ 3 * x₂ ^ 3 +
              X 1 ^ 3 * x₂ ^ 2) := by
            dsimp only [t₃, t₄]; ring
    rw [hid] at hq
    have hval := congrArg (eval ![1, 0]) hq
    have hsimp : eval ![1, 0] (x₂ ^ 6 * (X 0 ^ 2 * X 1 - X 0 ^ 4 +
        X 0 ^ 2 * X 1 ^ 2 * x₂ ^ 2 - X 0 ^ 4 * X 1 * x₂ ^ 2 + X 0 * X 1 ^ 2 * x₂ +
        X 0 * X 1 ^ 3 * x₂ ^ 3 + X 1 ^ 3 * x₂ ^ 2) : D₀) = -(ex10LocalX2 ^ 6) := by
      simp [x₂]
    have hrhs : eval ![1, 0] (x₂ ^ 8 * q) = ex10LocalX2 ^ 8 * eval ![1, 0] q := by
      simp [x₂]
    rw [hsimp, hrhs] at hval
    have hps := congrArg sec5Ex16LocalToPS hval
    simp only [map_neg, map_mul, map_pow, sec5Ex16LocalToPS_x2, ← pow_mul] at hps
    have hmul : (PowerSeries.X ^ 12 : PowerSeries ℚ) =
        PowerSeries.X ^ 12 * (-1 * (PowerSeries.X ^ 4 *
          sec5Ex16LocalToPS (eval ![1, 0] q))) := by
      calc (PowerSeries.X ^ 12 : PowerSeries ℚ)
          = -(-(PowerSeries.X ^ 12)) := by ring
        _ = -(PowerSeries.X ^ 16 * sec5Ex16LocalToPS (eval ![1, 0] q)) := by rw [hps]
        _ = PowerSeries.X ^ 12 * (-1 * (PowerSeries.X ^ 4 *
              sec5Ex16LocalToPS (eval ![1, 0] q))) := by ring
    have h12 : (1 : PowerSeries ℚ) =
        PowerSeries.X ^ 4 * (-1 * sec5Ex16LocalToPS (eval ![1, 0] q)) := by
      have hdiv : (PowerSeries.X ^ 12 : PowerSeries ℚ) * 1 =
          PowerSeries.X ^ 12 * (-1 * (PowerSeries.X ^ 4 *
            sec5Ex16LocalToPS (eval ![1, 0] q))) := by simpa using hmul
      have hc12 := mul_left_cancel₀ (pow_ne_zero 12 PowerSeries.X_ne_zero) hdiv
      exact hc12.trans (by ring)
    have hc0 := congrArg PowerSeries.constantCoeff h12
    simp at hc0
  have hx2m : ex10LocalX2 ∈ IsLocalRing.maximalIdeal ex10LocalRing := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal ex10MaxIdeal ex10LocalRing]
    refine Ideal.mem_map_of_mem _ ?_
    change ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal (X 1)) ∈ cuspMaxIdeal
    change Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) (X 1)) ∈
      cuspMaxIdeal
    rw [renameEquiv_apply, rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
    exact cuspX_mem_cuspMaxIdeal.1
  have hres_x2 : IsLocalRing.residue ex10LocalRing ex10LocalX2 = 0 :=
    (IsLocalRing.residue_eq_zero_iff ex10LocalX2).mpr hx2m
  have hres_g2 : IsLocalRing.residue ex10LocalRing (eval ![1, 1] g2_const_printed) = -1 := by
    simp only [g2_const_printed, x₂, map_sub, map_add, map_neg, map_mul, map_pow, map_one,
      map_ofNat, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hres_x2]
    ring
  have hg2_not_mem : g2_const_printed ∉ Ideal.span {x₂ ^ 4} := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hv := congrArg (fun z ↦ IsLocalRing.residue ex10LocalRing (eval ![1, 1] z)) hq
    simp only [x₂, map_mul, map_pow, eval_C, hres_x2, zero_pow (by decide : 4 ≠ 0), zero_mul,
      hres_g2] at hv
    exact neg_ne_zero.mpr (one_ne_zero (α := IsLocalRing.ResidueField ex10LocalRing)) hv
  have hb1_res : ∀ a : Fin 2 → ex10LocalRing,
      IsLocalRing.residue ex10LocalRing (eval a (sec5Ex16B 1)) = 0 := fun a ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (sec5Ex16_eval_facts.2.2.2 1)
    have hv := congrArg (fun z ↦ IsLocalRing.residue ex10LocalRing (eval a z)) hq
    simpa [map_mul, map_pow, eval_C, hres_x2] using hv
  have hjac := sec5Ex16_jac_pderiv x₂
  have hjac2 : ∑ k : Fin 5, pderiv k f₂ * sec5Ex16G x₂ x₂ k 2 = 0 := by
    simpa [f₂] using hjac 2 2
  have hjac4 :
      ∑ k : Fin 5, pderiv k f₂ * sec5Ex16G x₂ x₂ k 4 = 16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 := by
    simpa [f₂] using hjac 2 4
  have hg3_diff :
      aeval ![0, 0, 1, 0, 0] (C (sec5Ex16S ^ 3) * (C (sec5Ex16B 2) + X 4) + Q₂) -
        aeval ![0, 0, 1, 0, 0] (C (sec5Ex16S ^ 3) * (C (sec5Ex16B 2) + X 2) + Q₂) =
        -(sec5Ex16S ^ 3) := by
    have h2 : (![0, 0, 1, 0, 0] : Fin 5 → D₀) 2 = 1 := rfl
    have h4 : (![0, 0, 1, 0, 0] : Fin 5 → D₀) 4 = 0 := rfl
    simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      h2, h4]
    ring
  have hs_ne0 : -(sec5Ex16S ^ 3) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp sec5Ex16_eval_facts.2.2.1
    have hres_s : IsLocalRing.residue ex10LocalRing (eval 0 sec5Ex16S) = 1 := by
      have hv := congrArg (fun z ↦ IsLocalRing.residue ex10LocalRing (eval 0 z)) hq
      simp only [map_sub, map_one, map_mul, map_pow, eval_C, hres_x2,
        zero_pow (by decide : 12 ≠ 0), zero_mul, sub_eq_zero] at hv
      exact hv
    have hv0 := congrArg (fun z ↦ IsLocalRing.residue ex10LocalRing (eval 0 z)) h0
    simp only [map_neg, map_pow, map_zero, hres_s, one_pow] at hv0
    exact neg_ne_zero.mpr (one_ne_zero (α := IsLocalRing.ResidueField ex10LocalRing)) hv0
  exact ⟨hs_ne, hf3_not_mem, hg2_not_mem,
    ⟨hres_g2, neg_ne_zero.mpr one_ne_zero⟩, hb1_res, hjac2, hjac4, hg3_diff, hs_ne0⟩

end Section5Ex16

end Papers.arxiv_1508_05511
