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
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.Examples
public import Papers.arxiv_1508_05511.Section5Elim
public import Papers.arxiv_1508_05511.SmoothExtension

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_1508_05511.JacobianTaylor

/-!
# Section 5 Worked Computations and Statement Discrepancies: `ex 15` (`arXiv:1508.05511` `v1`)

Formalizes the complete explicit `s, y', h, Q, g` equations, elimination isomorphisms
`D₁₅[Y, T] / (h, T₁, T₄) ≃ₐ[D₁₅] D₁₅[T] / (T₁, T₄) ≃ₐ[D₁₅] D₁₅[T₂, T₃]`, localization
equivalences, and statement-discrepancy disproofs for Example 26 (`main.tex:799-892`):

* `sec5Ex15YPrime`, `sec5Ex15HPoly`: exact `y'` (with `y'₄ = 1`) and `h₁..h₄` matching
  `main.tex:814-818, 871-875` (`- x₁² x₃⁴ T₄ - 1` in `h₄`).
* `sec5Ex15_paper_computation`: verifies `y'`, `P(y') = x₁² x₃⁴`, `f₁(y') = f₂(y') = 0`,
  `scaledTaylorH 1 (-x₁ x₃²) y' G₀ = sec5Ex15HPoly`, `(∂f/∂Y) * G = diag(P, 0, 0, -P)`,
  `Q₁ = Q₂ = 0`, `(f₁, f₂)` and `ex7Ker 0..5` in `(h, T₁, T₄)`, and
  `D₁₅[Y, T] / (h, T₁, T₄) ≃ₐ[D₁₅] D₁₅[T₂, T₃]` + localization isomorphism (`main.tex:799-892`).
* `sec5Ex15_theorem_m_computation`: verifies Theorem 3's scaling `d = x₁² x₃⁴` with
  `scaledTaylorH`, `scaledTaylorG = ![T₁, T₄]`, `(f₁, f₂)` and `ex7Ker 0..5` in `(h_m, g)`, and
  elimination to `D₁₅[T₂, T₃]`.
* `sec5Ex15_printed_errata`: disproves `main.tex:820` vs `875` (`h₄` `T₄`-sign contradiction and
  `y'₄ = -1` failing `f₂(y') = 0` at `main.tex:884`) and `main.tex:830, 888, 891` (`g₂ = T₂` and
  `D[T₃, T₄]` instead of `g₂ = T₄` and `D[T₂, T₃]`).

## Formalization notes

* `main.tex:820, 875, 884` (`ex 15`): `L820` prints `h₄ = Y₄ + x₁² x₃⁴ T₄ + 1` whereas `L875`
  prints `Y₄ - x₁² x₃⁴ T₄ + 1`; both give `y'₄ = -1`, contradicting `f[2] = x₁ x₃² Y₄ - x₁ x₃²`
  at `L884` (`y'₄ = 1`, giving `h₄ = Y₄ - x₁² x₃⁴ T₄ - 1` under `d = -x₁ x₃²`).
* `main.tex:830, 888, 891` (`ex 15`): prints `g₂ = T₂` and `D[T₃, T₄]` instead of `g₂ = T₄` and
  `D[T₂, T₃]`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Section5Ex15

private lemma ex7Local_x_cube_eq :
    let x₁ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 0)
    let x₂ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 1)
    let x₃ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 2)
    x₁ ^ 3 = x₃ ^ 2 ∧ x₂ ^ 3 = x₃ ^ 2 ∧ x₁ ^ 3 * x₃ ^ 6 = x₃ ^ 8 := by
  intro x₁ x₂ x₃
  have h1 : x₁ ^ 3 = x₃ ^ 2 := by
    simp only [x₁, x₃, ← map_pow, ex7X_cube_eq.1]
  have h2 : x₂ ^ 3 = x₃ ^ 2 := by
    simp only [x₂, x₃, ← map_pow, ex7X_cube_eq.2]
  exact ⟨h1, h2, by rw [h1]; ring⟩

private lemma ex7Local_nonzero_check :
    let x₁ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 0)
    let x₃ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 2)
    (-(2 * x₁ * x₃ ^ 2) ≠ 0) ∧ 2 * x₁ ^ 2 * x₃ ^ 4 ≠ 0 ∧ x₃ ^ 8 ≠ 0 := by
  intro x₁ x₃
  have hinj : Function.Injective (algebraMap ex7CoordRing ex7LocalRing) :=
    IsLocalization.injective ex7LocalRing ex7MaxIdeal_primeCompl_le_nonZeroDivisors
  have hbx0 : ex7Branch1 (ex7X 0) = Polynomial.X ^ 2 := ex7Branch1_X 0
  have hbx2 : ex7Branch1 (ex7X 2) = Polynomial.X ^ 3 := ex7Branch1_X 2
  have hn1 : -(2 * x₁ * x₃ ^ 2) ≠ 0 := fun h0 ↦ by
    have hc : -(2 * ex7X 0 * ex7X 2 ^ 2) = 0 := hinj <| by
      simpa only [map_neg, map_mul, map_ofNat, map_pow, map_zero] using h0
    have hb := congrArg ex7Branch1 hc
    rw [map_neg, map_mul, map_mul, map_ofNat, map_pow, hbx0, hbx2, map_zero] at hb
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 8) hb
    have hpol : -(2 * (Polynomial.X : Polynomial ℚ) ^ 2 * (Polynomial.X ^ 3) ^ 2) =
        Polynomial.C (-2 : ℚ) * Polynomial.X ^ 8 := by
      simp only [Polynomial.C_neg, Polynomial.C_ofNat]; ring
    rw [hpol, Polynomial.coeff_C_mul_X_pow] at hcoeff
    norm_num at hcoeff
  have hn2 : 2 * x₁ ^ 2 * x₃ ^ 4 ≠ 0 := fun h0 ↦ by
    have hc : 2 * ex7X 0 ^ 2 * ex7X 2 ^ 4 = 0 := hinj <| by
      simpa only [map_mul, map_ofNat, map_pow, map_zero] using h0
    have hb := congrArg ex7Branch1 hc
    rw [map_mul, map_mul, map_ofNat, map_pow, map_pow, hbx0, hbx2, map_zero] at hb
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 16) hb
    have hpol : 2 * ((Polynomial.X : Polynomial ℚ) ^ 2) ^ 2 * (Polynomial.X ^ 3) ^ 4 =
        Polynomial.C (2 : ℚ) * Polynomial.X ^ 16 := by
      simp only [Polynomial.C_ofNat]; ring
    rw [hpol, Polynomial.coeff_C_mul_X_pow] at hcoeff
    norm_num at hcoeff
  have hn3 : x₃ ^ 8 ≠ 0 := fun h0 ↦ by
    have hc : ex7X 2 ^ 8 = 0 := hinj <| by simpa only [map_pow, map_zero] using h0
    have hb := congrArg ex7Branch1 hc
    rw [map_pow, hbx2, map_zero] at hb
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 24) hb
    rw [show ((Polynomial.X : Polynomial ℚ) ^ 3) ^ 8 = Polynomial.X ^ 24 by ring,
      Polynomial.coeff_X_pow] at hcoeff
    norm_num at hcoeff
  exact ⟨hn1, hn2, hn3⟩

/-- `y' = (a₃ x₁, a₃ x₂, a₁ ∑_{i=0}^7 x₃^i / i!, 1)` over `D₁₅ = ex7LocalRing[a₁, a₃]`
(`main.tex:814-818, 871-875`, with corrected `y'₄ = 1` for `f[2] = x₁ x₃² Y₄ - x₁ x₃²`). -/
@[expose] noncomputable def sec5Ex15YPrime : Fin 4 → MvPolynomial (Fin 2) ex7LocalRing :=
  let a₁ : MvPolynomial (Fin 2) ex7LocalRing := X 0
  let a₃ : MvPolynomial (Fin 2) ex7LocalRing := X 1
  let x₁ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
  let x₂ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
  let x₃ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
  let y₃ : MvPolynomial (Fin 2) ex7LocalRing := a₁ * ∑ i ∈ Finset.range 8,
    C (algebraMap ℚ ex7LocalRing (1 / (Nat.factorial i : ℚ))) * x₃ ^ i
  ![a₃ * x₁, a₃ * x₂, y₃, 1]

/-- Linear relations `h₁..h₄` of `ex 15` (`main.tex:814-818, 871-875` with corrected `h₄` constant
`-1` matching `y'₄ = 1`). -/
@[expose] noncomputable def sec5Ex15HPoly :
    Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) (MvPolynomial (Fin 2) ex7LocalRing) :=
  let x₁ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
  let x₂ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
  let x₃ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
  let h₁ := X (Sum.inl 0) + C (x₁ ^ 3 * x₃ ^ 6) * X (Sum.inr 2) - C (sec5Ex15YPrime 0)
  let h₂ := X (Sum.inl 1) - C (x₁ ^ 2 * x₃ ^ 6) * X (Sum.inr 0) +
    C (x₁ ^ 2 * x₂ * x₃ ^ 6) * X (Sum.inr 2) - C (sec5Ex15YPrime 1)
  let h₃ := X (Sum.inl 2) + C (x₁ ^ 3 * x₃ ^ 6) * X (Sum.inr 1) - C (sec5Ex15YPrime 2)
  let h₄ := X (Sum.inl 3) - C (x₁ ^ 2 * x₃ ^ 4) * X (Sum.inr 3) - C (sec5Ex15YPrime 3)
  ![h₁, h₂, h₃, h₄]

/-- Scaled Taylor relations `h_m` of Theorem 3 (`s = 1`, `d = x₁² x₃⁴`) for `ex 15`. -/
@[expose] noncomputable def sec5Ex15ThmMH :
    Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) (MvPolynomial (Fin 2) ex7LocalRing) :=
  let x₁ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
  let x₂ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
  let x₃ : MvPolynomial (Fin 2) ex7LocalRing :=
    C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
  let G₀ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) ex7LocalRing) :=
    (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
  scaledTaylorH 1 (x₁ ^ 2 * x₃ ^ 4) sec5Ex15YPrime G₀

@[elab_as_elim]
private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i <;> assumption

@[elab_as_elim]
private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

private lemma sec5Ex15G_def' {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    sec5Ex15G x₁ x₂ x₃ =
      (X 3 ^ 2 : MvPolynomial (Fin 4) R) • Matrix.of
        ![![0, 0, C (x₁ ^ 2 * x₃ ^ 4), 0], ![-C (x₁ * x₃ ^ 4), 0, C (x₁ * x₂ * x₃ ^ 4), 0],
          ![0, C (x₁ ^ 2 * x₃ ^ 4), 0, 0], ![0, 0, 0, -C (x₁ * x₃ ^ 2)]] := rfl

private lemma sec5Ex15_G₀_entries :
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
    let x₁ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
    let x₂ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
    let x₃ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
    let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
    ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₁ ^ 2 * x₃ ^ 4, 0],
      ![-(x₁ * x₃ ^ 4), 0, x₁ * x₂ * x₃ ^ 4, 0],
      ![0, x₁ ^ 2 * x₃ ^ 4, 0, 0], ![0, 0, 0, -(x₁ * x₃ ^ 2)]] i j := by
  intro D₁₅ x₁ x₂ x₃ G₀ i j
  have hy3 : sec5Ex15YPrime 3 = 1 := rfl
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp [G₀, sec5Ex15G_def', hy3]

private lemma sec5Ex15_jac_pderiv {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    let f₁ : MvPolynomial (Fin 4) R := C x₂ * X 0 - C x₁ * X 1
    let f₂ : MvPolynomial (Fin 4) R := C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)
    let f : Fin 2 → MvPolynomial (Fin 4) R := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) R := C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2
    ∀ (i : Fin 2) (j : Fin 4),
      ∑ k : Fin 4, pderiv k (f i) * sec5Ex15G x₁ x₂ x₃ k j =
        if i = 0 ∧ j = 0 then P else if i = 1 ∧ j = 3 then -P else 0 := by
  intro f₁ f₂ f P i j
  have h00 : pderiv 0 f₁ = C x₂ := by simp [f₁, pderiv_X]
  have h01 : pderiv 1 f₁ = -C x₁ := by simp [f₁, pderiv_X]
  have h02 : pderiv 2 f₁ = 0 := by simp [f₁, pderiv_X]
  have h03 : pderiv 3 f₁ = 0 := by simp [f₁, pderiv_X]
  have h10 : pderiv 0 f₂ = 0 := by simp [f₂, pderiv_X]
  have h11 : pderiv 1 f₂ = 0 := by simp [f₂, pderiv_X]
  have h12 : pderiv 2 f₂ = 0 := by simp [f₂, pderiv_X]
  have h13 : pderiv 3 f₂ = C (x₁ * x₃ ^ 2) := by simp [f₂, pderiv_X]
  induction i using fin2_elim <;> induction j using fin4_elim
  all_goals try (simp [Fin.sum_univ_four, f, h00, h01, h02, h03, h10, h11, h12, h13,
    sec5Ex15G_def', P]; done)
  all_goals
    simp [Fin.sum_univ_four, f, h00, h01, h02, h03, h10, h11, h12, h13, sec5Ex15G_def', P]
    ring

private lemma sec5Ex15_ex7Ker_le_ideal (d : MvPolynomial (Fin 2) ex7LocalRing)
    (h : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) (MvPolynomial (Fin 2) ex7LocalRing))
    (hh : ∀ k : Fin 4,
      let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
      let x₁ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
      let x₂ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
      let x₃ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
      let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
      scaledTaylorH 1 d sec5Ex15YPrime G₀ k = h k) :
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
    let g : Fin 2 → MvPolynomial (Fin 4) D₁₅ := ![X 0, X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) :=
      Ideal.span (Set.range (Sum.elim h fun i ↦ rename Sum.inr (g i)))
    Ideal.map (rename Sum.inl) (Ideal.span (Set.range fun i : Fin 6 ↦
      rename (Fin.castAdd 1)
        (MvPolynomial.map (algebraMap ex7CoordRing D₁₅) (ex7Ker i)))) ≤ I_hg := by
  intro D₁₅ g I_hg
  let x₁ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
  let x₂ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
  let x₃ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
  let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
  let Q := MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ ⧸ I_hg
  let mk : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ →+* Q := Ideal.Quotient.mk I_hg
  have hmk_h (k : Fin 4) : mk (h k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl k, rfl⟩)
  have hmk_t0 : mk (X (Sum.inr 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inr 0, by simp [g]⟩)
  have halg_D (c : ex7CoordRing) :
      algebraMap ex7CoordRing D₁₅ c = C (algebraMap ex7CoordRing ex7LocalRing c) := by
    rw [IsScalarTower.algebraMap_apply ex7CoordRing ex7LocalRing D₁₅, algebraMap_eq]
  have halg_Q (c : ex7CoordRing) :
      algebraMap ex7CoordRing Q c = mk (C (algebraMap ex7CoordRing D₁₅ c)) := by
    rw [IsScalarTower.algebraMap_apply ex7CoordRing D₁₅ Q]
    rfl
  have hG0 : G₀ 0 0 = 0 ∧ G₀ 0 1 = 0 ∧ G₀ 0 2 = x₁ ^ 2 * x₃ ^ 4 ∧ G₀ 0 3 = 0 :=
    ⟨sec5Ex15_G₀_entries 0 0, sec5Ex15_G₀_entries 0 1,
      sec5Ex15_G₀_entries 0 2, sec5Ex15_G₀_entries 0 3⟩
  have hG1 : G₀ 1 0 = -(x₁ * x₃ ^ 4) ∧ G₀ 1 1 = 0 ∧
      G₀ 1 2 = x₁ * x₂ * x₃ ^ 4 ∧ G₀ 1 3 = 0 :=
    ⟨sec5Ex15_G₀_entries 1 0, sec5Ex15_G₀_entries 1 1,
      sec5Ex15_G₀_entries 1 2, sec5Ex15_G₀_entries 1 3⟩
  have hy0 : sec5Ex15YPrime 0 = X 1 * x₁ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)) = _; ring
  have hy1 : sec5Ex15YPrime 1 = X 1 * x₂ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)) = _; ring
  let u : Q := mk (C (X 1 : D₁₅) + C (d * x₁ * x₃ ^ 4) * X (Sum.inr 2))
  have hx0_eq : mk (X (Sum.inl 0)) = u * algebraMap ex7CoordRing Q (ex7X 0) := by
    have hh0 : scaledTaylorH 1 d sec5Ex15YPrime G₀ 0 = h 0 := hh 0
    rw [scaledTaylorH_def, Fin.sum_univ_four, hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2, hy0] at hh0
    have hm0 := congrArg mk hh0
    rw [hmk_h 0] at hm0
    rw [halg_Q, halg_D]
    change _ = mk (C (X 1 : D₁₅) + C (d * x₁ * x₃ ^ 4) * X (Sum.inr 2)) * mk (C x₁)
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    calc mk (X (Sum.inl 0) - (C (X 1 : D₁₅) + C (d * x₁ * x₃ ^ 4) * X (Sum.inr 2)) * C x₁)
        = mk (C (1 : D₁₅) * (X (Sum.inl 0) - C (X 1 * x₁)) -
            C d * (C 0 * X (Sum.inr 0) + C 0 * X (Sum.inr 1) +
              C (x₁ ^ 2 * x₃ ^ 4) * X (Sum.inr 2) + C 0 * X (Sum.inr 3))) := by
          congr 1; simp only [C_1, one_mul, C_0, zero_mul, add_zero, zero_add, map_mul, map_pow]
          ring
      _ = 0 := hm0
  have hx1_eq : mk (X (Sum.inl 1)) = u * algebraMap ex7CoordRing Q (ex7X 1) := by
    have hh1 : scaledTaylorH 1 d sec5Ex15YPrime G₀ 1 = h 1 := hh 1
    rw [scaledTaylorH_def, Fin.sum_univ_four, hG1.1, hG1.2.1, hG1.2.2.1, hG1.2.2.2, hy1] at hh1
    have hm1 := congrArg mk hh1
    rw [hmk_h 1] at hm1
    rw [halg_Q, halg_D]
    change _ = mk (C (X 1 : D₁₅) + C (d * x₁ * x₃ ^ 4) * X (Sum.inr 2)) * mk (C x₂)
    have hm2 : mk (C (d * x₁ * x₃ ^ 4) * X (Sum.inr 0)) = 0 := by
      rw [map_mul, hmk_t0, mul_zero]
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    calc mk (X (Sum.inl 1) - (C (X 1 : D₁₅) + C (d * x₁ * x₃ ^ 4) * X (Sum.inr 2)) * C x₂)
        = mk ((C (1 : D₁₅) * (X (Sum.inl 1) - C (X 1 * x₂)) -
              C d * (C (-(x₁ * x₃ ^ 4)) * X (Sum.inr 0) + C 0 * X (Sum.inr 1) +
                C (x₁ * x₂ * x₃ ^ 4) * X (Sum.inr 2) + C 0 * X (Sum.inr 3))) -
            C (d * x₁ * x₃ ^ 4) * X (Sum.inr 0)) := by
          congr 1
          simp only [C_1, one_mul, C_0, zero_mul, add_zero, map_neg, map_mul, map_pow]
          ring
      _ = 0 := by rw [map_sub, hm1, hm2, sub_zero]
  let y₃Q : Q := mk (X (Sum.inl 2))
  let φ : MvPolynomial (Fin 3) ex7CoordRing →ₐ[ex7CoordRing] Q :=
    aeval ![u * algebraMap ex7CoordRing Q (ex7X 0),
      u * algebraMap ex7CoordRing Q (ex7X 1), y₃Q]
  have hcomp (p : MvPolynomial (Fin 3) ex7CoordRing) :
      mk (rename Sum.inl (rename (Fin.castAdd 1)
        (MvPolynomial.map (algebraMap ex7CoordRing D₁₅) p))) = φ p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.map_C, rename_C, aeval_C, φ]
      exact (halg_Q c).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, MvPolynomial.map_X, rename_X, hp]
      congr 1
      fin_cases k
      · simpa [φ] using hx0_eq
      · simpa [φ] using hx1_eq
      · simp [φ, y₃Q]
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
  intro i
  change rename Sum.inl (rename (Fin.castAdd 1)
    (MvPolynomial.map (algebraMap ex7CoordRing D₁₅) (ex7Ker i))) ∈ I_hg
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change mk _ = 0
  rw [hcomp (ex7Ker i)]
  exact ex7Ker_eval_eq_zero u y₃Q i

/-- Exact Section 5 computation for `ex 15` (`main.tex:799-892`) using the paper's `d = -x₁ x₃²`
scaling (`h₁..h₄` matching `main.tex:814-818, 871-875`): verifies `P(y') = x₁² x₃⁴`, `f_i(y') = 0`,
`scaledTaylorH = sec5Ex15HPoly`, `(∂f/∂Y) * G = diag(P, 0, 0, -P)`, `Q₁ = Q₂ = 0`,
`(f₁, f₂)` and all `ex7Ker 0..5` lie in `(h, T₁, T₄)`, elimination
`D₁₅[Y, T] / (h, T₁, T₄) ≃ₐ[D₁₅] D₁₅[T₂, T₃]`, and localization isomorphism. -/
theorem sec5Ex15_paper_computation :
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
    let x₁ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
    let x₂ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
    let x₃ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
    let d_eff : D₁₅ := -(x₁ * x₃ ^ 2)
    let f₁ : MvPolynomial (Fin 4) D₁₅ := C x₂ * X 0 - C x₁ * X 1
    let f₂ : MvPolynomial (Fin 4) D₁₅ := C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)
    let f : Fin 2 → MvPolynomial (Fin 4) D₁₅ := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) D₁₅ := C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2
    let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
    let g : Fin 2 → MvPolynomial (Fin 4) D₁₅ := ![X 0, X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) :=
      Ideal.span (Set.range (Sum.elim sec5Ex15HPoly fun i ↦ rename Sum.inr (g i)))
    eval sec5Ex15YPrime f₁ = 0 ∧ eval sec5Ex15YPrime f₂ = 0 ∧
      eval sec5Ex15YPrime P = x₁ ^ 2 * x₃ ^ 4 ∧
      (∀ k : Fin 4, scaledTaylorH 1 d_eff sec5Ex15YPrime G₀ k = sec5Ex15HPoly k) ∧
      (∀ (i : Fin 2) (j : Fin 4),
        ∑ k : Fin 4, pderiv k (f i) * sec5Ex15G x₁ x₂ x₃ k j =
          if i = 0 ∧ j = 0 then P else if i = 1 ∧ j = 3 then -P else 0) ∧
      taylorScaledQuadRemainder 1 d_eff sec5Ex15YPrime G₀ 1 f₁ = 0 ∧
      taylorScaledQuadRemainder 1 d_eff sec5Ex15YPrime G₀ 1 f₂ = 0 ∧
      (rename Sum.inl f₁ - C (-(x₃ ^ 8)) * rename Sum.inr (g 0) ∈
          Ideal.span (Set.range sec5Ex15HPoly) ∧
        rename Sum.inl f₂ - C (x₃ ^ 8) * rename Sum.inr (g 1) ∈
          Ideal.span (Set.range sec5Ex15HPoly)) ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range fun i : Fin 6 ↦
        rename (Fin.castAdd 1)
          (MvPolynomial.map (algebraMap ex7CoordRing D₁₅) (ex7Ker i)))) ≤ I_hg ∧
      ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ ⧸ I_hg) ≃ₐ[D₁₅] MvPolynomial (Fin 2) D₁₅,
        ∀ u, Nonempty (Localization.Away u ≃ₐ[D₁₅] Localization.Away (e u)) := by
  intro D₁₅ x₁ x₂ x₃ d_eff f₁ f₂ f P G₀ g I_hg
  have hcube : x₁ ^ 3 * x₃ ^ 6 = x₃ ^ 8 := by
    have h := ex7Local_x_cube_eq.2.2
    dsimp only [x₁, x₃]
    simpa only [← map_pow, ← map_mul] using congrArg (C : ex7LocalRing →+* D₁₅) h
  have hy0 : sec5Ex15YPrime 0 = X 1 * x₁ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)) = _; ring
  have hy1 : sec5Ex15YPrime 1 = X 1 * x₂ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)) = _; ring
  have hy3 : sec5Ex15YPrime 3 = 1 := rfl
  have hf1_0 : eval sec5Ex15YPrime f₁ = 0 := by
    simp only [f₁, map_sub, map_mul, eval_C, eval_X, hy0, hy1]; ring
  have hf2_0 : eval sec5Ex15YPrime f₂ = 0 := by
    simp only [f₂, map_sub, map_mul, eval_C, eval_X, hy3]; ring
  have hP_0 : eval sec5Ex15YPrime P = x₁ ^ 2 * x₃ ^ 4 := by
    simp only [P, map_mul, map_pow, eval_C, eval_X, hy3, one_pow, mul_one]
  have hG₀_clean := sec5Ex15_G₀_entries
  have hH_eq : ∀ k : Fin 4, scaledTaylorH 1 d_eff sec5Ex15YPrime G₀ k = sec5Ex15HPoly k := by
    intro k; rw [scaledTaylorH_def]
    have hg00 : G₀ 0 0 = 0 := hG₀_clean 0 0
    have hg01 : G₀ 0 1 = 0 := hG₀_clean 0 1
    have hg02 : G₀ 0 2 = x₁ ^ 2 * x₃ ^ 4 := hG₀_clean 0 2
    have hg03 : G₀ 0 3 = 0 := hG₀_clean 0 3
    have hg10 : G₀ 1 0 = -(x₁ * x₃ ^ 4) := hG₀_clean 1 0
    have hg11 : G₀ 1 1 = 0 := hG₀_clean 1 1
    have hg12 : G₀ 1 2 = x₁ * x₂ * x₃ ^ 4 := hG₀_clean 1 2
    have hg13 : G₀ 1 3 = 0 := hG₀_clean 1 3
    have hg20 : G₀ 2 0 = 0 := hG₀_clean 2 0
    have hg21 : G₀ 2 1 = x₁ ^ 2 * x₃ ^ 4 := hG₀_clean 2 1
    have hg22 : G₀ 2 2 = 0 := hG₀_clean 2 2
    have hg23 : G₀ 2 3 = 0 := hG₀_clean 2 3
    have hg30 : G₀ 3 0 = 0 := hG₀_clean 3 0
    have hg31 : G₀ 3 1 = 0 := hG₀_clean 3 1
    have hg32 : G₀ 3 2 = 0 := hG₀_clean 3 2
    have hg33 : G₀ 3 3 = -(x₁ * x₃ ^ 2) := hG₀_clean 3 3
    induction k using fin4_elim
    · change C (1 : D₁₅) * (X (Sum.inl 0) - C (sec5Ex15YPrime 0)) -
          C d_eff * ∑ j : Fin 4, C (G₀ 0 j) * X (Sum.inr j) =
        X (Sum.inl 0) + C (x₁ ^ 3 * x₃ ^ 6) * X (Sum.inr 2) - C (sec5Ex15YPrime 0)
      rw [Fin.sum_univ_four, hg00, hg01, hg02, hg03]
      simp only [d_eff, sec5Ex15YPrime, C_1, one_mul, C_0, zero_mul, add_zero, zero_add]
      simp only [map_neg, map_mul, map_pow]; ring
    · change C (1 : D₁₅) * (X (Sum.inl 1) - C (sec5Ex15YPrime 1)) -
          C d_eff * ∑ j : Fin 4, C (G₀ 1 j) * X (Sum.inr j) =
        X (Sum.inl 1) - C (x₁ ^ 2 * x₃ ^ 6) * X (Sum.inr 0) +
          C (x₁ ^ 2 * x₂ * x₃ ^ 6) * X (Sum.inr 2) - C (sec5Ex15YPrime 1)
      rw [Fin.sum_univ_four, hg10, hg11, hg12, hg13]
      simp only [d_eff, sec5Ex15YPrime, C_1, one_mul, C_0, zero_mul, add_zero]
      simp only [map_neg, map_mul, map_pow]; ring
    · change C (1 : D₁₅) * (X (Sum.inl 2) - C (sec5Ex15YPrime 2)) -
          C d_eff * ∑ j : Fin 4, C (G₀ 2 j) * X (Sum.inr j) =
        X (Sum.inl 2) + C (x₁ ^ 3 * x₃ ^ 6) * X (Sum.inr 1) - C (sec5Ex15YPrime 2)
      rw [Fin.sum_univ_four, hg20, hg21, hg22, hg23]
      simp only [d_eff, sec5Ex15YPrime, C_1, one_mul, C_0, zero_mul, add_zero, zero_add]
      simp only [map_neg, map_mul, map_pow]; ring
    · change C (1 : D₁₅) * (X (Sum.inl 3) - C (sec5Ex15YPrime 3)) -
          C d_eff * ∑ j : Fin 4, C (G₀ 3 j) * X (Sum.inr j) =
        X (Sum.inl 3) - C (x₁ ^ 2 * x₃ ^ 4) * X (Sum.inr 3) - C (sec5Ex15YPrime 3)
      rw [Fin.sum_univ_four, hg30, hg31, hg32, hg33]
      simp only [d_eff, sec5Ex15YPrime, C_1, one_mul, C_0, zero_mul, add_zero, zero_add]
      simp only [map_neg, map_mul, map_pow]; ring
  have hjac := sec5Ex15_jac_pderiv x₁ x₂ x₃
  have hdeg1 : f₁.totalDegree ≤ 1 ∧ f₂.totalDegree ≤ 1 := by
    have hm (c : D₁₅) (k : Fin 4) : (C c * X k : MvPolynomial (Fin 4) D₁₅).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one k)
    exact ⟨(totalDegree_sub _ _).trans (max_le (hm x₂ 0) (hm x₁ 1)),
      (totalDegree_sub _ _).trans
        (max_le (hm (x₁ * x₃ ^ 2) 3) (by rw [totalDegree_C]; exact Nat.zero_le 1))⟩
  have hQ1 : taylorScaledQuadRemainder 1 d_eff sec5Ex15YPrime G₀ 1 f₁ = 0 :=
    taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one 1 d_eff sec5Ex15YPrime G₀ 1 hdeg1.1
  have hQ2 : taylorScaledQuadRemainder 1 d_eff sec5Ex15YPrime G₀ 1 f₂ = 0 :=
    taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one 1 d_eff sec5Ex15YPrime G₀ 1 hdeg1.2
  have hsum_set : Set.range (fun k : Fin 4 ↦ C (1 : D₁₅) * (X (Sum.inl k) -
      C (sec5Ex15YPrime k)) - C d_eff * ∑ j : Fin 4, C (G₀ k j) * X (Sum.inr j)) =
      Set.range sec5Ex15HPoly := by
    congr 1; funext k; exact (scaledTaylorH_def 1 d_eff sec5Ex15YPrime G₀ k).symm.trans (hH_eq k)
  have hcong1 : rename Sum.inl f₁ - C (-(x₃ ^ 8)) * rename Sum.inr (g 0) ∈
      Ideal.span (Set.range sec5Ex15HPoly) := by
    have hst := scaled_taylor_congruence 1 d_eff sec5Ex15YPrime G₀ hdeg1.1
    dsimp only at hst
    rw [hsum_set] at hst
    have hlin : (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₁)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
        C (x₁ ^ 2 * x₃ ^ 4) * X (Sum.inr 0) := by
      calc (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₁)) *
            ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅))
          = ∑ j : Fin 4, C (∑ k : Fin 4, eval sec5Ex15YPrime (pderiv k f₁) * G₀ k j) *
              X (Sum.inr j) := by
            trans ∑ j : Fin 4, (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₁)) *
                C (G₀ k j)) * X (Sum.inr j)
            · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [map_sum, map_mul]
        _ = ∑ j : Fin 4, C (eval sec5Ex15YPrime (if (0 : Fin 2) = 0 ∧ j = 0 then P else
              if (0 : Fin 2) = 1 ∧ j = 3 then -P else 0)) * X (Sum.inr j) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
            have hg : ∀ k, G₀ k j = eval sec5Ex15YPrime (sec5Ex15G x₁ x₂ x₃ k j) := fun _ ↦ rfl
            simp_rw [hg, ← map_mul, ← map_sum]
            simpa only [Matrix.cons_val_zero, Fin.isValue] using
              congrArg (eval sec5Ex15YPrime) (hjac 0 j)
        _ = C (x₁ ^ 2 * x₃ ^ 4) * X (Sum.inr 0) := by
            simp [Fin.sum_univ_four, hP_0]
    have hcoeff1 : C ((1 : D₁₅) ^ (1 - 1) * d_eff) *
          (C (x₁ ^ 2 * x₃ ^ 4) * (X (Sum.inr 0) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
        C (-(x₃ ^ 8)) * (rename Sum.inr (g 0) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) := by
      have hd_eq : d_eff * (x₁ ^ 2 * x₃ ^ 4) = -(x₃ ^ 8) := by
        dsimp only [d_eff]; linear_combination -hcube
      rw [one_pow, one_mul, ← mul_assoc, ← map_mul, hd_eq]
      simp [g]
    rw [hf1_0, mul_zero, C_0, sub_zero, hlin, hQ1, one_pow, C_1, one_mul, map_zero, mul_zero,
      add_zero, hcoeff1] at hst
    exact hst
  have hcong2 : rename Sum.inl f₂ - C (x₃ ^ 8) * rename Sum.inr (g 1) ∈
      Ideal.span (Set.range sec5Ex15HPoly) := by
    have hst := scaled_taylor_congruence 1 d_eff sec5Ex15YPrime G₀ hdeg1.2
    dsimp only at hst
    rw [hsum_set] at hst
    have hlin : (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₂)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
        C (-(x₁ ^ 2 * x₃ ^ 4)) * X (Sum.inr 3) := by
      calc (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₂)) *
            ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅))
          = ∑ j : Fin 4, C (∑ k : Fin 4, eval sec5Ex15YPrime (pderiv k f₂) * G₀ k j) *
              X (Sum.inr j) := by
            trans ∑ j : Fin 4, (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₂)) *
                C (G₀ k j)) * X (Sum.inr j)
            · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [map_sum, map_mul]
        _ = ∑ j : Fin 4, C (eval sec5Ex15YPrime (if (1 : Fin 2) = 0 ∧ j = 0 then P else
              if (1 : Fin 2) = 1 ∧ j = 3 then -P else 0)) * X (Sum.inr j) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
            have hg : ∀ k, G₀ k j = eval sec5Ex15YPrime (sec5Ex15G x₁ x₂ x₃ k j) := fun _ ↦ rfl
            simp_rw [hg, ← map_mul, ← map_sum]
            have hj1 := congrArg (eval sec5Ex15YPrime) (hjac 1 j)
            change eval sec5Ex15YPrime (∑ k : Fin 4, pderiv k f₂ * sec5Ex15G x₁ x₂ x₃ k j) =
              eval sec5Ex15YPrime (if (1 : Fin 2) = 0 ∧ j = 0 then P else
                if (1 : Fin 2) = 1 ∧ j = 3 then -P else 0) at hj1
            simpa using hj1
        _ = C (-(x₁ ^ 2 * x₃ ^ 4)) * X (Sum.inr 3) := by
            simp [Fin.sum_univ_four, hP_0]
    have hcoeff2 : C ((1 : D₁₅) ^ (1 - 1) * d_eff) *
          (C (-(x₁ ^ 2 * x₃ ^ 4)) * (X (Sum.inr 3) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
        C (x₃ ^ 8) * (rename Sum.inr (g 1) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) := by
      have hd_eq : d_eff * (-(x₁ ^ 2 * x₃ ^ 4)) = x₃ ^ 8 := by
        dsimp only [d_eff]; linear_combination hcube
      rw [one_pow, one_mul, ← mul_assoc, ← map_mul, hd_eq]
      simp [g]
    rw [hf2_0, mul_zero, C_0, sub_zero, hlin, hQ2, one_pow, C_1, one_mul, map_zero, mul_zero,
      add_zero, hcoeff2] at hst
    exact hst
  have hI_le : Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    intro i; induction i using fin2_elim
    · have h1 : rename Sum.inl f₁ - C (-(x₃ ^ 8)) * rename Sum.inr (g 0) ∈ I_hg :=
        Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) hcong1
      have h2 : C (-(x₃ ^ 8)) * rename Sum.inr (g 0) ∈ I_hg :=
        I_hg.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr 0, rfl⟩)
      simpa [f] using I_hg.add_mem h1 h2
    · have h1 : rename Sum.inl f₂ - C (x₃ ^ 8) * rename Sum.inr (g 1) ∈ I_hg :=
        Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) hcong2
      have h2 : C (x₃ ^ 8) * rename Sum.inr (g 1) ∈ I_hg :=
        I_hg.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr 1, rfl⟩)
      simpa [f] using I_hg.add_mem h1 h2
  have hp_eq : ∀ k : Fin 4, sec5Ex15HPoly k = C (1 : D₁₅) * X (Sum.inl k) -
      rename Sum.inr (C (sec5Ex15YPrime k) + C d_eff * ∑ j : Fin 4, C (G₀ k j) * X j) := by
    intro k; rw [← hH_eq k, scaledTaylorH_def]
    simp only [C_1, one_mul, map_add, map_mul, map_sum, rename_C, rename_X]; ring
  have hI_hg_eq : I_hg = Ideal.span (Set.range (Sum.elim
      (fun k ↦ C (1 : D₁₅) * X (Sum.inl k) -
        rename Sum.inr (C (sec5Ex15YPrime k) + C d_eff * ∑ j : Fin 4, C (G₀ k j) * X j))
      fun i ↦ rename Sum.inr (g i))) := by
    refine congrArg Ideal.span <| by
      ext z; constructor <;> rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl a, (hp_eq a).symm⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl a, hp_eq a⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hI_g_eq : Ideal.span (Set.range g) =
      Ideal.span ({C (1 : D₁₅) * X 0, C (1 : D₁₅) * X 3} : Set (MvPolynomial (Fin 4) D₁₅)) := by
    refine congrArg Ideal.span <| by
      ext z; simp only [g, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, C_1, one_mul, eq_comm]
  let e : (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ ⧸ I_hg) ≃ₐ[D₁₅] MvPolynomial (Fin 2) D₁₅ :=
    (Ideal.quotientEquivAlgOfEq D₁₅ hI_hg_eq).trans
      ((sec5_linearElimAlgEquiv 1 isUnit_one _ g).trans
        ((Ideal.quotientEquivAlgOfEq D₁₅ hI_g_eq).trans
          (mvPolynomial_fin4_elim03_equiv isUnit_one isUnit_one)))
  exact ⟨hf1_0, hf2_0, hP_0, hH_eq, hjac, hQ1, hQ2, ⟨hcong1, hcong2⟩, hI_le,
    sec5Ex15_ex7Ker_le_ideal d_eff sec5Ex15HPoly hH_eq, e,
    fun u ↦ ⟨algEquiv_localizationAway e u⟩⟩

/-- Exact Theorem 3 scaling (`s = 1`, `d = x₁² x₃⁴`) for `ex 15` (`main.tex:535-555, 891`),
giving `scaledTaylorG = ![T₁, T₄]`, `(f₁, f₂)` and all `ex7Ker 0..5` in `(h_m, T₁, T₄)`, and
`D₁₅[Y, T] / (h_m, T₁, T₄) ≃ₐ[D₁₅] D₁₅[T₂, T₃]`. -/
theorem sec5Ex15_theorem_m_computation :
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
    let x₁ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
    let x₂ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
    let x₃ : D₁₅ := C (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
    let d_m : D₁₅ := x₁ ^ 2 * x₃ ^ 4
    let f₁ : MvPolynomial (Fin 4) D₁₅ := C x₂ * X 0 - C x₁ * X 1
    let f₂ : MvPolynomial (Fin 4) D₁₅ := -(C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2))
    let f : Fin 2 → MvPolynomial (Fin 4) D₁₅ := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) D₁₅ := C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2
    let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁ x₂ x₃).map (eval sec5Ex15YPrime)
    let g_m : Fin 2 → MvPolynomial (Fin 4) D₁₅ := ![X 0, X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) :=
      Ideal.span (Set.range (Sum.elim sec5Ex15ThmMH fun i ↦ rename Sum.inr (g_m i)))
    sec5Ex15ThmMH = scaledTaylorH 1 d_m sec5Ex15YPrime G₀ ∧
      (∀ (i : Fin 2) (j : Fin 4),
        ∑ k : Fin 4, pderiv k (f i) * sec5Ex15G x₁ x₂ x₃ k j =
          if ![0, 3] i = j then P else 0) ∧
      (∀ i : Fin 2, rename Sum.inl (f i) - C (d_m ^ 2) * rename Sum.inr (g_m i) ∈
        Ideal.span (Set.range sec5Ex15ThmMH)) ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range fun i : Fin 6 ↦
        rename (Fin.castAdd 1)
          (MvPolynomial.map (algebraMap ex7CoordRing D₁₅) (ex7Ker i)))) ≤ I_hg ∧
      ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ ⧸ I_hg) ≃ₐ[D₁₅] MvPolynomial (Fin 2) D₁₅,
        ∀ u, Nonempty (Localization.Away u ≃ₐ[D₁₅] Localization.Away (e u)) := by
  intro D₁₅ x₁ x₂ x₃ d_m f₁ f₂ f P G₀ g_m I_hg
  have hy0 : sec5Ex15YPrime 0 = X 1 * x₁ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)) = _; ring
  have hy1 : sec5Ex15YPrime 1 = X 1 * x₂ := by
    change (X 1 : D₁₅) * C (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)) = _; ring
  have hy3 : sec5Ex15YPrime 3 = 1 := rfl
  have hf1_0 : eval sec5Ex15YPrime f₁ = 0 := by
    simp only [f₁, map_sub, map_mul, eval_C, eval_X, hy0, hy1]; ring
  have hf2_0 : eval sec5Ex15YPrime f₂ = 0 := by
    simp only [f₂, map_neg, map_sub, map_mul, eval_C, eval_X, hy3]; ring
  have hP_0 : eval sec5Ex15YPrime P = d_m := by
    simp only [P, d_m, map_mul, map_pow, eval_C, eval_X, hy3, one_pow, mul_one]
  have hjac0 := sec5Ex15_jac_pderiv x₁ x₂ x₃
  have hjac : ∀ (i : Fin 2) (j : Fin 4),
      ∑ k : Fin 4, pderiv k (f i) * sec5Ex15G x₁ x₂ x₃ k j =
        if ![0, 3] i = j then P else 0 := by
    intro i j
    have hj0 := hjac0 i j
    induction i using fin2_elim
    · change ∑ k : Fin 4, pderiv k (C x₂ * X 0 - C x₁ * X 1) * sec5Ex15G x₁ x₂ x₃ k j =
        if (0 : Fin 2) = 0 ∧ j = 0 then P else if (0 : Fin 2) = 1 ∧ j = 3 then -P else 0 at hj0
      change ∑ k : Fin 4, pderiv k (C x₂ * X 0 - C x₁ * X 1) * sec5Ex15G x₁ x₂ x₃ k j = _
      rw [hj0]
      by_cases hj : j = 0 <;> simp [hj, eq_comm, P]
    · change ∑ k : Fin 4, pderiv k (C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)) *
          sec5Ex15G x₁ x₂ x₃ k j =
        if (1 : Fin 2) = 0 ∧ j = 0 then P else if (1 : Fin 2) = 1 ∧ j = 3 then -P else 0 at hj0
      have hpd_neg (k : Fin 4) :
          pderiv k (f 1) = -pderiv k (C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)) :=
        map_neg (pderiv k) _
      simp_rw [hpd_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hj0]
      by_cases hj : j = 3 <;> simp [hj, eq_comm, P]
  have hdeg1 : f₁.totalDegree ≤ 1 := by
    have hm (c : D₁₅) (k : Fin 4) : (C c * X k : MvPolynomial (Fin 4) D₁₅).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one k)
    exact (totalDegree_sub _ _).trans (max_le (hm x₂ 0) (hm x₁ 1))
  have hdeg2 : f₂.totalDegree ≤ 1 := by
    have hm : (C (x₁ * x₃ ^ 2) * X (3 : Fin 4) : MvPolynomial (Fin 4) D₁₅).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one 3)
    have hpos : (C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2) :
        MvPolynomial (Fin 4) D₁₅).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le hm (by rw [totalDegree_C]; exact Nat.zero_le 1))
    rw [show f₂ = -(C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)) by rfl, totalDegree_neg]
    exact hpos
  have hthm : sec5Ex15ThmMH = scaledTaylorH 1 d_m sec5Ex15YPrime G₀ := rfl
  have hcong : ∀ i : Fin 2, rename Sum.inl (f i) - C (d_m ^ 2) * rename Sum.inr (g_m i) ∈
      Ideal.span (Set.range sec5Ex15ThmMH) := by
    have hsum_set : Set.range (fun k : Fin 4 ↦ C (1 : D₁₅) * (X (Sum.inl k) -
        C (sec5Ex15YPrime k)) - C d_m * ∑ j : Fin 4, C (G₀ k j) * X (Sum.inr j)) =
        Set.range sec5Ex15ThmMH := by
      congr 1; funext k; exact (scaledTaylorH_def 1 d_m sec5Ex15YPrime G₀ k).symm
    have hlin (i : Fin 2) :
        (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k (f i))) *
          ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
          C d_m * X (Sum.inr (![0, 3] i)) := by
      calc (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k (f i))) *
            ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅))
          = ∑ j : Fin 4, C (∑ k : Fin 4, eval sec5Ex15YPrime (pderiv k (f i)) * G₀ k j) *
              X (Sum.inr j) := by
            trans ∑ j : Fin 4, (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k (f i))) *
                C (G₀ k j)) * X (Sum.inr j)
            · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [map_sum, map_mul]
        _ = ∑ j : Fin 4, C (eval sec5Ex15YPrime (if ![0, 3] i = j then P else 0)) *
              X (Sum.inr j) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
            have hg : ∀ k, G₀ k j = eval sec5Ex15YPrime (sec5Ex15G x₁ x₂ x₃ k j) := fun _ ↦ rfl
            simp_rw [hg, ← map_mul, ← map_sum]
            exact congrArg (eval sec5Ex15YPrime) (hjac i j)
        _ = C d_m * X (Sum.inr (![0, 3] i)) := by
            induction i using fin2_elim <;>
              simp [Fin.sum_univ_four, apply_ite (eval sec5Ex15YPrime), hP_0]
    intro i; induction i using fin2_elim
    · have hst := scaled_taylor_congruence 1 d_m sec5Ex15YPrime G₀ hdeg1
      have hQ := taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one 1 d_m sec5Ex15YPrime
        G₀ 1 hdeg1
      have hlin0 : (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₁)) *
          ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
          C d_m * X (Sum.inr 0) := by
        simpa [f] using hlin 0
      dsimp only at hst
      rw [hsum_set] at hst
      have hcoeff : C ((1 : D₁₅) ^ (1 - 1) * d_m) *
            (C d_m * (X (Sum.inr 0) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
          C (d_m ^ 2) * (rename Sum.inr (g_m 0) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) := by
        rw [one_pow, one_mul, ← mul_assoc, ← map_mul, ← sq]; simp [g_m]
      rw [hf1_0, mul_zero, C_0, sub_zero, hlin0, hQ, one_pow, C_1, one_mul, map_zero, mul_zero,
        add_zero, hcoeff] at hst
      exact hst
    · have hst := scaled_taylor_congruence 1 d_m sec5Ex15YPrime G₀ hdeg2
      have hQ := taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one 1 d_m sec5Ex15YPrime
        G₀ 1 hdeg2
      have hlin1 : (∑ k : Fin 4, C (eval sec5Ex15YPrime (pderiv k f₂)) *
          ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
          C d_m * X (Sum.inr 3) := by
        simpa [f] using hlin 1
      dsimp only at hst
      rw [hsum_set] at hst
      have hcoeff : C ((1 : D₁₅) ^ (1 - 1) * d_m) *
            (C d_m * (X (Sum.inr 3) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅)) =
          C (d_m ^ 2) * (rename Sum.inr (g_m 1) : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅) := by
        rw [one_pow, one_mul, ← mul_assoc, ← map_mul, ← sq]; simp [g_m]
      rw [hf2_0, mul_zero, C_0, sub_zero, hlin1, hQ, one_pow, C_1, one_mul, map_zero, mul_zero,
        add_zero, hcoeff] at hst
      exact hst
  have hI_le : Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg :=
    rename_inl_ideal_le_of_s_one (I := Ideal.span (Set.range f))
      (fun i ↦ (⟨f i, Ideal.subset_span ⟨i, rfl⟩⟩ : Ideal.span (Set.range f)))
      (by simp) d_m sec5Ex15ThmMH g_m hcong
  have hp_eq : ∀ k : Fin 4, sec5Ex15ThmMH k = C (1 : D₁₅) * X (Sum.inl k) -
      rename Sum.inr (C (sec5Ex15YPrime k) + C d_m * ∑ j : Fin 4, C (G₀ k j) * X j) := by
    intro k; rw [hthm, scaledTaylorH_def]
    simp only [C_1, one_mul, map_add, map_mul, map_sum, rename_C, rename_X]; ring
  have hI_hg_eq : I_hg = Ideal.span (Set.range (Sum.elim
      (fun k ↦ C (1 : D₁₅) * X (Sum.inl k) -
        rename Sum.inr (C (sec5Ex15YPrime k) + C d_m * ∑ j : Fin 4, C (G₀ k j) * X j))
      fun i ↦ rename Sum.inr (g_m i))) := by
    refine congrArg Ideal.span <| by
      ext z; constructor <;> rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl a, (hp_eq a).symm⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl a, hp_eq a⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hI_g_eq : Ideal.span (Set.range g_m) =
      Ideal.span ({C (1 : D₁₅) * X 0, C (1 : D₁₅) * X 3} : Set (MvPolynomial (Fin 4) D₁₅)) := by
    refine congrArg Ideal.span <| by
      ext z; simp only [g_m, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, C_1, one_mul, eq_comm]
  let e : (MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ ⧸ I_hg) ≃ₐ[D₁₅] MvPolynomial (Fin 2) D₁₅ :=
    (Ideal.quotientEquivAlgOfEq D₁₅ hI_hg_eq).trans
      ((sec5_linearElimAlgEquiv 1 isUnit_one _ g_m).trans
        ((Ideal.quotientEquivAlgOfEq D₁₅ hI_g_eq).trans
          (mvPolynomial_fin4_elim03_equiv isUnit_one isUnit_one)))
  exact ⟨hthm, hjac, hcong, hI_le,
    sec5Ex15_ex7Ker_le_ideal d_m sec5Ex15ThmMH (fun k ↦ (congrFun hthm k).symm),
    e, fun u ↦ ⟨algEquiv_localizationAway e u⟩⟩

/-- **Disproof of `main.tex:820, 830, 875, 884, 888, 891` (Example 26)**: over
`ex7LocalRing` and `D₁₅ = ex7LocalRing[a₁, a₃]`,
1. `h₄` in `main.tex:820` (`+ x₁² x₃⁴ T₄ + 1`) and `main.tex:875` (`- x₁² x₃⁴ T₄ + 1`) differ at
   `Y = 0, T = (0, 0, 0, 1)` by `2 x₁² x₃⁴ ≠ 0`, and both yield `y'₄ = -1`, which evaluates
   `f₂ = x₁ x₃² Y₄ - x₁ x₃²` (`main.tex:884`) to `-2 x₁ x₃² ≠ 0`;
2. Evaluating `f₂` along `y' + d_eff G₀ T` yields `x₃⁸ T₄`, which is `0` at `T = (0, 1, 0, 0)`
   (whereas `x₃⁸ T₂` evaluates to `x₃⁸ ≠ 0`) and `x₃⁸ ≠ 0` at `T = (0, 0, 0, 1)`;
3. Quotienting `D₁₅[T]` by `(T₁, T₄)` leaves `T₂` nonzero (`D₁₅[T₂, T₃]`), whereas quotienting by
   `(T₁, T₂)` (`main.tex:830, 888, 891`) annihilates `T₂`. -/
theorem sec5Ex15_printed_errata :
    let x₁ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 0)
    let x₂ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 1)
    let x₃ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 2)
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing
    let x₁D : D₁₅ := C x₁
    let x₂D : D₁₅ := C x₂
    let x₃D : D₁₅ := C x₃
    let h4_820 : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ :=
      X (Sum.inl 3) + C (x₁D ^ 2 * x₃D ^ 4) * X (Sum.inr 3) + 1
    let h4_875 : MvPolynomial (Fin 4 ⊕ Fin 4) D₁₅ :=
      X (Sum.inl 3) - C (x₁D ^ 2 * x₃D ^ 4) * X (Sum.inr 3) + 1
    let f₂ : MvPolynomial (Fin 4) ex7LocalRing := C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)
    let G₀ : Matrix (Fin 4) (Fin 4) D₁₅ := (sec5Ex15G x₁D x₂D x₃D).map (eval sec5Ex15YPrime)
    let d_eff : D₁₅ := -(x₁D * x₃D ^ 2)
    let liftT : Fin 4 → MvPolynomial (Fin 4) D₁₅ :=
      fun k ↦ C (sec5Ex15YPrime k) + C d_eff * ∑ j : Fin 4, C (G₀ k j) * X j
    let f2T : MvPolynomial (Fin 4) D₁₅ := C (x₁D * x₃D ^ 2) * liftT 3 - C (x₁D * x₃D ^ 2)
    (aeval (Sum.elim (0 : Fin 4 → ex7LocalRing) ![0, 0, 0, 1]) (h4_820.map (eval 0)) -
        aeval (Sum.elim (0 : Fin 4 → ex7LocalRing) ![0, 0, 0, 1]) (h4_875.map (eval 0)) =
        2 * x₁ ^ 2 * x₃ ^ 4 ∧ 2 * x₁ ^ 2 * x₃ ^ 4 ≠ 0) ∧
      (eval ![0, 0, 0, -1] f₂ = -(2 * x₁ * x₃ ^ 2) ∧ -(2 * x₁ * x₃ ^ 2) ≠ 0) ∧
      (aeval (![0, 1, 0, 0] : Fin 4 → D₁₅) f2T = 0 ∧
        eval 0 (aeval (![0, 1, 0, 0] : Fin 4 → D₁₅) (C (x₃D ^ 8) * X 1)) = x₃ ^ 8 ∧
        eval 0 (aeval (![0, 0, 0, 1] : Fin 4 → D₁₅) f2T) = x₃ ^ 8 ∧ x₃ ^ 8 ≠ 0) ∧
      (Ideal.Quotient.mk (Ideal.span ({X 0, X 3} : Set (MvPolynomial (Fin 4) D₁₅))) (X 1) ≠ 0 ∧
        Ideal.Quotient.mk (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 4) D₁₅))) (X 1) =
          0) := by
  intro x₁ x₂ x₃ D₁₅ x₁D x₂D x₃D h4_820 h4_875 f₂ G₀ d_eff liftT f2T
  have hnz := ex7Local_nonzero_check
  have hcube : x₁ ^ 3 * x₃ ^ 6 = x₃ ^ 8 := ex7Local_x_cube_eq.2.2
  have hv3 : (![0, 0, 0, 1] : Fin 4 → ex7LocalRing) 3 = 1 := rfl
  have hm3 : (![0, 0, 0, -1] : Fin 4 → ex7LocalRing) 3 = -1 := rfl
  have h4diff :
      aeval (Sum.elim (0 : Fin 4 → ex7LocalRing) ![0, 0, 0, 1]) (h4_820.map (eval 0)) -
        aeval (Sum.elim (0 : Fin 4 → ex7LocalRing) ![0, 0, 0, 1]) (h4_875.map (eval 0)) =
        2 * x₁ ^ 2 * x₃ ^ 4 := by
    simp only [h4_820, h4_875, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.map_C,
      MvPolynomial.map_X, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hv3,
      Algebra.algebraMap_self, RingHom.id_apply, zero_add]
    simp only [x₁D, x₃D, eval_C]
    ring
  have hf2_m1 : eval ![0, 0, 0, -1] f₂ = -(2 * x₁ * x₃ ^ 2) := by
    simp only [f₂, map_sub, map_mul, eval_C, eval_X, hm3]; ring
  have hG33 : G₀ 3 3 = -(x₁D * x₃D ^ 2) := by
    have hy3 : sec5Ex15YPrime 3 = 1 := rfl
    simp [G₀, sec5Ex15G_def', hy3]
  have hG3j (j : Fin 4) (hj : j ≠ 3) : G₀ 3 j = 0 := by
    simp only [G₀, sec5Ex15G_def', Matrix.map_apply]
    induction j using fin4_elim
    all_goals try exact absurd rfl hj
    all_goals simp
  have hf2T_eq : f2T = C (x₃D ^ 8) * X 3 := by
    dsimp only [f2T, liftT]
    rw [Fin.sum_univ_four, hG3j 0 (by decide), hG3j 1 (by decide), hG3j 2 (by decide), hG33]
    have hy3 : sec5Ex15YPrime 3 = 1 := rfl
    have hcb : x₁D ^ 3 * x₃D ^ 6 = x₃D ^ 8 := by
      dsimp only [x₁D, x₃D]
      simpa only [← map_pow, ← map_mul] using congrArg (C : ex7LocalRing →+* D₁₅) hcube
    rw [hy3]
    simp only [C_0, zero_mul, add_zero, zero_add, map_one]
    dsimp only [d_eff]
    calc (C (x₁D * x₃D ^ 2) * (1 + C (-(x₁D * x₃D ^ 2)) * (C (-(x₁D * x₃D ^ 2)) * X 3)) -
          C (x₁D * x₃D ^ 2) : MvPolynomial (Fin 4) D₁₅)
        = C (x₁D ^ 3 * x₃D ^ 6) * X 3 := by simp only [map_neg, map_mul, map_pow]; ring
      _ = C (x₃D ^ 8) * X 3 := by rw [hcb]
  have h0100 : aeval (![0, 1, 0, 0] : Fin 4 → D₁₅) f2T = 0 := by
    rw [hf2T_eq]; simp
  have hx1_0100 : eval 0 (aeval (![0, 1, 0, 0] : Fin 4 → D₁₅) (C (x₃D ^ 8) * X 1)) = x₃ ^ 8 := by
    simp [x₃D]
  have h0001 : eval 0 (aeval (![0, 0, 0, 1] : Fin 4 → D₁₅) f2T) = x₃ ^ 8 := by
    rw [hf2T_eq]
    have hx3_1 : (![0, 0, 0, 1] : Fin 4 → D₁₅) 3 = 1 := rfl
    simp [x₃D, hx3_1]
  have hT2_ne : Ideal.Quotient.mk (Ideal.span ({X 0, X 3} : Set (MvPolynomial (Fin 4) D₁₅)))
      (X 1) ≠ 0 := by
    intro h0
    let φ : MvPolynomial (Fin 4) D₁₅ →ₐ[D₁₅] D₁₅ := aeval ![0, 1, 0, 0]
    have hker : Ideal.span ({X 0, X 3} : Set (MvPolynomial (Fin 4) D₁₅)) ≤
        RingHom.ker φ.toRingHom :=
      Ideal.span_le.mpr (by rintro q (rfl | rfl) <;> simp [φ])
    have h1 : (1 : D₁₅) = 0 := by
      have hm := hker (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      change φ (X 1) = 0 at hm
      simp only [φ, aeval_X, Matrix.cons_val_one] at hm
      exact hm
    have h1_ex : (1 : ex7LocalRing) = 0 := by
      simpa using congrArg (eval (0 : Fin 2 → ex7LocalRing)) h1
    have hm := congrArg (· * x₃ ^ 8) h1_ex
    rw [one_mul, zero_mul] at hm
    exact hnz.2.2 hm
  have hT2_eq : Ideal.Quotient.mk (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 4) D₁₅)))
      (X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  exact ⟨⟨h4diff, hnz.2.1⟩, ⟨hf2_m1, hnz.1⟩, ⟨h0100, hx1_0100, h0001, hnz.2.2⟩, hT2_ne, hT2_eq⟩

end Section5Ex15

end Papers.arxiv_1508_05511
