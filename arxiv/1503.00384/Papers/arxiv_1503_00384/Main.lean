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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1503_00384.ThroughStrings

/-!
# A formula for the Jones-Wenzl projections: the results over `ℂ(q)`

The paper works in the Temperley-Lieb algebra on `n` strands over `ℂ(q)`, with closed loops
worth `-[2]`.
The other modules prove its results over an arbitrary commutative ring `R` with `[2] = δ`,
assuming the quantum integers that occur as denominators are units. In `ℂ(q)` every quantum
integer `[k]` with `k ≥ 1` is invertible, so here the results hold as the paper states them.

We write `qNum n` for the quantum integer `[n] ∈ ℂ(q)`, `TL n` for the paper's Temperley-Lieb
algebra, and `coeff n D` for the coefficient of the diagram `D` in the Jones-Wenzl idempotent
`f^(n)`.

## Main results

* `existsUnique_isJonesWenzl_ratFunc`: the characterisation (2.1) determines a unique element of
  `TL n` (Lemmas 2.1 and 2.2, together with existence).
* `coeff_singleRightCup`: `coeff_n(g_{n,i}) = [i] / [n]` (Proposition 3.3).
* `reduction_formula_ratFunc`: the reduction formula (Proposition 4.1).
* `explicit_formula_ratFunc`: the explicit formula (Proposition 5.1).
* `kMove_formula_ratFunc`: `k`-move invariance (Proposition 6.1).
* `coeff_oneCapOneCup`, `coeff_oneCapOneCup_ge`: coefficients of diagrams with `n - 2` through
  strings (Section 8).
* `coeff_twoCapTwoCup`, `coeff_twoCapTwoCup_style2`, `coeff_twoCapTwoCup_style1`: coefficients of
  all three styles of non-nested diagrams with `n - 4` through strings (Section 8).
-/

public section

namespace Papers.arxiv_1503_00384

open TauCeti

/-- `[2] = q + q⁻¹ ∈ ℂ(q)`. A closed loop in a Temperley-Lieb diagram is worth `-[2]`. -/
noncomputable abbrev qTwo : RatFunc ℂ := RatFunc.X + RatFunc.X⁻¹

/-- The quantum integer `[n] ∈ ℂ(q)`. -/
noncomputable abbrev qNum (n : ℕ) : RatFunc ℂ := qInt (RatFunc ℂ) qTwo n

/-- The `n` strand Temperley-Lieb algebra `TL_n` over `ℂ(q)`, with closed loops worth `-[2]`. -/
abbrev TL (n : ℕ) : Type := DiagramTL (RatFunc ℂ) (-qTwo) n

/-- The coefficient of the diagram `D` in the Jones-Wenzl idempotent `f^(n) ∈ TL_n`. -/
noncomputable abbrev coeff (n : ℕ) (D : PlanarMatching (n + n)) : RatFunc ℂ := jwCoeff qTwo n D

/-- `qNum` is the quantum integer of Section 1: `[n] = (qⁿ - q⁻ⁿ) / (q - q⁻¹)`. -/
theorem qNum_eq (n : ℕ) :
    qNum n = ((RatFunc.X : RatFunc ℂ) ^ n - RatFunc.X⁻¹ ^ n) / (RatFunc.X - RatFunc.X⁻¹) := by
  rw [qNum, qInt_add_inv_eq_quantumInteger isGenericQuantumParameter_ratFuncX.sub_inv_ne_zero,
    quantumInteger_def, zpow_neg, zpow_natCast, inv_pow]

private theorem isUnit_qNum (n : ℕ) : ∀ k ∈ Finset.Icc 1 n, IsUnit (qNum k) := fun _ hk ↦
  isUnit_qInt_ratFunc (Finset.mem_Icc.mp hk).left

/-- **The Jones-Wenzl idempotent exists and is unique** (Section 2, including Lemma 2.2):
exactly one element of `TL_n` satisfies the characterisation (2.1). -/
theorem existsUnique_isJonesWenzl_ratFunc (n : ℕ) : ∃! f : TL n, IsJonesWenzl qTwo f :=
  existsUnique_isJonesWenzl qTwo n (isUnit_qNum n)

/-- **Proposition 3.3**, Equation (3.3): `coeff_n(g_{n,i}) = [i] / [n]`. Here `n` and `i` are
both shifted by one, as `singleRightCup (n + 1) i` is the paper's `g_{n+1,i+1}`. -/
theorem coeff_singleRightCup (n : ℕ) (i : Fin (n + 1)) :
    coeff (n + 1) (singleRightCup (n + 1) i) = qNum (i + 1) / qNum (n + 1) := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_singleRightCup qTwo n (isUnit_qNum (n + 1)) i

/-- **Proposition 4.1** (reduction formula): for a diagram `D` on `n + 1` strands,
`coeff_{n+1}(D) = ∑_i ([i] / [n+1]) coeff_n(D_i)`, the sum being over the positions `i` of the
innermost caps of the diagram obtained by folding down the top right point of `D`, and `D_i`
being `D` with that cap removed. -/
theorem reduction_formula_ratFunc (n : ℕ) (D : PlanarMatching ((n + 1) + (n + 1))) :
    coeff (n + 1) D =
      ∑ i ∈ innermostCaps D, qNum (i + 1) / qNum (n + 1) * coeff n (removeCap D i) := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    reduction_formula qTwo n (isUnit_qNum (n + 1)) D

/-- **Proposition 5.1** (explicit formula): `coeff_n(D) = (1 / [n]!) ∑_{s ∈ S} [τ(s)]`. -/
theorem explicit_formula_ratFunc (n : ℕ) (D : PlanarMatching (n + n)) :
    coeff n D = (∑ s ∈ indexSet D, tauProd qTwo s) / qFactorial (RatFunc ℂ) qTwo n := by
  simpa [Ring.inverse_eq_inv', div_eq_inv_mul] using explicit_formula qTwo n (isUnit_qNum n) D

/-- **Proposition 6.1** (`k`-move invariance): if `D'` is obtained from `D` by a `k`-move then
`[k] coeff_n(D) = coeff_n(D')`. -/
theorem kMove_formula_ratFunc {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) : qNum k * coeff n D = coeff n D' :=
  kMove_formula qTwo (isUnit_qNum n) hm

/-- **Diagrams with `n - 2` through strings (`b ≤ t`)**: the diagram with a cap at position
`b` and a cup at position `t` has coefficient `[b] [n - t] / [n]`. -/
theorem coeff_oneCapOneCup {n b t : ℕ} (hb1 : 1 ≤ b) (hbt : b ≤ t) (htn : t + 1 ≤ n) :
    coeff n (oneCapOneCup n b t hb1 (by omega) (by omega) htn) =
      qNum b * qNum (n - t) / qNum n := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_oneCapOneCup qTwo (isUnit_qNum n) hb1 hbt htn

/-- **Diagrams with `n - 2` through strings (`t ≤ b`)**: the diagram with a cap at position
`b` and a cup at position `t` has coefficient `[t] [n - b] / [n]`. -/
theorem coeff_oneCapOneCup_ge {n b t : ℕ} (ht1 : 1 ≤ t) (htb : t ≤ b) (hbn : b + 1 ≤ n) :
    coeff n (oneCapOneCup n b t (by omega) hbn ht1 (by omega)) =
      qNum t * qNum (n - b) / qNum n := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_oneCapOneCup_ge qTwo (isUnit_qNum n) ht1 htb hbn

/-- **Diagrams with `n - 4` through strings, Style 3** (Section 8): the diagram with caps at
positions `b₁` and `b₂` and cups at positions `t₁` and `t₂`, none of them nested, with `b₂ ≤ t₂`
and `b₂ - 2 ≤ t₁`, has coefficient `[2] [b₁] [b₂ - 1] [n - 1 - t₁] [n - t₂] / ([n] [n - 1])`. -/
theorem coeff_twoCapTwoCup {n b₁ b₂ t₁ t₂ : ℕ}
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) (hbt : b₂ - 2 ≤ t₁) :
    coeff n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      qNum 2 * qNum b₁ * qNum (b₂ - 1) * qNum (n - 1 - t₁) * qNum (n - t₂) /
        (qNum n * qNum (n - 1)) := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_twoCapTwoCup qTwo (isUnit_qNum n) hb1 hb12 hb2t2 ht1 ht12 ht2n hbt

/-- **Diagrams with `n - 4` through strings, Style 2** (Section 8, interleaved case
`b₁ ≤ t₁ ≤ b₂ - 2` with `b₂ ≤ t₂`): the diagram has coefficient
`[b₁] ([t₁] [n + 1 - b₂] + [b₂] [n - 1 - t₁]) [n - t₂] / ([n] [n - 1])`. -/
theorem coeff_twoCapTwoCup_style2 {n b₁ b₂ t₁ t₂ : ℕ}
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n)
    (hlo : b₁ ≤ t₁) (hhi : t₁ ≤ b₂ - 2) :
    coeff n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      qNum b₁ * (qNum t₁ * qNum (n + 1 - b₂) + qNum b₂ * qNum (n - 1 - t₁)) * qNum (n - t₂) /
        (qNum n * qNum (n - 1)) := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_twoCapTwoCup_style2 qTwo (isUnit_qNum n) hb1 hb12 hb2t2 ht1 ht12 ht2n hlo hhi

/-- **Diagrams with `n - 4` through strings, Style 1** (Section 8, horizontally nested case
`t₁ ≤ b₁` with `b₂ ≤ t₂`): the diagram has coefficient
`[t₁] ([b₁] [n + 1 - b₂] + [b₂] [n - 1 - b₁]) [n - t₂] / ([n] [n - 1])`. -/
theorem coeff_twoCapTwoCup_style1 {n b₁ b₂ t₁ t₂ : ℕ}
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) (hstyle1 : t₁ ≤ b₁) :
    coeff n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      qNum t₁ * (qNum b₁ * qNum (n + 1 - b₂) + qNum b₂ * qNum (n - 1 - b₁)) * qNum (n - t₂) /
        (qNum n * qNum (n - 1)) := by
  simpa [Ring.inverse_eq_inv', div_eq_mul_inv] using
    jwCoeff_twoCapTwoCup_style1 qTwo (isUnit_qNum n) hb1 hb12 hb2t2 ht1 ht12 ht2n hstyle1

/-! ### The hypotheses can be satisfied, and cannot be dropped -/

section NonVacuity

/-- A `2`-move on four strands that changes the diagram. -/
example : ∃ D D' : PlanarMatching (4 + 4), IsKMove D D' 1 2 ∧ D ≠ D' := by
  refine ⟨PlanarMatching.reflect (4 + 4) (oneCapOneCup 4 1 3 (by omega) (by omega) (by omega)
      (by omega)),
    PlanarMatching.reflect (4 + 4) (oneCapOneCup 4 1 2 (by omega) (by omega) (by omega)
      (by omega)),
    isKMove_reflect_oneCapOneCup 4 1 2 (by omega) (by omega) (by omega), ?_⟩
  intro h
  have hv := congrArg (fun M : PlanarMatching (4 + 4) => (M.val.val ⟨1, by omega⟩ : ℕ)) h
  have h1 : ((PlanarMatching.reflect (4 + 4) (oneCapOneCup 4 1 3 (by omega) (by omega) (by omega)
      (by omega))).val.val ⟨1, by omega⟩ : ℕ) = 4 :=
    (isKMove_reflect_oneCapOneCup 4 1 2 (by omega) (by omega) (by omega)).hD_block
      ⟨1, by omega⟩ (by decide) (by decide)
  have h2 : ((PlanarMatching.reflect (4 + 4) (oneCapOneCup 4 1 2 (by omega) (by omega) (by omega)
      (by omega))).val.val ⟨1, by omega⟩ : ℕ) = 2 :=
    (isKMove_reflect_oneCapOneCup 4 1 2 (by omega) (by omega) (by omega)).hD'_cap
  rw [h1, h2] at hv
  exact absurd hv (by decide)

/-- The hypothesis of Proposition 6.1 that the centre of the `k` nested caps lies *strictly* in
the left half of the capform cannot be dropped. On two strands the capform of the identity
diagram consists of two nested caps centred on the midline, and the `2`-move would turn it into
the diagram `e_1 = g_{2,1}`. With `[2] = 2` (that is, `q = 1`) the coefficients of these diagrams
in `f^(2)` are `1` and `1 / 2`, and `[2] · 1 ≠ 1 / 2`. -/
example : qInt ℚ 2 2 * jwCoeff (2 : ℚ) 2 (PlanarMatching.nested 2) ≠
    jwCoeff (2 : ℚ) 2 (singleRightCup 2 0) := by
  have hunit : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt ℚ 2 k) := fun k hk ↦ by
    rw [qInt_two_left, isUnit_iff_ne_zero, Nat.cast_ne_zero]
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hk).left
  rw [jwCoeff_id, jwCoeff_singleRightCup 2 1 hunit 0]
  norm_num [qInt_two_left]

end NonVacuity

end Papers.arxiv_1503_00384
