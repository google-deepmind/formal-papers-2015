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

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_1507_00177.Defs

import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1507_00177.NisanWigdersonDerivatives

/-!
# Explicit Nisan--Wigderson polynomial family in `VNP`

This module constructs the single field-independent Nisan--Wigderson polynomial family
`nwFamily K` of Section 6.1 (Definition 2.1 and Theorem 1.1) of Kumar and Saptharishi
(`arXiv:1507.00177v1`) with parameters $m = 2^r = \Theta(d^2)$ (`nwFieldSize d`) and
$e = \lfloor d / r \rfloor$ (`nwDegBound d`) satisfying $2^d / m \le m^e \le 2^d$, and proves
`nwFamily K ∈ Cslib.Circuits.Arithmetic.VNP K` over every commutative ring `K`
(`nwFamily_mem_VNP`).

The `VNP` witness encodes each degree-`< e` polynomial over `GaloisField 2 r` by its `e * r ≤ d`
coordinates over `ZMod 2`, computes each output coordinate of the $\mathbb{F}_2$-linear evaluation
map via a balanced binary XOR tree (`xorPoly P Q = P + Q + C (-2) * (P * Q)`) of quadratic formula
size and linear degree valid in every characteristic, and multiplies the resulting indicator
polynomials by the corresponding variables.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Cslib.Circuits.Arithmetic

universe u

/-! ### Field parameters and fixed family `nwFamily` -/

section NWParameters

/-- Extension degree `r = max 1 ⌈log₂ (max 2 d²)⌉` of the binary field `GaloisField 2 r`
used at index `d`. -/
def nwFieldBitLen (d : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (max 2 (d ^ 2)))

/-- Field cardinality `m = 2 ^ nwFieldBitLen d = Θ(d²)`. -/
@[expose] def nwFieldSize (d : ℕ) : ℕ :=
  2 ^ nwFieldBitLen d

theorem nwFieldSize_eq_pow (d : ℕ) : nwFieldSize d = 2 ^ nwFieldBitLen d := rfl

/-- Univariate degree bound `e = ⌊d / nwFieldBitLen d⌋`, giving `2^d / m ≤ m^e ≤ 2^d`. -/
def nwDegBound (d : ℕ) : ℕ :=
  d / nwFieldBitLen d

/-- `nwFieldBitLen d ≥ 1` for every `d`. -/
theorem nwFieldBitLen_pos (d : ℕ) : 1 ≤ nwFieldBitLen d :=
  le_max_left 1 _

/-- `nwFieldBitLen d ≠ 0` for every `d`. -/
theorem nwFieldBitLen_ne_zero (d : ℕ) : nwFieldBitLen d ≠ 0 := by
  have := nwFieldBitLen_pos d
  omega

/-- `d² ≤ nwFieldSize d` for every `d`. -/
theorem sq_le_nwFieldSize (d : ℕ) : d ^ 2 ≤ nwFieldSize d := by
  have h1 : max 2 (d ^ 2) ≤ 2 ^ Nat.clog 2 (max 2 (d ^ 2)) :=
    Nat.le_pow_clog (by norm_num) (max 2 (d ^ 2))
  have h2 : 2 ^ Nat.clog 2 (max 2 (d ^ 2)) ≤ 2 ^ nwFieldBitLen d :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
  exact (le_max_right 2 (d ^ 2)).trans (h1.trans h2)

/-- `d ≤ nwFieldSize d` for every `d`. -/
theorem le_nwFieldSize (d : ℕ) : d ≤ nwFieldSize d := by
  have hsq : d ≤ d ^ 2 := by nlinarith
  exact hsq.trans (sq_le_nwFieldSize d)

/-- `2 ≤ nwFieldSize d` for every `d`. -/
theorem nwFieldSize_ge_two (d : ℕ) : 2 ≤ nwFieldSize d := by
  have h1 : 2 ^ 1 ≤ 2 ^ nwFieldBitLen d := Nat.pow_le_pow_right (by norm_num) (nwFieldBitLen_pos d)
  simpa [nwFieldSize] using h1

/-- Upper bound `nwFieldSize d ≤ max 2 (2 * d²)` showing `m = Θ(d²)`. -/
theorem nwFieldSize_le (d : ℕ) : nwFieldSize d ≤ max 2 (2 * d ^ 2) := by
  unfold nwFieldSize nwFieldBitLen
  set M := max 2 (d ^ 2)
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hclog1 : 1 ≤ Nat.clog 2 M := by
    have : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) (by omega)
    omega
  rw [max_eq_right hclog1]
  have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
    Nat.pow_pred_clog_lt_self (b := 2) (by omega)
  have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hclog1]
  rw [hpow]
  rcases le_or_gt (d ^ 2) 2 with hd | hd
  · have hMeq : M = 2 := max_eq_left hd
    have hclog_eq : Nat.clog 2 2 = 1 := by decide
    rw [hMeq, hclog_eq]
    norm_num
  · have hMeq : M = d ^ 2 := max_eq_right hd.le
    rw [hMeq] at hlt ⊢
    omega

/-- Upper bound `nwFieldSize d ≤ 2 * (d + 1)²`. -/
theorem nwFieldSize_le_two_mul_sq_succ (d : ℕ) : nwFieldSize d ≤ 2 * (d + 1) ^ 2 := by
  have hm := nwFieldSize_le d
  have hsq : d ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (by omega)
  rcases max_choice 2 (2 * d ^ 2) with h | h <;> rw [h] at hm <;> omega

/-- Upper bound `nwFieldBitLen d ≤ max 2 (2 * d²)`. -/
theorem nwFieldBitLen_le (d : ℕ) : nwFieldBitLen d ≤ max 2 (2 * d ^ 2) := by
  have h1 : nwFieldBitLen d < 2 ^ nwFieldBitLen d := Nat.lt_two_pow_self
  exact h1.le.trans (nwFieldSize_le d)

/-- `nwDegBound d ≤ d`. -/
theorem nwDegBound_le (d : ℕ) : nwDegBound d ≤ d :=
  Nat.div_le_self d (nwFieldBitLen d)

/-- `nwDegBound d * nwFieldBitLen d ≤ d`. -/
theorem nwDegBound_mul_le (d : ℕ) : nwDegBound d * nwFieldBitLen d ≤ d :=
  Nat.div_mul_le_self d (nwFieldBitLen d)

/-- `d < (nwDegBound d + 1) * nwFieldBitLen d`. -/
theorem lt_nwDegBound_succ_mul (d : ℕ) : d < (nwDegBound d + 1) * nwFieldBitLen d := by
  have hpos : 0 < nwFieldBitLen d := nwFieldBitLen_pos d
  have hdm := Nat.div_add_mod d (nwFieldBitLen d)
  have hmod : d % nwFieldBitLen d < nwFieldBitLen d := Nat.mod_lt d hpos
  have hmul : (d / nwFieldBitLen d + 1) * nwFieldBitLen d =
      nwFieldBitLen d * (d / nwFieldBitLen d) + nwFieldBitLen d := by ring
  unfold nwDegBound
  omega

/-- The Goldilocks-projection condition `2^d / m ≤ m^e ≤ 2^d` holds for `nwFieldSize d` and
`nwDegBound d` for every `d`. -/
theorem nwFieldSize_pow_nwDegBound_bounds (d : ℕ) :
    (2 : ℝ) ^ d / (nwFieldSize d : ℝ) ≤ (nwFieldSize d : ℝ) ^ nwDegBound d ∧
    (nwFieldSize d : ℝ) ^ nwDegBound d ≤ (2 : ℝ) ^ d := by
  have hm_pos : (0 : ℝ) < (nwFieldSize d : ℝ) := by
    have := nwFieldSize_ge_two d; positivity
  have hpow : (nwFieldSize d : ℝ) ^ nwDegBound d =
      (2 : ℝ) ^ (nwFieldBitLen d * nwDegBound d) := by
    rw [nwFieldSize, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  constructor
  · rw [div_le_iff₀ hm_pos, hpow, nwFieldSize, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    have hlt := lt_nwDegBound_succ_mul d
    have hle : d ≤ nwFieldBitLen d * nwDegBound d + nwFieldBitLen d := by
      have : (nwDegBound d + 1) * nwFieldBitLen d =
          nwFieldBitLen d * nwDegBound d + nwFieldBitLen d := by ring
      omega
    exact pow_le_pow_right₀ (by norm_num) hle
  · rw [hpow]
    have hle : nwFieldBitLen d * nwDegBound d ≤ d := by
      rw [mul_comm]; exact nwDegBound_mul_le d
    exact pow_le_pow_right₀ (by norm_num) hle

/-- Canonical enumeration of `GaloisField 2 (nwFieldBitLen d)`. -/
noncomputable def nwEvalEquiv (d : ℕ) :
    GaloisField 2 (nwFieldBitLen d) ≃ Fin (nwFieldSize d) :=
  Finite.equivFinOfCardEq (GaloisField.card 2 (nwFieldBitLen d) (nwFieldBitLen_ne_zero d))

/-- Canonical `Fintype` instance on `GaloisField 2 (nwFieldBitLen d)` induced by `nwEvalEquiv`. -/
@[instance_reducible]
noncomputable def nwFieldFintype (d : ℕ) : Fintype (GaloisField 2 (nwFieldBitLen d)) :=
  Fintype.ofEquiv (Fin (nwFieldSize d)) (nwEvalEquiv d).symm

/-- Cardinality of `nwFieldFintype d` equals `nwFieldSize d`. -/
theorem nwFieldFintype_card (d : ℕ) :
    @Fintype.card (GaloisField 2 (nwFieldBitLen d)) (nwFieldFintype d) = nwFieldSize d := by
  rw [nwFieldFintype, Fintype.ofEquiv_card, Fintype.card_fin]

/-- Canonical injection of the `d` rows into `GaloisField 2 (nwFieldBitLen d)`. -/
noncomputable def nwEvalPts (d : ℕ) : Fin d ↪ GaloisField 2 (nwFieldBitLen d) :=
  (Fin.castLEEmb (le_nwFieldSize d)).trans (nwEvalEquiv d).symm.toEmbedding

/-- Bijection between flat indices `Fin (d * nwFieldSize d)` and grid coordinates
`Fin d × GaloisField 2 (nwFieldBitLen d)`. -/
noncomputable def nwVarEquiv (d : ℕ) :
    Fin (d * nwFieldSize d) ≃ Fin d × GaloisField 2 (nwFieldBitLen d) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin d)) (nwEvalEquiv d).symm)

/-- The `d`-th Nisan--Wigderson polynomial in flat variable indexing `Fin (d * nwFieldSize d)`. -/
noncomputable def nwPolyFin (K : Type u) [CommSemiring K] (d : ℕ) :
    MvPolynomial (Fin (d * nwFieldSize d)) K :=
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  MvPolynomial.rename (nwVarEquiv d).symm (nwPoly K (nwEvalPts d) (nwDegBound d))

/-- The fixed explicit Nisan--Wigderson polynomial family `nwFamily K` of Section 6.1. -/
@[expose] noncomputable def nwFamily (K : Type u) [CommSemiring K] : PolynomialFamily K where
  vars d := d * nwFieldSize d
  poly d := nwPolyFin K d

/-- Variable count of `nwFamily K` at index `d`. -/
theorem nwFamily_vars (K : Type u) [CommSemiring K] (d : ℕ) :
    (nwFamily K).vars d = d * nwFieldSize d := by rfl

/-- Polynomial of `nwFamily K` at index `d`. -/
theorem nwFamily_poly (K : Type u) [CommSemiring K] (d : ℕ) :
    (nwFamily K).poly d = nwPolyFin K d := by rfl

/-- Expressing `nwPolyFin K d` as a renaming of `nwPoly`. -/
theorem nwPolyFin_eq_rename (K : Type u) [CommSemiring K] (d : ℕ) :
    nwPolyFin K d =
      MvPolynomial.rename (nwVarEquiv d).symm
        (@nwPoly K _ (GaloisField 2 (nwFieldBitLen d)) _ (nwFieldFintype d) d
          (nwEvalPts d) (nwDegBound d)) := by rfl

/-- `nwPolyFin K d` is homogeneous of degree `d`. -/
theorem isHomogeneous_nwPolyFin (K : Type u) [CommSemiring K] (d : ℕ) :
    (nwPolyFin K d).IsHomogeneous d := by
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  rw [nwPolyFin_eq_rename]
  have hhom := isHomogeneous_nwPoly K (nwEvalPts d) (nwDegBound d)
  intro μ hμ
  classical
  set ν : (Fin d × GaloisField 2 (nwFieldBitLen d)) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun x => μ ((nwVarEquiv d).symm x))
  have hmap : Finsupp.mapDomain (nwVarEquiv d).symm ν = μ := by
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    simp [ν]
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (nwVarEquiv d).symm.injective] at hμ
  have hν := hhom hμ
  rw [← hmap, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp)]
  simpa [Finsupp.weight_apply] using hν

/-- `nwPolyFin K d` has total degree at most `d`. -/
theorem totalDegree_nwPolyFin_le (K : Type u) [CommSemiring K] (d : ℕ) :
    (nwPolyFin K d).totalDegree ≤ d :=
  (isHomogeneous_nwPolyFin K d).totalDegree_le

/-- `nwFamily K` is a p-family over every commutative semiring `K`. -/
theorem isPFamily_nwFamily (K : Type u) [CommSemiring K] : (nwFamily K).IsPFamily := by
  refine ⟨?_, Cslib.PolynomiallyBounded.id.mono_of_le (totalDegree_nwPolyFin_le K)⟩
  refine Cslib.PolynomiallyBounded.of_forall_le 2 3 fun d => ?_
  rw [nwFamily_vars]
  calc d * nwFieldSize d ≤ (d + 1) * (2 * (d + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) (nwFieldSize_le_two_mul_sq_succ d)
    _ = 2 * (d + 1) ^ 3 := by ring

end NWParameters

/-! ### Balanced binary XOR tree over any commutative ring -/

section XorTree

variable {σ : Type*} {K : Type u} [CommRing K]

private def boolToK (b : Bool) : K :=
  bif b then 1 else 0

private noncomputable def xorPoly (P Q : MvPolynomial σ K) : MvPolynomial σ K :=
  (P + Q) + C (-2 : K) * (P * Q)

private theorem computedWithin_xorPoly {P Q : MvPolynomial σ K} {s : ℕ}
    (hP : ComputedWithin P s) (hQ : ComputedWithin Q s) :
    ComputedWithin (xorPoly P Q) (4 * s + 5) := by
  have hadd := hP.add hQ
  have hmul := hP.mul hQ
  have hneg2 : ComputedWithin (C (-2 : K) * (P * Q)) (2 * s + 3) :=
    ((computedWithin_C (-2 : K)).mul hmul).mono (by omega)
  exact (hadd.add hneg2).mono (by omega)

private theorem totalDegree_xorPoly_le (P Q : MvPolynomial σ K) :
    (xorPoly P Q).totalDegree ≤ P.totalDegree + Q.totalDegree := by
  unfold xorPoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_add _ _).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_mul P Q

private theorem map_xorPoly_bool {τ : Type*} (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    {P Q : MvPolynomial σ K} {u v : Bool}
    (hP : φ P = C (boolToK u)) (hQ : φ Q = C (boolToK v)) :
    φ (xorPoly P Q) = C (boolToK (xor u v)) := by
  rw [xorPoly, map_add, map_add, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, MvPolynomial.algebraMap_eq, hP, hQ, ← map_mul, ← map_mul, ← map_add, ← map_add]
  congr 1
  cases u <;> cases v <;> simp [boolToK]; ring

private noncomputable def xorTreeFuel : ℕ → List (MvPolynomial σ K) → MvPolynomial σ K
  | _, [] => 0
  | _, [p] => p
  | 0, _ :: _ :: _ => 0
  | fuel + 1, L =>
    let k := L.length / 2
    xorPoly (xorTreeFuel fuel (L.take k)) (xorTreeFuel fuel (L.drop k))

private theorem computedWithin_xorTreeFuel (fuel : ℕ) (L : List (MvPolynomial σ K))
    (hlen : L.length ≤ 2 ^ fuel) (hL : ∀ p ∈ L, ComputedWithin p 1) :
    ComputedWithin (xorTreeFuel fuel L) (3 * 4 ^ fuel - 2) := by
  induction fuel generalizing L with
  | zero =>
    cases L with
    | nil =>
      simpa [xorTreeFuel] using (computedWithin_C (σ := σ) (0 : K)).mono (by norm_num)
    | cons p rest =>
      cases rest with
      | nil => exact (hL p (by simp)).mono (by norm_num)
      | cons q rest' => simp at hlen
  | succ fuel ih =>
    have hpow4 : 1 ≤ 4 ^ fuel := Nat.one_le_pow fuel 4 (by norm_num)
    have hge1 : 1 ≤ 3 * 4 ^ (fuel + 1) - 2 := by
      have : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by ring
      omega
    cases L with
    | nil =>
      simpa [xorTreeFuel] using (computedWithin_C (σ := σ) (0 : K)).mono hge1
    | cons p rest =>
      cases rest with
      | nil => exact (hL p (by simp)).mono hge1
      | cons q rest' =>
        set L' := p :: q :: rest'
        have htake : (L'.take (L'.length / 2)).length ≤ 2 ^ fuel := by
          rw [List.length_take]
          have : L'.length ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
          omega
        have hdrop : (L'.drop (L'.length / 2)).length ≤ 2 ^ fuel := by
          rw [List.length_drop]
          have : L'.length ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
          omega
        have h1 := ih (L'.take (L'.length / 2)) htake (fun x hx => hL x (List.mem_of_mem_take hx))
        have h2 := ih (L'.drop (L'.length / 2)) hdrop (fun x hx => hL x (List.mem_of_mem_drop hx))
        change ComputedWithin (xorPoly (xorTreeFuel fuel (L'.take (L'.length / 2)))
          (xorTreeFuel fuel (L'.drop (L'.length / 2)))) (3 * 4 ^ (fuel + 1) - 2)
        refine (computedWithin_xorPoly h1 h2).mono ?_
        have hstep : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by ring
        omega

private theorem totalDegree_xorTreeFuel_le (fuel : ℕ) (L : List (MvPolynomial σ K))
    (hL : ∀ p ∈ L, p.totalDegree ≤ 1) :
    (xorTreeFuel fuel L).totalDegree ≤ L.length := by
  induction fuel generalizing L with
  | zero =>
    cases L with
    | nil => simp [xorTreeFuel]
    | cons p rest =>
      cases rest with
      | nil => exact hL p (by simp)
      | cons q rest' => simp [xorTreeFuel]
  | succ fuel ih =>
    cases L with
    | nil => simp [xorTreeFuel]
    | cons p rest =>
      cases rest with
      | nil => exact hL p (by simp)
      | cons q rest' =>
        set L' := p :: q :: rest'
        change (xorPoly (xorTreeFuel fuel (L'.take (L'.length / 2)))
          (xorTreeFuel fuel (L'.drop (L'.length / 2)))).totalDegree ≤ L'.length
        have h1 := ih (L'.take (L'.length / 2)) (fun x hx => hL x (List.mem_of_mem_take hx))
        have h2 := ih (L'.drop (L'.length / 2)) (fun x hx => hL x (List.mem_of_mem_drop hx))
        refine (totalDegree_xorPoly_le _ _).trans ((Nat.add_le_add h1 h2).trans ?_)
        rw [List.length_take, List.length_drop]
        omega

private theorem foldl_xor_append (init : Bool) (L₁ L₂ : List Bool) :
    (L₁ ++ L₂).foldl xor init = xor (L₁.foldl xor init) (L₂.foldl xor false) := by
  induction L₂ generalizing init L₁ with
  | nil => simp
  | cons b rest _ =>
    have hgen : ∀ (a : Bool) (L : List Bool), L.foldl xor a = xor a (L.foldl xor false) := by
      intro a L
      induction L generalizing a with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ihc (xor a c), ihc c, Bool.xor_assoc]
    rw [List.foldl_append, hgen (L₁.foldl xor init) (b :: rest)]

private theorem map_xorTreeFuel_bool {τ : Type*} {α : Type*}
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (f : α → MvPolynomial σ K) (g : α → Bool)
    (hfg : ∀ a, φ (f a) = C (boolToK (g a))) :
    ∀ (fuel : ℕ) (L : List α), L.length ≤ 2 ^ fuel →
      φ (xorTreeFuel fuel (L.map f)) = C (boolToK ((L.map g).foldl xor false)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro L hlen
    cases L with
    | nil => simp [xorTreeFuel, boolToK]
    | cons a rest =>
      cases rest with
      | nil => simpa [xorTreeFuel] using hfg a
      | cons b rest' => simp at hlen
  | succ fuel ih =>
    intro L hlen
    cases L with
    | nil => simp [xorTreeFuel, boolToK]
    | cons a rest =>
      cases rest with
      | nil => simpa [xorTreeFuel] using hfg a
      | cons b rest' =>
        set L' := a :: b :: rest'
        have hlen_map : (L'.map f).length = L'.length := List.length_map _
        have htake_len : (L'.take (L'.length / 2)).length ≤ 2 ^ fuel := by
          rw [List.length_take]
          have : L'.length ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
          omega
        have hdrop_len : (L'.drop (L'.length / 2)).length ≤ 2 ^ fuel := by
          rw [List.length_drop]
          have : L'.length ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
          omega
        have htake_map : (L'.map f).take ((L'.map f).length / 2) =
            (L'.take (L'.length / 2)).map f := by
          rw [hlen_map, List.map_take]
        have hdrop_map : (L'.map f).drop ((L'.map f).length / 2) =
            (L'.drop (L'.length / 2)).map f := by
          rw [hlen_map, List.map_drop]
        change φ (xorPoly (xorTreeFuel fuel ((L'.map f).take ((L'.map f).length / 2)))
          (xorTreeFuel fuel ((L'.map f).drop ((L'.map f).length / 2)))) = _
        rw [htake_map, hdrop_map]
        have h1 := ih (L'.take (L'.length / 2)) htake_len
        have h2 := ih (L'.drop (L'.length / 2)) hdrop_len
        rw [map_xorPoly_bool φ h1 h2]
        congr 2
        rw [← foldl_xor_append, ← List.map_append, List.take_append_drop]

end XorTree

/-! ### `VNP` membership of `nwFamily K` over every commutative ring `K` -/

section NWVNP

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  bif b then 1 else 0

private def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private theorem zmod2_eq_zero_of_ne_one {c : ZMod 2} (h : c ≠ 1) : c = 0 := by
  fin_cases c
  · rfl
  · exact absurd rfl h

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl h
  · rfl

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

private theorem boolToZMod2_xor (u v : Bool) :
    boolToZMod2 (xor u v) = boolToZMod2 u + boolToZMod2 v := by
  cases u <;> cases v <;> decide

private theorem foldl_xor_toList_eq_sum {α : Type*} (S : Finset α) (g : α → Bool) :
    boolToZMod2 ((S.toList.map g).foldl xor false) = ∑ a ∈ S, boolToZMod2 (g a) := by
  have hlist : ∀ (L : List α),
      boolToZMod2 ((L.map g).foldl xor false) = (L.map fun a => boolToZMod2 (g a)).sum := by
    intro L
    induction L with
    | nil => simp [boolToZMod2]
    | cons a rest ih =>
      have hgen : ∀ (b : Bool) (M : List Bool),
          boolToZMod2 (M.foldl xor b) = boolToZMod2 b + boolToZMod2 (M.foldl xor false) := by
        intro b M
        induction M generalizing b with
        | nil => simp [boolToZMod2]
        | cons c cs ihc =>
          simp only [List.foldl_cons, Bool.false_xor]
          rw [ihc (xor b c), ihc c, boolToZMod2_xor, add_assoc]
      simp only [List.map_cons, List.foldl_cons, Bool.false_xor, List.sum_cons]
      rw [hgen (g a) (rest.map g), ih]
  rw [hlist S.toList]
  have hsum : (S.toList.map fun a => boolToZMod2 (g a)).sum =
      (S.val.map fun a => boolToZMod2 (g a)).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact hsum

private noncomputable def nwBasis (d : ℕ) :
    Module.Basis (Fin (nwFieldBitLen d)) (ZMod 2) (GaloisField 2 (nwFieldBitLen d)) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 (nwFieldBitLen d))).reindex
    (finCongr (GaloisField.finrank 2 (nwFieldBitLen_ne_zero d)))

private def nwWitnessBits (d : ℕ) : ℕ :=
  nwDegBound d * nwFieldBitLen d

private noncomputable def bitsToCoeffs (d : ℕ) (β : Fin (nwWitnessBits d) → Bool) :
    Fin (nwDegBound d) → GaloisField 2 (nwFieldBitLen d) :=
  fun j => ∑ t : Fin (nwFieldBitLen d), boolToZMod2 (β (finProdFinEquiv (j, t))) • nwBasis d t

private noncomputable def coeffsToBits (d : ℕ)
    (c : Fin (nwDegBound d) → GaloisField 2 (nwFieldBitLen d)) :
    Fin (nwWitnessBits d) → Bool :=
  fun p => zmod2ToBool
    ((nwBasis d).repr (c (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)

private theorem bitsToCoeffs_coeffsToBits (d : ℕ)
    (c : Fin (nwDegBound d) → GaloisField 2 (nwFieldBitLen d)) :
    bitsToCoeffs d (coeffsToBits d c) = c := by
  funext j
  simp only [bitsToCoeffs, coeffsToBits, Equiv.symm_apply_apply, boolToZMod2_zmod2ToBool]
  exact (nwBasis d).sum_repr (c j)

private theorem coeffsToBits_bitsToCoeffs (d : ℕ) (β : Fin (nwWitnessBits d) → Bool) :
    coeffsToBits d (bitsToCoeffs d β) = β := by
  funext p
  rcases finProdFinEquiv.surjective p with ⟨⟨j, t⟩, rfl⟩
  simp only [coeffsToBits, bitsToCoeffs, Equiv.symm_apply_apply]
  have hev : (nwBasis d).repr
      (∑ x : Fin (nwFieldBitLen d), boolToZMod2 (β (finProdFinEquiv (j, x))) • nwBasis d x) t =
      boolToZMod2 (β (finProdFinEquiv (j, t))) := by
    rw [← Finsupp.lapply_apply (R := ZMod 2) t, map_sum, map_sum]
    rw [Finset.sum_eq_single t]
    · simp [Finsupp.lapply_apply, Module.Basis.repr_self]
    · intro t' _ hne
      simp [Finsupp.lapply_apply, Module.Basis.repr_self, hne]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hev, zmod2ToBool_boolToZMod2]

private noncomputable def bitsToCoeffsEquiv (d : ℕ) :
    (Fin (nwWitnessBits d) → Bool) ≃ (Fin (nwDegBound d) → GaloisField 2 (nwFieldBitLen d)) where
  toFun := bitsToCoeffs d
  invFun := coeffsToBits d
  left_inv := coeffsToBits_bitsToCoeffs d
  right_inv := bitsToCoeffs_coeffsToBits d

private noncomputable def activeBits (d : ℕ) (i : Fin d) (s : Fin (nwFieldBitLen d)) :
    Finset (Fin (nwWitnessBits d)) :=
  Finset.univ.filter fun p =>
    (nwBasis d).repr
      (nwBasis d (finProdFinEquiv.symm p).2 *
        (nwEvalPts d i) ^ ((finProdFinEquiv.symm p).1 : ℕ)) s = 1

private theorem eval_coord_eq_sum_activeBits (d : ℕ) (β : Fin (nwWitnessBits d) → Bool)
    (i : Fin d) (s : Fin (nwFieldBitLen d)) :
    (nwBasis d).repr ((coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)) s =
      ∑ p ∈ activeBits d i s, boolToZMod2 (β p) := by
  rw [eval_coeffToPoly]
  have hexp : ∑ j : Fin (nwDegBound d), bitsToCoeffs d β j * (nwEvalPts d i) ^ (j : ℕ) =
      ∑ p : Fin (nwWitnessBits d),
        boolToZMod2 (β p) •
          (nwBasis d (finProdFinEquiv.symm p).2 *
            (nwEvalPts d i) ^ ((finProdFinEquiv.symm p).1 : ℕ)) := by
    simp only [bitsToCoeffs, Finset.sum_mul, Algebra.smul_mul_assoc]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨j, t⟩ => ?_
    simp
  rw [hexp, ← Finsupp.lapply_apply (R := ZMod 2) s, map_sum, map_sum]
  simp only [map_smul, Finsupp.lapply_apply, smul_eq_mul]
  rw [activeBits, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : (nwBasis d).repr
      (nwBasis d (finProdFinEquiv.symm p).2 *
        (nwEvalPts d i) ^ ((finProdFinEquiv.symm p).1 : ℕ)) s = 1
  · simp [hc]
  · simp [zmod2_eq_zero_of_ne_one hc]

private abbrev NWWitnessPoly (K : Type u) [CommRing K] (d : ℕ) :=
  MvPolynomial (Fin (d * nwFieldSize d + nwWitnessBits d)) K

private noncomputable def nwXVar (K : Type u) [CommRing K] (d : ℕ)
    (i : Fin d) (u : GaloisField 2 (nwFieldBitLen d)) : NWWitnessPoly K d :=
  X (Fin.castAdd (nwWitnessBits d) ((nwVarEquiv d).symm (i, u)))

private noncomputable def nwYVar (K : Type u) [CommRing K] (d : ℕ)
    (p : Fin (nwWitnessBits d)) : NWWitnessPoly K d :=
  X (Fin.natAdd (d * nwFieldSize d) p)

private noncomputable def nwBitPoly (K : Type u) [CommRing K] (d : ℕ) (i : Fin d)
    (s : Fin (nwFieldBitLen d)) : NWWitnessPoly K d :=
  xorTreeFuel (Nat.clog 2 (max 1 d)) ((activeBits d i s).toList.map (nwYVar K d))

private noncomputable def nwEqPoly (K : Type u) [CommRing K] (d : ℕ) (i : Fin d)
    (u : GaloisField 2 (nwFieldBitLen d)) : NWWitnessPoly K d :=
  ∏ s : Fin (nwFieldBitLen d),
    if (nwBasis d).repr u s = 1 then nwBitPoly K d i s
    else (1 : NWWitnessPoly K d) - nwBitPoly K d i s

private noncomputable def nwWitness (K : Type u) [CommRing K] (d : ℕ) : NWWitnessPoly K d :=
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  ∏ i : Fin d, ∑ u : GaloisField 2 (nwFieldBitLen d), nwEqPoly K d i u * nwXVar K d i u

section NWVNPProofs

variable {K : Type u} [CommRing K]

private theorem projection_nwYVar (d : ℕ) (β : Fin (nwWitnessBits d) → Bool)
    (p : Fin (nwWitnessBits d)) :
    projection (booleanAssignment β) (nwYVar K d p) = C (boolToK (β p)) := by
  rw [nwYVar, projection_X]
  simp only [booleanAssignment, Fin.append_right, Sum.elim_inr, boolToK]

private theorem projection_nwXVar (d : ℕ) (β : Fin (nwWitnessBits d) → Bool)
    (i : Fin d) (u : GaloisField 2 (nwFieldBitLen d)) :
    projection (booleanAssignment β) (nwXVar K d i u) = X ((nwVarEquiv d).symm (i, u)) := by
  rw [nwXVar, projection_X]
  simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]

private theorem projection_nwBitPoly (d : ℕ) (β : Fin (nwWitnessBits d) → Bool)
    (i : Fin d) (s : Fin (nwFieldBitLen d)) :
    projection (booleanAssignment β) (nwBitPoly K d i s) =
      C (boolToK (zmod2ToBool
        ((nwBasis d).repr ((coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)) s))) := by
  unfold nwBitPoly
  have hlen : (activeBits d i s).toList.length ≤ 2 ^ Nat.clog 2 (max 1 d) := by
    calc (activeBits d i s).toList.length
        = (activeBits d i s).card := Finset.length_toList _
      _ ≤ nwWitnessBits d := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (activeBits d i s)
      _ ≤ d := nwDegBound_mul_le d
      _ ≤ max 1 d := le_max_right 1 d
      _ ≤ 2 ^ Nat.clog 2 (max 1 d) := Nat.le_pow_clog (by norm_num) (max 1 d)
  rw [map_xorTreeFuel_bool (projection (booleanAssignment β)) (nwYVar K d) β
    (projection_nwYVar d β) _ _ hlen]
  congr 2
  rw [eval_coord_eq_sum_activeBits, ← foldl_xor_toList_eq_sum, zmod2ToBool_boolToZMod2]

private theorem projection_nwEqPoly (d : ℕ) (β : Fin (nwWitnessBits d) → Bool)
    (i : Fin d) (u : GaloisField 2 (nwFieldBitLen d)) :
    projection (booleanAssignment β) (nwEqPoly K d i u) =
      by
        classical
        exact if (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i) = u then 1 else 0 := by
  classical
  set v := (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)
  unfold nwEqPoly
  rw [map_prod]
  by_cases hvu : v = u
  · subst hvu
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    refine Finset.prod_eq_one fun s _ => ?_
    split_ifs with hs
    · rw [projection_nwBitPoly, hs]
      simp [zmod2ToBool, boolToK]
    · rw [map_sub, map_one, projection_nwBitPoly, zmod2_eq_zero_of_ne_one hs]
      simp [zmod2ToBool, boolToK]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvu)]
    have hne_repr : (nwBasis d).repr v ≠ (nwBasis d).repr u := fun h =>
      hvu ((nwBasis d).repr.injective h)
    have hex : ∃ s : Fin (nwFieldBitLen d), (nwBasis d).repr v s ≠ (nwBasis d).repr u s := by
      by_contra hall
      push Not at hall
      exact hne_repr (Finsupp.ext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    split_ifs with hs
    · rw [projection_nwBitPoly]
      have hz : (nwBasis d).repr v s₀ = 0 :=
        zmod2_eq_zero_of_ne_one (by rwa [hs] at hs₀)
      rw [hz]
      simp [zmod2ToBool, boolToK]
    · rw [map_sub, map_one, projection_nwBitPoly]
      have hu0 : (nwBasis d).repr u s₀ = 0 := zmod2_eq_zero_of_ne_one hs
      have hv1 : (nwBasis d).repr v s₀ = 1 :=
        zmod2_eq_one_of_ne_zero (by rwa [hu0] at hs₀)
      rw [hv1]
      simp [zmod2ToBool, boolToK]

private theorem booleanSum_nwWitness (d : ℕ) :
    booleanSum (nwWitnessBits d) (nwWitness K d) = nwPolyFin K d := by
  classical
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  have hproj : ∀ β : Fin (nwWitnessBits d) → Bool,
      projection (booleanAssignment β) (nwWitness K d) =
        MvPolynomial.rename (nwVarEquiv d).symm
          (nwMonomial K (nwEvalPts d) (bitsToCoeffs d β)) := by
    intro β
    unfold nwWitness
    rw [map_prod]
    have hfac : ∀ i : Fin d,
        projection (booleanAssignment β)
          (∑ u : GaloisField 2 (nwFieldBitLen d), nwEqPoly K d i u * nwXVar K d i u) =
        X ((nwVarEquiv d).symm
          (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i))) := by
      intro i
      rw [map_sum]
      set v := (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)
      rw [Finset.sum_eq_single v]
      · rw [map_mul, projection_nwEqPoly, projection_nwXVar]
        simp [v]
      · intro u _ hne
        rw [map_mul, projection_nwEqPoly]
        have hne' : v ≠ u := hne.symm
        simp [v, hne']
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [Finset.prod_congr rfl (fun i _ => hfac i)]
    have hprod : ∏ i : Fin d,
          (X ((nwVarEquiv d).symm (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i))) :
            MvPolynomial (Fin (d * nwFieldSize d)) K) =
        MvPolynomial.rename (nwVarEquiv d).symm
          (∏ i : Fin d, (X (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)) :
            MvPolynomial (Fin d × GaloisField 2 (nwFieldBitLen d)) K)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hprod]
    congr 1
    rw [nwMonomial_eq_monomial_nwExp]
    have hmono : ∏ i : Fin d, (X (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)) :
          MvPolynomial (Fin d × GaloisField 2 (nwFieldBitLen d)) K) =
        monomial (finsetExp (Finset.univ.image fun i : Fin d =>
          (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i)))) 1 := by
      rw [← prod_X_eq_monomial_finsetExp, Finset.prod_image (fun i _ j _ h => (Prod.mk.inj h).1)]
    rw [hmono]
    refine congrArg (fun μ => monomial μ (1 : K)) ?_
    ext x
    rw [nwExp_apply, finsetExp_apply]
    have hiff : x ∈ Finset.univ.image (fun i : Fin d =>
          (i, (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d i))) ↔
        (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d x.1) = x.2 := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩
        rcases x with ⟨i', u⟩
        have h1 : i = i' := (Prod.mk.inj hi).1
        subst h1
        exact (Prod.mk.inj hi).2
      · intro h
        exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl h⟩
    by_cases hp : (coeffToPoly (bitsToCoeffs d β)).eval (nwEvalPts d x.1) = x.2 <;>
      simp [hiff, hp]
  rw [booleanSum, Finset.sum_congr rfl (fun β _ => hproj β)]
  change ∑ β, MvPolynomial.rename (nwVarEquiv d).symm
      (nwMonomial K (nwEvalPts d) (bitsToCoeffsEquiv d β)) = nwPolyFin K d
  rw [Fintype.sum_equiv (bitsToCoeffsEquiv d) _
    (fun c => MvPolynomial.rename (nwVarEquiv d).symm (nwMonomial K (nwEvalPts d) c))
    (fun _ => rfl)]
  rw [← map_sum, nwPolyFin_eq_rename]
  congr 1
  symm
  ext μ
  rw [MvPolynomial.coeff_sum]
  simp_rw [nwMonomial_eq_monomial_nwExp, MvPolynomial.coeff_monomial]
  by_cases hex : ∃ c : Fin (nwDegBound d) → GaloisField 2 (nwFieldBitLen d),
      nwExp (nwEvalPts d) c = μ
  · obtain ⟨c, rfl⟩ := hex
    rw [coeff_nwPoly_of_eq K (nwEvalPts d) (nwDegBound_le d) c, Finset.sum_eq_single c]
    · simp
    · intro c' _ hne
      exact ite_eq_right (fun h => hne (nwExp_injective (nwEvalPts d) (nwDegBound_le d) h))
    · intro h; exact absurd (Finset.mem_univ c) h
  · rw [coeff_nwPoly_of_not_exists K (nwEvalPts d) hex]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    exact ite_eq_right (fun h => hex ⟨c, h⟩)

private theorem computedWithin_nwWitness (d : ℕ) :
    ComputedWithin (nwWitness K d) (2000 * (d + 1) ^ 7) := by
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  have hclog_pow : 2 ^ Nat.clog 2 (max 1 d) ≤ 2 * (d + 1) := by
    rcases le_or_gt d 1 with hd | hd
    · have hm : max 1 d = 1 := max_eq_left hd
      rw [hm, Nat.clog_one_right]
      omega
    · have hm : max 1 d = d := max_eq_right (by omega)
      rw [hm]
      have hpos : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
      have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
      omega
  have h4pow : 4 ^ Nat.clog 2 (max 1 d) ≤ 4 * (d + 1) ^ 2 := by
    have hsq : (2 ^ Nat.clog 2 (max 1 d)) ^ 2 ≤ (2 * (d + 1)) ^ 2 :=
      Nat.pow_le_pow_left hclog_pow 2
    have heq : (2 ^ Nat.clog 2 (max 1 d)) ^ 2 = 4 ^ Nat.clog 2 (max 1 d) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [heq] at hsq
    linarith [show (2 * (d + 1)) ^ 2 = 4 * (d + 1) ^ 2 by ring]
  have hbit : ∀ i s, ComputedWithin (nwBitPoly K d i s) (12 * (d + 1) ^ 2) := by
    intro i s
    have hlen : ((activeBits d i s).toList.map (nwYVar K d)).length ≤
        2 ^ Nat.clog 2 (max 1 d) := by
      rw [List.length_map, Finset.length_toList]
      calc (activeBits d i s).card
          ≤ nwWitnessBits d := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (activeBits d i s)
        _ ≤ d := nwDegBound_mul_le d
        _ ≤ max 1 d := le_max_right 1 d
        _ ≤ 2 ^ Nat.clog 2 (max 1 d) := Nat.le_pow_clog (by norm_num) (max 1 d)
    have hmem : ∀ p ∈ (activeBits d i s).toList.map (nwYVar K d), ComputedWithin p 1 := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact computedWithin_X _
    exact (computedWithin_xorTreeFuel _ _ hlen hmem).mono (by omega)
  have heq_fac : ∀ i u s,
      ComputedWithin
        (if (nwBasis d).repr u s = 1 then nwBitPoly K d i s
         else (1 : NWWitnessPoly K d) - nwBitPoly K d i s)
        (12 * (d + 1) ^ 2 + 4) := by
    intro i u s
    split_ifs
    · exact (hbit i s).mono (by omega)
    · have hsub := (computedWithin_C (σ := Fin (d * nwFieldSize d + nwWitnessBits d)) (1 : K)).add
        ((computedWithin_C (-1 : K)).mul (hbit i s))
      rw [C_1, map_neg, C_1, neg_one_mul, ← sub_eq_add_neg] at hsub
      exact hsub.mono (by omega)
  have heq_poly : ∀ i u,
      ComputedWithin (nwEqPoly K d i u)
        (nwFieldBitLen d * (12 * (d + 1) ^ 2 + 5) + 1) := fun i u => by
    simpa [nwEqPoly, Fintype.card_fin] using
      ComputedWithin.prod Finset.univ fun s _ => heq_fac i u s
  have hterm : ∀ i u,
      ComputedWithin (nwEqPoly K d i u * nwXVar K d i u)
        (nwFieldBitLen d * (12 * (d + 1) ^ 2 + 5) + 3) := fun i u =>
    ((heq_poly i u).mul (computedWithin_X _)).mono (by omega)
  have hrow : ∀ i : Fin d,
      ComputedWithin
        (∑ u : GaloisField 2 (nwFieldBitLen d), nwEqPoly K d i u * nwXVar K d i u)
        (nwFieldSize d * (nwFieldBitLen d * (12 * (d + 1) ^ 2 + 5) + 4) + 1) := fun i => by
    simpa [Finset.card_univ, nwFieldFintype_card] using
      ComputedWithin.sum Finset.univ fun u _ => hterm i u
  have hall := ComputedWithin.prod Finset.univ fun i _ => hrow i
  refine hall.mono ?_
  rw [Finset.card_univ, Fintype.card_fin]
  have hm_le : nwFieldSize d ≤ 2 * (d + 1) ^ 2 := nwFieldSize_le_two_mul_sq_succ d
  have hr_le : nwFieldBitLen d ≤ 2 * (d + 1) ^ 2 :=
    (Nat.lt_two_pow_self (n := nwFieldBitLen d)).le.trans hm_le
  set D := d + 1
  have hD1 : 1 ≤ D := by omega
  have h1 : nwFieldBitLen d * (12 * D ^ 2 + 5) + 4 ≤ 38 * D ^ 4 := by
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD1
    have h12 : 12 * D ^ 2 + 5 ≤ 17 * D ^ 2 := by omega
    calc nwFieldBitLen d * (12 * D ^ 2 + 5) + 4
        ≤ (2 * D ^ 2) * (17 * D ^ 2) + 4 := Nat.add_le_add_right (Nat.mul_le_mul hr_le h12) 4
      _ = 34 * D ^ 4 + 4 := by ring
      _ ≤ 38 * D ^ 4 := by have := Nat.one_le_pow 4 D hD1; omega
  have h2 : nwFieldSize d * (nwFieldBitLen d * (12 * D ^ 2 + 5) + 4) + 2 ≤ 78 * D ^ 6 := by
    have hD6 : 1 ≤ D ^ 6 := Nat.one_le_pow 6 D hD1
    calc nwFieldSize d * (nwFieldBitLen d * (12 * D ^ 2 + 5) + 4) + 2
        ≤ (2 * D ^ 2) * (38 * D ^ 4) + 2 := Nat.add_le_add_right (Nat.mul_le_mul hm_le h1) 2
      _ = 76 * D ^ 6 + 2 := by ring
      _ ≤ 78 * D ^ 6 := by omega
  have hD7 : 1 ≤ D ^ 7 := Nat.one_le_pow 7 D hD1
  calc d * (nwFieldSize d * (nwFieldBitLen d * (12 * D ^ 2 + 5) + 4) + 1 + 1) + 1
      = d * (nwFieldSize d * (nwFieldBitLen d * (12 * D ^ 2 + 5) + 4) + 2) + 1 := by ring
    _ ≤ D * (78 * D ^ 6) + 1 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) h2) 1
    _ = 78 * D ^ 7 + 1 := by ring
    _ ≤ 2000 * D ^ 7 := by omega

private theorem totalDegree_nwWitness_le (d : ℕ) :
    (nwWitness K d).totalDegree ≤ 2000 * (d + 1) ^ 7 := by
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  have hbit : ∀ i s, (nwBitPoly K d i s).totalDegree ≤ d := fun i s => by
    unfold nwBitPoly
    refine (totalDegree_xorTreeFuel_le _ _ fun p hp => ?_).trans ?_
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact totalDegree_X_le _
    · rw [List.length_map, Finset.length_toList]
      have hcard : (activeBits d i s).card ≤ nwWitnessBits d := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (activeBits d i s)
      exact hcard.trans (nwDegBound_mul_le d)
  have heq_poly : ∀ i u, (nwEqPoly K d i u).totalDegree ≤ nwFieldBitLen d * d := fun i u => by
    unfold nwEqPoly
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => d) fun s _ => ?_).trans (by simp)
    split_ifs
    · exact hbit i s
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (hbit i s))
  unfold nwWitness
  refine (totalDegree_finsetProd _ _).trans ?_
  have hrow : ∀ i : Fin d,
      (∑ u : GaloisField 2 (nwFieldBitLen d), nwEqPoly K d i u * nwXVar K d i u).totalDegree ≤
        nwFieldBitLen d * d + 1 := fun i =>
    totalDegree_finsetSum_le fun u _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (heq_poly i u) (totalDegree_X_le _))
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hr_le : nwFieldBitLen d ≤ 2 * (d + 1) ^ 2 :=
    (Nat.lt_two_pow_self (n := nwFieldBitLen d)).le.trans (nwFieldSize_le_two_mul_sq_succ d)
  set D := d + 1
  have hD1 : 1 ≤ D := by omega
  have hD4 : D ^ 4 ≤ D ^ 7 := Nat.pow_le_pow_right hD1 (by norm_num)
  calc d * (nwFieldBitLen d * d + 1)
      ≤ D * ((2 * D ^ 2) * D + 1) :=
        Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul hr_le (by omega)) 1)
    _ = 2 * D ^ 4 + D := by ring
    _ ≤ 2 * D ^ 7 + D ^ 7 := by
        have : D ≤ D ^ 7 := le_trans (by simp) (Nat.pow_le_pow_right hD1 (show 1 ≤ 7 by norm_num))
        omega
    _ ≤ 2000 * D ^ 7 := by omega

end NWVNPProofs

/-- **Explicit Nisan--Wigderson family belongs to `VNP`**: over every commutative ring `K`,
`nwFamily K ∈ Cslib.Circuits.Arithmetic.VNP K`. -/
theorem nwFamily_mem_VNP (K : Type u) [CommRing K] : nwFamily K ∈ VNP K := by
  have hb : Cslib.PolynomiallyBounded fun d => 2000 * (d + 1) ^ 7 :=
    Cslib.PolynomiallyBounded.of_forall_le 2000 7 fun _ => le_rfl
  refine ⟨nwWitnessBits, nwWitness K,
    mem_VP_iff.2 ⟨⟨?_, hb.mono_of_le (totalDegree_nwWitness_le (K := K))⟩,
      _, hb, computedWithin_nwWitness (K := K)⟩,
    fun d => (booleanSum_nwWitness (K := K) d).symm⟩
  exact (isPFamily_nwFamily K).1.add
    (Cslib.PolynomiallyBounded.id.mono_of_le nwDegBound_mul_le)

end NWVNP

end Papers.arxiv_1507_00177
