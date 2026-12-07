module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Gabrys, Han Mao Kiah, Olgica
   Milenkovic, "Asymmetric Lee Distance Codes for DNA-Based Storage", arXiv:1506.00740 (v5),
   https://arxiv.org/abs/1506.00740. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1506_00740.Basic
public import Papers.arxiv_1506_00740.NonlinearParity
public import PaperLib.InformationTheory.Coding.AmalgamatedCovering
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear BCH-Variant and General-`λ` Asymmetric Lee Distance Codes

This module formalizes the remaining non-linear code constructions from Section 6
of Gabrys–Kiah–Milenkovic (`arXiv:1506.00740v5`):

1. **Quaternary symbol map (`phi4Sym`, `phi4`)**: embeds `𝔽_2 × 𝔽_2` into `{0, 1, 2, 3}` and
   bounds coordinatewise differences by `aldCoord 1`.
2. **BCH-variant code `C_N(n, u, z)` (`codeCN`, `lem_constr`, `eq_codesize20`)**: for an odd prime
   `q ≥ d + 1`, odd `d`, `n = q ^ l - 1` (`l ≥ 1`), and primitive `α ∈ (𝔽_{q^l})ˣ`, proves
   `IsALDCode 1 d (codeCN q l d α u z)` (Lemma 20, Eq. (12)) via Newton's identities
   (`Multiset.mul_esymm_eq_sum`) and unique factorization in `𝔽_{q^l}[X]`, and deduces the
   averaging lower bound `4 ^ n / (d * (n + 1) ^ ⌊d / 2⌋) ≤ A_1(n, d)` (Eq. (13)).
3. **Section 6 `𝔽_4` comparison and Proposition 9 sandwich (`ALD-Olgica.tex:1385–1387`)**:
   - Universal refutation of line 1385 (`hammingBallVolume_four_lt_odd_mul_pow`,
     `quaternary_eq_codesize20_comparison_disproof`, `eq_codesize20_lt_quaternary_sphere_packing`):
     proves `V_4(n, r) < (2 * r + 1) * (n + 1) ^ r` and the reversed inequality
     `4 ^ n / ((2 * r + 1) * (n + 1) ^ r) < 4 ^ n / V_4(n, r)` for all `r ≥ 1, n : ℕ`, noting
     that `4 ^ n / V_4(n, r)` is the sphere-packing upper bound.
   - Counterexample and sharp repairs for the line 1386 sandwich
     (`sandwich_1386_counterexample` at `λ = 2, n = 2, r = 1`; `sandwich_1386_repaired` at
     `λ = 1, n = q ^ l - 1`; and `sandwich_1386_repaired_lam` for integer `λ ≥ 1`).
4. **General-`λ` construction `C_λ(n, d)` (`aldDistReal`, `sumVec`, `codeCLam`,
   `lem_codeCLam_dist`)**: combines a ternary Manhattan-distance code `C_M` on coordinate sums
   `a_i + b_i ∈ {0, 1, 2}` with binary Hamming-distance codes `C_H` on `𝒮(a; b)` to achieve
   minimum ALD at least `d` for any real `λ > 0` (Eq. (14) and Lemma 21).

## Main declarations

* `Papers.arxiv_1506_00740.phi4Sym`, `Papers.arxiv_1506_00740.phi4`,
  `Papers.arxiv_1506_00740.natAbs_sub_phi4Sym_le_aldCoord`.
* `Papers.arxiv_1506_00740.codeCN`, `Papers.arxiv_1506_00740.lem_constr`,
  `Papers.arxiv_1506_00740.exists_codeCN_card_ge`, `Papers.arxiv_1506_00740.eq_codesize20`.
* `Papers.arxiv_1506_00740.hammingBallVolume_four_lt_odd_mul_pow`,
  `Papers.arxiv_1506_00740.quaternary_eq_codesize20_comparison_disproof`,
  `Papers.arxiv_1506_00740.eq_codesize20_lt_quaternary_sphere_packing`,
  `Papers.arxiv_1506_00740.sandwich_1386_counterexample`,
  `Papers.arxiv_1506_00740.sandwich_1386_repaired`,
  `Papers.arxiv_1506_00740.sandwich_1386_repaired_lam`.
* `Papers.arxiv_1506_00740.aldDistReal`, `Papers.arxiv_1506_00740.sumVec`,
  `Papers.arxiv_1506_00740.codeCLam`, `Papers.arxiv_1506_00740.manhattanDist_sumVec_eq`,
  `Papers.arxiv_1506_00740.lem_codeCLam_dist`,
  `Papers.arxiv_1506_00740.isALDCode_of_subset_codeCLam`.

## Source correspondence

* `ALD-Olgica.tex` lines 1339–1460 (Section 6):
  - Lines 1342–1346: `phi4Sym`, `phi4`, `phi4Sym_injective`, `phi4_injective`.
  - Eq. (12) (lines 1348–1356): `codeCN`.
  - Lemma 20 (lines 1361–1378): `lem_constr`.
  - Eq. (13) (lines 1380–1384): `exists_codeCN_card_ge`, `eq_codesize20`.
  - Line 1385: `hammingBallVolume_four_lt_odd_mul_pow`,
    `quaternary_eq_codesize20_comparison_disproof`, `eq_codesize20_lt_quaternary_sphere_packing`.
  - Lines 1386–1387: `sandwich_1386_counterexample`, `sandwich_1386_repaired`,
    `sandwich_1386_repaired_lam`.
  - Eq. (14) and Lemma 21 (lines 1434–1459): `aldDistReal`, `sumVec`, `codeCLam`,
    `manhattanDist_sumVec_eq`, `lem_codeCLam_dist`, `isALDCode_of_subset_codeCLam`.

## Formalization notes

* **`𝔽_4` `d ≥ 9` comparison (`ALD-Olgica.tex:1385`)**: the text asserts that
  `4^n / (d * (n + 1)^r) > 4^n / V_4(n, r)` for `d = 2r + 1 ≥ 9` and sufficiently large `n`,
  and describes `4^n / V_4(n, r)` as the largest quaternary `d`-Hamming code size. In fact,
  `V_4(n, r) < (2r + 1) * (n + 1)^r` holds for every `r ≥ 1, n : ℕ`, reversing the strict
  inequality for all `n` (`quaternary_eq_codesize20_comparison_disproof`), while
  `4^n / V_4(n, r)` is the sphere-packing upper bound.
* **Section 6 Proposition 9 sandwich (`ALD-Olgica.tex:1386–1387`)**: the displayed sandwich
  `4^n / (d * (n + 1)^r) ≤ A_λ(n, 2r + 1) ≤ 2^n * ∑_{ℓ=0}^n C(n, ℓ) / ∑_{j=0}^r C(ℓ, j)`
  omits `λ = 1` on the RHS (`λ = 2, n = 2, r = 1` gives `28/3 < 10 = |𝒞_p(2)| ≤ A_2(2, 3)`
  via `sandwich_1386_counterexample`) and the Eq. (13) condition `n = q^l - 1` (`q ≥ d + 1`
  odd prime, `l ≥ 1`) on the LHS. `sandwich_1386_repaired` (`λ = 1`) and
  `sandwich_1386_repaired_lam` (`λ ≥ 1`) state the sharp repaired forms.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators

section SymbolMap

/-- Quaternary symbol embedding `ϕ^(4) : 𝔽_2 × 𝔽_2 → {0, 1, 2, 3}` sending `(0; 0) ↦ 0`,
`(0; 1) ↦ 1`, `(1; 0) ↦ 2`, `(1; 1) ↦ 3`. -/
def phi4Sym (x : ZMod 2 × ZMod 2) : Fin 4 :=
  if x.1 = 0 then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 2 else 3)

theorem phi4Sym_def (x : ZMod 2 × ZMod 2) :
    phi4Sym x =
      if x.1 = 0 then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 2 else 3) := by rfl

@[simp] theorem phi4Sym_zero_zero : phi4Sym (0, 0) = 0 := by rfl
@[simp] theorem phi4Sym_zero_one : phi4Sym (0, 1) = 1 := by decide
@[simp] theorem phi4Sym_one_zero : phi4Sym (1, 0) = 2 := by decide
@[simp] theorem phi4Sym_one_one : phi4Sym (1, 1) = 3 := by decide

theorem phi4Sym_injective : Function.Injective phi4Sym := by
  have h : ∀ x y : ZMod 2 × ZMod 2, phi4Sym x = phi4Sym y → x = y := by decide
  exact fun x y ↦ h x y

theorem phi4Sym_bijective : Function.Bijective phi4Sym := by
  have hsurj : ∀ y : Fin 4, ∃ x : ZMod 2 × ZMod 2, phi4Sym x = y := by decide
  exact ⟨phi4Sym_injective, hsurj⟩

/-- Coordinatewise quaternary embedding `ϕ^(4) : 𝔽_2^n × 𝔽_2^n → {0, 1, 2, 3}^n`. -/
def phi4 {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → Fin 4 :=
  fun i ↦ phi4Sym (x.1 i, x.2 i)

theorem phi4_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    phi4 x = fun i ↦ phi4Sym (x.1 i, x.2 i) := by rfl

@[simp]
theorem phi4_apply {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    phi4 x i = phi4Sym (x.1 i, x.2 i) := by rfl

theorem phi4_injective {n : ℕ} : Function.Injective (phi4 (n := n)) := by
  intro x y h
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact congrArg Prod.fst (phi4Sym_injective (congrFun h i))
  · exact congrArg Prod.snd (phi4Sym_injective (congrFun h i))

/-- Coordinatewise `ℓ_1` difference under `phi4Sym` is bounded by `aldCoord 1`. -/
theorem natAbs_sub_phi4Sym_le_aldCoord (x y : ZMod 2 × ZMod 2) :
    ((phi4Sym x : ℤ) - (phi4Sym y : ℤ)).natAbs ≤ aldCoord 1 x y := by
  rw [aldCoord_eq_ite]
  revert x y
  decide

end SymbolMap

section BCHVariant

/-- Nonlinear BCH-variant code `C_N(q^l - 1, u, z)` over `𝔽_2^{q^l - 1} × 𝔽_2^{q^l - 1}`
(Eq. (12)). -/
noncomputable def codeCN (q l d : ℕ) [Fact (Nat.Prime q)] (α : (GaloisField q l)ˣ)
    (u : ZMod d) (z : Fin (d / 2) → GaloisField q l) :
    Finset ((Fin (q ^ l - 1) → ZMod 2) × (Fin (q ^ l - 1) → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun p ↦
    (∑ i : Fin (q ^ l - 1), ((phi4Sym (p.1 i, p.2 i) : ℕ) : ZMod d)) = u ∧
      ∀ k : Fin (d / 2),
        (∑ i : Fin (q ^ l - 1),
          ((phi4Sym (p.1 i, p.2 i) : ℕ) : GaloisField q l) *
            (α : GaloisField q l) ^ ((i.1 + 1) * (k.1 + 1))) = z k

theorem codeCN_def (q l d : ℕ) [Fact (Nat.Prime q)] (α : (GaloisField q l)ˣ)
    (u : ZMod d) (z : Fin (d / 2) → GaloisField q l) :
    codeCN q l d α u z = by
      classical
      exact Finset.univ.filter fun p ↦
        (∑ i : Fin (q ^ l - 1), ((phi4Sym (p.1 i, p.2 i) : ℕ) : ZMod d)) = u ∧
          ∀ k : Fin (d / 2),
            (∑ i : Fin (q ^ l - 1),
              ((phi4Sym (p.1 i, p.2 i) : ℕ) : GaloisField q l) *
                (α : GaloisField q l) ^ ((i.1 + 1) * (k.1 + 1))) = z k := by
  rfl

@[simp]
theorem mem_codeCN {q l d : ℕ} [Fact (Nat.Prime q)] {α : (GaloisField q l)ˣ}
    {u : ZMod d} {z : Fin (d / 2) → GaloisField q l}
    {p : (Fin (q ^ l - 1) → ZMod 2) × (Fin (q ^ l - 1) → ZMod 2)} :
    p ∈ codeCN q l d α u z ↔
      (∑ i : Fin (q ^ l - 1), ((phi4Sym (p.1 i, p.2 i) : ℕ) : ZMod d)) = u ∧
        ∀ k : Fin (d / 2),
          (∑ i : Fin (q ^ l - 1),
            ((phi4Sym (p.1 i, p.2 i) : ℕ) : GaloisField q l) *
              (α : GaloisField q l) ^ ((i.1 + 1) * (k.1 + 1))) = z k := by
  rw [codeCN_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma toNat_add_neg_toNat (m : ℤ) : m.toNat + (-m).toNat = m.natAbs := by omega

private lemma toNat_sub_neg_toNat (m : ℤ) : (m.toNat : ℤ) - ((-m).toNat : ℤ) = m := by omega

private lemma toNat_eq_neg_toNat_iff (m : ℤ) : m.toNat = (-m).toNat → m = 0 := by omega

private lemma pow_inj_of_orderOf {G : Type*} [Group G] (α : G) {n : ℕ}
    (hn : n = orderOf α) :
    Function.Injective (fun i : Fin n ↦ α ^ (i.1 + 1)) := by
  intro i j hij
  dsimp only at hij
  have hij' : α ^ i.1 = α ^ j.1 := by
    rw [pow_succ, pow_succ] at hij
    exact mul_right_cancel hij
  have hi : i.1 < orderOf α := hn ▸ i.2
  have hj : j.1 < orderOf α := hn ▸ j.2
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj hij')

private lemma multiset_esymm_eq_of_sum_pow_eq {F : Type*} [Field F] {q : ℕ} [CharP F q]
    {P N : Multiset F} (hcard : P.card = N.card) (hPq : P.card < q)
    (hpow : ∀ k ∈ Finset.Icc 1 P.card, (P.map (· ^ k)).sum = (N.map (· ^ k)).sum) :
    ∀ k ≤ P.card, P.esymm k = N.esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [Multiset.esymm_zero]
    · have hk_q : (k : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F q k]
        exact Nat.not_dvd_of_pos_of_lt hk_pos (lt_of_le_of_lt hk hPq)
      have hP := Multiset.mul_esymm_eq_sum P k
      have hN := Multiset.mul_esymm_eq_sum N k
      have hsum :
          (∑ a ∈ Finset.antidiagonal k with a.1 < k,
              (-1 : F) ^ a.1 * P.esymm a.1 * (P.map (· ^ a.2)).sum) =
            ∑ a ∈ Finset.antidiagonal k with a.1 < k,
              (-1 : F) ^ a.1 * N.esymm a.1 * (N.map (· ^ a.2)).sum := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha1 : a.1 ≤ P.card := le_trans (le_of_lt ha.2) hk
        have ha2_pos : 1 ≤ a.2 := by omega
        have ha2_le : a.2 ≤ P.card := by omega
        rw [ih a.1 ha.2 ha1, hpow a.2 (Finset.mem_Icc.mpr ⟨ha2_pos, ha2_le⟩)]
      have hmul : (k : F) * P.esymm k = (k : F) * N.esymm k := by
        rw [hP, hN, hsum]
      exact mul_left_cancel₀ hk_q hmul

private lemma multiset_eq_of_esymm_eq {F : Type*} [Field F] {P N : Multiset F}
    (hcard : P.card = N.card) (hesymm : ∀ k ≤ P.card, P.esymm k = N.esymm k) :
    P = N := by
  have hpoly :
      (P.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
        (N.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    ext k
    by_cases hk : k ≤ P.card
    · have hkN : k ≤ N.card := hcard ▸ hk
      rw [Multiset.prod_X_sub_C_coeff P hk, Multiset.prod_X_sub_C_coeff N hkN, ← hcard,
        hesymm (P.card - k) (Nat.sub_le _ _)]
    · have hlt : P.card < k := Nat.lt_of_not_le hk
      have hdegP : (P.map fun t ↦ Polynomial.X - Polynomial.C t).prod.natDegree < k := by
        have h1 := Polynomial.natDegree_multiset_prod_le
          (P.map fun t ↦ Polynomial.X - Polynomial.C t)
        have h2 :
            ((P.map fun t ↦ Polynomial.X - Polynomial.C t).map Polynomial.natDegree).sum =
              P.card := by
          simp [Multiset.map_map]
        omega
      have hdegN : (N.map fun t ↦ Polynomial.X - Polynomial.C t).prod.natDegree < k := by
        have h1 := Polynomial.natDegree_multiset_prod_le
          (N.map fun t ↦ Polynomial.X - Polynomial.C t)
        have h2 :
            ((N.map fun t ↦ Polynomial.X - Polynomial.C t).map Polynomial.natDegree).sum =
              N.card := by
          simp [Multiset.map_map]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdegP,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdegN]
  have hroots := congrArg Polynomial.roots hpoly
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hroots

/-- **BCH-variant lower bound (Lemma 20)**: For an odd prime `q ≥ d + 1`, odd `d`, and
primitive `α ∈ (𝔽_{q^l})ˣ` (which forces `1 ≤ l` since `0 < orderOf α = q ^ l - 1`), the nonlinear
BCH-variant code `codeCN q l d α u z` has minimum ALD at least `d` (with `λ = 1`). -/
theorem lem_constr {q l d : ℕ} [Fact (Nat.Prime q)] (hq : 2 < q) (hdq : d + 1 ≤ q)
    (hd : Odd d) (α : (GaloisField q l)ˣ) (hα : orderOf α = q ^ l - 1)
    (u : ZMod d) (z : Fin (d / 2) → GaloisField q l) :
    IsALDCode 1 d (codeCN q l d α u z) := by
  classical
  rw [isALDCode_iff]
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  let n := q ^ l - 1
  let v : Fin n → ℤ := fun i ↦
    ((phi4Sym (x.1 i, x.2 i) : ℕ) : ℤ) - ((phi4Sym (y.1 i, y.2 i) : ℕ) : ℤ)
  have hv_sum_abs : ∑ i : Fin n, (v i).natAbs ≤ d - 1 := by
    have h1 : ∑ i : Fin n, (v i).natAbs ≤ aldDist 1 x y := by
      rw [aldDist_def]
      exact Finset.sum_le_sum fun i _ ↦
        natAbs_sub_phi4Sym_le_aldCoord (x.1 i, x.2 i) (y.1 i, y.2 i)
    omega
  let β : Fin n → GaloisField q l := fun i ↦ (α : GaloisField q l) ^ (i.1 + 1)
  let P : Multiset (GaloisField q l) :=
    Finset.univ.val.bind fun i ↦ Multiset.replicate (v i).toNat (β i)
  let N : Multiset (GaloisField q l) :=
    Finset.univ.val.bind fun i ↦ Multiset.replicate (-v i).toNat (β i)
  have hP_card : P.card = ∑ i : Fin n, (v i).toNat := by
    simp [P, Multiset.card_bind, Finset.sum_eq_multiset_sum]
  have hN_card : N.card = ∑ i : Fin n, (-v i).toNat := by
    simp [N, Multiset.card_bind, Finset.sum_eq_multiset_sum]
  have hPN_sum : P.card + N.card ≤ d - 1 := by
    rw [hP_card, hN_card, ← Finset.sum_add_distrib]
    calc ∑ i : Fin n, ((v i).toNat + (-v i).toNat)
        = ∑ i : Fin n, (v i).natAbs := by
          refine Finset.sum_congr rfl fun i _ ↦ toNat_add_neg_toNat (v i)
      _ ≤ d - 1 := hv_sum_abs
  have hPN_diff : (P.card : ℤ) - (N.card : ℤ) = ∑ i : Fin n, v i := by
    rw [hP_card, hN_card]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ toNat_sub_neg_toNat (v i)
  have hx_mem := mem_codeCN.mp hx
  have hy_mem := mem_codeCN.mp hy
  have hdvd : (d : ℤ) ∣ (P.card : ℤ) - (N.card : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hPN_diff, Int.cast_sum]
    have hdiff :
        (∑ i : Fin n, (v i : ZMod d)) =
          (∑ i : Fin n, ((phi4Sym (x.1 i, x.2 i) : ℕ) : ZMod d)) -
            ∑ i : Fin n, ((phi4Sym (y.1 i, y.2 i) : ℕ) : ZMod d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v]
    rw [hdiff, hx_mem.1, hy_mem.1, sub_self]
  have hd_pos : 0 < d := hd.pos
  have hPN_eq : P.card = N.card := by
    have habs : ((P.card : ℤ) - (N.card : ℤ)).natAbs < d := by omega
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by
      by_contra hm_ne
      have h1 : d ≤ ((d : ℤ) * m).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right d (Int.natAbs_pos.mpr hm_ne)
      omega
    have h0 : (P.card : ℤ) - (N.card : ℤ) = 0 := by rw [hm, hm0, mul_zero]
    omega
  have hP_le_half : P.card ≤ d / 2 := by
    have hd_odd : d = 2 * (d / 2) + 1 := by
      have := Nat.div_add_mod d 2
      have hmod := Nat.odd_iff.mp hd
      omega
    omega
  have hP_lt_q : P.card < q := by omega
  have hsum_pow :
      ∀ k ∈ Finset.Icc 1 P.card,
        (P.map (· ^ k)).sum = (N.map (· ^ k)).sum := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_half : k ≤ d / 2 := le_trans hk.2 hP_le_half
    let k' : Fin (d / 2) := ⟨k - 1, by omega⟩
    have hk' : k'.1 + 1 = k := Nat.sub_add_cancel hk.1
    have hP_eval :
        (P.map (· ^ k)).sum =
          ∑ i : Fin n, ((v i).toNat : GaloisField q l) * (β i) ^ k := by
      simp [P, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    have hN_eval :
        (N.map (· ^ k)).sum =
          ∑ i : Fin n, ((-v i).toNat : GaloisField q l) * (β i) ^ k := by
      simp [N, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    rw [← sub_eq_zero, hP_eval, hN_eval, ← Finset.sum_sub_distrib]
    have hterm :
        ∀ i : Fin n,
          ((v i).toNat : GaloisField q l) * (β i) ^ k -
              ((-v i).toNat : GaloisField q l) * (β i) ^ k =
            (v i : GaloisField q l) * (β i) ^ k := by
      intro i
      rw [← sub_mul]
      congr 1
      have hcast := congrArg (Int.cast (R := GaloisField q l)) (toNat_sub_neg_toNat (v i))
      push_cast at hcast
      exact hcast
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hpow_eq :
        ∀ i : Fin n, (β i) ^ k = (α : GaloisField q l) ^ ((i.1 + 1) * (k'.1 + 1)) := by
      intro i
      simp only [β, ← hk', ← pow_mul]
    simp_rw [hpow_eq, v, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [hx_mem.2 k', hy_mem.2 k', sub_self]
  have hesymm := multiset_esymm_eq_of_sum_pow_eq hPN_eq hP_lt_q hsum_pow
  have hmult_eq : P = N := multiset_eq_of_esymm_eq hPN_eq hesymm
  have hβ_inj : Function.Injective β := by
    have hinj := pow_inj_of_orderOf α hα.symm
    intro i j hij
    apply hinj
    ext1
    simpa [β] using hij
  have hv_zero : ∀ i : Fin n, v i = 0 := by
    intro i
    have hcnt := congrArg (Multiset.count (β i)) hmult_eq
    have hcntP : P.count (β i) = (v i).toNat := by
      simp only [P, Multiset.count_bind, Multiset.count_replicate, hβ_inj.eq_iff]
      rw [← Finset.sum_eq_multiset_sum]
      simp
    have hcntN : N.count (β i) = (-v i).toNat := by
      simp only [N, Multiset.count_bind, Multiset.count_replicate, hβ_inj.eq_iff]
      rw [← Finset.sum_eq_multiset_sum]
      simp
    rw [hcntP, hcntN] at hcnt
    exact toNat_eq_neg_toNat_iff (v i) hcnt
  apply hxy
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hvi : ((phi4Sym (x.1 i, x.2 i) : ℕ) : ℤ) -
        ((phi4Sym (y.1 i, y.2 i) : ℕ) : ℤ) = 0 := hv_zero i
    have hphi : phi4Sym (x.1 i, x.2 i) = phi4Sym (y.1 i, y.2 i) := by
      apply Fin.ext
      omega
    exact congrArg Prod.fst (phi4Sym_injective hphi)
  · have hvi : ((phi4Sym (x.1 i, x.2 i) : ℕ) : ℤ) -
        ((phi4Sym (y.1 i, y.2 i) : ℕ) : ℤ) = 0 := hv_zero i
    have hphi : phi4Sym (x.1 i, x.2 i) = phi4Sym (y.1 i, y.2 i) := by
      apply Fin.ext
      omega
    exact congrArg Prod.snd (phi4Sym_injective hphi)

/-- Every finite field `GaloisField q l` (`l ≥ 1`) possesses a primitive unit of order
`q ^ l - 1`. -/
theorem exists_primitive_galoisField (q l : ℕ) [Fact (Nat.Prime q)] (hl : 1 ≤ l) :
    ∃ α : (GaloisField q l)ˣ, orderOf α = q ^ l - 1 := by
  classical
  have : Fintype (GaloisField q l) := Fintype.ofFinite (GaloisField q l)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField q l)ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, Fintype.card_units,
    ← Nat.card_eq_fintype_card, GaloisField.card q l (by omega)]

/-- Fiberwise averaging bound (Eq. (13)) for a fixed primitive element `α`: some coset
`codeCN q l d α u z` has cardinality at least `4 ^ (q ^ l - 1) / (d * (q ^ l) ^ (d / 2))`. -/
theorem exists_codeCN_card_ge {q l d : ℕ} [Fact (Nat.Prime q)] (hd : 0 < d) (hl : 1 ≤ l)
    (α : (GaloisField q l)ˣ) :
    ∃ u : ZMod d, ∃ z : Fin (d / 2) → GaloisField q l,
      (4 ^ (q ^ l - 1) : ℝ) / ((d : ℝ) * (q ^ l : ℝ) ^ (d / 2)) ≤
        ((codeCN q l d α u z).card : ℝ) := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have : Fintype (GaloisField q l) := Fintype.ofFinite (GaloisField q l)
  let n := q ^ l - 1
  let Ω := (Fin n → ZMod 2) × (Fin n → ZMod 2)
  let T := ZMod d × (Fin (d / 2) → GaloisField q l)
  let syn : Ω → T := fun p ↦
    (∑ i : Fin n, ((phi4Sym (p.1 i, p.2 i) : ℕ) : ZMod d),
      fun k ↦ ∑ i : Fin n,
        ((phi4Sym (p.1 i, p.2 i) : ℕ) : GaloisField q l) *
          (α : GaloisField q l) ^ ((i.1 + 1) * (k.1 + 1)))
  have hfiber : ∀ t : T, codeCN q l d α t.1 t.2 = Finset.univ.filter fun p ↦ syn p = t := by
    rintro ⟨u, z⟩
    ext p
    rw [mem_codeCN, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, syn]
    constructor
    · rintro ⟨hu, hz⟩
      exact Prod.ext hu (funext hz)
    · intro h
      exact ⟨congrArg Prod.fst h, fun k ↦ congrFun (congrArg Prod.snd h) k⟩
  have hsum : ∑ t : T, (codeCN q l d α t.1 t.2).card = Fintype.card Ω := by
    simp_rw [hfiber]
    rw [← Finset.card_eq_sum_card_fiberwise (f := syn) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]
  have hΩ : Fintype.card Ω = 4 ^ n := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← mul_pow]
    rfl
  have hT : Fintype.card T = d * (q ^ l) ^ (d / 2) := by
    have hGF : Fintype.card (GaloisField q l) = q ^ l := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card q l (by omega)]
    simp [T, Fintype.card_prod, ZMod.card, hGF]
  have hex : ∃ t : T, 4 ^ n ≤ (codeCN q l d α t.1 t.2).card * Fintype.card T := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := T)) fun t _ ↦ h t
    rw [← Finset.sum_mul, hsum, hΩ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨⟨u, z⟩, hcard⟩ := hex
  refine ⟨u, z, ?_⟩
  rw [hT] at hcard
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hden_pos : (0 : ℝ) < (d : ℝ) * (q ^ l : ℝ) ^ (d / 2) := by positivity
  rw [div_le_iff₀ hden_pos]
  exact_mod_cast hcard

/-- **Lower Bound (Eq. (13))**: for an odd prime `q ≥ d + 1`, odd `d`, and `l ≥ 1`,
`4 ^ (q ^ l - 1) / (d * (q ^ l) ^ (d / 2)) ≤ A_1(q ^ l - 1, d)`. -/
theorem eq_codesize20 {q l d : ℕ} [Fact (Nat.Prime q)] (hq : 2 < q) (hdq : d + 1 ≤ q)
    (hd : Odd d) (hl : 1 ≤ l) :
    (4 ^ (q ^ l - 1) : ℝ) / ((d : ℝ) * (q ^ l : ℝ) ^ (d / 2)) ≤
      (aldMaxSize 1 (q ^ l - 1) d : ℝ) := by
  obtain ⟨α, hα⟩ := exists_primitive_galoisField q l hl
  obtain ⟨u, z, hge⟩ := exists_codeCN_card_ge hd.pos hl α
  have hcode : IsALDCode 1 d (codeCN q l d α u z) := lem_constr hq hdq hd α hα u z
  have hle : ((codeCN q l d α u z).card : ℝ) ≤ (aldMaxSize 1 (q ^ l - 1) d : ℝ) := by
    exact_mod_cast card_le_aldMaxSize hcode
  exact hge.trans hle

private lemma two_mul_three_pow_le_nine_mul_factorial (j : ℕ) :
    2 * 3 ^ j ≤ 9 * j.factorial := by
  induction j with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> decide
    · rw [pow_succ, Nat.factorial_succ]
      calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
        _ ≤ 3 * (9 * k.factorial) := Nat.mul_le_mul_left 3 ih
        _ ≤ (k + 1) * (9 * k.factorial) := Nat.mul_le_mul_right _ (by omega)
        _ = 9 * ((k + 1) * k.factorial) := by ring

/-- For every `r ≥ 1` and `n : ℕ`, the radius-`r` quaternary Hamming ball volume satisfies
`V_4(n, r) < (2 * r + 1) * (n + 1) ^ r`. -/
theorem hammingBallVolume_four_lt_odd_mul_pow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    TauCeti.hammingBallVolume 4 n r < (2 * r + 1) * (n + 1) ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [TauCeti.hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    omega
  · rw [TauCeti.hammingBallVolume_def]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        2 * (n.choose j * (4 - 1) ^ j) ≤ 9 * (r.choose j * n ^ j) := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow3 : (4 - 1 : ℕ) ^ j = 3 ^ j := by norm_num
      have hchoose_pos : 1 ≤ r.choose j := Nat.choose_pos hjr
      have hdesc : j.factorial * n.choose j ≤ n ^ j := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose n j]
        exact Nat.descFactorial_le_pow n j
      calc 2 * (n.choose j * (4 - 1) ^ j)
          = n.choose j * (2 * 3 ^ j) := by rw [hpow3]; ring
        _ ≤ n.choose j * (9 * j.factorial) :=
            Nat.mul_le_mul_left _ (two_mul_three_pow_le_nine_mul_factorial j)
        _ = 9 * (j.factorial * n.choose j) := by ring
        _ ≤ 9 * n ^ j := Nat.mul_le_mul_left 9 hdesc
        _ ≤ 9 * (r.choose j * n ^ j) :=
            Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_left _ hchoose_pos)
    have hsum : 2 * ∑ j ∈ Finset.range (r + 1), n.choose j * (4 - 1) ^ j ≤
        9 * (n + 1) ^ r := by
      calc 2 * ∑ j ∈ Finset.range (r + 1), n.choose j * (4 - 1) ^ j
          = ∑ j ∈ Finset.range (r + 1), 2 * (n.choose j * (4 - 1) ^ j) := Finset.mul_sum ..
        _ ≤ ∑ j ∈ Finset.range (r + 1), 9 * (r.choose j * n ^ j) := Finset.sum_le_sum hterm
        _ = 9 * ∑ j ∈ Finset.range (r + 1), r.choose j * n ^ j := (Finset.mul_sum ..).symm
        _ = 9 * (n + 1) ^ r := by
            congr 1
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have hpos : 0 < (n + 1) ^ r := Nat.pow_pos (Nat.succ_pos n)
    have hlt : 9 * (n + 1) ^ r < 2 * ((2 * r + 1) * (n + 1) ^ r) := by
      have h9 : 9 < 2 * (2 * r + 1) := by omega
      calc 9 * (n + 1) ^ r
          < (2 * (2 * r + 1)) * (n + 1) ^ r := Nat.mul_lt_mul_of_pos_right h9 hpos
        _ = 2 * ((2 * r + 1) * (n + 1) ^ r) := by ring
    exact Nat.lt_of_mul_lt_mul_left (hsum.trans_lt hlt)

/-- Universal refutation of the Section 6 quaternary Hamming comparison (`ALD-Olgica.tex:1385`):
for every `r ≥ 1` (in particular every odd `d = 2 * r + 1 ≥ 9`, i.e., `r ≥ 4`) and every
`n : ℕ`, `V_4(n, r) < (2 * r + 1) * (n + 1) ^ r`, so the Eq. (13) lower bound is strictly
smaller than the sphere-packing quotient `4 ^ n / V_4(n, r)` (the opposite of line 1385).
Moreover, `4 ^ n / V_4(n, r)` is the sphere-packing upper bound on any quaternary
`(2 * r + 1)`-Hamming code of length `n`. -/
theorem quaternary_eq_codesize20_comparison_disproof {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (TauCeti.hammingBallVolume 4 n r : ℝ) < (2 * r + 1 : ℝ) * (n + 1 : ℝ) ^ r ∧
    (4 ^ n : ℝ) / ((2 * r + 1 : ℝ) * (n + 1 : ℝ) ^ r) <
      (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n r : ℝ) ∧
    ∀ C : Set (Fin n → Fin 4), C.Subsingleton ∨ 2 * r + 1 ≤ C.hammingMinDist →
      (Nat.card C : ℝ) ≤ (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n r : ℝ) := by
  have hlt_nat : TauCeti.hammingBallVolume 4 n r < (2 * r + 1) * (n + 1) ^ r :=
    hammingBallVolume_four_lt_odd_mul_pow hr n
  have hlt_real : (TauCeti.hammingBallVolume 4 n r : ℝ) < (2 * r + 1 : ℝ) * (n + 1 : ℝ) ^ r := by
    exact_mod_cast hlt_nat
  have hpos_vol : (0 : ℝ) < (TauCeti.hammingBallVolume 4 n r : ℝ) := by
    exact_mod_cast TauCeti.hammingBallVolume_pos 4 n r
  refine ⟨hlt_real, div_lt_div_of_pos_left (by positivity) hpos_vol hlt_real, fun C hC ↦ ?_⟩
  have hsp := TauCeti.sphere_packing_bound (t := r) hC
  rw [Fintype.card_fin, Fintype.card_fin] at hsp
  rw [le_div_iff₀ hpos_vol]
  exact_mod_cast hsp

/-- On the exact parameter family `n = q ^ l - 1` of Eq. (13) (`q ≥ 2 * r + 2` odd prime,
`r ≥ 1`, `l ≥ 1`), the `eq_codesize20` lower bound on `A_1(n, 2 * r + 1)` is strictly smaller
than `4 ^ n / V_4(n, r)` for every `n` (`ALD-Olgica.tex:1385`). -/
theorem eq_codesize20_lt_quaternary_sphere_packing {q l r : ℕ} [Fact (Nat.Prime q)]
    (hq : 2 < q) (hdq : (2 * r + 1) + 1 ≤ q) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    let d : ℕ := 2 * r + 1
    let n : ℕ := q ^ l - 1
    (4 ^ n : ℝ) / ((d : ℝ) * (q ^ l : ℝ) ^ (d / 2)) ≤ (aldMaxSize 1 n d : ℝ) ∧
    (4 ^ n : ℝ) / ((d : ℝ) * (q ^ l : ℝ) ^ (d / 2)) <
      (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n r : ℝ) := by
  intro d n
  refine ⟨eq_codesize20 hq hdq ⟨r, rfl⟩ hl, ?_⟩
  have hq1 : 1 ≤ q ^ l := Nat.one_le_pow l q (by omega)
  have hcast : ((n : ℝ) + 1) = (q ^ l : ℝ) := by
    have hn1 : n + 1 = q ^ l := Nat.sub_add_cancel hq1
    exact_mod_cast hn1
  have hhalf : d / 2 = r := by omega
  have h := (quaternary_eq_codesize20_comparison_disproof hr n).2.1
  have hden : ((d : ℝ) * (q ^ l : ℝ) ^ (d / 2)) = (2 * r + 1 : ℝ) * (n + 1 : ℝ) ^ r := by
    rw [hhalf, hcast]
    simp [d]
  rw [hden]
  exact h

/-- Counterexample to the literal Section 6 sandwich (`ALD-Olgica.tex:1386–1387`): at
`λ = 2, n = 2, r = 1` (`d = 3`), `codeCp 2` has `IsALDCode 2 3 (codeCp 2)` and cardinality `10`,
strictly exceeding the unscaled Proposition 9 upper bound `28 / 3`. -/
theorem sandwich_1386_counterexample :
    (codeCp 2).card = 10 ∧
    IsALDCode 2 3 (codeCp 2) ∧
    (2 ^ 2 : ℝ) * ∑ ℓ ∈ Finset.range (2 + 1),
      ((2 : ℕ).choose ℓ : ℝ) / (∑ j ∈ Finset.range (1 + 1), (ℓ.choose j : ℝ)) = 28 / 3 ∧
    (2 ^ 2 : ℝ) * ∑ ℓ ∈ Finset.range (2 + 1),
      ((2 : ℕ).choose ℓ : ℝ) / (∑ j ∈ Finset.range (1 + 1), (ℓ.choose j : ℝ)) <
      ((codeCp 2).card : ℝ) ∧
    ((codeCp 2).card : ℝ) ≤ (aldMaxSize 2 2 3 : ℝ) := by
  have hcard : (codeCp 2).card = 10 := by
    rw [card_codeCp (by decide : 1 ≤ 2)]
    decide
  have hald : IsALDCode 2 3 (codeCp 2) := by
    rw [isALDCode_iff]
    intro x hx y hy hxy
    have h1 : 2 ≤ aldDist 1 x y := (isALDCode_iff.mp (isALDCode_codeCp 2)) x hx y hy hxy
    rw [aldDist_eq_class_counts] at h1 ⊢
    omega
  have hsum :
      (2 ^ 2 : ℝ) * ∑ ℓ ∈ Finset.range (2 + 1),
        ((2 : ℕ).choose ℓ : ℝ) / (∑ j ∈ Finset.range (1 + 1), (ℓ.choose j : ℝ)) = 28 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self]
    norm_num
  have hmax : ((codeCp 2).card : ℝ) ≤ (aldMaxSize 2 2 3 : ℝ) := by
    exact_mod_cast card_le_aldMaxSize hald
  refine ⟨hcard, hald, hsum, ?_, hmax⟩
  rw [hcard, hsum]
  norm_num

/-- Repaired Section 6 sandwich (`ALD-Olgica.tex:1386–1387`) at `λ = 1`: under the hypotheses of
Eq. (13) (`d = 2 * r + 1`, odd prime `q ≥ d + 1`, `1 ≤ l`, `n = q ^ l - 1`), combining
`eq_codesize20` and `prop_simple` yields
`4 ^ n / (d * (n + 1) ^ r) ≤ A_1(n, 2 * r + 1) ≤ 2 ^ n * ∑_{ℓ=0}^n C(n, ℓ) / ∑_{j=0}^r C(ℓ, j)`.
-/
theorem sandwich_1386_repaired {q l r : ℕ} [Fact (Nat.Prime q)] (hq : 2 < q)
    (hdq : (2 * r + 1) + 1 ≤ q) (hl : 1 ≤ l) :
    let d : ℕ := 2 * r + 1
    let n : ℕ := q ^ l - 1
    (4 ^ n : ℝ) / ((d : ℝ) * ((n : ℝ) + 1) ^ r) ≤ (aldMaxSize 1 n d : ℝ) ∧
    (aldMaxSize 1 n d : ℝ) ≤
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range (r + 1), (ℓ.choose j : ℝ)) := by
  intro d n
  have hq1 : 1 ≤ q ^ l := Nat.one_le_pow l q (by omega)
  have hcast : ((n : ℝ) + 1) = (q ^ l : ℝ) := by
    have hn1 : n + 1 = q ^ l := Nat.sub_add_cancel hq1
    exact_mod_cast hn1
  have hhalf : d / 2 = r := by omega
  refine ⟨?_, ?_⟩
  · simpa only [d, n, hhalf, hcast] using (eq_codesize20 hq hdq ⟨r, rfl⟩ hl)
  · simpa only [Nat.div_one] using (prop_simple n r 1)

/-- General-`λ` repaired Section 6 sandwich (`ALD-Olgica.tex:1386–1387`): for any integer `λ ≥ 1`
and `n = q ^ l - 1` (`q ≥ 2 * r + 2` odd prime, `1 ≤ l`), monotonicity in `λ` lifts
`eq_codesize20` to `A_λ(n, 2 * r + 1)` while `prop_simple` gives the upper bound with summation
cutoff `r / λ`. -/
theorem sandwich_1386_repaired_lam {q l r lam : ℕ} [Fact (Nat.Prime q)] (hq : 2 < q)
    (hdq : (2 * r + 1) + 1 ≤ q) (hl : 1 ≤ l) (hlam : 1 ≤ lam) :
    let d : ℕ := 2 * r + 1
    let n : ℕ := q ^ l - 1
    (4 ^ n : ℝ) / ((d : ℝ) * ((n : ℝ) + 1) ^ r) ≤ (aldMaxSize lam n d : ℝ) ∧
    (aldMaxSize lam n d : ℝ) ≤
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range (r / lam + 1), (ℓ.choose j : ℝ)) := by
  intro d n
  refine ⟨?_, prop_simple n r lam⟩
  have hlow := (sandwich_1386_repaired hq hdq hl).1
  have hmono : aldMaxSize 1 n d ≤ aldMaxSize lam n d := by
    obtain ⟨C, hC, hcard⟩ := exists_isALDCode_card_eq_aldMaxSize 1 n d
    rw [← hcard]
    refine card_le_aldMaxSize ?_
    rw [isALDCode_iff] at hC ⊢
    intro x hx y hy hxy
    have h1 := hC x hx y hy hxy
    have hdist : aldDist 1 x y ≤ aldDist lam x y := by
      rw [aldDist_eq_class_counts, aldDist_eq_class_counts]
      nlinarith
    exact h1.trans hdist
  exact hlow.trans (by exact_mod_cast hmono)

end BCHVariant

section GeneralLambdaConstruction

/-- Real-valued asymmetric Lee distance `d_λ` for arbitrary `λ : ℝ`
(Section 6, Eq. (14)). -/
noncomputable def aldDistReal {n : ℕ} (lam : ℝ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ :=
  lam * (class1Count x y : ℝ) + (1 + lam) * (class2Count x y : ℝ) +
    2 * (1 + lam) * (class3Count x y : ℝ)

theorem aldDistReal_def {n : ℕ} (lam : ℝ) (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDistReal lam x y =
      lam * (class1Count x y : ℝ) + (1 + lam) * (class2Count x y : ℝ) +
        2 * (1 + lam) * (class3Count x y : ℝ) := by rfl

theorem aldDistReal_natCast {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDistReal (lam : ℝ) x y = (aldDist lam x y : ℝ) := by
  rw [aldDistReal_def, aldDist_eq_class_counts]
  push_cast
  ring

@[simp]
theorem aldDistReal_self {n : ℕ} (lam : ℝ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDistReal lam x x = 0 := by
  simp [aldDistReal_def, class1Count_def, class2Count_def, class3Count_def]

/-- Coordinatewise integer sum vector `(a_1 + b_1, …, a_n + b_n) ∈ {0, 1, 2}^n` (Eq. (14)). -/
def sumVec {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → ℕ :=
  fun i ↦ (x.1 i).val + (x.2 i).val

theorem sumVec_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    sumVec x = fun i ↦ (x.1 i).val + (x.2 i).val := by rfl

@[simp]
theorem sumVec_apply {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    sumVec x i = (x.1 i).val + (x.2 i).val := by rfl

theorem sumVec_le_two {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    sumVec x i ≤ 2 := by
  have h := fun a b : ZMod 2 ↦ show a.val + b.val ≤ 2 by revert a b; decide
  exact h (x.1 i) (x.2 i)

theorem sumVec_eq_one_iff {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    sumVec x i = 1 ↔ x.1 i ≠ x.2 i := by
  have h : ∀ a b : ZMod 2, a.val + b.val = 1 ↔ a ≠ b := by decide
  exact h (x.1 i) (x.2 i)

private lemma manhattanCoord_sumVec_eq (x y : ZMod 2 × ZMod 2) :
    Int.natAbs (((x.1.val + x.2.val : ℕ) : ℤ) - ((y.1.val + y.2.val : ℕ) : ℤ)) =
      (if (x.1 = x.2 ∧ y.1 ≠ y.2) ∨ (x.1 ≠ x.2 ∧ y.1 = y.2) then 1 else 0) +
        2 * (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ y.1 then 1 else 0) := by
  revert x y
  decide

/-- Manhattan distance between `sumVec x` and `sumVec y` equals `K + 2 * J` (Eq. (14)). -/
theorem manhattanDist_sumVec_eq {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    InformationTheory.manhattanDist (sumVec x) (sumVec y) =
      class2Count x y + 2 * class3Count x y := by
  rw [InformationTheory.manhattanDist_def, class2Count_def, class3Count_def]
  simp only [sumVec_apply, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    manhattanCoord_sumVec_eq (x.1 i, x.2 i) (y.1 i, y.2 i)

theorem hammingDist_le_length {n : ℕ} (a b : Fin n → ZMod 2) : hammingDist a b ≤ n := by
  rw [← card_suppPair]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- General-`λ` code construction `C_λ(n, d)` (Eq. (14)), combining a Manhattan-distance code `CM`
on `sumVec x` and Hamming-distance codes `CH` on `subseqPair x.1 x.2`. -/
def codeCLam (n : ℕ) (CM : Set (Fin n → ℕ)) (CH : ∀ w ≤ n, Set (Fin w → ZMod 2)) :
    Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  { x | sumVec x ∈ CM ∧
      subseqPair x.1 x.2 ∈ CH (hammingDist x.1 x.2) (hammingDist_le_length x.1 x.2) }

theorem codeCLam_def (n : ℕ) (CM : Set (Fin n → ℕ))
    (CH : ∀ w ≤ n, Set (Fin w → ZMod 2)) :
    codeCLam n CM CH =
      { x | sumVec x ∈ CM ∧
          subseqPair x.1 x.2 ∈ CH (hammingDist x.1 x.2) (hammingDist_le_length x.1 x.2) } := by
  rfl

@[simp]
theorem mem_codeCLam {n : ℕ} {CM : Set (Fin n → ℕ)}
    {CH : ∀ w ≤ n, Set (Fin w → ZMod 2)}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    x ∈ codeCLam n CM CH ↔
      sumVec x ∈ CM ∧
        subseqPair x.1 x.2 ∈ CH (hammingDist x.1 x.2) (hammingDist_le_length x.1 x.2) := by
  rfl

private lemma mem_cast_set_of_eq {n : ℕ} (CH : ∀ w ≤ n, Set (Fin w → ZMod 2))
    {w₁ w₂ : ℕ} (hw₁ : w₁ ≤ n) (hw₂ : w₂ ≤ n) (heq : w₁ = w₂)
    {u : Fin w₂ → ZMod 2} (hu : u ∈ CH w₂ hw₂) :
    u ∘ Fin.cast heq ∈ CH w₁ hw₁ := by
  subst heq
  exact hu

/-- **General-`λ` minimum distance (Lemma 21, Eq. (14))**: For any real `λ > 0` and target
distance `d`, if
`CM` has minimum Manhattan distance at least `⌈d / (1 + λ)⌉` and each `CH w` has minimum
Hamming distance at least `⌈d / λ⌉`, then `codeCLam n CM CH` has minimum ALD at least `d`. -/
theorem lem_codeCLam_dist {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {CM : Set (Fin n → ℕ)} {CH : ∀ w ≤ n, Set (Fin w → ZMod 2)}
    (hCM : ∀ u ∈ CM, ∀ v ∈ CM, u ≠ v →
      Nat.ceil ((d : ℝ) / (1 + lam)) ≤ InformationTheory.manhattanDist u v)
    (hCH : ∀ w (hw : w ≤ n), ∀ u ∈ CH w hw, ∀ v ∈ CH w hw, u ≠ v →
      Nat.ceil ((d : ℝ) / lam) ≤ hammingDist u v) :
    ∀ x ∈ codeCLam n CM CH, ∀ y ∈ codeCLam n CM CH, x ≠ y →
      (d : ℝ) ≤ aldDistReal lam x y := by
  intro x hx y hy hxy
  rw [mem_codeCLam] at hx hy
  by_cases hsum : sumVec x = sumVec y
  · have hsupp : suppPair x.1 x.2 = suppPair y.1 y.2 := by
      ext i
      rw [mem_suppPair, mem_suppPair, ← sumVec_eq_one_iff x i, ← sumVec_eq_one_iff y i, hsum]
    have hcard : hammingDist x.1 x.2 = hammingDist y.1 y.2 := by
      rw [← card_suppPair, ← card_suppPair, hsupp]
    have hdist_sub :
        hammingDist (subseqPair x.1 x.2) (subseqPair y.1 y.2 ∘ Fin.cast hcard) =
          class1Count x y :=
      hammingDist_subseqPair_eq_class1Count hsupp
    have hclass23 : class2Count x y + 2 * class3Count x y = 0 := by
      rw [← manhattanDist_sumVec_eq, hsum, InformationTheory.manhattanDist_self]
    have hpos_sum : 0 < class1Count x y + class2Count x y + class3Count x y := by
      rw [class1_add_class2_add_class3, Finset.card_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      apply hxy
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · have hi := not_not.mp (hempty (Finset.mem_univ i))
        exact congrArg Prod.fst hi
      · have hi := not_not.mp (hempty (Finset.mem_univ i))
        exact congrArg Prod.snd hi
    have hsub_ne : subseqPair x.1 x.2 ≠ subseqPair y.1 y.2 ∘ Fin.cast hcard := by
      intro heq
      have h0 : class1Count x y = 0 := by
        rw [← hdist_sub, heq, hammingDist_self]
      omega
    have hy_cast :
        subseqPair y.1 y.2 ∘ Fin.cast hcard ∈
          CH (hammingDist x.1 x.2) (hammingDist_le_length x.1 x.2) :=
      mem_cast_set_of_eq CH _ _ hcard hy.2
    have hceil := hCH _ _ _ hx.2 _ hy_cast hsub_ne
    rw [hdist_sub] at hceil
    have hR : (d : ℝ) / lam ≤ (class1Count x y : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : (d : ℝ) ≤ (class1Count x y : ℝ) * lam := (div_le_iff₀ hlam).mp hR
    have hnonneg :
        0 ≤ (1 + lam) * (class2Count x y : ℝ) + 2 * (1 + lam) * (class3Count x y : ℝ) := by
      positivity
    rw [aldDistReal_def]
    linarith
  · have hceil := hCM _ hx.1 _ hy.1 hsum
    rw [manhattanDist_sumVec_eq] at hceil
    have hR : (d : ℝ) / (1 + lam) ≤ (class2Count x y : ℝ) + 2 * (class3Count x y : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h1lam : 0 < 1 + lam := by positivity
    have hmul : (d : ℝ) ≤ ((class2Count x y : ℝ) + 2 * (class3Count x y : ℝ)) * (1 + lam) :=
      (div_le_iff₀ h1lam).mp hR
    have hnonneg : 0 ≤ lam * (class1Count x y : ℝ) := by positivity
    rw [aldDistReal_def]
    linarith

/-- Integer-`λ` specialization of `lem_codeCLam_dist` as `IsALDCode lam d`. -/
theorem isALDCode_of_subset_codeCLam {n lam d : ℕ} (hlam : 0 < lam)
    {CM : Set (Fin n → ℕ)} {CH : ∀ w ≤ n, Set (Fin w → ZMod 2)}
    (hCM : ∀ u ∈ CM, ∀ v ∈ CM, u ≠ v →
      Nat.ceil ((d : ℝ) / (1 + (lam : ℝ))) ≤ InformationTheory.manhattanDist u v)
    (hCH : ∀ w (hw : w ≤ n), ∀ u ∈ CH w hw, ∀ v ∈ CH w hw, u ≠ v →
      Nat.ceil ((d : ℝ) / (lam : ℝ)) ≤ hammingDist u v)
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : (C : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆ codeCLam n CM CH) :
    IsALDCode lam d C := by
  rw [isALDCode_iff]
  intro x hx y hy hxy
  have hreal := lem_codeCLam_dist (Nat.cast_pos.mpr hlam) hCM hCH x (hC hx) y (hC hy) hxy
  rw [aldDistReal_natCast] at hreal
  exact_mod_cast hreal

end GeneralLambdaConstruction

end Papers.arxiv_1506_00740
