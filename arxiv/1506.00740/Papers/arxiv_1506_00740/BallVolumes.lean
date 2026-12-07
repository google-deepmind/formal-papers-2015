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

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Asymmetric Lee Distance Ball and Sphere Volumes and Monotonicity

This module formalizes the remaining Section 2 results of Gabrys–Kiah–Milenkovic
(`arXiv:1506.00740v5`):

1. **Symmetry group action (`aldSymmApply`)**: coordinate permutations and bit-pair
   complementation preserve `aldDist` and `hammingDist` (`w(a; b)`), act transitively on weight
   level sets, and imply that sphere and ball sizes depend only on `w(a; b)` (Lemma 1).
2. **Exact sphere and ball formulas (`aldSphereCount`, `aldBallCount`)**: polynomial generating
   function derivation of `S_λ(n, w, r)` (Lemma 2) and `𝒱_λ(n, w, r)` (Corollary 3).
3. **Ball monotonicity (Corollary 4)**: `𝒱_λ(n, w, r) ≥ 𝒱_λ(n, w - 1, r)` via an explicit
   single-coordinate `(0, 1)`-swap injection.
4. **Worked example (Example 1)**: ball cardinalities `8` and `7` at `n = 3, r = 2, λ = 1`.

## Main declarations

* `Papers.arxiv_1506_00740.aldSymmApply`,
  `Papers.arxiv_1506_00740.exists_aldSymmApply_eq_of_hammingDist_eq`,
  `Papers.arxiv_1506_00740.card_aldBall_eq_of_hammingDist_eq`.
* `Papers.arxiv_1506_00740.canonPair`, `Papers.arxiv_1506_00740.aldSphereCount`,
  `Papers.arxiv_1506_00740.aldBallCount`,
  `Papers.arxiv_1506_00740.card_aldSphere_eq_aldSphereCount`,
  `Papers.arxiv_1506_00740.card_aldBall_eq_aldBallCount`.
* `Papers.arxiv_1506_00740.aldBallCount_mono`,
  `Papers.arxiv_1506_00740.card_aldBall_mono`.
* `Papers.arxiv_1506_00740.example_intro_ball_one`,
  `Papers.arxiv_1506_00740.example_intro_ball_zero`.

## Source correspondence

* `ALD-Olgica.tex` lines 535–610 (Section 2):
  - Example 1 (lines 535–550): `example_intro_ball_one`, `example_intro_ball_zero`.
  - Lemma 1 (lines 556–557): `card_aldBall_eq_of_hammingDist_eq`.
  - Lemma 2 and Corollary 3 (lines 579–596): `aldSphereCount`, `aldBallCount`,
    `card_aldSphere_eq_aldSphereCount`, `card_aldBall_eq_aldBallCount`.
  - Corollary 4 (lines 600–610): `aldBallCount_mono`, `card_aldBall_mono`.

## Formalization notes

Corollary 4 holds unconditionally via a single-coordinate `(0, 1)`-swap injection, avoiding the
term-by-term ratio in the paper's proof sketch.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators

section Symmetries

/-- Coordinate permutation and simultaneous bit-pair complementation `π_{σ, z}` (Eq. (6)). -/
def aldSymmApply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun i ↦ x.1 (σ i) + z i, fun i ↦ x.2 (σ i) + z i)

theorem aldSymmApply_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldSymmApply σ z x = (fun i ↦ x.1 (σ i) + z i, fun i ↦ x.2 (σ i) + z i) := by rfl

@[simp]
theorem aldSymmApply_fst {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    (aldSymmApply σ z x).1 i = x.1 (σ i) + z i := by rfl

@[simp]
theorem aldSymmApply_snd {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    (aldSymmApply σ z x).2 i = x.2 (σ i) + z i := by rfl

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self_cancel (a b : ZMod 2) : a + b + b = a := by
  revert a b; decide

private lemma zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  revert a b; decide

private lemma zmod2_pair_match (a b c d : ZMod 2) (h : a ≠ b ↔ c ≠ d) :
    b + (a + c) = d := by
  revert a b c d; decide

theorem aldSymmApply_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2) :
    Function.Bijective (aldSymmApply σ z) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have h1 := congrArg (fun p ↦ p.1 (σ.symm i)) h
      simp only [aldSymmApply_fst, Equiv.apply_symm_apply] at h1
      exact add_right_cancel h1
    · have h2 := congrArg (fun p ↦ p.2 (σ.symm i)) h
      simp only [aldSymmApply_snd, Equiv.apply_symm_apply] at h2
      exact add_right_cancel h2
  · refine ⟨(fun i ↦ y.1 (σ.symm i) + z (σ.symm i), fun i ↦ y.2 (σ.symm i) + z (σ.symm i)), ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [aldSymmApply_fst, aldSymmApply_snd, Equiv.symm_apply_apply] <;>
      exact zmod2_add_self_cancel _ _

private lemma aldCoord_add_z {lam : ℕ} (z : ZMod 2) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam (x.1 + z, x.2 + z) (y.1 + z, y.2 + z) = aldCoord lam x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  rw [aldCoord_eq_ite, aldCoord_eq_ite]
  fin_cases z <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

@[simp]
theorem aldDist_aldSymmApply {n : ℕ} (lam : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam (aldSymmApply σ z x) (aldSymmApply σ z y) = aldDist lam x y := by
  rw [aldDist_def, aldDist_def]
  have h1 : ∀ i : Fin n,
      aldCoord lam (x.1 (σ i) + z i, x.2 (σ i) + z i) (y.1 (σ i) + z i, y.2 (σ i) + z i) =
        aldCoord lam (x.1 (σ i), x.2 (σ i)) (y.1 (σ i), y.2 (σ i)) :=
    fun i ↦ aldCoord_add_z (z i) (x.1 (σ i), x.2 (σ i)) (y.1 (σ i), y.2 (σ i))
  calc ∑ i : Fin n,
        aldCoord lam ((aldSymmApply σ z x).1 i, (aldSymmApply σ z x).2 i)
          ((aldSymmApply σ z y).1 i, (aldSymmApply σ z y).2 i)
      = ∑ i : Fin n, aldCoord lam (x.1 (σ i), x.2 (σ i)) (y.1 (σ i), y.2 (σ i)) :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∑ i : Fin n, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) :=
          Equiv.sum_comp σ fun i ↦ aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i)

@[simp]
theorem hammingDist_aldSymmApply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    hammingDist (aldSymmApply σ z x).1 (aldSymmApply σ z x).2 = hammingDist x.1 x.2 := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  calc ∑ i : Fin n, (if x.1 (σ i) + z i ≠ x.2 (σ i) + z i then 1 else 0)
      = ∑ i : Fin n, (if x.1 (σ i) ≠ x.2 (σ i) then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by simp
    _ = ∑ i : Fin n, (if x.1 i ≠ x.2 i then 1 else 0) :=
          Equiv.sum_comp σ fun i ↦ if x.1 i ≠ x.2 i then 1 else 0

/-- Symmetry transitivity on weight level sets: any two pairs `(a, b)` and `(c, d)` with
`d_H(a, b) = d_H(c, d)` are related by some `aldSymmApply σ z`. -/
theorem exists_aldSymmApply_eq_of_hammingDist_eq {n : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hw : hammingDist x.1 x.2 = hammingDist y.1 y.2) :
    ∃ (σ : Equiv.Perm (Fin n)) (z : Fin n → ZMod 2), aldSymmApply σ z x = y := by
  let Sx : Finset (Fin n) := Finset.univ.filter fun i ↦ x.1 i ≠ x.2 i
  let Sy : Finset (Fin n) := Finset.univ.filter fun i ↦ y.1 i ≠ y.2 i
  have hS : Fintype.card ↥(Sy : Set (Fin n)) = Fintype.card ↥(Sx : Set (Fin n)) := by
    simpa [Sx, Sy, hammingDist] using hw.symm
  have hSc : Fintype.card ↥((Sy : Set (Fin n))ᶜ) = Fintype.card ↥((Sx : Set (Fin n))ᶜ) := by
    have hsumY := Fintype.card_congr (Equiv.Set.sumCompl (Sy : Set (Fin n)))
    have hsumX := Fintype.card_congr (Equiv.Set.sumCompl (Sx : Set (Fin n)))
    rw [Fintype.card_sum] at hsumY hsumX
    omega
  obtain ⟨e1⟩ := Fintype.card_eq.mp hS
  obtain ⟨e2⟩ := Fintype.card_eq.mp hSc
  let eAll : ↥(Sy : Set (Fin n)) ⊕ ↥((Sy : Set (Fin n))ᶜ) ≃
      ↥(Sx : Set (Fin n)) ⊕ ↥((Sx : Set (Fin n))ᶜ) := Equiv.sumCongr e1 e2
  let eDom : Fin n ≃ ↥(Sy : Set (Fin n)) ⊕ ↥((Sy : Set (Fin n))ᶜ) :=
    (Equiv.Set.sumCompl (Sy : Set (Fin n))).symm
  let eCod : ↥(Sx : Set (Fin n)) ⊕ ↥((Sx : Set (Fin n))ᶜ) ≃ Fin n :=
    Equiv.Set.sumCompl (Sx : Set (Fin n))
  let σ : Equiv.Perm (Fin n) := (eDom.trans eAll).trans eCod
  have hσ_mem : ∀ i : Fin n, σ i ∈ Sx ↔ i ∈ Sy := fun i ↦ by
    dsimp only [σ, eDom, eAll, eCod]
    by_cases hi : i ∈ (Sy : Set (Fin n))
    · have he : (Equiv.Set.sumCompl (Sy : Set (Fin n))).symm i = Sum.inl ⟨i, hi⟩ :=
        (Equiv.Set.sumCompl (Sy : Set (Fin n))).symm_apply_eq.mpr rfl
      rw [Equiv.trans_apply, Equiv.trans_apply, he]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
      exact iff_of_true (e1 ⟨i, hi⟩).2 (Finset.mem_coe.mp hi)
    · have he : (Equiv.Set.sumCompl (Sy : Set (Fin n))).symm i = Sum.inr ⟨i, hi⟩ :=
        (Equiv.Set.sumCompl (Sy : Set (Fin n))).symm_apply_eq.mpr rfl
      rw [Equiv.trans_apply, Equiv.trans_apply, he]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
      have hmem : (e2 ⟨i, hi⟩ : Fin n) ∈ (Sx : Set (Fin n))ᶜ := (e2 ⟨i, hi⟩).2
      have hnotin : (e2 ⟨i, hi⟩ : Fin n) ∉ Sx := fun h ↦ hmem (Finset.mem_coe.mpr h)
      have hnoty : i ∉ Sy := fun h ↦ hi (Finset.mem_coe.mpr h)
      exact iff_of_false hnotin hnoty
  refine ⟨σ, fun i ↦ x.1 (σ i) + y.1 i, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
  · simp only [aldSymmApply_fst]
    exact zmod2_add_cancel_left (x.1 (σ i)) (y.1 i)
  · simp only [aldSymmApply_snd]
    have hiff : x.1 (σ i) ≠ x.2 (σ i) ↔ y.1 i ≠ y.2 i := by
      simpa [Sx, Sy] using hσ_mem i
    exact zmod2_pair_match (x.1 (σ i)) (x.2 (σ i)) (y.1 i) (y.2 i) hiff

theorem card_aldSphere_eq_of_hammingDist_eq {n r lam : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hw : hammingDist x.1 x.2 = hammingDist y.1 y.2) :
    (aldSphere n r lam x).card = (aldSphere n r lam y).card := by
  obtain ⟨σ, z, rfl⟩ := exists_aldSymmApply_eq_of_hammingDist_eq hw
  refine Finset.card_bij (fun u _ ↦ aldSymmApply σ z u) ?_ ?_ ?_
  · intro u hu
    rw [mem_aldSphere] at hu ⊢
    simpa [aldDist_aldSymmApply] using hu
  · intro u₁ _ u₂ _ h
    exact (aldSymmApply_bijective σ z).injective h
  · intro v hv
    obtain ⟨u, rfl⟩ := (aldSymmApply_bijective σ z).surjective v
    rw [mem_aldSphere, aldDist_aldSymmApply] at hv
    exact ⟨u, mem_aldSphere.mpr hv, rfl⟩

/-- Lemma 1 (Section 2, line 556): `|ℬ_{(r, λ)}(a; b)|` depends only on `w(a; b)`. -/
theorem card_aldBall_eq_of_hammingDist_eq {n r lam : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hw : hammingDist x.1 x.2 = hammingDist y.1 y.2) :
    (aldBall n r lam x).card = (aldBall n r lam y).card := by
  rw [card_aldBall_eq_sum_card_aldSphere, card_aldBall_eq_sum_card_aldSphere]
  exact Finset.sum_congr rfl fun j _ ↦ card_aldSphere_eq_of_hammingDist_eq hw

end Symmetries

section SphereAndBallFormulas

/-- Canonical pair of length `n` and Hamming weight `w` (for `w ≤ n`), putting `(0; 1)` on the
first `w` coordinates and `(0; 0)` on the remaining coordinates. -/
def canonPair (n w : ℕ) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun _ ↦ 0, fun i ↦ if i.1 < w then 1 else 0)

theorem canonPair_def (n w : ℕ) :
    canonPair n w = (fun _ ↦ 0, fun i ↦ if i.1 < w then 1 else 0) := by rfl

@[simp]
theorem canonPair_fst (n w : ℕ) (i : Fin n) : (canonPair n w).1 i = 0 := by
  rw [canonPair_def]

@[simp]
theorem canonPair_snd (n w : ℕ) (i : Fin n) :
    (canonPair n w).2 i = if i.1 < w then 1 else 0 := by
  rw [canonPair_def]

theorem hammingDist_canonPair {n w : ℕ} (hw : w ≤ n) :
    hammingDist (canonPair n w).1 (canonPair n w).2 = w := by
  rw [canonPair_def, hammingDist]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (0 : ZMod 2) ≠ if i.1 < w then 1 else 0) =
      Finset.univ.filter fun i : Fin n ↦ i.1 < w := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.1 < w
    · simp [h]
    · simp [h]
  rw [hfilt, Finset.card_filter]
  have hsum : ∑ i : Fin n, (if i.1 < w then 1 else 0) =
      ∑ k ∈ Finset.range n, (if k < w then 1 else 0) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ if k < w then 1 else 0) n
  rw [hsum, ← Finset.card_filter]
  have hr : (Finset.range n).filter (· < w) = Finset.range w := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hr, Finset.card_range]

/-- Exact binomial formula `S_λ(n, w, r)` for the ALD sphere size (Section 2, Lemma 2, line 588). -/
def aldSphereCount (n w r lam : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - w + 1),
    ∑ l ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (w + 1),
        if (2 * k + l) * (1 + lam) + lam * m = r then
          w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l
        else 0

theorem aldSphereCount_def (n w r lam : ℕ) :
    aldSphereCount n w r lam =
      ∑ k ∈ Finset.range (n - w + 1),
        ∑ l ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (w + 1),
            if (2 * k + l) * (1 + lam) + lam * m = r then
              w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l
            else 0 := by rfl

/-- Exact binomial formula `𝒱_λ(n, w, r)` for the ALD ball size
(Section 2, Corollary 3, line 595). -/
def aldBallCount (n w r lam : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - w + 1),
    ∑ l ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (w + 1),
        if (2 * k + l) * (1 + lam) + lam * m ≤ r then
          w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l
        else 0

theorem aldBallCount_def (n w r lam : ℕ) :
    aldBallCount n w r lam =
      ∑ k ∈ Finset.range (n - w + 1),
        ∑ l ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (w + 1),
            if (2 * k + l) * (1 + lam) + lam * m ≤ r then
              w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l
            else 0 := by rfl

theorem aldBallCount_eq_sum_aldSphereCount (n w r lam : ℕ) :
    aldBallCount n w r lam = ∑ j ∈ Finset.range (r + 1), aldSphereCount n w j lam := by
  rw [aldBallCount_def]
  simp only [aldSphereCount_def]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : (2 * k + l) * (1 + lam) + lam * m ≤ r
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      Finset.sum_eq_single ((2 * k + l) * (1 + lam) + lam * m)]
    · simp
    · intro j _ hj; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj.symm]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; omega
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ite_eq_right_iff.mpr]; omega

private noncomputable def coordGF0 (lam : ℕ) : Polynomial ℕ :=
  1 + Polynomial.C 2 * Polynomial.X ^ (1 + lam) + Polynomial.X ^ (2 * (1 + lam))

private noncomputable def coordGF1 (lam : ℕ) : Polynomial ℕ :=
  1 + Polynomial.C 2 * Polynomial.X ^ (1 + lam) + Polynomial.X ^ lam

private lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [univ_zmod2, Finset.sum_pair zmod2_zero_ne_one]

private lemma sum_pow_aldCoord_zero (lam : ℕ) :
    (∑ y : ZMod 2 × ZMod 2, Polynomial.X ^ aldCoord lam (0, 0) y) = coordGF0 lam := by
  rw [Fintype.sum_prod_type, sum_zmod2]
  simp_rw [sum_zmod2]
  have h01 : (0 : ZMod 2) ≠ 1 := zmod2_zero_ne_one
  have h10 : (1 : ZMod 2) ≠ 0 := h01.symm
  simp only [aldCoord_eq_ite, Prod.mk.injEq, h01, h10, ne_eq, not_true_eq_false,
    not_false_eq_true, true_and, false_and, and_self, ↓reduceIte]
  rw [coordGF0, Polynomial.C_ofNat]
  ring

private lemma sum_pow_aldCoord_one (lam : ℕ) :
    (∑ y : ZMod 2 × ZMod 2, Polynomial.X ^ aldCoord lam (0, 1) y) = coordGF1 lam := by
  rw [Fintype.sum_prod_type, sum_zmod2]
  simp_rw [sum_zmod2]
  have h01 : (0 : ZMod 2) ≠ 1 := zmod2_zero_ne_one
  have h10 : (1 : ZMod 2) ≠ 0 := h01.symm
  simp only [aldCoord_eq_ite, Prod.mk.injEq, h01, h10, ne_eq, not_true_eq_false,
    not_false_eq_true, true_and, false_and, and_self, ↓reduceIte]
  rw [coordGF1, Polynomial.C_ofNat]
  ring

private lemma prod_univ_sum_eq_sum_prod {n : ℕ} (f : Fin n → ZMod 2 × ZMod 2 → Polynomial ℕ) :
    ∏ i : Fin n, ∑ y : ZMod 2 × ZMod 2, f i y =
      ∑ y : Fin n → ZMod 2 × ZMod 2, ∏ i : Fin n, f i (y i) :=
  Fintype.prod_sum f

private lemma canonPair_gf {n w lam : ℕ} (hw : w ≤ n) :
    ∑ y : (Fin n → ZMod 2) × (Fin n → ZMod 2), Polynomial.X ^ aldDist lam (canonPair n w) y =
      coordGF1 lam ^ w * coordGF0 lam ^ (n - w) := by
  let e : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ (Fin n → ZMod 2 × ZMod 2) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
      left_inv := fun p ↦ Prod.ext rfl rfl
      right_inv := fun g ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun g ↦ Polynomial.X ^ ∑ i : Fin n,
      aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) (g i))
    (fun p ↦ by simp [aldDist_def, e])]
  have hpow (g : Fin n → ZMod 2 × ZMod 2) :
      Polynomial.X ^ ∑ i : Fin n, aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) (g i) =
        ∏ i : Fin n, Polynomial.X ^
          aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) (g i) :=
    (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun i ↦ aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) (g i))
      (Polynomial.X : Polynomial ℕ)).symm
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun i y ↦
    Polynomial.X ^ aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) y)]
  have hsplit : ∏ i : Fin n, ∑ y : ZMod 2 × ZMod 2,
      Polynomial.X ^ aldCoord lam ((canonPair n w).1 i, (canonPair n w).2 i) y =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < w), coordGF1 lam) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < w), coordGF0 lam) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < w)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [canonPair_def, hi.2, sum_pow_aldCoord_one]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [canonPair_def, hi.2, sum_pow_aldCoord_zero]
  rw [hsplit, Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter (fun i : Fin n ↦ i.1 < w)).card = w := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k ↦ if k < w then 1 else 0) n,
      ← Finset.card_filter]
    have hr : (Finset.range n).filter (· < w) = Finset.range w := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hr, Finset.card_range]
  have hc0 : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < w)).card = n - w := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, hc1]
  rw [hc1, hc0]

private lemma gf_expand (n w lam : ℕ) (hw : w ≤ n) :
    coordGF1 lam ^ w * coordGF0 lam ^ (n - w) =
      ∑ k ∈ Finset.range (n - w + 1),
        ∑ l ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (w + 1),
            Polynomial.C (w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l) *
              Polynomial.X ^ ((2 * k + l) * (1 + lam) + lam * m) := by
  let A : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ (1 + lam)
  have h1 : coordGF1 lam = Polynomial.X ^ lam + (1 + A) := by
    rw [coordGF1]; ring
  have h0 : coordGF0 lam = Polynomial.X ^ (2 * (1 + lam)) + (1 + A) := by
    rw [coordGF0]; ring
  have hC (j : ℕ) : (j : Polynomial ℕ) = Polynomial.C j :=
    (map_natCast (Polynomial.C : ℕ →+* Polynomial ℕ) j).symm
  rw [h1, h0, add_pow, add_pow]
  simp_rw [hC]
  rw [Finset.sum_mul]
  have h2 : ∑ m ∈ Finset.range (w + 1),
      (Polynomial.X ^ lam) ^ m * (1 + A) ^ (w - m) * Polynomial.C (w.choose m) *
        ∑ k ∈ Finset.range (n - w + 1),
          (Polynomial.X ^ (2 * (1 + lam))) ^ k * (1 + A) ^ (n - w - k) *
            Polynomial.C ((n - w).choose k) =
      ∑ k ∈ Finset.range (n - w + 1), ∑ m ∈ Finset.range (w + 1),
        Polynomial.C (w.choose m * (n - w).choose k) *
          Polynomial.X ^ (2 * k * (1 + lam) + lam * m) * (1 + A) ^ (n - k - m) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    have hpow : (1 + A) ^ (w - m) * (1 + A) ^ (n - w - k) = (1 + A) ^ (n - k - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← pow_mul, ← pow_mul]
    calc (Polynomial.X ^ (lam * m) * (1 + A) ^ (w - m) * Polynomial.C (w.choose m)) *
          (Polynomial.X ^ (2 * (1 + lam) * k) * (1 + A) ^ (n - w - k) *
            Polynomial.C ((n - w).choose k))
        = (Polynomial.C (w.choose m) * Polynomial.C ((n - w).choose k)) *
            (Polynomial.X ^ (2 * (1 + lam) * k) * Polynomial.X ^ (lam * m)) *
            ((1 + A) ^ (w - m) * (1 + A) ^ (n - w - k)) := by ring
      _ = Polynomial.C (w.choose m * (n - w).choose k) *
            Polynomial.X ^ (2 * k * (1 + lam) + lam * m) * (1 + A) ^ (n - k - m) := by
            rw [← map_mul, ← pow_add, hpow]; ring_nf
  rw [h2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hexp : ∑ m ∈ Finset.range (w + 1),
      Polynomial.C (w.choose m * (n - w).choose k) *
        Polynomial.X ^ (2 * k * (1 + lam) + lam * m) * (1 + A) ^ (n - k - m) =
      ∑ m ∈ Finset.range (w + 1), ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l) *
          Polynomial.X ^ ((2 * k + l) * (1 + lam) + lam * m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    rw [add_comm 1 A, add_pow]
    simp_rw [hC]
    have hsub : Finset.range (n - k - m + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    have hsum : ∑ l ∈ Finset.range (n - k - m + 1),
        A ^ l * (1 : Polynomial ℕ) ^ (n - k - m - l) * Polynomial.C ((n - k - m).choose l) =
        ∑ l ∈ Finset.range (n + 1),
          A ^ l * Polynomial.C ((n - k - m).choose l) := by
      simp only [one_pow, mul_one]
      refine Finset.sum_subset hsub fun l _ hln ↦ ?_
      rw [Finset.mem_range, not_lt] at hln
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [A]
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul]
    simp only [map_mul]
    ring_nf
  rw [hexp, Finset.sum_comm]

/-- Lemma 2 (Section 2, line 588): exact binomial formula for sphere cardinality
`S_λ(n, w, r)` when `w ≤ n` and `w(a; b) = w`. -/
theorem card_aldSphere_eq_aldSphereCount {n w r lam : ℕ} (hw : w ≤ n)
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx : hammingDist x.1 x.2 = w) :
    (aldSphere n r lam x).card = aldSphereCount n w r lam := by
  rw [card_aldSphere_eq_of_hammingDist_eq (hx.trans (hammingDist_canonPair hw).symm)]
  have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff r)
    ((canonPair_gf hw).trans (gf_expand n w lam hw))
  have hlhs : (∑ y : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      Polynomial.X ^ aldDist lam (canonPair n w) y).coeff r =
      (aldSphere n r lam (canonPair n w)).card := by
    rw [Polynomial.finsetSum_coeff, aldSphere_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    have hiff : r = aldDist lam (canonPair n w) y ↔ aldDist lam (canonPair n w) y = r :=
      eq_comm
    simp only [hiff]
  have hrhs : (∑ k ∈ Finset.range (n - w + 1),
      ∑ l ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (w + 1),
          Polynomial.C (w.choose m * (n - w).choose k * (n - k - m).choose l * 2 ^ l) *
            Polynomial.X ^ ((2 * k + l) * (1 + lam) + lam * m)).coeff r =
      aldSphereCount n w r lam := by
    rw [Polynomial.finsetSum_coeff, aldSphereCount_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  exact hlhs.symm.trans (hcoeff.trans hrhs)

/-- Corollary 3 (Section 2, line 595): exact binomial formula for ball volume
`𝒱_λ(n, w, r)` when `w ≤ n` and `w(a; b) = w`. -/
theorem card_aldBall_eq_aldBallCount {n w r lam : ℕ} (hw : w ≤ n)
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx : hammingDist x.1 x.2 = w) :
    (aldBall n r lam x).card = aldBallCount n w r lam := by
  rw [aldBallCount_eq_sum_aldSphereCount, card_aldBall_eq_sum_card_aldSphere]
  exact Finset.sum_congr rfl fun j _ ↦ card_aldSphere_eq_aldSphereCount hw hx

/-- Single-coordinate bijection witnessing stochastic dominance of distance from `(0, 1)` over
`(0, 0)`. -/
private def swapBit01 : ZMod 2 × ZMod 2 ≃ ZMod 2 × ZMod 2 where
  toFun p := (p.1, p.1 + p.2 + 1)
  invFun p := (p.1, p.1 + p.2 + 1)
  left_inv p := by rcases p with ⟨a, b⟩; revert a b; decide
  right_inv p := by rcases p with ⟨a, b⟩; revert a b; decide

private lemma aldCoord_zero_one_swapBit01_le (lam : ℕ) (p : ZMod 2 × ZMod 2) :
    aldCoord lam (0, 1) (swapBit01 p) ≤ aldCoord lam (0, 0) p := by
  rcases p with ⟨a, b⟩
  change aldCoord lam (0, 1) (a, a + b + 1) ≤ aldCoord lam (0, 0) (a, b)
  rw [aldCoord_eq_ite, aldCoord_eq_ite]
  have h01 : (0 : ZMod 2) ≠ 1 := zmod2_zero_ne_one
  have h10 : (1 : ZMod 2) ≠ 0 := h01.symm
  rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl <;>
    simp only [add_zero, zero_add, zmod2_one_add_one, Prod.mk.injEq, ne_eq, h01, h10,
      not_true_eq_false, not_false_eq_true, true_and, false_and, and_self, ↓reduceIte] <;>
    omega

/-- Corollary 4 (Section 2, line 600): `𝒱_λ(n, w, r) ≥ 𝒱_λ(n, w - 1, r)` for
`1 ≤ w ≤ n`. -/
theorem aldBallCount_mono {n w r lam : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ n) :
    aldBallCount n (w - 1) r lam ≤ aldBallCount n w r lam := by
  have hw1' : w - 1 ≤ n := by omega
  rw [← card_aldBall_eq_aldBallCount hw1' (hammingDist_canonPair hw1'),
    ← card_aldBall_eq_aldBallCount hw2 (hammingDist_canonPair hw2)]
  let idx : Fin n := ⟨w - 1, by omega⟩
  let φ : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    fun p ↦ (p.1, Function.update p.2 idx (p.1 idx + p.2 idx + 1))
  have hφ_inj : Function.Injective φ := by
    intro p q h
    dsimp only [φ] at h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    refine Prod.ext h1 (funext fun i ↦ ?_)
    by_cases hi : i = idx
    · have hidx := congrFun h2 idx
      dsimp only at hidx
      rw [Function.update_self, Function.update_self, h1] at hidx
      rw [hi]
      exact add_left_cancel (add_right_cancel hidx)
    · have ho := congrFun h2 i
      simpa [Function.update_of_ne hi] using ho
  refine Finset.card_le_card_of_injOn φ ?_ (fun p _ q _ h ↦ hφ_inj h)
  intro p hp
  rw [Finset.mem_coe, mem_aldBall] at hp ⊢
  refine le_trans ?_ hp
  rw [aldDist_def, aldDist_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = idx
  · have hi_val : i.1 = w - 1 := congrArg Fin.val hi
    have hlt : i.1 < w := by omega
    have hnlt : ¬ (i.1 < w - 1) := by omega
    have h01 : (canonPair n w).1 i = 0 ∧ (canonPair n w).2 i = 1 := by
      simp [canonPair_fst, canonPair_snd, hlt]
    have h00 : (canonPair n (w - 1)).1 i = 0 ∧ (canonPair n (w - 1)).2 i = 0 := by
      simp [canonPair_fst, canonPair_snd, hnlt]
    rw [h01.1, h01.2, h00.1, h00.2]
    dsimp only [φ]
    rw [hi, Function.update_self]
    exact aldCoord_zero_one_swapBit01_le lam (p.1 idx, p.2 idx)
  · have hlt : (i.1 < w) ↔ (i.1 < w - 1) := by
      have hne : i.1 ≠ w - 1 := fun heq ↦ hi (Fin.ext heq)
      omega
    simp only [canonPair_fst, canonPair_snd, hlt, φ, Function.update_of_ne hi]
    exact le_rfl

theorem card_aldBall_mono {n w r lam : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ n)
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hx : hammingDist x.1 x.2 = w - 1) (hy : hammingDist y.1 y.2 = w) :
    (aldBall n r lam x).card ≤ (aldBall n r lam y).card := by
  rw [card_aldBall_eq_aldBallCount (by omega) hx, card_aldBall_eq_aldBallCount hw2 hy]
  exact aldBallCount_mono hw1 hw2

/-- Example 1 (Section 2, line 535): ball of radius `2` around `((0,1,1);(1,1,1))`
for `n = 3, λ = 1` has size `8`. -/
theorem example_intro_ball_one :
    (aldBall 3 2 1 (![0, 1, 1], ![1, 1, 1])).card = 8 := by
  have hw : hammingDist (![0, 1, 1] : Fin 3 → ZMod 2) ![1, 1, 1] = 1 := by decide
  rw [card_aldBall_eq_aldBallCount (by omega) hw]
  decide

/-- Example 1 (Section 2, line 543): ball of radius `2` around `((0,0,0);(0,0,0))`
for `n = 3, λ = 1` has size `7`. -/
theorem example_intro_ball_zero :
    (aldBall 3 2 1 (![0, 0, 0], ![0, 0, 0])).card = 7 := by
  have hw : hammingDist (![0, 0, 0] : Fin 3 → ZMod 2) ![0, 0, 0] = 0 := by decide
  rw [card_aldBall_eq_aldBallCount (by omega) hw]
  decide

end SphereAndBallFormulas

end Papers.arxiv_1506_00740
