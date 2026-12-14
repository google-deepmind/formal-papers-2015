module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Colored Partitions and a Binomial Inequality

Lemma `lem:effect-on-tuples`, Corollary `cor:effect-on-tuples2`, Claim `claim:binom`, Proposition
`prop:binom-ineq` and Corollary `cor:binom-ineq` (`main.tex:2800–2919`) of Babai,
*Graph Isomorphism in Quasipolynomial Time*.

The binomial inequalities are stated over `ℕ` with denominators cleared: `x ≤ (2/3) y` is
`3 x ≤ 2 y`, while Corollary `cor:effect-on-tuples2` is stated over `ℝ` for a real parameter
`α < 1`.

Lemma `lem:effect-on-tuples` concerns the canonical coloring of `Φ = Γ.powersetCard t` induced by
a partition `Γ = Δ₁ ⊔ ⋯ ⊔ Δ_k`: the color of `T ∈ Φ` is the vector `tupleColor Δ T = (|T ∩ Δ_i|)`.
Part (a) needs the hypothesis `2 * t ≤ #Γ`, which the source omits
(`lem_effect_on_tuples_a_counterexample`); it is the standing hypothesis of `prop:binom-ineq`,
through which the source proves (a).

## Main declarations

- `claim_binom`: `C(n, k)² ≤ 4 C(n, k - 1) C(n, k + 1)` for `1 ≤ k ≤ n - 1`.
- `prop_binom_ineq`: `C(m₁, t₁) C(m₂, t₂) ≤ (2/3) C(m, t)` for `t_i ≥ 1`, `t ≤ m / 2`.
- `cor_binom_ineq`: `C(m, t)^r ≤ (2/3)^(r-1) C(m r, t r)` for `r, t ≥ 1`, `m ≥ 2 t`.
- `tupleColor`, `tupleColorClass`: canonical coloring of `Γ.powersetCard t` by a partition `Δ`.
- `lem_effect_on_tuples_a`, `lem_effect_on_tuples_a_unique`, `lem_effect_on_tuples_b`.
- `cor_effect_on_tuples2`: an `α`-coloring of `Γ` induces a `max (2/3) α`-coloring of
  `Γ.powersetCard t`.
-/

public section

open Finset

namespace Papers.arxiv_1512_03547

/-- **Claim `claim:binom`.** For `1 ≤ k ≤ n - 1`, `C(n, k)² ≤ 4 C(n, k - 1) C(n, k + 1)`. -/
theorem claim_binom {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    n.choose k ^ 2 ≤ 4 * n.choose (k - 1) * n.choose (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, n = j + 2 + N := ⟨n - j - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : n.choose (j + 1) * (j + 1) = n.choose j * (N + 2) := by
    rw [Nat.choose_succ_right_eq, show n - j = N + 2 by omega]
  have h2 : n.choose (j + 1 + 1) * (j + 2) = n.choose (j + 1) * (N + 1) := by
    rw [Nat.choose_succ_right_eq, show n - (j + 1) = N + 1 by omega]
  refine Nat.le_of_mul_le_mul_right (c := (N + 2) * (j + 2)) ?_ (by positivity)
  calc n.choose (j + 1) ^ 2 * ((N + 2) * (j + 2))
        ≤ n.choose (j + 1) ^ 2 * (4 * (j + 1) * (N + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = 4 * (n.choose (j + 1) * (j + 1)) * (n.choose (j + 1) * (N + 1)) := by ring
    _ = 4 * (n.choose j * (N + 2)) * (n.choose (j + 1 + 1) * (j + 2)) := by rw [h1, h2]
    _ = 4 * n.choose j * n.choose (j + 1 + 1) * ((N + 2) * (j + 2)) := by ring

/-- Binomial coefficients increase up to the middle: `C(N, a) ≤ C(N, b)` for `a ≤ b ≤ N / 2`. -/
theorem choose_le_choose_of_le_half {N a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ N) :
    N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `C(a, b) C(c, d) ≤ C(a + c, b + d)`: one term of Vandermonde's identity. -/
theorem choose_mul_choose_le (a b c d : ℕ) : a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ ↦ a.choose ij.1 * c.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) (show (b, d) ∈ antidiagonal (b + d) from mem_antidiagonal.mpr rfl)

/-- The boundary case `t₁ ≥ m₁` of `prop_binom_ineq`. -/
theorem binom_ineq_boundary {m₁ m₂ t₁ t₂ : ℕ} (ht : 2 * (t₁ + t₂) ≤ m₁ + m₂) (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) (hm : m₁ ≤ t₁) :
    3 * (m₁.choose t₁ * m₂.choose t₂) ≤ 2 * (m₁ + m₂).choose (t₁ + t₂) := by
  rcases hm.lt_or_eq with hlt | heq
  · simp [Nat.choose_eq_zero_of_lt hlt]
  subst heq
  rw [Nat.choose_self, one_mul]
  obtain ⟨m, hm⟩ : ∃ m, m = m₁ + m₂ := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = m₁ + t₂ := ⟨_, rfl⟩
  rw [← hm, ← ht']
  -- `C(m₂, t₂) ≤ C(m - 1, t₂) ≤ C(m - 1, t - 1) = (t / m) C(m, t) ≤ C(m, t) / 2`
  have hA : m₂.choose t₂ ≤ (m - 1).choose t₂ := Nat.choose_le_choose _ (by omega)
  have hB : (m - 1).choose t₂ ≤ (m - 1).choose (t - 1) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  have hC : m * (m - 1).choose (t - 1) = m.choose t * t := by
    have := Nat.add_one_mul_choose_eq (m - 1) (t - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
  have hD : 2 * (m - 1).choose (t - 1) ≤ m.choose t := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
    have h2t : 2 * t ≤ m := by omega
    calc m * (2 * (m - 1).choose (t - 1)) = 2 * (m * (m - 1).choose (t - 1)) := by ring
      _ = 2 * t * m.choose t := by rw [hC]; ring
      _ ≤ m * m.choose t := Nat.mul_le_mul_right _ h2t
  omega

/-- **Proposition `prop:binom-ineq`.** Let `m = m₁ + m₂` and `t = t₁ + t₂` with `t ≤ m / 2` and
`t₁, t₂ ≥ 1`. Then `C(m₁, t₁) C(m₂, t₂) ≤ (2/3) C(m, t)`. -/
theorem prop_binom_ineq {m₁ m₂ t₁ t₂ : ℕ} (ht : 2 * (t₁ + t₂) ≤ m₁ + m₂) (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) : 3 * (m₁.choose t₁ * m₂.choose t₂) ≤ 2 * (m₁ + m₂).choose (t₁ + t₂) := by
  by_cases hm₁ : m₁ ≤ t₁
  · exact binom_ineq_boundary ht h1 h2 hm₁
  by_cases hm₂ : m₂ ≤ t₂
  · have := binom_ineq_boundary (m₁ := m₂) (m₂ := m₁) (t₁ := t₂) (t₂ := t₁) (by omega) h2 h1 hm₂
    rwa [mul_comm (m₂.choose t₂), add_comm m₂, add_comm t₂] at this
  -- the main case `1 ≤ t_i ≤ m_i - 1`
  set a₀ := m₁.choose (t₁ - 1) * m₂.choose (t₂ + 1)
  set a₁ := m₁.choose t₁ * m₂.choose t₂
  set a₂ := m₁.choose (t₁ + 1) * m₂.choose (t₂ - 1)
  have c1 := claim_binom (n := m₁) h1 (by omega)
  have c2 := claim_binom (n := m₂) h2 (by omega)
  have hsq : a₁ ^ 2 ≤ 16 * a₀ * a₂ := by
    calc a₁ ^ 2 = m₁.choose t₁ ^ 2 * m₂.choose t₂ ^ 2 := by ring
      _ ≤ (4 * m₁.choose (t₁ - 1) * m₁.choose (t₁ + 1)) *
          (4 * m₂.choose (t₂ - 1) * m₂.choose (t₂ + 1)) := Nat.mul_le_mul c1 c2
      _ = 16 * a₀ * a₂ := by ring
  have hlin : a₁ ≤ 2 * (a₀ + a₂) := by
    by_contra! hc
    nlinarith [sq_nonneg ((a₀ : ℤ) - a₂)]
  have hsum : a₀ + a₁ + a₂ ≤ (m₁ + m₂).choose (t₁ + t₂) := by
    rw [Nat.add_choose_eq]
    have hsub : ({(t₁ - 1, t₂ + 1), (t₁, t₂), (t₁ + 1, t₂ - 1)} : Finset (ℕ × ℕ)) ⊆
        antidiagonal (t₁ + t₂) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rw [mem_antidiagonal]
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    ring
  omega

/-- The induction step of `cor_binom_ineq`, in the form `3^s C(m,t)^(s+1) ≤ 2^s C(m(s+1),t(s+1))`.
-/
theorem cor_binom_ineq_aux {m t : ℕ} (ht : 1 ≤ t) (hm : 2 * t ≤ m) (s : ℕ) :
    3 ^ s * m.choose t ^ (s + 1) ≤ 2 ^ s * (m * (s + 1)).choose (t * (s + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hp := prop_binom_ineq (m₁ := m * (s + 1)) (m₂ := m) (t₁ := t * (s + 1)) (t₂ := t)
      (by nlinarith) (by nlinarith) ht
    have e1 : m * (s + 1) + m = m * (s + 1 + 1) := by ring
    have e2 : t * (s + 1) + t = t * (s + 1 + 1) := by ring
    rw [e1, e2] at hp
    calc 3 ^ (s + 1) * m.choose t ^ (s + 1 + 1)
        = 3 * ((3 ^ s * m.choose t ^ (s + 1)) * m.choose t) := by ring
      _ ≤ 3 * ((2 ^ s * (m * (s + 1)).choose (t * (s + 1))) * m.choose t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = 2 ^ s * (3 * ((m * (s + 1)).choose (t * (s + 1)) * m.choose t)) := by ring
      _ ≤ 2 ^ s * (2 * (m * (s + 1 + 1)).choose (t * (s + 1 + 1))) :=
          Nat.mul_le_mul_left _ hp
      _ = 2 ^ (s + 1) * (m * (s + 1 + 1)).choose (t * (s + 1 + 1)) := by ring

/-- **Corollary `cor:binom-ineq`.** For `r ≥ 1`, `t ≥ 1` and `m ≥ 2 t`,
`C(m, t)^r ≤ (2/3)^(r - 1) C(m r, t r)`. -/
theorem cor_binom_ineq {m t r : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 2 * t ≤ m) :
    3 ^ (r - 1) * m.choose t ^ r ≤ 2 ^ (r - 1) * (m * r).choose (t * r) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simpa using cor_binom_ineq_aux ht hm s

/-- A product of binomial coefficients is at most the binomial coefficient of the sums. -/
theorem prod_choose_le_choose_sum {ι : Type*} (s : Finset ι) (m t : ι → ℕ) :
    ∏ l ∈ s, (m l).choose (t l) ≤ (∑ l ∈ s, m l).choose (∑ l ∈ s, t l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (choose_mul_choose_le _ _ _ _)

/-- Numeric form of Lemma `lem:effect-on-tuples` (a): a product of binomial coefficients with at
least two nonzero `t l` is at most `(2/3) C(∑ m l, ∑ t l)` when `2 * ∑ t l ≤ ∑ m l`. -/
theorem lem_effect_on_tuples_a_card {k : ℕ} (m t : Fin k → ℕ) (ht : 2 * ∑ l, t l ≤ ∑ l, m l)
    {i j : Fin k} (hij : i ≠ j) (hi : 1 ≤ t i) (hj : 1 ≤ t j) :
    3 * ∏ l, (m l).choose (t l) ≤ 2 * (∑ l, m l).choose (∑ l, t l) := by
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hT : 1 ≤ ∑ l ∈ univ.erase i, t l :=
    hj.trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hj')
  rw [← mul_prod_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i)]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at ht
  calc 3 * ((m i).choose (t i) * ∏ l ∈ univ.erase i, (m l).choose (t l))
      ≤ 3 * ((m i).choose (t i) *
          (∑ l ∈ univ.erase i, m l).choose (∑ l ∈ univ.erase i, t l)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prod_choose_le_choose_sum _ _ _))
    _ ≤ _ := prop_binom_ineq ht hi hT

/-- Numeric uniqueness form of Lemma `lem:effect-on-tuples` (a): for `t ≥ 1`, at most one
`C(m i, t)` exceeds `(2/3) C(∑ m l, t)`. -/
theorem lem_effect_on_tuples_a_unique_card {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    {i j : Fin k} (hij : i ≠ j) :
    3 * (m i).choose t ≤ 2 * (∑ l, m l).choose t ∨
      3 * (m j).choose t ≤ 2 * (∑ l, m l).choose t := by
  have hsum : (m i).choose t + (m j).choose t ≤ (∑ l, m l).choose t := by
    have h1 : (m i + m j).choose t ≤ (∑ l, m l).choose t := by
      apply Nat.choose_le_choose
      rw [← sum_pair hij]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    refine le_trans ?_ h1
    rw [Nat.add_choose_eq]
    have hsub : ({(t, 0), (0, t)} : Finset (ℕ × ℕ)) ⊆ antidiagonal t := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_insert (by simp only [mem_singleton, Prod.mk.injEq]; omega), sum_singleton]
    simp [Nat.choose_zero_right]
  omega

/-- Numeric form of Lemma `lem:effect-on-tuples` (b): `C(d, t) m^t ≤ d^t C(m, t)` for `d ≤ m`. -/
theorem lem_effect_on_tuples_b_card {d m : ℕ} (hdm : d ≤ m) (t : ℕ) :
    d.choose t * m ^ t ≤ d ^ t * m.choose t := by
  have key : d.descFactorial t * m ^ t ≤ d ^ t * m.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hstep : (d - t) * m ≤ d * (m - t) := by
        rcases le_or_gt t d with htd | htd
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htd
          obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hdm
          rw [Nat.add_sub_cancel_left, show t + a + b - t = a + b by omega]
          nlinarith
        · simp [Nat.sub_eq_zero_of_le htd.le]
      calc (d - t) * d.descFactorial t * (m ^ t * m)
          = ((d - t) * m) * (d.descFactorial t * m ^ t) := by ring
        _ ≤ (d * (m - t)) * (d ^ t * m.descFactorial t) := Nat.mul_le_mul hstep ih
        _ = d ^ t * d * ((m - t) * m.descFactorial t) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  refine Nat.le_of_mul_le_mul_left (?_ : t.factorial * _ ≤ t.factorial * _)
    (Nat.factorial_pos t)
  calc t.factorial * (d.choose t * m ^ t) = t.factorial * d.choose t * m ^ t := by ring
    _ ≤ d ^ t * (t.factorial * m.choose t) := key
    _ = t.factorial * (d ^ t * m.choose t) := by ring

section InducedColoring

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- The canonical coloring of `t`-subsets of `Γ` induced by a partition `Δ : Fin k → Finset α`:
the color of `T` is the vector `i ↦ #(T ∩ Δ i)`. -/
def tupleColor (Δ : Fin k → Finset α) (T : Finset α) : Fin k → ℕ :=
  fun i ↦ #(T ∩ Δ i)

/-- The color class of color vector `c` in `Γ.powersetCard t` under `tupleColor Δ`. -/
def tupleColorClass (Γ : Finset α) (t : ℕ) (Δ : Fin k → Finset α) (c : Fin k → ℕ) :
    Finset (Finset α) :=
  (Γ.powersetCard t).filter (fun T ↦ tupleColor Δ T = c)

private lemma biUnion_inter_eq {Γ : Finset α} {Δ : Fin k → Finset α}
    (hcover : univ.biUnion Δ = Γ) {T : Finset α} (hT : T ⊆ Γ) :
    univ.biUnion (fun i ↦ T ∩ Δ i) = T := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨_, hx, _⟩; exact hx
  · intro hx
    have hxΓ : x ∈ univ.biUnion Δ := hcover ▸ hT hx
    rcases mem_biUnion.mp hxΓ with ⟨i, -, hxi⟩
    exact ⟨i, hx, hxi⟩

private lemma card_eq_sum_inter {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    {T : Finset α} (hT : T ⊆ Γ) :
    ∑ i, #(T ∩ Δ i) = #T := by
  rw [← card_biUnion, biUnion_inter_eq hcover hT]
  intro i _ j _ hij
  exact (hdisj hij).mono inter_subset_right inter_subset_right

private lemma card_partition_sum {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ) :
    ∑ i, #(Δ i) = #Γ := by
  rw [← hcover, card_biUnion]
  intro i _ j _ hij
  exact hdisj hij

/-- The cardinality of the color class of `c` in `Γ.powersetCard t` is `∏ i, (#(Δ i)).choose (c i)`
when `∑ i, c i = t`, and `0` otherwise. -/
theorem card_tupleColorClass {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    (t : ℕ) (c : Fin k → ℕ) (hsum : ∑ i, c i = t) :
    #(tupleColorClass Γ t Δ c) = ∏ i, (#(Δ i)).choose (c i) := by
  rw [show ∏ i, (#(Δ i)).choose (c i) = #(Fintype.piFinset fun i ↦ (Δ i).powersetCard (c i)) by
    simp [Fintype.card_piFinset, card_powersetCard]]
  refine card_bij (fun T _ i ↦ T ∩ Δ i) ?_ ?_ ?_
  · intro T hT
    simp only [tupleColorClass, mem_filter, mem_powersetCard] at hT
    rcases hT with ⟨⟨-, -⟩, hcol⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_powersetCard]
    exact ⟨inter_subset_right, congrFun hcol i⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [tupleColorClass, mem_filter, mem_powersetCard] at hT₁ hT₂
    rcases hT₁ with ⟨⟨hT₁Γ, -⟩, -⟩
    rcases hT₂ with ⟨⟨hT₂Γ, -⟩, -⟩
    rw [← biUnion_inter_eq hcover hT₁Γ, ← biUnion_inter_eq hcover hT₂Γ]
    exact congrArg (univ.biUnion) heq
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine ⟨univ.biUnion f, ?_, ?_⟩
    · simp only [tupleColorClass, mem_filter, mem_powersetCard]
      have hsub : ∀ i, f i ⊆ Δ i := fun i ↦ (mem_powersetCard.mp (hf i)).left
      have hcard : ∀ i, #(f i) = c i := fun i ↦ (mem_powersetCard.mp (hf i)).right
      have hfdisj : Set.Pairwise (↑(univ : Finset (Fin k))) (fun i j ↦ Disjoint (f i) (f j)) :=
        fun i _ j _ hij ↦ (hdisj hij).mono (hsub i) (hsub j)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hcover]
        exact biUnion_subset.mpr fun i _ ↦ (hsub i).trans (subset_biUnion_of_mem Δ (mem_univ i))
      · rw [card_biUnion hfdisj, ← hsum]
        exact sum_congr rfl (fun i _ ↦ hcard i)
      · ext i
        change #(univ.biUnion f ∩ Δ i) = c i
        have hinter : univ.biUnion f ∩ Δ i = f i := by
          ext x
          simp only [mem_inter, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hxj⟩, hxi⟩
            by_cases hij : j = i
            · rwa [hij] at hxj
            · exact absurd (Disjoint.le_bot (hdisj hij) (mem_inter.mpr ⟨hsub j hxj, hxi⟩))
                (notMem_empty x)
          · intro hxi
            exact ⟨⟨i, hxi⟩, hsub i hxi⟩
        rw [hinter, hcard i]
    · ext i x
      have hsub : ∀ j, f j ⊆ Δ j := fun j ↦ (mem_powersetCard.mp (hf j)).left
      simp only [mem_inter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hxj⟩, hxi⟩
        by_cases hij : j = i
        · rwa [hij] at hxj
        · exact absurd (Disjoint.le_bot (hdisj hij) (mem_inter.mpr ⟨hsub j hxj, hxi⟩))
            (notMem_empty x)
      · intro hxi
        exact ⟨⟨i, hxi⟩, hsub i hxi⟩

private lemma tupleColorClass_eq_empty_of_sum_ne {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    {t : ℕ} {c : Fin k → ℕ} (hne : ∑ i, c i ≠ t) :
    tupleColorClass Γ t Δ c = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  simp only [tupleColorClass, mem_filter, mem_powersetCard] at hT
  rcases hT with ⟨⟨hTΓ, hTt⟩, hcol⟩
  have hsum : ∑ i, c i = #T := by
    rw [← card_eq_sum_inter hdisj hcover hTΓ]
    exact sum_congr rfl (fun i _ ↦ (congrFun hcol i).symm)
  exact hne (hsum.trans hTt)

/-- The color class of the singleton-support vector `Pi.single i t` is `(Δ i).powersetCard t`. -/
theorem tupleColorClass_single {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    (t : ℕ) (i : Fin k) :
    tupleColorClass Γ t Δ (Pi.single i t) = (Δ i).powersetCard t := by
  ext T
  simp only [tupleColorClass, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hTt⟩, hcol⟩
    have hi : #(T ∩ Δ i) = t := by simpa [tupleColor] using congrFun hcol i
    have hsub : T ⊆ Δ i := by
      have heq : T ∩ Δ i = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← heq]
      exact inter_subset_right
    exact ⟨hsub, hTt⟩
  · rintro ⟨hsub, hTt⟩
    have hΓ : T ⊆ Γ := hsub.trans (hcover ▸ subset_biUnion_of_mem Δ (mem_univ i))
    refine ⟨⟨hΓ, hTt⟩, ?_⟩
    ext j
    change #(T ∩ Δ j) = (Pi.single i t : Fin k → ℕ) j
    by_cases hji : j = i
    · subst hji
      simp [inter_eq_left.mpr hsub, hTt]
    · have hdj : Disjoint T (Δ j) := (hdisj (Ne.symm hji)).mono_left hsub
      simp [Pi.single_eq_of_ne hji, disjoint_iff_inter_eq_empty.mp hdj]

/-- **Lemma `lem:effect-on-tuples` (a) (with `1 ≤ t` and `2 * t ≤ #Γ`).** Let `Γ` be partitioned
into color classes `Δ : Fin k → Finset α`. Every color class of `Γ.powersetCard t` other than the
`k` sets `(Δ i).powersetCard t` has size at most `(2/3) * #(Γ.powersetCard t)`. -/
theorem lem_effect_on_tuples_a {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ #Γ) (c : Fin k → ℕ)
    (hnot : ∀ i, tupleColorClass Γ t Δ c ≠ (Δ i).powersetCard t) :
    3 * #(tupleColorClass Γ t Δ c) ≤ 2 * #(Γ.powersetCard t) := by
  by_cases hsum : ∑ l, c l = t
  · rw [card_tupleColorClass hdisj hcover t c hsum, card_powersetCard,
      ← card_partition_sum hdisj hcover, ← hsum]
    have hpos : ∃ i, 1 ≤ c i := by
      by_contra h
      push Not at h
      have hzero : ∑ l, c l = 0 := sum_eq_zero (fun l _ ↦ Nat.lt_one_iff.mp (h l))
      omega
    rcases hpos with ⟨i, hi⟩
    have hex : ∃ j, i ≠ j ∧ 1 ≤ c j := by
      by_contra h
      push Not at h
      have hceq : c = Pi.single i t := by
        ext j
        by_cases hji : j = i
        · subst hji
          rw [Pi.single_eq_same, ← hsum, ← add_sum_erase _ _ (mem_univ j)]
          have hrest : ∑ l ∈ univ.erase j, c l = 0 := sum_eq_zero fun l hl ↦
            Nat.lt_one_iff.mp (h l (mem_erase.mp hl).left.symm)
          omega
        · rw [Pi.single_eq_of_ne hji]
          exact Nat.lt_one_iff.mp (h j (Ne.symm hji))
      exact hnot i (hceq ▸ tupleColorClass_single hdisj hcover t i)
    rcases hex with ⟨j, hij, hj⟩
    rw [← card_partition_sum hdisj hcover, ← hsum] at ht2
    exact lem_effect_on_tuples_a_card (fun l ↦ #(Δ l)) c ht2 hij hi hj
  · rw [tupleColorClass_eq_empty_of_sum_ne hdisj hcover hsum]
    simp

/-- **Lemma `lem:effect-on-tuples` (a), uniqueness of the exceptional class.** For `t ≥ 1`, at most
one of the `k` sets `(Δ i).powersetCard t` has more than `(2/3) * #(Γ.powersetCard t)` elements. -/
theorem lem_effect_on_tuples_a_unique {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin k} (hij : i ≠ j) :
    3 * #((Δ i).powersetCard t) ≤ 2 * #(Γ.powersetCard t) ∨
      3 * #((Δ j).powersetCard t) ≤ 2 * #(Γ.powersetCard t) := by
  rw [card_powersetCard, card_powersetCard, card_powersetCard, ← card_partition_sum hdisj hcover]
  exact lem_effect_on_tuples_a_unique_card (fun l ↦ #(Δ l)) ht hij

/-- **Lemma `lem:effect-on-tuples` (b).** `#((Δ i).powersetCard t) / #(Γ.powersetCard t) ≤
(#(Δ i) / #Γ)^t`, stated with denominators cleared. -/
theorem lem_effect_on_tuples_b {Γ : Finset α} {Δ : Fin k → Finset α}
    (hcover : univ.biUnion Δ = Γ) (t : ℕ) (i : Fin k) :
    #((Δ i).powersetCard t) * (#Γ) ^ t ≤ (#(Δ i)) ^ t * #(Γ.powersetCard t) := by
  rw [card_powersetCard, card_powersetCard]
  have hsub : Δ i ⊆ Γ := hcover ▸ subset_biUnion_of_mem Δ (mem_univ i)
  exact lem_effect_on_tuples_b_card (card_le_card hsub) t

/-- **Corollary `cor:effect-on-tuples2` (with `2 * t ≤ #Γ`).** Let `α < 1` and `t ≥ 2` with
`2 * t ≤ #Γ`. Then any `α`-coloring of `Γ` (every color class has size `≤ α * #Γ`) induces a
`max (2/3) α`-coloring of `Γ.powersetCard t`. -/
theorem cor_effect_on_tuples2 {Γ : Finset α} {Δ : Fin k → Finset α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hcover : univ.biUnion Δ = Γ)
    {t : ℕ} (ht : 2 ≤ t) (ht2 : 2 * t ≤ #Γ) {α_r : ℝ} (hα : α_r < 1)
    (hcol : ∀ i, (#(Δ i) : ℝ) ≤ α_r * (#Γ : ℝ)) (c : Fin k → ℕ) :
    (#(tupleColorClass Γ t Δ c) : ℝ) ≤ max (2 / 3 : ℝ) α_r * (#(Γ.powersetCard t) : ℝ) := by
  by_cases hex : ∃ i, tupleColorClass Γ t Δ c = (Δ i).powersetCard t
  · rcases hex with ⟨i, hci⟩
    rw [hci]
    have hΓpos : (0 : ℝ) < (#Γ : ℝ) := by exact_mod_cast (show 0 < #Γ by omega)
    have hα0 : 0 ≤ α_r := by
      have hnonneg : (0 : ℝ) ≤ α_r * (#Γ : ℝ) := le_trans (Nat.cast_nonneg _) (hcol i)
      exact nonneg_of_mul_nonneg_left hnonneg hΓpos
    have hb : (#((Δ i).powersetCard t) : ℝ) * (#Γ : ℝ) ^ t ≤
        (#(Δ i) : ℝ) ^ t * (#(Γ.powersetCard t) : ℝ) := by
      exact_mod_cast lem_effect_on_tuples_b hcover t i
    have hpow : (#(Δ i) : ℝ) ^ t ≤ (α_r * (#Γ : ℝ)) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hcol i) t
    have hαpow : α_r ^ t ≤ α_r := by
      have hle : α_r ^ t ≤ α_r ^ 1 := pow_le_pow_of_le_one hα0 hα.le (by omega)
      simpa using hle
    have hmul : (#((Δ i).powersetCard t) : ℝ) * (#Γ : ℝ) ^ t ≤
        (α_r * (#(Γ.powersetCard t) : ℝ)) * (#Γ : ℝ) ^ t := by
      calc (#((Δ i).powersetCard t) : ℝ) * (#Γ : ℝ) ^ t
          ≤ (#(Δ i) : ℝ) ^ t * (#(Γ.powersetCard t) : ℝ) := hb
        _ ≤ (α_r * (#Γ : ℝ)) ^ t * (#(Γ.powersetCard t) : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ = α_r ^ t * (#(Γ.powersetCard t) : ℝ) * (#Γ : ℝ) ^ t := by rw [mul_pow]; ring
        _ ≤ α_r * (#(Γ.powersetCard t) : ℝ) * (#Γ : ℝ) ^ t := by
            gcongr
    have hle_α : (#((Δ i).powersetCard t) : ℝ) ≤ α_r * (#(Γ.powersetCard t) : ℝ) :=
      le_of_mul_le_mul_right hmul (pow_pos hΓpos t)
    exact hle_α.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · push Not at hex
    have ha : 3 * (#(tupleColorClass Γ t Δ c) : ℝ) ≤ 2 * (#(Γ.powersetCard t) : ℝ) := by
      exact_mod_cast lem_effect_on_tuples_a hdisj hcover (by omega) ht2 c hex
    have hle : (#(tupleColorClass Γ t Δ c) : ℝ) ≤ (2 / 3 : ℝ) * (#(Γ.powersetCard t) : ℝ) := by
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))

end InducedColoring

/-- Counterexample partition of `Fin 4` into `{0, 1, 2}` and `{3}` showing that Lemma
`lem:effect-on-tuples` (a) fails without `2 * t ≤ #Γ`. -/
def cexTuplePartition : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {3}]

/-- Counterexample color vector `(2, 1)` on `cexTuplePartition` for `t = 3`. -/
def cexTupleColor : Fin 2 → ℕ := ![2, 1]

/-- **Lemma `lem:effect-on-tuples` (a) fails without `2 * t ≤ #Γ`.** Take `Γ = Fin 4`,
`Δ₀ = {0, 1, 2}`, `Δ₁ = {3}`, and `t = 3`: the color class `(2, 1)` has `3` of the `4` elements
of `(Γ choose 3)`, and `3 > (2/3) · 4`, although it is not one of the sets `(Δ_i choose 3)`. -/
theorem lem_effect_on_tuples_a_counterexample :
    Pairwise (fun i j ↦ Disjoint (cexTuplePartition i) (cexTuplePartition j)) ∧
      univ.biUnion cexTuplePartition = (univ : Finset (Fin 4)) ∧
      (∀ i, tupleColorClass (univ : Finset (Fin 4)) 3 cexTuplePartition cexTupleColor ≠
        (cexTuplePartition i).powersetCard 3) ∧
      ¬3 * #(tupleColorClass (univ : Finset (Fin 4)) 3 cexTuplePartition cexTupleColor) ≤
        2 * #((univ : Finset (Fin 4)).powersetCard 3) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro i j hij
  revert i j hij
  decide

end Papers.arxiv_1512_03547
