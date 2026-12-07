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

public import Papers.arxiv_1507_00177.HomDag
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth reduction to homogeneous depth-6 circuits (Lemma 7.1)

This module proves **Lemma 7.1** (Section 7.5, `main.tex:749-755`) of Kumar and Saptharishi
(`arXiv:1507.00177v1`) unconditionally under standard Lean axioms over every commutative semiring
`K`:
* `exists_homDag_of_computedWithin`: Strassen homogenization of any `ComputedWithin P s` into a
  `HomDag` of size `s * (d + 1) ^ 2` computing every homogeneous component `r ≤ d`.
* `exists_depthSixCircuit_of_computedWithin` and `depth_six_reduction_poly`: **Lemma 7.1**,
  giving a homogeneous depth-6 circuit of size `exp(O(d^(1/3) log d))` and all product fan-ins
  `O(d^(1/3))`.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Cslib.Circuits.Arithmetic

section StrassenHomogenization

variable {K σ : Type*} [CommSemiring K]

private theorem homogeneousComponent_mul_eq_sum (r : ℕ) (P Q : MvPolynomial σ K) :
    MvPolynomial.homogeneousComponent r (P * Q) =
      ∑ a ∈ Finset.range (r + 1),
        MvPolynomial.homogeneousComponent a P * MvPolynomial.homogeneousComponent (r - a) Q := by
  classical
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  by_cases hμ : μ.degree = r
  · simp only [hμ, ↓reduceIte]
    rw [MvPolynomial.coeff_mul]
    have hsplit : ∀ p ∈ Finset.antidiagonal μ,
        P.coeff p.1 * Q.coeff p.2 =
          ∑ a ∈ Finset.range (r + 1),
            (MvPolynomial.homogeneousComponent a P).coeff p.1 *
              (MvPolynomial.homogeneousComponent (r - a) Q).coeff p.2 := by
      intro p hp
      have hp12 : p.1 + p.2 = μ := Finset.mem_antidiagonal.mp hp
      have hdeg_sum : p.1.degree + p.2.degree = r := by
        rw [← map_add, hp12]; exact hμ
      set a₀ := p.1.degree
      have ha0_mem : a₀ ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single a₀]
      · rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        have hp1 : p.1.degree = a₀ := rfl
        have hp2 : p.2.degree = r - a₀ := by omega
        simp only [hp1, hp2, ↓reduceIte]
      · intro a _ hne
        rw [MvPolynomial.coeff_homogeneousComponent]
        have hne' : ¬ (p.1.degree = a) := fun h => hne h.symm
        simp only [hne', ↓reduceIte, zero_mul]
      · intro h; exact absurd ha0_mem h
    calc ∑ p ∈ Finset.antidiagonal μ, P.coeff p.1 * Q.coeff p.2
        = ∑ p ∈ Finset.antidiagonal μ, ∑ a ∈ Finset.range (r + 1),
            (MvPolynomial.homogeneousComponent a P).coeff p.1 *
              (MvPolynomial.homogeneousComponent (r - a) Q).coeff p.2 :=
          Finset.sum_congr rfl hsplit
      _ = ∑ a ∈ Finset.range (r + 1), ∑ p ∈ Finset.antidiagonal μ,
            (MvPolynomial.homogeneousComponent a P).coeff p.1 *
              (MvPolynomial.homogeneousComponent (r - a) Q).coeff p.2 := Finset.sum_comm
      _ = ∑ a ∈ Finset.range (r + 1),
            (MvPolynomial.homogeneousComponent a P *
              MvPolynomial.homogeneousComponent (r - a) Q).coeff μ :=
          Finset.sum_congr rfl fun a _ => (MvPolynomial.coeff_mul _ _ _).symm
  · simp only [hμ, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hhom : (MvPolynomial.homogeneousComponent a P *
        MvPolynomial.homogeneousComponent (r - a) Q).IsHomogeneous r := by
      have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous a P).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (r - a) Q)
      rwa [Nat.add_sub_cancel' ha_le] at h1
    by_contra hne
    exact hμ (by rw [Finsupp.degree_eq_weight_one]; exact hhom hne)

/-- **Strassen homogenization**: any polynomial `P` computed within `s` arithmetic operations
(`ComputedWithin P s`) has a `HomDag` of size `s * (d + 1) ^ 2` computing every homogeneous
component `homogeneousComponent r P` for `r ≤ d`. -/
theorem exists_homDag_of_computedWithin {P : MvPolynomial σ K} {s : ℕ}
    (hP : ComputedWithin P s) (d : ℕ) :
    ∃ (G : HomDag K σ) (root : Fin (d + 1) → Fin G.numGates),
      G.numGates = s * (d + 1) * (d + 1) ∧
      (∀ r : Fin (d + 1), G.deg (root r) = r.1) ∧
      (∀ r : Fin (d + 1), G.poly (root r) = MvPolynomial.homogeneousComponent r.1 P) := by
  classical
  obtain ⟨l, hsteps, k₀, hk₀, hlk₀⟩ := hP.exists_steps
  set B := d + 1
  set M := s * B * B
  have hB_pos : 0 < B := Nat.succ_pos d
  -- Block index: for step `k < s`, degree `r < B`, sub-slot `a < B`: `(k * B + r) * B + a`.
  let pos (k : Fin s) (r : Fin B) (a : Fin B) : Fin M :=
    ⟨(k.1 * B + r.1) * B + a.1, by
      have h1 : k.1 * B + r.1 < s * B := by
        calc k.1 * B + r.1 < k.1 * B + B := Nat.add_lt_add_left r.2 _
          _ = (k.1 + 1) * B := by ring
          _ ≤ s * B := Nat.mul_le_mul_right B k.2
      calc (k.1 * B + r.1) * B + a.1 < (k.1 * B + r.1) * B + B := Nat.add_lt_add_left a.2 _
        _ = (k.1 * B + r.1 + 1) * B := by ring
        _ ≤ s * B * B := Nat.mul_le_mul_right B h1⟩
  let posSum (k : Fin s) (r : Fin B) : Fin M := pos k r ⟨d, by omega⟩
  -- Inverse coordinates of `idx : Fin M`.
  let slotOf (u : Fin M) : Fin B := ⟨u.1 % B, Nat.mod_lt _ hB_pos⟩
  let degOf (u : Fin M) : Fin B := ⟨(u.1 / B) % B, Nat.mod_lt _ hB_pos⟩
  let stepOf (u : Fin M) : Fin s :=
    ⟨(u.1 / B) / B, by
      rw [Nat.div_div_eq_div_mul]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hB_pos hB_pos)).mpr (by
        have := u.2; dsimp only [M] at this; linarith [show s * B * B = s * (B * B) by ring])⟩
  have hpos_slot : ∀ k r a, slotOf (pos k r a) = a := by
    intro k r a; ext; dsimp only [slotOf, pos]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
  have hpos_deg : ∀ k r a, degOf (pos k r a) = r := by
    intro k r a; ext; dsimp only [degOf, pos]
    rw [mul_comm _ B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt a.2, add_zero,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  have hpos_step : ∀ k r a, stepOf (pos k r a) = k := by
    intro k r a; ext; dsimp only [stepOf, pos]
    rw [mul_comm _ B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt a.2, add_zero,
      mul_comm _ B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt r.2, add_zero]
  have hpos_inj : ∀ k₁ r₁ a₁ k₂ r₂ a₂, pos k₁ r₁ a₁ = pos k₂ r₂ a₂ →
      k₁ = k₂ ∧ r₁ = r₂ ∧ a₁ = a₂ := by
    intro k₁ r₁ a₁ k₂ r₂ a₂ h
    exact ⟨by simpa [hpos_step] using congrArg stepOf h,
      by simpa [hpos_deg] using congrArg degOf h,
      by simpa [hpos_slot] using congrArg slotOf h⟩
  have hpos_lt_of_step : ∀ {k₁ k₂ : Fin s} (r₁ a₁ r₂ a₂ : Fin B), k₁.1 < k₂.1 →
      (pos k₁ r₁ a₁).1 < (pos k₂ r₂ a₂).1 := by
    intro k₁ k₂ r₁ a₁ r₂ a₂ hk
    dsimp only [pos]
    have h1 : k₁.1 * B + r₁.1 < k₂.1 * B := by
      calc k₁.1 * B + r₁.1 < k₁.1 * B + B := Nat.add_lt_add_left r₁.2 _
        _ = (k₁.1 + 1) * B := by ring
        _ ≤ k₂.1 * B := Nat.mul_le_mul_right B hk
    calc (k₁.1 * B + r₁.1) * B + a₁.1 < (k₁.1 * B + r₁.1) * B + B := Nat.add_lt_add_left a₁.2 _
      _ = (k₁.1 * B + r₁.1 + 1) * B := by ring
      _ ≤ (k₂.1 * B) * B := Nat.mul_le_mul_right B h1
      _ ≤ (k₂.1 * B + r₂.1) * B + a₂.1 := by nlinarith
  have hpos_lt_of_slot : ∀ (k : Fin s) (r : Fin B) {a₁ a₂ : Fin B}, a₁.1 < a₂.1 →
      (pos k r a₁).1 < (pos k r a₂).1 := by
    intro k r a₁ a₂ ha; dsimp only [pos]; omega
  -- Classify each step `k : Fin s` into a concrete tagged operation.
  let stepOp (k : Fin s) :
      σ ⊕ K ⊕ ({p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}) ⊕
        ({p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}) :=
    if h1 : ∃ i, l k.1 = X i then Sum.inl (Classical.choose h1)
    else if h2 : ∃ a, l k.1 = C a then Sum.inr (Sum.inl (Classical.choose h2))
    else if h3 : ∃ i < k.1, ∃ j < k.1, l k.1 = l i + l j then
      let i := Classical.choose h3
      let hi := Classical.choose_spec h3
      let j := Classical.choose hi.2
      let hj := Classical.choose_spec hi.2
      Sum.inr (Sum.inr (Sum.inl ⟨(⟨i, hi.1.trans k.2⟩, ⟨j, hj.1.trans k.2⟩), hi.1, hj.1⟩))
    else
      have h4 : ∃ i < k.1, ∃ j < k.1, l k.1 = l i * l j := by
        rcases hsteps k.1 k.2 with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
      let i := Classical.choose h4
      let hi := Classical.choose_spec h4
      let j := Classical.choose hi.2
      let hj := Classical.choose_spec hi.2
      Sum.inr (Sum.inr (Sum.inr ⟨(⟨i, hi.1.trans k.2⟩, ⟨j, hj.1.trans k.2⟩), hi.1, hj.1⟩))
  -- Formal degree of each gate `u : Fin M`.
  let gateDeg (u : Fin M) : ℕ :=
    let k := stepOf u
    let r := degOf u
    let a := slotOf u
    if a.1 = d then r.1
    else match stepOp k with
      | Sum.inr (Sum.inr (Sum.inr _)) => if 1 ≤ a.1 ∧ a.1 < r.1 then r.1 else 0
      | _ => 0
  have hgateDeg_sum : ∀ k r, gateDeg (posSum k r) = r.1 := by
    intro k r; dsimp only [gateDeg, posSum]; simp [hpos_slot, hpos_deg]
  have hgateDeg_mul_slot : ∀ k r a (p : {p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}),
      a.1 < d → stepOp k = Sum.inr (Sum.inr (Sum.inr p)) → 1 ≤ a.1 → a.1 < r.1 →
      gateDeg (pos k r a) = r.1 := by
    intro k r a p had hop ha1 har
    dsimp only [gateDeg]
    rw [hpos_step, hpos_deg, hpos_slot]
    have hne : a.1 ≠ d := by omega
    simp [hne, hop, ha1, har]
  -- Gate operation at each `u : Fin M`.
  let gateKind (u : Fin M) : HomGateKind K σ M u :=
    let k := stepOf u
    let r := degOf u
    let a := slotOf u
    have hu_eq : pos k r a = u := by
      ext; dsimp only [pos, k, r, a, stepOf, degOf, slotOf]
      have h1 := Nat.div_add_mod u.1 B
      have h2 := Nat.div_add_mod (u.1 / B) B
      nlinarith
    if had : a.1 = d then
      if hr0 : r.1 = 0 then .const ((l k.1).coeff 0)
      else match stepOp k with
        | Sum.inl x => if r.1 = 1 then .var x else .sum (fun _ => 0) (fun _ h => absurd rfl h)
        | Sum.inr (Sum.inl _) => .sum (fun _ => 0) (fun _ h => absurd rfl h)
        | Sum.inr (Sum.inr (Sum.inl p)) =>
          .sum (fun v => (if v = posSum p.1.1 r then 1 else 0) +
              (if v = posSum p.1.2 r then 1 else 0)) (fun v hv => by
            by_cases h1 : v = posSum p.1.1 r
            · subst h1; rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.1
            · by_cases h2 : v = posSum p.1.2 r
              · subst h2; rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.2
              · simp [h1, h2] at hv)
        | Sum.inr (Sum.inr (Sum.inr p)) =>
          .sum (fun v =>
            (if v = posSum p.1.2 r then (l p.1.1.1).coeff 0 else 0) +
            (if v = posSum p.1.1 r then (l p.1.2.1).coeff 0 else 0) +
            (if stepOf v = k ∧ degOf v = r ∧ 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1 then 1 else 0))
            (fun v hv => by
              by_cases h1 : v = posSum p.1.2 r
              · subst h1; rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.2
              · by_cases h2 : v = posSum p.1.1 r
                · subst h2; rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.1
                · by_cases h3 : stepOf v = k ∧ degOf v = r ∧ 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1
                  · have hv_eq : pos k r (slotOf v) = v := by
                      ext; dsimp only [pos, stepOf, degOf, slotOf]
                      have hv1 := Nat.div_add_mod v.1 B
                      have hv2 := Nat.div_add_mod (v.1 / B) B
                      have hs : (v.1 / B) / B = k.1 := congrArg Fin.val h3.1
                      have hd' : (v.1 / B) % B = r.1 := congrArg Fin.val h3.2.1
                      calc (k.1 * B + r.1) * B + v.1 % B
                          = B * (B * ((v.1 / B) / B) + (v.1 / B) % B) + v.1 % B := by
                            rw [hs, hd']; ring
                        _ = B * (v.1 / B) + v.1 % B := by rw [hv2]
                        _ = v.1 := hv1
                    rw [← hu_eq, ← hv_eq]
                    have hr_lt : r.1 < B := r.2
                    exact hpos_lt_of_slot k r (by omega)
                  · simp only [h1, h2, h3, ↓reduceIte, add_zero] at hv
                    exact absurd rfl hv)
    else match stepOp k with
      | Sum.inr (Sum.inr (Sum.inr p)) =>
        if hrange : 1 ≤ a.1 ∧ a.1 < r.1 then
          let ra : Fin B := ⟨r.1 - a.1, by omega⟩
          if hge : ra.1 ≤ a.1 then
            .mul (posSum p.1.1 a) (posSum p.1.2 ra)
              (by rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.1)
              (by rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.2)
          else
            .mul (posSum p.1.2 ra) (posSum p.1.1 a)
              (by rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.2)
              (by rw [← hu_eq]; exact hpos_lt_of_step _ _ _ _ p.2.1)
        else .const 0
      | _ => .const 0
  let G : HomDag K σ :=
    { numGates := M
      deg := gateDeg
      kind := gateKind
      deg_ok := fun u => by
        by_cases had : (slotOf u).1 = d
        · by_cases hr0 : (degOf u).1 = 0
          · simp only [gateKind, gateDeg, had, hr0, ↓reduceDIte, ↓reduceIte]
          · cases hop : stepOp (stepOf u) with
            | inl x =>
              by_cases hr1 : (degOf u).1 = 1
              · simp only [gateKind, gateDeg, had, hr0, hop, ↓reduceDIte]
                simp only [hr1, ↓reduceIte]
              · simp only [gateKind, gateDeg, had, hr0, hop, ↓reduceDIte]
                simp only [hr1, ↓reduceIte]
                intro _ h; exact absurd rfl h
            | inr s1 =>
              cases s1 with
              | inl a =>
                simp only [gateKind, gateDeg, had, hr0, hop, ↓reduceDIte, ↓reduceIte]
                intro _ h; exact absurd rfl h
              | inr s2 =>
                cases s2 with
                | inl p =>
                  simp only [gateKind, gateDeg, had, hr0, hop, ↓reduceDIte, ↓reduceIte]
                  intro v hv
                  by_cases h1 : v = posSum p.1.1 (degOf u)
                  · subst h1; exact hgateDeg_sum _ _
                  · by_cases h2 : v = posSum p.1.2 (degOf u)
                    · subst h2; exact hgateDeg_sum _ _
                    · simp [h1, h2] at hv
                | inr p =>
                  simp only [gateKind, gateDeg, had, hr0, hop, ↓reduceDIte, ↓reduceIte]
                  intro v hv
                  by_cases h1 : v = posSum p.1.2 (degOf u)
                  · subst h1; exact hgateDeg_sum _ _
                  · by_cases h2 : v = posSum p.1.1 (degOf u)
                    · subst h2; exact hgateDeg_sum _ _
                    · by_cases h3 : stepOf v = stepOf u ∧ degOf v = degOf u ∧
                          1 ≤ (slotOf v).1 ∧ (slotOf v).1 < (degOf u).1
                      · have hv_eq : pos (stepOf u) (degOf u) (slotOf v) = v := by
                          ext; dsimp only [pos, stepOf, degOf, slotOf]
                          have hv1 := Nat.div_add_mod v.1 B
                          have hv2 := Nat.div_add_mod (v.1 / B) B
                          have hs : (v.1 / B) / B = (stepOf u).1 := congrArg Fin.val h3.1
                          have hd' : (v.1 / B) % B = (degOf u).1 := congrArg Fin.val h3.2.1
                          calc ((stepOf u).1 * B + (degOf u).1) * B + v.1 % B
                              = B * (B * ((v.1 / B) / B) + (v.1 / B) % B) + v.1 % B := by
                                rw [hs, hd']; ring
                            _ = B * (v.1 / B) + v.1 % B := by rw [hv2]
                            _ = v.1 := hv1
                        rw [← hv_eq]
                        exact hgateDeg_mul_slot _ _ _ p (by have := (degOf u).2; omega) hop
                          h3.2.2.1 h3.2.2.2
                      · simp only [h1, h2, h3, ↓reduceIte, add_zero] at hv
                        exact absurd rfl hv
        · cases hop : stepOp (stepOf u) with
          | inl x => simp only [gateKind, gateDeg, had, hop, ↓reduceDIte, ↓reduceIte]
          | inr s1 =>
            cases s1 with
            | inl a => simp only [gateKind, gateDeg, had, hop, ↓reduceDIte, ↓reduceIte]
            | inr s2 =>
              cases s2 with
              | inl p => simp only [gateKind, gateDeg, had, hop, ↓reduceDIte, ↓reduceIte]
              | inr p =>
                by_cases hrange : 1 ≤ (slotOf u).1 ∧ (slotOf u).1 < (degOf u).1
                · let ra : Fin B := ⟨(degOf u).1 - (slotOf u).1, by have := (degOf u).2; omega⟩
                  have hgd : gateDeg u = (degOf u).1 := by
                    simp only [gateDeg, had, hop, hrange, and_self, ↓reduceIte]
                  by_cases hge : (degOf u).1 - (slotOf u).1 ≤ (slotOf u).1
                  · have hk_mul : ∃ hl hr,
                        gateKind u = .mul (posSum p.1.1 (slotOf u)) (posSum p.1.2 ra) hl hr :=
                      ⟨_, _, by
                        dsimp only [gateKind]
                        simp only [had, hop, hrange, and_self, ↓reduceDIte]
                        simp only [hge, ↓reduceDIte]
                        rfl⟩
                    obtain ⟨hl, hr, hk_mul⟩ := hk_mul
                    rw [hk_mul]
                    dsimp only
                    rw [hgateDeg_sum, hgateDeg_sum, hgd]
                    dsimp only [ra]
                    omega
                  · have hk_mul : ∃ hl hr,
                        gateKind u = .mul (posSum p.1.2 ra) (posSum p.1.1 (slotOf u)) hl hr :=
                      ⟨_, _, by
                        dsimp only [gateKind]
                        simp only [had, hop, hrange, and_self, ↓reduceDIte]
                        simp only [hge, ↓reduceDIte]
                        rfl⟩
                    obtain ⟨hl, hr, hk_mul⟩ := hk_mul
                    rw [hk_mul]
                    dsimp only
                    rw [hgateDeg_sum, hgateDeg_sum, hgd]
                    dsimp only [ra]
                    omega
                · simp only [gateKind, gateDeg, had, hop, hrange, ↓reduceDIte, ↓reduceIte] }
  have hkind_of_inl : ∀ {u : Fin M} {k : Fin s} {r : Fin B} {x : σ},
      slotOf u = ⟨d, Nat.lt_succ_self d⟩ → degOf u = r → stepOf u = k →
      r.1 ≠ 0 → stepOp k = Sum.inl x →
      G.kind u = if r.1 = 1 then .var x else .sum (fun _ => 0) (fun _ h => absurd rfl h) := by
    intro u k r x hs hd hk hr0 hop
    dsimp only [G, gateKind]
    subst hk
    simp only [hs, hd, hr0, hop, ↓reduceDIte]
  have hkind_of_const : ∀ {u : Fin M} {k : Fin s} {r : Fin B} {a : K},
      slotOf u = ⟨d, Nat.lt_succ_self d⟩ → degOf u = r → stepOf u = k →
      r.1 ≠ 0 → stepOp k = Sum.inr (Sum.inl a) →
      G.kind u = .sum (fun _ => 0) (fun _ h => absurd rfl h) := by
    intro u k r a hs hd hk hr0 hop
    dsimp only [G, gateKind]
    subst hk
    simp only [hs, hd, hr0, hop, ↓reduceDIte]
  have hkind_of_add : ∀ {u : Fin M} {k : Fin s} {r : Fin B}
      {p : {p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}},
      slotOf u = ⟨d, Nat.lt_succ_self d⟩ → degOf u = r → stepOf u = k →
      r.1 ≠ 0 → stepOp k = Sum.inr (Sum.inr (Sum.inl p)) →
      ∃ hlt, G.kind u = .sum (fun v => (if v = posSum p.1.1 r then 1 else 0) +
        (if v = posSum p.1.2 r then 1 else 0)) hlt := by
    intro u k r p hs hd hk hr0 hop
    subst hk; subst hd
    conv =>
      arg 1; intro hlt; lhs
      dsimp only [G, gateKind]
      simp only [hs, hr0, hop, ↓reduceDIte]
    exact ⟨_, rfl⟩
  have hkind_of_mul_sum : ∀ {u : Fin M} {k : Fin s} {r : Fin B}
      {p : {p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}},
      slotOf u = ⟨d, Nat.lt_succ_self d⟩ → degOf u = r → stepOf u = k →
      r.1 ≠ 0 → stepOp k = Sum.inr (Sum.inr (Sum.inr p)) →
      ∃ hlt, G.kind u = .sum (fun v =>
        (if v = posSum p.1.2 r then (l p.1.1.1).coeff 0 else 0) +
        (if v = posSum p.1.1 r then (l p.1.2.1).coeff 0 else 0) +
        (if stepOf v = k ∧ degOf v = r ∧ 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1
          then 1 else 0)) hlt := by
    intro u k r p hs hd hk hr0 hop
    subst hk; subst hd
    conv =>
      arg 1; intro hlt; lhs
      dsimp only [G, gateKind]
      simp only [hs, hr0, hop, ↓reduceDIte]
    exact ⟨_, rfl⟩
  have hkind_of_mul_slot : ∀ {v : Fin M} {k : Fin s} {r : Fin B}
      {p : {p : Fin s × Fin s // p.1.1 < k.1 ∧ p.2.1 < k.1}},
      (slotOf v).1 ≠ d → degOf v = r → stepOf v = k →
      1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1 →
      stepOp k = Sum.inr (Sum.inr (Sum.inr p)) →
      let ra : Fin B := ⟨r.1 - (slotOf v).1, by have := r.2; omega⟩
      (ra.1 ≤ (slotOf v).1 →
        ∃ hl hr, G.kind v = .mul (posSum p.1.1 (slotOf v)) (posSum p.1.2 ra) hl hr) ∧
      (¬ ra.1 ≤ (slotOf v).1 →
        ∃ hl hr, G.kind v = .mul (posSum p.1.2 ra) (posSum p.1.1 (slotOf v)) hl hr) := by
    intro v k r p had hd hk hrange hop ra
    subst hk; subst hd
    constructor
    · intro hge
      dsimp only [ra] at hge ⊢
      conv =>
        arg 1; intro hl; arg 1; intro hr; lhs
        dsimp only [G, gateKind]
        simp only [had, hop, hrange, and_self, ↓reduceDIte]
        simp only [hge, ↓reduceDIte]
      exact ⟨_, _, rfl⟩
    · intro hge
      dsimp only [ra] at hge ⊢
      conv =>
        arg 1; intro hl; arg 1; intro hr; lhs
        dsimp only [G, gateKind]
        simp only [had, hop, hrange, and_self, ↓reduceDIte]
        simp only [hge, ↓reduceDIte]
      exact ⟨_, _, rfl⟩
  -- Prove by strong induction on `k.1` that `G.poly (posSum k r)` is the `r`-th component.
  have hpoly_sum_eq : ∀ (k : Fin s) (r : Fin B),
      G.poly (posSum k r) = MvPolynomial.homogeneousComponent r.1 (l k.1) := by
    intro ⟨k, hk⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r
      let kf : Fin s := ⟨k, hk⟩
      by_cases hr0 : r.1 = 0
      · have hk_eq : G.kind (posSum kf r) = .const ((l k).coeff 0) := by
          dsimp only [G, gateKind, posSum]
          simp [hpos_slot, hpos_deg, hpos_step, hr0, kf]
        rw [G.poly_const hk_eq, hr0, MvPolynomial.homogeneousComponent_zero]
      · -- Check each `stepOp kf` branch.
        have hop_spec :
            (∀ x, stepOp kf = Sum.inl x → l k = X x) ∧
            (∀ a, stepOp kf = Sum.inr (Sum.inl a) → l k = C a) ∧
            (∀ p, stepOp kf = Sum.inr (Sum.inr (Sum.inl p)) → l k = l p.1.1.1 + l p.1.2.1) ∧
            (∀ p, stepOp kf = Sum.inr (Sum.inr (Sum.inr p)) → l k = l p.1.1.1 * l p.1.2.1) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx
            dsimp only [stepOp] at hx
            split_ifs at hx with h1 h2 h3
            cases hx
            exact Classical.choose_spec h1
          · intro a ha
            dsimp only [stepOp] at ha
            split_ifs at ha with h1 h2 h3 <;> cases ha
            exact Classical.choose_spec h2
          · intro p hp
            dsimp only [stepOp] at hp
            split_ifs at hp with h1 h2 h3 <;> cases hp
            exact (Classical.choose_spec (Classical.choose_spec h3).2).2
          · intro p hp
            dsimp only [stepOp] at hp
            split_ifs at hp with h1 h2 h3 <;> cases hp
            exact (Classical.choose_spec (Classical.choose_spec (by
              rcases hsteps k hk with h | h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact absurd h h3
              · exact h : ∃ i < k, ∃ j < k, l k = l i * l j)).2).2
        cases hop : stepOp kf with
        | inl x =>
          have hlx := hop_spec.1 x hop
          rw [hlx]
          have hkind := hkind_of_inl (hpos_slot kf r _) (hpos_deg kf r _) (hpos_step kf r _) hr0 hop
          by_cases hr1 : r.1 = 1
          · have hk_eq : G.kind (posSum kf r) = .var x := by simpa [posSum, hr1] using hkind
            rw [G.poly_var hk_eq, hr1, MvPolynomial.homogeneousComponent_eq_self]
            exact MvPolynomial.isHomogeneous_X K x
          · have hk_eq : G.kind (posSum kf r) =
                .sum (fun _ => 0) (fun _ h => absurd rfl h) := by simpa [posSum, hr1] using hkind
            rw [G.poly_sum hk_eq]
            simp only [map_zero, zero_mul, Finset.sum_const_zero]
            symm
            exact MvPolynomial.homogeneousComponent_eq_zero' r.1 (X x) fun μ hμ => by
              have hhom : μ.degree = 1 := by
                rw [Finsupp.degree_eq_weight_one]
                exact MvPolynomial.isHomogeneous_X K x (MvPolynomial.mem_support_iff.mp hμ)
              omega
        | inr s1 =>
          cases s1 with
          | inl a =>
            have hla := hop_spec.2.1 a hop
            rw [hla]
            have hk_eq : G.kind (posSum kf r) =
                .sum (fun _ => 0) (fun _ h => absurd rfl h) :=
              hkind_of_const (hpos_slot kf r _) (hpos_deg kf r _) (hpos_step kf r _) hr0 hop
            rw [G.poly_sum hk_eq]
            simp only [map_zero, zero_mul, Finset.sum_const_zero]
            symm
            exact MvPolynomial.homogeneousComponent_eq_zero' r.1 (C a) fun μ hμ => by
              have hhom : μ.degree = 0 := by
                rw [Finsupp.degree_eq_weight_one]
                exact MvPolynomial.isHomogeneous_C σ a (MvPolynomial.mem_support_iff.mp hμ)
              omega
          | inr s2 =>
            cases s2 with
            | inl p =>
              have hlp := hop_spec.2.2.1 p hop
              rw [hlp, map_add]
              obtain ⟨hlt, hk_eq⟩ := hkind_of_add (hpos_slot kf r _) (hpos_deg kf r _)
                (hpos_step kf r _) hr0 hop
              rw [G.poly_sum hk_eq]
              simp_rw [map_add, add_mul]
              rw [Finset.sum_add_distrib]
              have hs1 : ∑ v : Fin M, C (if v = posSum p.1.1 r then (1 : K) else 0) * G.poly v =
                  G.poly (posSum p.1.1 r) := by
                rw [Finset.sum_eq_single (posSum p.1.1 r)]
                · simp
                · intro v _ hv; simp [hv]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hs2 : ∑ v : Fin M, C (if v = posSum p.1.2 r then (1 : K) else 0) * G.poly v =
                  G.poly (posSum p.1.2 r) := by
                rw [Finset.sum_eq_single (posSum p.1.2 r)]
                · simp
                · intro v _ hv; simp [hv]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hs1, hs2, ih p.1.1.1 p.2.1 p.1.1.2 r, ih p.1.2.1 p.2.2 p.1.2.2 r]
            | inr p =>
              have hlp := hop_spec.2.2.2 p hop
              rw [hlp, homogeneousComponent_mul_eq_sum]
              obtain ⟨hlt, hk_eq⟩ := hkind_of_mul_sum (hpos_slot kf r _) (hpos_deg kf r _)
                (hpos_step kf r _) hr0 hop
              rw [G.poly_sum hk_eq]
              simp_rw [map_add, add_mul]
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
              have hs0 : ∑ v : Fin M,
                  C (if v = posSum p.1.2 r then (l p.1.1.1).coeff 0 else 0) *
                    G.poly v =
                  MvPolynomial.homogeneousComponent 0 (l p.1.1.1) *
                    MvPolynomial.homogeneousComponent r.1 (l p.1.2.1) := by
                rw [Finset.sum_eq_single (posSum p.1.2 r)]
                · simp only [↓reduceIte, ih p.1.2.1 p.2.2 p.1.2.2 r,
                    MvPolynomial.homogeneousComponent_zero]
                · intro v _ hv; simp [hv]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hsr : ∑ v : Fin M,
                  C (if v = posSum p.1.1 r then (l p.1.2.1).coeff 0 else 0) *
                    G.poly v =
                  MvPolynomial.homogeneousComponent r.1 (l p.1.1.1) *
                    MvPolynomial.homogeneousComponent 0 (l p.1.2.1) := by
                rw [Finset.sum_eq_single (posSum p.1.1 r)]
                · simp only [↓reduceIte, ih p.1.1.1 p.2.1 p.1.1.2 r,
                    MvPolynomial.homogeneousComponent_zero, mul_comm]
                · intro v _ hv; simp [hv]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hmid : ∑ v : Fin M,
                  C (if stepOf v = kf ∧ degOf v = r ∧ 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1
                      then (1 : K) else 0) * G.poly v =
                  ∑ a ∈ Finset.Ico 1 r.1,
                    MvPolynomial.homogeneousComponent a (l p.1.1.1) *
                      MvPolynomial.homogeneousComponent (r.1 - a) (l p.1.2.1) := by
                rw [← Finset.sum_filter_of_ne (p := fun v =>
                  stepOf v = kf ∧ degOf v = r ∧ 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1)]
                · refine Finset.sum_bij (fun v _ => (slotOf v).1) ?_ ?_ ?_ ?_
                  · intro v hv
                    have h := (Finset.mem_filter.mp hv).2
                    exact Finset.mem_Ico.mpr ⟨h.2.2.1, h.2.2.2⟩
                  · intro v₁ hv₁ v₂ hv₂ heq
                    have h1 := (Finset.mem_filter.mp hv₁).2
                    have h2 := (Finset.mem_filter.mp hv₂).2
                    have hv1_eq : pos kf r (slotOf v₁) = v₁ := by
                      ext; dsimp only [pos, stepOf, degOf, slotOf]
                      have a1 := Nat.div_add_mod v₁.1 B
                      have a2 := Nat.div_add_mod (v₁.1 / B) B
                      have hs : (v₁.1 / B) / B = kf.1 := congrArg Fin.val h1.1
                      have hd' : (v₁.1 / B) % B = r.1 := congrArg Fin.val h1.2.1
                      calc (kf.1 * B + r.1) * B + v₁.1 % B
                          = B * (B * ((v₁.1 / B) / B) + (v₁.1 / B) % B) + v₁.1 % B := by
                            rw [hs, hd']; ring
                        _ = B * (v₁.1 / B) + v₁.1 % B := by rw [a2]
                        _ = v₁.1 := a1
                    have hv2_eq : pos kf r (slotOf v₂) = v₂ := by
                      ext; dsimp only [pos, stepOf, degOf, slotOf]
                      have a1 := Nat.div_add_mod v₂.1 B
                      have a2 := Nat.div_add_mod (v₂.1 / B) B
                      have hs : (v₂.1 / B) / B = kf.1 := congrArg Fin.val h2.1
                      have hd' : (v₂.1 / B) % B = r.1 := congrArg Fin.val h2.2.1
                      calc (kf.1 * B + r.1) * B + v₂.1 % B
                          = B * (B * ((v₂.1 / B) / B) + (v₂.1 / B) % B) + v₂.1 % B := by
                            rw [hs, hd']; ring
                        _ = B * (v₂.1 / B) + v₂.1 % B := by rw [a2]
                        _ = v₂.1 := a1
                    rw [← hv1_eq, ← hv2_eq]
                    congr 1; exact Fin.ext heq
                  · intro a ha
                    have h1 := (Finset.mem_Ico.mp ha).1
                    have h2 := (Finset.mem_Ico.mp ha).2
                    have haB : a < B := h2.trans r.2
                    refine ⟨pos kf r ⟨a, haB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                    · simp [hpos_step, hpos_deg, hpos_slot, h1, h2]
                    · simp [hpos_slot]
                  · intro v hv
                    have h := (Finset.mem_filter.mp hv).2
                    simp only [h, and_self, ↓reduceIte, map_one, one_mul]
                    have had : (slotOf v).1 ≠ d := by have := r.2; omega
                    have hrange : 1 ≤ (slotOf v).1 ∧ (slotOf v).1 < r.1 := ⟨h.2.2.1, h.2.2.2⟩
                    let ra : Fin B := ⟨r.1 - (slotOf v).1, by have := r.2; omega⟩
                    have hslot := hkind_of_mul_slot had h.2.1 h.1 hrange hop
                    by_cases hge : ra.1 ≤ (slotOf v).1
                    · obtain ⟨hl, hr, hkv⟩ := hslot.1 hge
                      rw [G.poly_mul hkv, ih p.1.1.1 p.2.1 p.1.1.2 (slotOf v),
                        ih p.1.2.1 p.2.2 p.1.2.2 ra]
                    · obtain ⟨hl, hr, hkv⟩ := hslot.2 hge
                      rw [G.poly_mul hkv, ih p.1.2.1 p.2.2 p.1.2.2 ra,
                        ih p.1.1.1 p.2.1 p.1.1.2 (slotOf v), mul_comm]
                · intro v _ hv
                  by_contra hnot
                  simp only [hnot, ↓reduceIte, map_zero, zero_mul] at hv
                  exact hv rfl
              rw [hs0, hsr, hmid]
              have hrange_split : Finset.range (r.1 + 1) =
                  insert 0 (insert r.1 (Finset.Ico 1 r.1)) := by
                ext a
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
                omega
              rw [hrange_split, Finset.sum_insert (by simp; omega),
                Finset.sum_insert (by simp)]
              simp only [Nat.sub_zero, Nat.sub_self]
              ring
  refine ⟨G, fun r => posSum ⟨k₀, hk₀⟩ r, rfl, fun r => hgateDeg_sum _ r, fun r => ?_⟩
  rw [hpoly_sum_eq ⟨k₀, hk₀⟩ r, hlk₀]

end StrassenHomogenization

/-! ### Bounded-degree monomial expansion and Lemma 7.1 -/

section DepthSixAssembly

private theorem prod_X_eq_monomial_sum {K σ : Type*} [CommSemiring K] {r : ℕ} (v : Fin r → σ) :
    (∏ j : Fin r, (X (v j) : MvPolynomial σ K)) =
      monomial (∑ j : Fin r, Finsupp.single (v j) 1) 1 := by
  induction r with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem exists_listVars_of_degree {n : ℕ} :
    ∀ (k : ℕ) (ν : Fin n →₀ ℕ),
      ν.degree = k → ∃ v : Fin k → Fin n, ∑ j : Fin k, Finsupp.single (v j) 1 = ν := by
  intro k
  induction k with
  | zero =>
    intro ν hν
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    symm; ext i
    by_contra hne
    have hle : ν i ≤ ν.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (f := fun j => ν j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hne)
    have : 0 < ν i := Nat.pos_of_ne_zero hne
    omega
  | succ k ih =>
    intro ν hν
    have hne : ν ≠ 0 := by intro h0; subst h0; simp at hν
    have hex : ∃ i : Fin n, 0 < ν i := by
      by_contra hall; push Not at hall
      apply hne; ext i; exact Nat.eq_zero_of_le_zero (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    let ν' : Fin n →₀ ℕ := ν - Finsupp.single i₀ 1
    have hν_eq : ν = Finsupp.single i₀ 1 + ν' := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [ν']; omega
      · simp [ν', hj]
    have hν' : ν'.degree = k := by
      have hadd := congrArg Finsupp.degree hν_eq
      rw [map_add, Finsupp.degree_single] at hadd
      omega
    obtain ⟨v', hv'⟩ := ih ν' hν'
    refine ⟨Fin.cons i₀ v', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hv', ← hν_eq]

/-- Cardinality of `{μ : Fin n →₀ ℕ | μ.degree = r}` is at most `(n + 1) ^ r`. -/
private theorem card_support_le_pow_of_isHomogeneous {K : Type*} [CommSemiring K] {n r : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous r) :
    P.support.card ≤ (n + 1) ^ r := by
  classical
  have hdeg_of_mem : ∀ {μ : Fin n →₀ ℕ}, μ ∈ P.support → μ.degree = r := fun {μ} hμ => by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hμ)
  have hex : ∀ μ : P.support, ∃ v : Fin r → Fin n, ∑ j : Fin r, Finsupp.single (v j) 1 = μ.1 :=
    fun μ => exists_listVars_of_degree r μ.1 (hdeg_of_mem μ.2)
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro μ₁ μ₂ h
    apply Subtype.ext
    rw [← hf μ₁, ← hf μ₂, h]
  have hle : P.support.card ≤ Fintype.card (Fin r → Fin n) := by
    have h1 := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_coe] using h1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle.trans (Nat.pow_le_pow_left (Nat.le_succ n) r)

/-- Every homogeneous polynomial `P` of degree `r` in `Fin n` variables is a sum of at most
`(n + 1) ^ r` monomials of exact arity `r`. -/
private theorem exists_monomial_decomp_of_isHomogeneous {K : Type*} [CommSemiring K] {n r : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous r) :
    ∃ (T : ℕ) (coeff : Fin T → K) (vars : Fin T → Fin r → Fin n),
      T ≤ (n + 1) ^ r ∧
      P = ∑ i : Fin T, C (coeff i) * ∏ j : Fin r, X (vars i j) := by
  classical
  have hmon : ∀ μ ∈ P.support, ∃ v : Fin r → Fin n,
      monomial μ (P.coeff μ) = C (P.coeff μ) * ∏ j : Fin r, X (v j) := by
    intro μ hμ
    have hwt : μ.degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hμ)
    obtain ⟨v, hv⟩ := exists_listVars_of_degree r μ hwt
    refine ⟨v, ?_⟩
    rw [prod_X_eq_monomial_sum, hv, MvPolynomial.C_mul_monomial, mul_one]
  let e : Fin P.support.card ≃ P.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P.support)).symm
  choose vFun hvFun using hmon
  refine ⟨P.support.card, fun i => P.coeff (e i).1, fun i => vFun (e i).1 (e i).2,
    card_support_le_pow_of_isHomogeneous hP, ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [← Finset.sum_attach P.support fun μ => monomial μ (P.coeff μ)]
  symm
  refine Fintype.sum_equiv e _ _ fun i => (hvFun (e i).1 (e i).2).symm

/-- **Quantitative depth-6 reduction (for any degree-`d` polynomial with `ComputedWithin P s`)**:
given any two scale parameters `s₁ ≥ 1` and `s₂ ≥ 1` (`2 * s₂ ≤ 2 * s₁`), produces a layered
depth-6 circuit `c'` computing `P` with all product fan-ins bounded by
`max (2 * s₂) (max (4 * (2 * s₁ / s₂) + 1) (4 * (d / s₁) + 1))` and explicit size bound,
syntactically homogeneous (`IsHomogeneous d`) whenever `P.IsHomogeneous d` and component-wise
homogeneous (`IsHomogeneousLe d`) for arbitrary `P.totalDegree ≤ d`. -/
theorem exists_depthSixCircuit_of_computedWithin {K : Type*} [CommSemiring K] {n d s : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : ComputedWithin P s) (hdeg : P.totalDegree ≤ d)
    (s₁ s₂ : ℕ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    let M := s * (d + 1) * (d + 1)
    let F_max := max (2 * s₂) (max (4 * ((2 * s₁) / s₂) + 1) (4 * (d / s₁) + 1))
    ∃ c : DepthSixCircuit K (Fin n),
      c.polynomial = P ∧
      c.HasProdFanInLe F_max ∧
      c.IsHomogeneousLe d ∧
      (P.IsHomogeneous d → c.IsHomogeneous d) ∧
      c.botProd ≤ (M + 1) ^ 2 * (n + 1) ^ (2 * s₂) ∧
      c.botSum ≤ (M + 1) ^ 2 ∧
      (∀ b : Fin c.botSum, c.botSumArity b ≤ (n + 1) ^ (2 * s₂)) ∧
      c.midProd ≤ (M + 1) ^ 2 * (M + 1) ^ (3 * ((2 * s₁) / s₂)) ∧
      c.midSum ≤ (M + 1) ^ 2 ∧
      (∀ e : Fin c.midSum, c.midSumArity e ≤ (M + 1) ^ (3 * ((2 * s₁) / s₂))) ∧
      c.upperProd ≤ (d + 1) * (M + 1) ^ (3 * (d / s₁)) := by
  classical
  intro M F_max
  obtain ⟨G, root, hGM, hroot_deg, hroot_poly⟩ := exists_homDag_of_computedWithin hP d
  let _ : Fintype (HomAtom G) := HomAtom.instFintype G
  set A := Fintype.card (HomAtom G)
  have hA_le : A ≤ (M + 1) ^ 2 := by
    have := HomAtom.card_le G
    rwa [hGM] at this
  let eAtom : Fin A ≃ HomAtom G := (Fintype.equivFin (HomAtom G)).symm
  -- Layer 1 & 2: expand every `HomAtom G` of degree `≤ 2 * s₂` into monomials (else 0 terms).
  have hbot_ex : ∀ b : Fin A,
      ∃ (T : ℕ) (coeff : Fin T → K) (vars : Fin T → Fin (eAtom b).deg → Fin n),
        T ≤ (n + 1) ^ (2 * s₂) ∧
        ((eAtom b).deg ≤ 2 * s₂ →
          (eAtom b).poly = ∑ i : Fin T, C (coeff i) * ∏ j : Fin (eAtom b).deg, X (vars i j)) := by
    intro b
    by_cases hle : (eAtom b).deg ≤ 2 * s₂
    · obtain ⟨T, coeff, vars, hT, heq⟩ :=
        exists_monomial_decomp_of_isHomogeneous (eAtom b).isHomogeneous_poly
      exact ⟨T, coeff, vars, hT.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hle), fun _ => heq⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun h => absurd h hle⟩
  choose botT botC botV hbotT_le hbot_eq using hbot_ex
  let botTot : ℕ := ∑ b : Fin A, botT b
  let botEquiv : (Σ b : Fin A, Fin (botT b)) ≃ Fin botTot := finSigmaFinEquiv
  have hbotTot_le : botTot ≤ (M + 1) ^ 2 * (n + 1) ^ (2 * s₂) := by
    calc botTot ≤ ∑ _b : Fin A, (n + 1) ^ (2 * s₂) := Finset.sum_le_sum fun b _ => hbotT_le b
      _ = A * (n + 1) ^ (2 * s₂) := by simp
      _ ≤ (M + 1) ^ 2 * (n + 1) ^ (2 * s₂) := Nat.mul_le_mul_right _ hA_le
  -- Layer 3 & 4: decompose every `HomAtom G` of degree `≤ 2 * s₁` at scale `s₂`.
  have hmid_ex : ∀ e : Fin A,
      ∃ dmid : HomProdDecomp G (eAtom e).deg (2 * s₂),
        ((eAtom e).deg ≤ 2 * s₁ → dmid.polynomial = (eAtom e).poly) ∧
        dmid.numTerms ≤ (M + 1) ^ (3 * ((2 * s₁) / s₂)) ∧
        ∀ i, dmid.arity i ≤ 4 * ((2 * s₁) / s₂) + 1 := by
    intro e
    by_cases hle : (eAtom e).deg ≤ 2 * s₁
    · cases ha : eAtom e with
      | gate u =>
        obtain ⟨dm, hdmp, hdmT, hdmF⟩ := (G.exists_homProdDecomp s₂ hs₂ (G.deg u)).1 u rfl
        have hdiv : G.deg u / s₂ ≤ (2 * s₁) / s₂ := by
          have : G.deg u ≤ 2 * s₁ := by simpa [ha, HomAtom.deg_gate] using hle
          exact Nat.div_le_div_right this
        refine ⟨dm, fun _ => hdmp, ?_, fun i => ?_⟩
        · rw [hGM] at hdmT
          refine hdmT.trans (Nat.pow_le_pow_right (by omega) ?_)
          split_ifs <;> omega
        · have h1 := hdmF i; split_ifs at h1 <;> omega
      | quot u v =>
        by_cases hvu : G.deg v ≤ G.deg u
        · obtain ⟨dm, hdmp, hdmT, hdmF⟩ :=
            (G.exists_homProdDecomp s₂ hs₂ (G.deg u - G.deg v)).2 u v hvu rfl
          have hdiv : (G.deg u - G.deg v) / s₂ ≤ (2 * s₁) / s₂ := by
            have : G.deg u - G.deg v ≤ 2 * s₁ := by simpa [ha, HomAtom.deg_quot] using hle
            exact Nat.div_le_div_right this
          refine ⟨dm, fun _ => hdmp, ?_, fun i => ?_⟩
          · rw [hGM] at hdmT
            refine hdmT.trans (Nat.pow_le_pow_right (by omega) ?_)
            split_ifs <;> omega
          · have h1 := hdmF i; split_ifs at h1 <;> omega
        · refine ⟨HomProdDecomp.zero _ (2 * s₂), fun _ => ?_, Nat.zero_le _, fun i => Fin.elim0 i⟩
          rw [HomProdDecomp.polynomial_zero, HomAtom.poly_quot, G.quotPoly_of_deg_lt (by omega)]
    · exact ⟨HomProdDecomp.zero _ (2 * s₂), fun h => absurd h hle, Nat.zero_le _,
        fun i => Fin.elim0 i⟩
  choose midD hmid_eq hmidT_le hmidF_le using hmid_ex
  let midTot : ℕ := ∑ e : Fin A, (midD e).numTerms
  let midEquiv : (Σ e : Fin A, Fin (midD e).numTerms) ≃ Fin midTot := finSigmaFinEquiv
  have hmidTot_le : midTot ≤ (M + 1) ^ 2 * (M + 1) ^ (3 * ((2 * s₁) / s₂)) := by
    calc midTot ≤ ∑ _e : Fin A, (M + 1) ^ (3 * ((2 * s₁) / s₂)) :=
          Finset.sum_le_sum fun e _ => hmidT_le e
      _ = A * (M + 1) ^ (3 * ((2 * s₁) / s₂)) := by simp
      _ ≤ (M + 1) ^ 2 * (M + 1) ^ (3 * ((2 * s₁) / s₂)) := Nat.mul_le_mul_right _ hA_le
  -- Layer 5 & 6: decompose each `root r` (`r ≤ d`) at scale `s₁`; keep only `r = d` if homogeneous!
  have htop_ex : ∀ r : Fin (d + 1),
      ∃ dtop : HomProdDecomp G r.1 (2 * s₁),
        dtop.polynomial = G.poly (root r) ∧
        dtop.numTerms ≤ (M + 1) ^ (3 * (d / s₁)) ∧
        ∀ i, dtop.arity i ≤ 4 * (d / s₁) + 1 := by
    intro r
    obtain ⟨dt, hdtp, hdtT, hdtF⟩ :=
      (G.exists_homProdDecomp s₁ hs₁ r.1).1 (root r) (hroot_deg r)
    have hdiv : r.1 / s₁ ≤ d / s₁ := Nat.div_le_div_right (Nat.lt_succ_iff.mp r.2)
    refine ⟨dt, hdtp, ?_, fun i => ?_⟩
    · rw [hGM] at hdtT
      refine hdtT.trans (Nat.pow_le_pow_right (by omega) ?_)
      split_ifs <;> omega
    · have h1 := hdtF i; split_ifs at h1 <;> omega
  choose topD htop_eq htopT_le htopF_le using htop_ex
  let topTot : ℕ := ∑ r : Fin (d + 1), (topD r).numTerms
  let topEquiv : (Σ r : Fin (d + 1), Fin (topD r).numTerms) ≃ Fin topTot := finSigmaFinEquiv
  have htopTot_le : topTot ≤ (d + 1) * (M + 1) ^ (3 * (d / s₁)) := by
    calc topTot ≤ ∑ _r : Fin (d + 1), (M + 1) ^ (3 * (d / s₁)) :=
          Finset.sum_le_sum fun r _ => htopT_le r
      _ = (d + 1) * (M + 1) ^ (3 * (d / s₁)) := by simp
  -- Zero out non-`d` components whenever `P.IsHomogeneous d` so `IsHomogeneous d` holds!
  let useComp (r : Fin (d + 1)) : K :=
    if P.IsHomogeneous d then (if r.1 = d then 1 else 0) else 1
  -- Construct the `DepthSixCircuit`.
  let c : DepthSixCircuit K (Fin n) :=
    { botProd := botTot
      botArity := fun idx =>
        if (eAtom (botEquiv.symm idx).1).deg ≤ 2 * s₂ then (eAtom (botEquiv.symm idx).1).deg else 0
      botVars := fun idx j =>
        if h : (eAtom (botEquiv.symm idx).1).deg ≤ 2 * s₂ then
          botV (botEquiv.symm idx).1 (botEquiv.symm idx).2 (Fin.cast (by simp [h]) j)
        else Fin.elim0 (Fin.cast (by simp [h]) j)
      botCoeff := fun idx => botC (botEquiv.symm idx).1 (botEquiv.symm idx).2
      botSum := A
      botSumArity := botT
      botSumInputs := fun b i => botEquiv ⟨b, i⟩
      botSumCoeff := fun _ _ => 1
      midProd := midTot
      midArity := fun idx =>
        let p := midEquiv.symm idx
        (midD p.1).arity p.2
      midInputs := fun idx j =>
        let p := midEquiv.symm idx
        eAtom.symm ((midD p.1).factors p.2 j)
      midSum := A
      midSumArity := fun e => (midD e).numTerms
      midSumInputs := fun e i => midEquiv ⟨e, i⟩
      midSumCoeff := fun _ _ => 1
      upperProd := topTot
      upperArity := fun idx =>
        let p := topEquiv.symm idx
        (topD p.1).arity p.2
      upperInputs := fun idx j =>
        let p := topEquiv.symm idx
        eAtom.symm ((topD p.1).factors p.2 j)
      outCoeff := fun idx => useComp (topEquiv.symm idx).1 }
  -- Helper lemmas evaluating `c` at `botEquiv p` and `midEquiv p` via `subst`.
  have hbotProd_at : ∀ (idx : Fin botTot) (q : Σ b : Fin A, Fin (botT b)),
      botEquiv.symm idx = q →
      c.botProdPoly idx =
        C (botC q.1 q.2) *
          ∏ j : Fin (if (eAtom q.1).deg ≤ 2 * s₂ then (eAtom q.1).deg else 0),
            X (if h : (eAtom q.1).deg ≤ 2 * s₂ then botV q.1 q.2 (Fin.cast (by simp [h]) j)
              else Fin.elim0 (Fin.cast (by simp [h]) j)) := by
    intro idx q hq; subst hq; rfl
  have hbotProd_eq : ∀ (p : Σ b : Fin A, Fin (botT b)),
      c.botProdPoly (botEquiv p) =
        C (botC p.1 p.2) *
          ∏ j : Fin (if (eAtom p.1).deg ≤ 2 * s₂ then (eAtom p.1).deg else 0),
            X (if h : (eAtom p.1).deg ≤ 2 * s₂ then botV p.1 p.2 (Fin.cast (by simp [h]) j)
              else Fin.elim0 (Fin.cast (by simp [h]) j)) :=
    fun p => hbotProd_at (botEquiv p) p (botEquiv.symm_apply_apply p)
  have hmidProd_at : ∀ (idx : Fin midTot) (q : Σ e : Fin A, Fin (midD e).numTerms),
      midEquiv.symm idx = q →
      c.midProdPoly idx =
        ∏ j : Fin ((midD q.1).arity q.2),
          c.botSumPoly (eAtom.symm ((midD q.1).factors q.2 j)) := by
    intro idx q hq; subst hq; rfl
  have hmidProd_eq : ∀ (p : Σ e : Fin A, Fin (midD e).numTerms),
      c.midProdPoly (midEquiv p) =
        ∏ j : Fin ((midD p.1).arity p.2),
          c.botSumPoly (eAtom.symm ((midD p.1).factors p.2 j)) :=
    fun p => hmidProd_at (midEquiv p) p (midEquiv.symm_apply_apply p)
  have hmidDeg_at : ∀ (idx : Fin midTot) (q : Σ e : Fin A, Fin (midD e).numTerms),
      midEquiv.symm idx = q →
      (∑ i : Fin (c.midArity idx),
        if (eAtom (c.midInputs idx i)).deg ≤ 2 * s₂ then
          (eAtom (c.midInputs idx i)).deg else 0) =
      ∑ i : Fin ((midD q.1).arity q.2),
        if (eAtom (eAtom.symm ((midD q.1).factors q.2 i))).deg ≤ 2 * s₂ then
          (eAtom (eAtom.symm ((midD q.1).factors q.2 i))).deg else 0 := by
    intro idx q hq; subst hq; rfl
  have hmidDeg_eq : ∀ (p : Σ e : Fin A, Fin (midD e).numTerms),
      (∑ i : Fin (c.midArity (midEquiv p)),
        if (eAtom (c.midInputs (midEquiv p) i)).deg ≤ 2 * s₂ then
          (eAtom (c.midInputs (midEquiv p) i)).deg else 0) =
      ∑ i : Fin ((midD p.1).arity p.2),
        if (eAtom (eAtom.symm ((midD p.1).factors p.2 i))).deg ≤ 2 * s₂ then
          (eAtom (eAtom.symm ((midD p.1).factors p.2 i))).deg else 0 :=
    fun p => hmidDeg_at (midEquiv p) p (midEquiv.symm_apply_apply p)
  -- Verify layer-by-layer polynomial semantics.
  have hbotSum_eq : ∀ b : Fin A, (eAtom b).deg ≤ 2 * s₂ → c.botSumPoly b = (eAtom b).poly := by
    intro b hle
    rw [hbot_eq b hle]
    simp only [DepthSixCircuit.botSumPoly_eq_sum, c, map_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c.botProdPoly (botEquiv ⟨b, i⟩) = _
    rw [hbotProd_eq ⟨b, i⟩]
    refine congrArg (C (botC b i) * ·) ?_
    have har : (if (eAtom b).deg ≤ 2 * s₂ then (eAtom b).deg else 0) = (eAtom b).deg := by
      simp [hle]
    refine Finset.prod_bij (fun j _ => Fin.cast har j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨Fin.cast har.symm j, Finset.mem_univ _, by simp⟩) (fun j _ => ?_)
    simp [hle]
  have hmidSum_eq : ∀ e : Fin A, (eAtom e).deg ≤ 2 * s₁ → c.midSumPoly e = (eAtom e).poly := by
    intro e hle
    rw [← hmid_eq e hle, HomProdDecomp.polynomial_eq_sum]
    simp only [DepthSixCircuit.midSumPoly_eq_sum, c, map_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c.midProdPoly (midEquiv ⟨e, i⟩) = _
    rw [hmidProd_eq ⟨e, i⟩]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hdeg_le : ((midD e).factors i j).deg ≤ 2 * s₂ := (midD e).deg_le i j
    have h1 := hbotSum_eq (eAtom.symm ((midD e).factors i j)) (by simpa using hdeg_le)
    simpa using h1
  have htopTerm_at : ∀ (idx : Fin topTot) (q : Σ r : Fin (d + 1), Fin (topD r).numTerms),
      topEquiv.symm idx = q →
      C (c.outCoeff idx) * c.upperProdPoly idx =
        C (useComp q.1) *
          ∏ j : Fin ((topD q.1).arity q.2),
            c.midSumPoly (eAtom.symm ((topD q.1).factors q.2 j)) := by
    intro idx q hq; subst hq; rfl
  have htopTerm_eq : ∀ (p : Σ r : Fin (d + 1), Fin (topD r).numTerms),
      C (c.outCoeff (topEquiv p)) * c.upperProdPoly (topEquiv p) =
        C (useComp p.1) *
          ∏ j : Fin ((topD p.1).arity p.2),
            c.midSumPoly (eAtom.symm ((topD p.1).factors p.2 j)) :=
    fun p => htopTerm_at (topEquiv p) p (topEquiv.symm_apply_apply p)
  have hpoly_eq : c.polynomial = P := by
    rw [DepthSixCircuit.polynomial_eq_sum, ← Equiv.sum_comp topEquiv, Fintype.sum_sigma]
    have hsum_eq : ∑ r : Fin (d + 1), ∑ i : Fin (topD r).numTerms,
          C (c.outCoeff (topEquiv ⟨r, i⟩)) * c.upperProdPoly (topEquiv ⟨r, i⟩) =
        ∑ r : Fin (d + 1), C (useComp r) * MvPolynomial.homogeneousComponent r.1 P := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hterm_i : ∀ i : Fin (topD r).numTerms,
          C (c.outCoeff (topEquiv ⟨r, i⟩)) * c.upperProdPoly (topEquiv ⟨r, i⟩) =
          C (useComp r) * ∏ j : Fin ((topD r).arity i),
            ((topD r).factors i j).poly := by
        intro i
        rw [htopTerm_eq ⟨r, i⟩]
        refine congrArg (C (useComp r) * ·) (Finset.prod_congr rfl fun j _ => ?_)
        have hdeg_le : ((topD r).factors i j).deg ≤ 2 * s₁ := (topD r).deg_le i j
        have h1 := hmidSum_eq (eAtom.symm ((topD r).factors i j)) (by simpa using hdeg_le)
        simpa using h1
      calc ∑ i : Fin (topD r).numTerms, _
          = ∑ i : Fin (topD r).numTerms,
              C (useComp r) * ∏ j : Fin ((topD r).arity i), ((topD r).factors i j).poly :=
            Finset.sum_congr rfl fun i _ => hterm_i i
        _ = C (useComp r) * (topD r).polynomial := by
            rw [← Finset.mul_sum, HomProdDecomp.polynomial_eq_sum]
        _ = C (useComp r) * MvPolynomial.homogeneousComponent r.1 P := by
            rw [htop_eq r, hroot_poly r]
    rw [hsum_eq]
    by_cases hhom : P.IsHomogeneous d
    · simp only [useComp, hhom, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
      · simp [MvPolynomial.homogeneousComponent_eq_self hhom]
      · intro r _ hr
        have hne : r.1 ≠ d := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [useComp, hhom, ↓reduceIte, map_one, one_mul]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      rw [Fin.sum_univ_eq_sum_range (fun r => MvPolynomial.homogeneousComponent r P)]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun r hr hnot => ?_
      exact MvPolynomial.homogeneousComponent_eq_zero r P (by
        simp only [Finset.mem_range] at hr hnot; omega)
  -- Verify product fan-in bound and syntactic homogeneity.
  have hfanin : c.HasProdFanInLe F_max := by
    refine ⟨fun idx => ?_, fun idx => ?_, fun idx => ?_⟩
    · dsimp only [c, F_max]
      split_ifs with hle
      · exact hle.trans (le_max_left _ _)
      · exact Nat.zero_le _
    · exact (hmidF_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (htopF_le _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhomLe : c.IsHomogeneousLe d := by
    refine ⟨fun b => if (eAtom b).deg ≤ 2 * s₂ then (eAtom b).deg else 0,
      fun e => (eAtom e).deg, fun b j _ => ?_, fun e j _ => ?_, fun f _ => ?_⟩
    · dsimp only [c]; simp only [Equiv.symm_apply_apply]
    · change (∑ i : Fin (c.midArity (midEquiv ⟨e, j⟩)),
          if (eAtom (c.midInputs (midEquiv ⟨e, j⟩) i)).deg ≤ 2 * s₂ then
            (eAtom (c.midInputs (midEquiv ⟨e, j⟩) i)).deg else 0) = (eAtom e).deg
      rw [hmidDeg_eq ⟨e, j⟩]
      have hsum := (midD e).deg_sum j
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
      have hle := (midD e).deg_le j i
      simp [hle]
    · dsimp only [c]
      have hsum := (topD (topEquiv.symm f).1).deg_sum (topEquiv.symm f).2
      have h1 : ∑ i : Fin ((topD (topEquiv.symm f).1).arity (topEquiv.symm f).2),
          (eAtom (eAtom.symm ((topD (topEquiv.symm f).1).factors (topEquiv.symm f).2 i))).deg =
          (topEquiv.symm f).1.1 := by simpa using hsum
      rw [h1]
      exact Nat.lt_succ_iff.mp (topEquiv.symm f).1.2
  have hhomExact : P.IsHomogeneous d → c.IsHomogeneous d := by
    intro hP_hom
    refine ⟨fun b => if (eAtom b).deg ≤ 2 * s₂ then (eAtom b).deg else 0,
      fun e => (eAtom e).deg, fun b j _ => ?_, fun e j _ => ?_, fun f hf => ?_⟩
    · dsimp only [c]; simp only [Equiv.symm_apply_apply]
    · change (∑ i : Fin (c.midArity (midEquiv ⟨e, j⟩)),
          if (eAtom (c.midInputs (midEquiv ⟨e, j⟩) i)).deg ≤ 2 * s₂ then
            (eAtom (c.midInputs (midEquiv ⟨e, j⟩) i)).deg else 0) = (eAtom e).deg
      rw [hmidDeg_eq ⟨e, j⟩]
      have hsum := (midD e).deg_sum j
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
      have hle := (midD e).deg_le j i
      simp [hle]
    · dsimp only [c, useComp] at hf ⊢
      simp only [hP_hom, ↓reduceIte] at hf
      have hrd : (topEquiv.symm f).1.1 = d := by
        by_contra hne; exact hf (by simp [hne])
      have hsum := (topD (topEquiv.symm f).1).deg_sum (topEquiv.symm f).2
      simpa [hrd] using hsum
  exact ⟨c, hpoly_eq, hfanin, hhomLe, hhomExact, hbotTot_le, hA_le, hbotT_le, hmidTot_le, hA_le,
    hmidT_le, htopTot_le⟩

/-- **Lemma 7.1** (`main.tex:749-755`): for any polynomial-size / polynomial-variable exponents
(`n ≤ C_n * d ^ c_n`, `s ≤ C_s * d ^ c_s`), there exist explicit constants `A, B > 0` such that for
every commutative semiring `K`, every `d ≥ 2`, and every polynomial `P : MvPolynomial (Fin n) K` of
degree `≤ d` with `ComputedWithin P s`, there exists a depth-6 circuit `c` computing `P` (strictly
homogeneous `c.IsHomogeneous d` whenever `P.IsHomogeneous d`, and `c.IsHomogeneousLe d` in
general) satisfying `c.size ≤ exp(A * d^(1/3) * log d)` and all product fan-ins
`≤ ⌈B * d^(1/3)⌉`. -/
theorem depth_six_reduction_poly (C_n c_n C_s c_s : ℕ) (hCn : 1 ≤ C_n) (hCs : 1 ≤ C_s) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (K : Type*) [CommSemiring K] {d n s : ℕ} {P : MvPolynomial (Fin n) K},
        2 ≤ d →
        n ≤ C_n * d ^ c_n →
        s ≤ C_s * d ^ c_s →
        ComputedWithin P s →
        P.totalDegree ≤ d →
        ∃ c : DepthSixCircuit K (Fin n),
          c.polynomial = P ∧
          c.IsHomogeneousLe d ∧
          (P.IsHomogeneous d → c.IsHomogeneous d) ∧
          c.HasProdFanInLe (Nat.ceil (B * (d : ℝ) ^ ((1 : ℝ) / 3))) ∧
          (c.size : ℝ) ≤ Real.exp (A * (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (d : ℝ)) := by
  set E_exp : ℕ := max c_n c_s + 4
  set K_const : ℕ := max C_n C_s + 4
  set B : ℝ := 33
  set A : ℝ := 50 * ((E_exp : ℝ) + (K_const : ℝ) + 4)
  refine ⟨A, B, by positivity, by positivity, ?_⟩
  intro K _ d n s P hd hn hs hcomp hdeg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set t : ℝ := (d : ℝ) ^ ((1 : ℝ) / 3)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by norm_num)
  have ht3 : t ^ 3 = (d : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    norm_num
  set s₂ : ℕ := Nat.floor t
  have hs₂_pos : 1 ≤ s₂ := Nat.le_floor (by exact_mod_cast ht_ge1)
  have hs₂_le : (s₂ : ℝ) ≤ t := Nat.floor_le (by positivity)
  have ht_lt : t < (s₂ : ℝ) + 1 := Nat.lt_floor_add_one t
  have ht_le_2s2 : t ≤ 2 * (s₂ : ℝ) := by
    have : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂_pos
    linarith
  set s₁ : ℕ := s₂ ^ 2
  have hs₁_pos : 1 ≤ s₁ := Nat.one_le_pow 2 s₂ hs₂_pos
  obtain ⟨c, hcpoly, hcfan, hchomLe, hchom, hbotP, hbotS, _, hmidP, hmidS, _, hupP⟩ :=
    exists_depthSixCircuit_of_computedWithin hcomp hdeg s₁ s₂ hs₁_pos hs₂_pos
  -- Bound `d / s₁ ≤ 8 * s₂`.
  have hd_div_s1 : d / s₁ ≤ 8 * s₂ := by
    have hd_le_8 : (d : ℝ) ≤ ((8 * s₂ * s₁ : ℕ) : ℝ) := by
      push_cast [s₁]
      calc (d : ℝ) = t ^ 3 := ht3.symm
        _ ≤ (2 * (s₂ : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) ht_le_2s2 3
        _ = 8 * (s₂ : ℝ) * (s₂ : ℝ) ^ 2 := by ring
    have hd_nat : d ≤ 8 * s₂ * s₁ := by exact_mod_cast hd_le_8
    exact Nat.div_le_of_le_mul (by linarith)
  have h2s1_div_s2 : (2 * s₁) / s₂ ≤ 2 * s₂ := by
    have : 2 * s₁ = (2 * s₂) * s₂ := by dsimp only [s₁]; ring
    rw [this, Nat.mul_div_cancel _ hs₂_pos]
  -- Check `F_max ≤ ⌈33 * t⌉`.
  have hfan_le : max (2 * s₂) (max (4 * ((2 * s₁) / s₂) + 1) (4 * (d / s₁) + 1)) ≤
      Nat.ceil (B * t) := by
    have h1 : 4 * (d / s₁) + 1 ≤ 33 * s₂ := by omega
    have h2 : 4 * ((2 * s₁) / s₂) + 1 ≤ 33 * s₂ := by omega
    have h3 : 2 * s₂ ≤ 33 * s₂ := by omega
    have hmax : max (2 * s₂) (max (4 * ((2 * s₁) / s₂) + 1) (4 * (d / s₁) + 1)) ≤ 33 * s₂ :=
      max_le h3 (max_le h2 h1)
    have hceil : 33 * s₂ ≤ Nat.ceil (B * t) := by
      have h1 : ((33 * s₂ : ℕ) : ℝ) ≤ B * t := by
        push_cast [B]
        exact mul_le_mul_of_nonneg_left hs₂_le (by norm_num)
      have h2 : ((33 * s₂ : ℕ) : ℝ) ≤ (Nat.ceil (B * t) : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    exact hmax.trans hceil
  -- Bound `M + 1` and `n + 1` by `d ^ (E_exp + K_const + 2)`.
  set M := s * (d + 1) * (d + 1)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hbase_le : ∀ x : ℕ, x ≤ K_const * d ^ E_exp →
      ((x : ℕ) : ℝ) ≤ (d : ℝ) ^ (E_exp + K_const) := by
    intro x hx
    have hK_le : (K_const : ℝ) ≤ (d : ℝ) ^ K_const := by
      have h2K : (K_const : ℝ) ≤ (2 : ℝ) ^ K_const := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K_const)).le
      exact h2K.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) K_const)
    calc (x : ℝ) ≤ (K_const : ℝ) * (d : ℝ) ^ E_exp := by exact_mod_cast hx
      _ ≤ (d : ℝ) ^ K_const * (d : ℝ) ^ E_exp :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (d : ℝ) ^ (E_exp + K_const) := by rw [← pow_add, add_comm]
  have hM1_le : M + 1 ≤ K_const * d ^ E_exp := by
    have hd1 : d + 1 ≤ 2 * d := by omega
    have hcs : c_s + 2 ≤ E_exp := by dsimp only [E_exp]; omega
    have hCs' : C_s * 4 + 1 ≤ K_const * 4 := by dsimp only [K_const]; omega
    have h1 : M ≤ C_s * d ^ c_s * (2 * d) * (2 * d) := by
      dsimp only [M]
      exact Nat.mul_le_mul (Nat.mul_le_mul hs hd1) hd1
    have h2 : C_s * d ^ c_s * (2 * d) * (2 * d) = (4 * C_s) * d ^ (c_s + 2) := by ring
    have h3 : 4 * C_s ≤ K_const * d ^ 2 := by
      have hd2 : 4 ≤ d ^ 2 := by nlinarith
      have hCK : C_s ≤ K_const := by dsimp only [K_const]; omega
      calc 4 * C_s = C_s * 4 := by ring
        _ ≤ K_const * d ^ 2 := Nat.mul_le_mul hCK hd2
    have h4 : M ≤ K_const * d ^ (c_s + 4) := by
      calc M ≤ (4 * C_s) * d ^ (c_s + 2) := h2 ▸ h1
        _ ≤ (K_const * d ^ 2) * d ^ (c_s + 2) := Nat.mul_le_mul_right _ h3
        _ = K_const * d ^ (c_s + 4) := by ring
    have h5 : c_s + 4 ≤ E_exp := by dsimp only [E_exp]; omega
    have h6 : M ≤ (K_const - 1) * d ^ E_exp + d ^ E_exp := by
      have : K_const * d ^ (c_s + 4) ≤ K_const * d ^ E_exp :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h5)
      have hK1 : 1 ≤ K_const := by dsimp only [K_const]; omega
      calc M ≤ K_const * d ^ E_exp := h4.trans this
        _ = (K_const - 1 + 1) * d ^ E_exp := by rw [Nat.sub_add_cancel hK1]
        _ = (K_const - 1) * d ^ E_exp + d ^ E_exp := by ring
    -- Bound `M + 1 ≤ (4 * C_s + 1) * d ^ (c_s + 2)` and `4 * C_s + 1 ≤ K_const * d^2`.
    have hd_pow : 1 ≤ d ^ E_exp := Nat.one_le_pow _ _ (by omega)
    have h4C1 : 4 * C_s + 1 ≤ K_const * d ^ 2 := by
      have hd2 : 4 ≤ d ^ 2 := by nlinarith
      have hCK : C_s + 1 ≤ K_const := by dsimp only [K_const]; omega
      calc 4 * C_s + 1 ≤ (C_s + 1) * 4 := by omega
        _ ≤ K_const * d ^ 2 := Nat.mul_le_mul hCK hd2
    have hM1 : M + 1 ≤ (4 * C_s + 1) * d ^ (c_s + 2) := by
      have hpow1 : 1 ≤ d ^ (c_s + 2) := Nat.one_le_pow _ _ (by omega)
      have := h2 ▸ h1
      calc M + 1 ≤ (4 * C_s) * d ^ (c_s + 2) + d ^ (c_s + 2) := Nat.add_le_add this hpow1
        _ = (4 * C_s + 1) * d ^ (c_s + 2) := by ring
    calc M + 1 ≤ (K_const * d ^ 2) * d ^ (c_s + 2) :=
          hM1.trans (Nat.mul_le_mul_right _ h4C1)
      _ = K_const * d ^ (c_s + 4) := by ring
      _ ≤ K_const * d ^ E_exp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h5)
  have hn1_le : n + 1 ≤ K_const * d ^ E_exp := by
    have hpow1 : 1 ≤ d ^ c_n := Nat.one_le_pow _ _ (by omega)
    have hCK : C_n + 1 ≤ K_const := by dsimp only [K_const]; omega
    have hc : c_n ≤ E_exp := by dsimp only [E_exp]; omega
    calc n + 1 ≤ C_n * d ^ c_n + d ^ c_n := Nat.add_le_add hn hpow1
      _ = (C_n + 1) * d ^ c_n := by ring
      _ ≤ K_const * d ^ E_exp := Nat.mul_le_mul hCK (Nat.pow_le_pow_right (by omega) hc)
  -- Bound each of the 5 layer counts by `(d : ℝ) ^ (30 * s₂ * (E_exp + K_const))`.
  set P_exp : ℕ := E_exp + K_const
  have hM1R : ((M + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ P_exp := hbase_le (M + 1) hM1_le
  have hn1R : ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ P_exp := hbase_le (n + 1) hn1_le
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlayer_bound : ∀ k : ℕ, k ≤ 30 * s₂ →
      ((M + 1 : ℕ) : ℝ) ^ k ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
    intro k hk
    calc ((M + 1 : ℕ) : ℝ) ^ k ≤ ((d : ℝ) ^ P_exp) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R k
      _ = (d : ℝ) ^ (k * P_exp) := by rw [← pow_mul, mul_comm]
      _ ≤ (d : ℝ) ^ (30 * s₂ * P_exp) :=
          pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right P_exp hk)
  have hbotP_R : (c.botProd : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
    calc (c.botProd : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (2 * s₂) := by
          exact_mod_cast hbotP
      _ ≤ ((d : ℝ) ^ P_exp) ^ 2 * ((d : ℝ) ^ P_exp) ^ (2 * s₂) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R 2)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hn1R (2 * s₂)) (by positivity) (by positivity)
      _ = (d : ℝ) ^ ((2 + 2 * s₂) * P_exp) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ (d : ℝ) ^ (30 * s₂ * P_exp) :=
          pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right P_exp (by omega))
  have hbotS_R : (c.botSum : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) :=
    (show (c.botSum : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 by exact_mod_cast hbotS).trans
      (hlayer_bound 2 (by omega))
  have hmidP_R : (c.midProd : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
    have h1 : (c.midProd : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (2 + 3 * ((2 * s₁) / s₂)) := by
      have : c.midProd ≤ (M + 1) ^ (2 + 3 * ((2 * s₁) / s₂)) := by
        simpa [pow_add] using hmidP
      exact_mod_cast this
    exact h1.trans (hlayer_bound _ (by omega))
  have hmidS_R : (c.midSum : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) :=
    (show (c.midSum : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 by exact_mod_cast hmidS).trans
      (hlayer_bound 2 (by omega))
  have hupP_R : (c.upperProd : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d + 1 ≤ d ^ 2 := by
        calc d + 1 ≤ d + d := by omega
          _ = 2 * d := by ring
          _ ≤ d * d := Nat.mul_le_mul_right d hd
          _ = d ^ 2 := by ring
      exact_mod_cast this
    calc (c.upperProd : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (3 * (d / s₁)) := by
          exact_mod_cast hupP
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ P_exp) ^ (3 * (d / s₁)) :=
          mul_le_mul hd1_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R _) (by positivity)
            (by positivity)
      _ = (d : ℝ) ^ (2 + 3 * (d / s₁) * P_exp) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
          refine pow_le_pow_right₀ (by linarith) ?_
          have hP1 : 2 ≤ P_exp := by dsimp only [P_exp, E_exp, K_const]; omega
          have h1 : 3 * (d / s₁) ≤ 24 * s₂ := by omega
          calc 2 + 3 * (d / s₁) * P_exp ≤ P_exp + 24 * s₂ * P_exp :=
                Nat.add_le_add hP1 (Nat.mul_le_mul_right P_exp h1)
            _ = (1 + 24 * s₂) * P_exp := by ring
            _ ≤ 30 * s₂ * P_exp := Nat.mul_le_mul_right P_exp (by omega)
  have hsize_le : (c.size : ℝ) ≤ Real.exp (A * t * Real.log (d : ℝ)) := by
    have hsum : (c.size : ℝ) ≤ 6 * (d : ℝ) ^ (30 * s₂ * P_exp) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := one_le_pow₀ (by linarith)
      simp only [DepthSixCircuit.size_eq_add, Nat.cast_add, Nat.cast_one]
      linarith
    have h6_le : (6 : ℝ) ≤ (d : ℝ) ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hd_ge2 3
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hpow : (c.size : ℝ) ≤ (d : ℝ) ^ (3 + 30 * s₂ * P_exp) := by
      calc (c.size : ℝ) ≤ 6 * (d : ℝ) ^ (30 * s₂ * P_exp) := hsum
        _ ≤ (d : ℝ) ^ 3 * (d : ℝ) ^ (30 * s₂ * P_exp) :=
            mul_le_mul_of_nonneg_right h6_le (by positivity)
        _ = (d : ℝ) ^ (3 + 30 * s₂ * P_exp) := (pow_add _ _ _).symm
    refine hpow.trans ?_
    conv_lhs => rw [← Real.exp_log hd_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right ?_ hlogd_pos.le
    push_cast [P_exp, A]
    have hmul : (s₂ : ℝ) * ((E_exp : ℝ) + (K_const : ℝ)) ≤ t * ((E_exp : ℝ) + (K_const : ℝ)) :=
      mul_le_mul_of_nonneg_right hs₂_le (by positivity)
    have h1 : (3 : ℝ) ≤ 50 * 4 * t := by linarith
    have h2 : 30 * ((s₂ : ℝ) * ((E_exp : ℝ) + (K_const : ℝ))) ≤
        50 * (((E_exp : ℝ) + (K_const : ℝ)) * t) := by
      have hnn : 0 ≤ t * ((E_exp : ℝ) + (K_const : ℝ)) := by positivity
      linarith
    linarith
  exact ⟨c, hcpoly, hchomLe, hchom,
    ⟨fun a => (hcfan.1 a).trans hfan_le, fun p => (hcfan.2.1 p).trans hfan_le,
      fun f => (hcfan.2.2 f).trans hfan_le⟩,
    hsize_le⟩

end DepthSixAssembly

end Papers.arxiv_1507_00177
