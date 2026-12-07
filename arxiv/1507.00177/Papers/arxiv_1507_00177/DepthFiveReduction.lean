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

public import Papers.arxiv_1507_00177.Defs
public import Papers.arxiv_1507_00177.DepthSixReduction

import Papers.arxiv_1507_00177.DepthThreeReduction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth reduction to non-homogeneous depth-5 circuits (Lemma 7.2)

This module proves **Lemma 7.2** (Section 7.5, `main.tex:764-770`) of Kumar and Saptharishi
(`arXiv:1507.00177v1`) unconditionally under standard Lean axioms over every field `F` of
characteristic zero, combining `exists_depthSixCircuit_of_computedWithin` with the GKKS13b-style
depth-4 to depth-3 reduction and Lagrange field descent from `DepthThreeReduction`.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Cslib.Circuits.Arithmetic

/-! ### Depth-4 to depth-3 reduction over `F` and Lemma 7.2 -/

section DepthFiveAssembly

/-- **GKKS13b depth-4 to depth-3 reduction over any characteristic-zero field `F`**: reduces every
middle sum gate `c.midSumPoly e` of a `DepthSixCircuit F (Fin n)` with bounded middle/bottom
product fan-ins `a, b` (`1 ≤ b`) and sum fan-ins `S_mid, S_bot` to a `DepthThreeRep F (Fin n)`
with term degrees bounded by `a * b * R`. -/
private theorem exists_depthThree_of_midSumPoly {F : Type*} [Field F] [CharZero F]
    {n a b S_mid S_bot : ℕ} (hb : 1 ≤ b)
    (c : DepthSixCircuit F (Fin n))
    (ha : ∀ p : Fin c.midProd, c.midArity p ≤ a)
    (hbot : ∀ k : Fin c.botProd, c.botArity k ≤ b)
    (hSmid : ∀ e : Fin c.midSum, c.midSumArity e ≤ S_mid)
    (hSbot : ∀ g : Fin c.botSum, c.botSumArity g ≤ S_bot)
    (e : Fin c.midSum) :
    let R := a * max S_bot 1 * 2 ^ b
    ∃ D : DepthThreeRep F (Fin n),
      D.polynomial = c.midSumPoly e ∧
      D.numTerms ≤ ((a * b * R + 1) * (2 * b) + 1) *
        (S_mid * 2 ^ a * ((a + 1) * (a * b * R + 1))) ∧
      ∀ i : Fin D.numTerms, (D.terms i).deg ≤ a * b * R := by
  classical
  intro R
  obtain ⟨p, hp_monic, hp_irr, hp_dvd, hp_deg_pos, hp_deg_le⟩ :=
    exists_monic_irreducible_dvd_cyclotomic F b hb
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let K := AdjoinRoot p
  -- Step 1: Express every bottom product gate `C coeff * c.botProdPoly k` (and constant `1`) as a
  -- product of `b` affine linear forms over `F`.
  let padMonomial (coeff : F) (k : Fin c.botProd) : Fin b → AffineForm F (Fin n) := fun l =>
    if hl0 : l.1 = 0 then
      if h0 : 0 < c.botArity k then affineVar (coeff * c.botCoeff k) (c.botVars k ⟨0, h0⟩)
      else affineConst (coeff * c.botCoeff k)
    else
      if hl : l.1 < c.botArity k then affineVar 1 (c.botVars k ⟨l.1, hl⟩)
      else affineConst 1
  have hpadMonomial_poly : ∀ (coeff : F) (k : Fin c.botProd),
      (∏ l : Fin b, (padMonomial coeff k l).polynomial) = C coeff * c.botProdPoly k := by
    intro coeff k
    have hk_le : c.botArity k ≤ b := hbot k
    rw [DepthSixCircuit.botProdPoly_eq_mul_prod, ← mul_assoc, ← map_mul]
    by_cases h0 : c.botArity k = 0
    · rw [Finset.prod_eq_single (⟨0, hb⟩ : Fin b)]
      · simp [padMonomial, h0, affineConst_polynomial]
      · intro l _ hl
        have hne0 : l.1 ≠ 0 := fun h => hl (Fin.ext h)
        simp [padMonomial, hne0, h0, affineConst_polynomial]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0' : 0 < c.botArity k := Nat.pos_of_ne_zero h0
      have hsplit : (∏ l : Fin b, (padMonomial coeff k l).polynomial) =
          ∏ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < c.botArity k),
            (padMonomial coeff k l).polynomial := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
        have hge : ¬ l.1 < c.botArity k := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        have hne0 : l.1 ≠ 0 := by omega
        simp [padMonomial, hne0, hge, affineConst_polynomial]
      rw [hsplit]
      have hbij : (∏ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < c.botArity k),
            (padMonomial coeff k l).polynomial) =
          ∏ l : Fin (c.botArity k),
            (if l.1 = 0 then C (coeff * c.botCoeff k) * X (c.botVars k l)
              else X (c.botVars k l)) := by
        refine Finset.prod_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro l₁ _ l₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro l _
          exact ⟨⟨l.1, l.2.trans_le hk_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, by ext; rfl⟩
        · intro l hl
          have hlt := (Finset.mem_filter.mp hl).2
          by_cases hl0 : l.1 = 0
          · simp [padMonomial, hl0, h0', affineVar_polynomial]
          · simp [padMonomial, hl0, hlt, affineVar_polynomial]
      rw [hbij]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, h0'⟩ : Fin (c.botArity k)))]
      conv_rhs =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, h0'⟩ : Fin (c.botArity k)))]
      simp only [↓reduceIte, mul_assoc]
      refine congrArg (fun p => C (coeff * c.botCoeff k) * (X (c.botVars k ⟨0, h0'⟩) * p)) ?_
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne0 : l.1 ≠ 0 := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
      simp only [hne0, ↓reduceIte]
  -- Step 2: Express every padded factor of a middle product `p_m : Fin c.midProd` at index
  -- `i : Fin a` as a sum of `S_bot' := max S_bot 1` products of `b` affine linear forms.
  let S_bot' : ℕ := max S_bot 1
  let factorAffines (p_m : Fin c.midProd) (i : Fin a) (t : Fin S_bot') :
      Fin b → AffineForm F (Fin n) :=
    if hi : i.1 < c.midArity p_m then
      let g := c.midInputs p_m ⟨i.1, hi⟩
      if ht : t.1 < c.botSumArity g then
        padMonomial (c.botSumCoeff g ⟨t.1, ht⟩) (c.botSumInputs g ⟨t.1, ht⟩)
      else fun _ => affineConst 0
    else
      if t.1 = 0 then fun _ => affineConst 1 else fun _ => affineConst 0
  let paddedFactorPoly (p_m : Fin c.midProd) (i : Fin a) : MvPolynomial (Fin n) F :=
    if hi : i.1 < c.midArity p_m then c.botSumPoly (c.midInputs p_m ⟨i.1, hi⟩) else 1
  have hfactorAffines_sum : ∀ (p_m : Fin c.midProd) (i : Fin a),
      (∑ t : Fin S_bot', ∏ l : Fin b, (factorAffines p_m i t l).polynomial) =
        paddedFactorPoly p_m i := by
    intro p_m i
    dsimp only [paddedFactorPoly]
    by_cases hi : i.1 < c.midArity p_m
    · simp only [hi, ↓reduceDIte, DepthSixCircuit.botSumPoly_eq_sum]
      let g := c.midInputs p_m ⟨i.1, hi⟩
      have hg_le : c.botSumArity g ≤ S_bot' := (hSbot g).trans (le_max_left _ _)
      have hflt : (∑ t : Fin S_bot', ∏ l : Fin b, (factorAffines p_m i t l).polynomial) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin S_bot' => t.1 < c.botSumArity g),
            ∏ l : Fin b, (factorAffines p_m i t l).polynomial := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
        have hge : ¬ t.1 < c.botSumArity g := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hb⟩ : Fin b)) ?_
        simp [factorAffines, hi, g, hge, affineConst_polynomial]
      rw [hflt]
      refine Finset.sum_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro t _
        exact ⟨⟨t.1, t.2.trans_le hg_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩,
          by ext; rfl⟩
      · intro t ht
        have hlt : t.1 < c.botSumArity (c.midInputs p_m ⟨i.1, hi⟩) := (Finset.mem_filter.mp ht).2
        simp only [factorAffines, hi, hlt, ↓reduceDIte]
        exact hpadMonomial_poly _ _
    · simp only [hi, ↓reduceDIte]
      have hSpos : 0 < S_bot' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      rw [Finset.sum_eq_single (⟨0, hSpos⟩ : Fin S_bot')]
      · simp [factorAffines, hi, affineConst_polynomial]
      · intro t _ ht
        have hne0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hb⟩ : Fin b)) ?_
        simp [factorAffines, hi, hne0, affineConst_polynomial]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmidProd_eq : ∀ p_m : Fin c.midProd,
      c.midProdPoly p_m = ∏ i : Fin a, paddedFactorPoly p_m i := by
    intro p_m
    rw [DepthSixCircuit.midProdPoly_eq_prod]
    have hma : c.midArity p_m ≤ a := ha p_m
    have hflt : (∏ i : Fin a, paddedFactorPoly p_m i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin a => i.1 < c.midArity p_m),
          paddedFactorPoly p_m i := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      have hge : ¬ i.1 < c.midArity p_m := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [paddedFactorPoly, hge]
    rw [hflt]
    symm
    refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro i _
      exact ⟨⟨i.1, i.2.trans_le hma⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, by ext; rfl⟩
    · intro i hi
      simp [paddedFactorPoly, (Finset.mem_filter.mp hi).2]
  -- Step 3: For each `(j, ε)` where `j : Fin (c.midSumArity e)` and `ε : Fin a → Bool`, convert
  -- `(∑ i, sgn (ε i) * paddedFactorPoly p_j i) ^ a` into a `DepthThreeRep K (Fin n)`.
  let eB : Fin (2 ^ b) ≃ (Fin b → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eA : Fin (2 ^ a) ≃ (Fin a → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin R ≃ (Fin a × Fin S_bot') × Fin (2 ^ b) :=
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv).symm
  let cB : F := ((2 : F) ^ b * (b.factorial : F))⁻¹
  let cA : F := ((2 : F) ^ a * (a.factorial : F))⁻¹
  -- Sign parity `boolProd` satisfying `boolSign F (boolProd δ) = ∏ l, boolSign F (δ l)`.
  let boolProd (δ : Fin b → Bool) : Bool :=
    decide (Even (Finset.univ.filter fun l : Fin b => δ l = false).card)
  have hboolProd : ∀ δ : Fin b → Bool,
      boolSign F (boolProd δ) = ∏ l : Fin b, boolSign F (δ l) := by
    intro δ
    have hprod : (∏ l : Fin b, boolSign F (δ l)) =
        (-1 : F) ^ (Finset.univ.filter fun l : Fin b => δ l = false).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin b => δ l = false)]
      have h1 : (∏ l ∈ Finset.univ.filter (fun l : Fin b => δ l = false), boolSign F (δ l)) =
          (-1 : F) ^ (Finset.univ.filter fun l : Fin b => δ l = false).card := by
        calc _ = ∏ _l ∈ Finset.univ.filter (fun l : Fin b => δ l = false), (-1 : F) :=
              Finset.prod_congr rfl fun l hl => by
                rw [(Finset.mem_filter.mp hl).2, boolSign_false]
          _ = _ := Finset.prod_const _
      have h2 : (∏ l ∈ Finset.univ.filter (fun l : Fin b => ¬ δ l = false), boolSign F (δ l)) = 1 :=
        Finset.prod_eq_one fun l hl => by
          have htrue : δ l = true := by
            have := (Finset.mem_filter.mp hl).2; cases h : δ l <;> simp_all
          rw [htrue, boolSign_true]
      rw [h1, h2, mul_one]
    rw [hprod]
    by_cases hev : Even (Finset.univ.filter fun l : Fin b => δ l = false).card
    · simp only [boolProd, hev, decide_true, boolSign_true]
      exact hev.neg_one_pow.symm
    · simp only [boolProd, hev, decide_false, boolSign_false]
      exact (Nat.not_even_iff_odd.mp hev).neg_one_pow.symm
  -- Multiply two `Bool` signs via `beq`.
  have hboolMul : ∀ b₁ b₂ : Bool, boolSign F (b₁ == b₂) = boolSign F b₁ * boolSign F b₂ := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num [boolSign_true, boolSign_false]
  have hpiece : ∀ (j : Fin (c.midSumArity e)) (εIdx : Fin (2 ^ a)),
      ∃ D_K : DepthThreeRep K (Fin n),
        D_K.polynomial = MvPolynomial.map (algebraMap F K)
          (MvPolynomial.C (c.midSumCoeff e j * cA * (∏ i : Fin a, boolSign F (eA εIdx i))) *
            (∑ i : Fin a, MvPolynomial.C (boolSign F (eA εIdx i)) *
              paddedFactorPoly (c.midSumInputs e j) i) ^ a) ∧
        D_K.numTerms ≤ (a + 1) * (a * b * R + 1) ∧
        ∀ idx : Fin D_K.numTerms, (D_K.terms idx).deg ≤ a * b * R := by
    intro j εIdx
    let p_j := c.midSumInputs e j
    let ε := eA εIdx
    let signU (u : Fin R) : Bool := (ε (eR u).1.1 == boolProd (eB (eR u).2))
    let affU (u : Fin R) : AffineForm F (Fin n) :=
      affineSum Finset.univ fun l : Fin b =>
        affineSmul (boolSign F (eB (eR u).2 l)) (factorAffines p_j (eR u).1.1 (eR u).1.2 l)
    have hQ_eq : (∑ i : Fin a, MvPolynomial.C (boolSign F (ε i)) * paddedFactorPoly p_j i) =
        MvPolynomial.C cB *
          ∑ u : Fin R, MvPolynomial.C (boolSign F (signU u)) * (affU u).polynomial ^ b := by
      have h1 : ∀ i : Fin a,
          MvPolynomial.C (boolSign F (ε i)) * paddedFactorPoly p_j i =
          MvPolynomial.C cB * ∑ t : Fin S_bot', ∑ δIdx : Fin (2 ^ b),
            MvPolynomial.C (boolSign F (ε i) * ∏ l : Fin b, boolSign F (eB δIdx l)) *
              (affineSum Finset.univ fun l : Fin b =>
                affineSmul (boolSign F (eB δIdx l)) (factorAffines p_j i t l)).polynomial ^ b := by
        intro i
        rw [← hfactorAffines_sum p_j i, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [prod_eq_sum_pow_fischer b (fun l => (factorAffines p_j i t l).polynomial)]
        rw [← Fintype.sum_equiv eB _ (fun δ =>
            MvPolynomial.C (∏ l : Fin b, boolSign F (δ l)) *
              (∑ l : Fin b, MvPolynomial.C (boolSign F (δ l)) *
                (factorAffines p_j i t l).polynomial) ^ b) (fun _ => rfl)]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δIdx _ => ?_
        rw [affineSum_polynomial]
        simp_rw [affineSmul_polynomial]
        rw [map_mul]
        dsimp only [cB]
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_equiv eR _ (fun q : (Fin a × Fin S_bot') × Fin (2 ^ b) =>
          MvPolynomial.C (boolSign F (ε q.1.1) * ∏ l : Fin b, boolSign F (eB q.2 l)) *
            (affineSum Finset.univ fun l : Fin b =>
              affineSmul (boolSign F (eB q.2 l)) (factorAffines p_j q.1.1 q.1.2 l)).polynomial ^ b)
        (fun u => by
          dsimp only [signU, affU]
          rw [hboolMul, hboolProd])]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    obtain ⟨D₀, hD₀_poly, hD₀_num, hD₀_deg⟩ :=
      exists_depthThree_sum_pow_pow_adjoinRoot (n := n) (a := a) (R := R) hb hp_irr hp_dvd
        signU affU
    let scal : F := c.midSumCoeff e j * cA * (∏ i : Fin a, boolSign F (ε i)) * cB ^ a
    refine ⟨D₀.scale (algebraMap F K scal), ?_, hD₀_num, hD₀_deg⟩
    rw [DepthThreeRep.polynomial_scale, hD₀_poly, hQ_eq, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul]
    conv_rhs => rw [map_mul, MvPolynomial.map_C]
  -- Step 4: Sum all `c.midSumArity e * 2 ^ a` pieces into one `DepthThreeRep K (Fin n)`.
  choose Dpiece hDpiece_poly hDpiece_num hDpiece_deg using hpiece
  let D_K : DepthThreeRep K (Fin n) :=
    DepthThreeRep.sum (fun idx : Fin (c.midSumArity e * 2 ^ a) =>
      let q := finProdFinEquiv.symm idx
      Dpiece q.1 q.2)
  have hDK_poly : D_K.polynomial = MvPolynomial.map (algebraMap F K) (c.midSumPoly e) := by
    rw [DepthThreeRep.polynomial_sum]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin (c.midSumArity e) × Fin (2 ^ a) =>
        (Dpiece q.1 q.2).polynomial) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [hDpiece_poly, ← map_sum]
    rw [DepthSixCircuit.midSumPoly_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmidProd_eq (c.midSumInputs e j), prod_eq_sum_pow_fischer a]
    rw [← Fintype.sum_equiv eA _ (fun ε =>
        MvPolynomial.C (∏ i : Fin a, boolSign F (ε i)) *
          (∑ i : Fin a, MvPolynomial.C (boolSign F (ε i)) *
            paddedFactorPoly (c.midSumInputs e j) i) ^ a) (fun _ => rfl)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun εIdx _ => ?_
    dsimp only [cA]
    rw [map_mul, map_mul]
    ring
  have hDK_num : D_K.numTerms ≤ S_mid * 2 ^ a * ((a + 1) * (a * b * R + 1)) := by
    dsimp only [D_K]
    rw [DepthThreeRep.numTerms_sum]
    calc ∑ idx : Fin (c.midSumArity e * 2 ^ a),
            (Dpiece (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).numTerms
        ≤ ∑ _idx : Fin (c.midSumArity e * 2 ^ a), ((a + 1) * (a * b * R + 1)) :=
          Finset.sum_le_sum fun idx _ => hDpiece_num _ _
      _ = (c.midSumArity e * 2 ^ a) * ((a + 1) * (a * b * R + 1)) := by simp
      _ ≤ (S_mid * 2 ^ a) * ((a + 1) * (a * b * R + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hSmid e))
  have hDK_deg : ∀ idx : Fin D_K.numTerms, (D_K.terms idx).deg ≤ a * b * R := by
    intro idx
    dsimp only [D_K]
    rw [DepthThreeRep.terms_sum]
    exact hDpiece_deg _ _ _
  -- Step 5: Lagrange descent from `K = AdjoinRoot p` back to `F`!
  obtain ⟨D', hD'_poly, hD'_num, hD'_deg⟩ :=
    depthThree_descent_adjoinRoot hp_monic hp_deg_pos (c.midSumPoly e) D_K hDK_poly hDK_deg
  refine ⟨D', hD'_poly, hD'_num.trans ?_, hD'_deg⟩
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp_deg_le) 1) hDK_num

/-- **Lemma 7.2** (`main.tex:764-770`): over every field `F` of characteristic zero and any
polynomial-size / polynomial-variable exponents (`n ≤ C_n * d ^ c_n`, `s ≤ C_s * d ^ c_s`), there
exist explicit constants `A, B > 0` such that for every `d ≥ 2` and every polynomial
`P : MvPolynomial (Fin n) F` of degree `≤ d` with `ComputedWithin P s`, there exists a
(non-homogeneous) depth-5 ($\Sigma\Pi\Sigma\Pi\Sigma$) circuit `c` computing `P` with
upper product fan-in `≤ ⌈B * d^(1/3)⌉`, gate size `c.size ≤ exp(A * d^(1/3) * log d)`, every
bottom-layer product arity `(c.lowerTerm i).deg ≤ exp(A * d^(1/3) * log d)`, and total gate plus
bottom-layer linear-form arity count `c.size + ∑ i, (c.lowerTerm i).deg ≤ exp(A * d^(1/3) * log d)`.
-/
theorem depth_five_reduction_poly (C_n c_n C_s c_s : ℕ) (hCn : 1 ≤ C_n) (hCs : 1 ≤ C_s) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (F : Type*) [Field F] [CharZero F] {d n s : ℕ} {P : MvPolynomial (Fin n) F},
        2 ≤ d →
        n ≤ C_n * d ^ c_n →
        s ≤ C_s * d ^ c_s →
        ComputedWithin P s →
        P.totalDegree ≤ d →
        ∃ c : DepthFiveCircuit F (Fin n),
          c.polynomial = P ∧
          c.HasUpperArityLe (Nat.ceil (B * (d : ℝ) ^ ((1 : ℝ) / 3))) ∧
          (c.size : ℝ) ≤ Real.exp (A * (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (d : ℝ)) ∧
          (∀ i : Fin c.lower,
            ((c.lowerTerm i).deg : ℝ) ≤
              Real.exp (A * (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (d : ℝ))) ∧
          ((c.size + ∑ i : Fin c.lower, (c.lowerTerm i).deg : ℕ) : ℝ) ≤
            Real.exp (A * (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (d : ℝ)) := by
  classical
  set E_exp : ℕ := max c_n c_s + 4
  set K_const : ℕ := max C_n C_s + 4
  set P_exp : ℕ := E_exp + K_const
  set B : ℝ := 33
  set A : ℝ := 200 * ((P_exp : ℝ) + 4)
  refine ⟨A, B, by positivity, by positivity, ?_⟩
  intro F _ _ d n s P hd hn hs hcomp hdeg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set t : ℝ := (d : ℝ) ^ ((1 : ℝ) / 3)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by norm_num)
  have ht3 : t ^ 3 = (d : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    norm_num
  set s₂ : ℕ := Nat.floor t
  have hs₂_pos : 1 ≤ s₂ := Nat.le_floor (by exact_mod_cast ht_ge1)
  have hs₂_le : (s₂ : ℝ) ≤ t := Nat.floor_le (by positivity)
  have ht_le_2s2 : t ≤ 2 * (s₂ : ℝ) := by
    have h1 : t < (s₂ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h2 : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂_pos
    linarith
  set s₁ : ℕ := s₂ ^ 2
  have hs₁_pos : 1 ≤ s₁ := Nat.one_le_pow 2 s₂ hs₂_pos
  obtain ⟨c₆, hc6_poly, hc6_fan, _, _, _, _, hbotSumA, _, hmidS, hmidSumA, hupP⟩ :=
    exists_depthSixCircuit_of_computedWithin hcomp hdeg s₁ s₂ hs₁_pos hs₂_pos
  -- Scale bounds matching `depth_six_reduction_poly`.
  have hd_div_s1 : d / s₁ ≤ 8 * s₂ := by
    have hd_le_8 : (d : ℝ) ≤ ((8 * s₂ * s₁ : ℕ) : ℝ) := by
      push_cast [s₁]
      calc (d : ℝ) = t ^ 3 := ht3.symm
        _ ≤ (2 * (s₂ : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) ht_le_2s2 3
        _ = 8 * (s₂ : ℝ) * (s₂ : ℝ) ^ 2 := by ring
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact_mod_cast hd_le_8)
  have h2s1_div_s2 : (2 * s₁) / s₂ ≤ 2 * s₂ := by
    have : 2 * s₁ = (2 * s₂) * s₂ := by dsimp only [s₁]; ring
    rw [this, Nat.mul_div_cancel _ hs₂_pos]
  set F_max : ℕ := max (2 * s₂) (max (4 * ((2 * s₁) / s₂) + 1) (4 * (d / s₁) + 1))
  have hF_le : F_max ≤ 33 * s₂ := by
    dsimp only [F_max]; exact max_le (by omega) (max_le (by omega) (by omega))
  have hF_ceil : F_max ≤ Nat.ceil (B * t) := by
    have h1 : ((33 * s₂ : ℕ) : ℝ) ≤ B * t := by
      push_cast [B]; exact mul_le_mul_of_nonneg_left hs₂_le (by norm_num)
    have h2 : ((33 * s₂ : ℕ) : ℝ) ≤ (Nat.ceil (B * t) : ℝ) := h1.trans (Nat.le_ceil _)
    exact hF_le.trans (by exact_mod_cast h2)
  -- Apply `exists_depthThree_of_midSumPoly` with `a = b = F_max` (`1 ≤ 2 * s₂ ≤ F_max`).
  set M := s * (d + 1) * (d + 1)
  set S_mid := (M + 1) ^ (3 * ((2 * s₁) / s₂))
  set S_bot := (n + 1) ^ (2 * s₂)
  have hF_pos : 1 ≤ F_max := by dsimp only [F_max]; exact le_trans (by omega) (le_max_left _ _)
  have hD_ex : ∀ e : Fin c₆.midSum,
      let R := F_max * max S_bot 1 * 2 ^ F_max
      ∃ D : DepthThreeRep F (Fin n),
        D.polynomial = c₆.midSumPoly e ∧
        D.numTerms ≤ ((F_max * F_max * R + 1) * (2 * F_max) + 1) *
          (S_mid * 2 ^ F_max * ((F_max + 1) * (F_max * F_max * R + 1))) ∧
        ∀ i : Fin D.numTerms, (D.terms i).deg ≤ F_max * F_max * R :=
    fun e => exists_depthThree_of_midSumPoly hF_pos c₆ hc6_fan.2.1 hc6_fan.1 hmidSumA hbotSumA e
  choose D hD_poly hD_num hD_deg using hD_ex
  let c₅ : DepthFiveCircuit F (Fin n) := DepthFiveCircuit.ofDepthSix c₆ D
  suffices htotal_exp :
      ((c₅.size + ∑ i : Fin c₅.lower, (c₅.lowerTerm i).deg : ℕ) : ℝ) ≤
        Real.exp (A * t * Real.log (d : ℝ)) by
    refine ⟨c₅, ?_, ?_, ?_, ?_, htotal_exp⟩
    · rw [DepthFiveCircuit.ofDepthSix_polynomial c₆ D hD_poly, hc6_poly]
    · intro u
      rw [DepthFiveCircuit.ofDepthSix_upperArity]
      exact (hc6_fan.2.2 u).trans hF_ceil
    · exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans htotal_exp
    · intro i
      have hi : (c₅.lowerTerm i).deg ≤ c₅.size + ∑ j : Fin c₅.lower, (c₅.lowerTerm j).deg :=
        (Finset.single_le_sum (f := fun j => (c₅.lowerTerm j).deg)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
      exact (Nat.cast_le.mpr hi).trans htotal_exp
  · -- Polynomial base bounds `M + 1 ≤ d ^ P_exp` and `n + 1 ≤ d ^ P_exp`.
    have hbase_le : ∀ x : ℕ, x ≤ K_const * d ^ E_exp → ((x : ℕ) : ℝ) ≤ (d : ℝ) ^ P_exp := by
      intro x hx
      have hK_le : (K_const : ℝ) ≤ (d : ℝ) ^ K_const := by
        have h2K : (K_const : ℝ) ≤ (2 : ℝ) ^ K_const := by
          exact_mod_cast (Nat.lt_two_pow_self (n := K_const)).le
        exact h2K.trans (pow_le_pow_left₀ (by norm_num) hd_ge2 K_const)
      calc (x : ℝ) ≤ (K_const : ℝ) * (d : ℝ) ^ E_exp := by exact_mod_cast hx
        _ ≤ (d : ℝ) ^ K_const * (d : ℝ) ^ E_exp :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (d : ℝ) ^ P_exp := by rw [← pow_add, add_comm]
    have hM1_le : M + 1 ≤ K_const * d ^ E_exp := by
      have hd1 : d + 1 ≤ 2 * d := by omega
      have h1 : M ≤ (4 * C_s) * d ^ (c_s + 2) := by
        calc M ≤ C_s * d ^ c_s * (2 * d) * (2 * d) :=
              Nat.mul_le_mul (Nat.mul_le_mul hs hd1) hd1
          _ = (4 * C_s) * d ^ (c_s + 2) := by ring
      have h4C1 : 4 * C_s + 1 ≤ K_const * d ^ 2 := by
        have hd2 : 4 ≤ d ^ 2 := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
        have hCK : C_s + 1 ≤ K_const := by dsimp only [K_const]; omega
        calc 4 * C_s + 1 ≤ (C_s + 1) * 4 := by omega
          _ ≤ K_const * d ^ 2 := Nat.mul_le_mul hCK hd2
      have hM1 : M + 1 ≤ (4 * C_s + 1) * d ^ (c_s + 2) := by
        have hpow1 : 1 ≤ d ^ (c_s + 2) := Nat.one_le_pow _ _ (by omega)
        calc M + 1 ≤ (4 * C_s) * d ^ (c_s + 2) + d ^ (c_s + 2) := Nat.add_le_add h1 hpow1
          _ = (4 * C_s + 1) * d ^ (c_s + 2) := by ring
      have h5 : c_s + 4 ≤ E_exp := by dsimp only [E_exp]; omega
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
    have hM1R : ((M + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ P_exp := hbase_le (M + 1) hM1_le
    have hn1R : ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ P_exp := hbase_le (n + 1) hn1_le
    have hP_ge2 : 2 ≤ P_exp := by dsimp only [P_exp, E_exp, K_const]; omega
    -- Bound every quantity in `c₅.size` cleanly as powers of `d`.
    have hF_d : (F_max : ℝ) ≤ (d : ℝ) ^ (7 * s₂) := by
      have h33 : (33 : ℝ) ≤ (d : ℝ) ^ 6 := by
        have : (2 : ℝ) ^ 6 ≤ (d : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hd_ge2 6
        linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
      have hs2_d : (s₂ : ℝ) ≤ (d : ℝ) ^ s₂ := by
        have : (s₂ : ℝ) ≤ (2 : ℝ) ^ s₂ := by exact_mod_cast (Nat.lt_two_pow_self (n := s₂)).le
        exact this.trans (pow_le_pow_left₀ (by norm_num) hd_ge2 s₂)
      calc (F_max : ℝ) ≤ 33 * (s₂ : ℝ) := by exact_mod_cast hF_le
        _ ≤ (d : ℝ) ^ 6 * (d : ℝ) ^ s₂ := mul_le_mul h33 hs2_d (by positivity) (by positivity)
        _ = (d : ℝ) ^ (6 + s₂) := (pow_add _ _ _).symm
        _ ≤ (d : ℝ) ^ (7 * s₂) := pow_le_pow_right₀ (by linarith) (by omega)
    have hF1_d : ((F_max + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (8 * s₂) := by
      have h1 : ((F_max + 1 : ℕ) : ℝ) ≤ 2 * (F_max : ℝ) := by
        have hF1 : (1 : ℝ) ≤ (F_max : ℝ) := by exact_mod_cast hF_pos
        push_cast
        linarith
      calc ((F_max + 1 : ℕ) : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ (7 * s₂) :=
            h1.trans (mul_le_mul hd_ge2 hF_d (by positivity) (by positivity))
        _ = (d : ℝ) ^ (1 + 7 * s₂) := by rw [pow_add, pow_one]
        _ ≤ (d : ℝ) ^ (8 * s₂) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2F_d : ((2 ^ F_max : ℕ) : ℝ) ≤ (d : ℝ) ^ (33 * s₂) := by
      calc ((2 ^ F_max : ℕ) : ℝ) = (2 : ℝ) ^ F_max := by push_cast; rfl
        _ ≤ (d : ℝ) ^ F_max := pow_le_pow_left₀ (by norm_num) hd_ge2 F_max
        _ ≤ (d : ℝ) ^ (33 * s₂) := pow_le_pow_right₀ (by linarith) hF_le
    have hSbot_d : ((max S_bot 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * s₂ * P_exp) := by
      have h1 : (S_bot : ℝ) ≤ (d : ℝ) ^ (2 * s₂ * P_exp) := by
        calc (S_bot : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (2 * s₂) := by dsimp only [S_bot]; push_cast; rfl
          _ ≤ ((d : ℝ) ^ P_exp) ^ (2 * s₂) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn1R (2 * s₂)
          _ = (d : ℝ) ^ (2 * s₂ * P_exp) := by rw [← pow_mul, mul_comm]
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ (2 * s₂ * P_exp) := one_le_pow₀ (by linarith)
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h1 h2
    set R := F_max * max S_bot 1 * 2 ^ F_max
    have hR_d : (R : ℝ) ≤ (d : ℝ) ^ (22 * s₂ * P_exp) := by
      calc (R : ℝ) = (F_max : ℝ) * ((max S_bot 1 : ℕ) : ℝ) * ((2 ^ F_max : ℕ) : ℝ) := by
            dsimp only [R]; push_cast; rfl
        _ ≤ (d : ℝ) ^ (7 * s₂) * (d : ℝ) ^ (2 * s₂ * P_exp) * (d : ℝ) ^ (33 * s₂) := by
            refine mul_le_mul (mul_le_mul hF_d hSbot_d (by positivity) (by positivity)) h2F_d
              (by positivity) (by positivity)
        _ = (d : ℝ) ^ (40 * s₂ + 2 * s₂ * P_exp) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ (d : ℝ) ^ (22 * s₂ * P_exp) := by
            refine pow_le_pow_right₀ (by linarith) ?_
            calc 40 * s₂ + 2 * s₂ * P_exp
                = 20 * s₂ * 2 + 2 * s₂ * P_exp := by ring
              _ ≤ 20 * s₂ * P_exp + 2 * s₂ * P_exp :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_ge2) _
              _ = 22 * s₂ * P_exp := by ring
    have hFFR1_d : ((F_max * F_max * R + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
      have hRpos : 1 ≤ F_max * F_max * R := by
        have h1 : 1 ≤ max S_bot 1 := le_max_right _ _
        have h2 : 1 ≤ 2 ^ F_max := Nat.one_le_pow _ _ (by omega)
        have h3 : 1 ≤ R := by dsimp only [R]; exact Nat.mul_pos (Nat.mul_pos hF_pos h1) h2
        exact Nat.mul_pos (Nat.mul_pos hF_pos hF_pos) h3
      have h1 : ((F_max * F_max * R + 1 : ℕ) : ℝ) ≤ 2 * ((F_max : ℝ) * (F_max : ℝ) * (R : ℝ)) := by
        have : (1 : ℝ) ≤ (F_max : ℝ) * (F_max : ℝ) * (R : ℝ) := by exact_mod_cast hRpos
        push_cast; linarith
      calc ((F_max * F_max * R + 1 : ℕ) : ℝ)
          ≤ (d : ℝ) * ((d : ℝ) ^ (7 * s₂) * (d : ℝ) ^ (7 * s₂) * (d : ℝ) ^ (22 * s₂ * P_exp)) :=
            h1.trans (mul_le_mul hd_ge2 (mul_le_mul (mul_le_mul hF_d hF_d (by positivity)
              (by positivity)) hR_d (by positivity) (by positivity)) (by positivity)
              (by positivity))
        _ = (d : ℝ) ^ (1 + 14 * s₂ + 22 * s₂ * P_exp) := by
            rw [← pow_add, ← pow_add, ← pow_succ']; ring_nf
        _ ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
            refine pow_le_pow_right₀ (by linarith) ?_
            calc 1 + 14 * s₂ + 22 * s₂ * P_exp
                ≤ 16 * s₂ + 22 * s₂ * P_exp := by omega
              _ = 8 * s₂ * 2 + 22 * s₂ * P_exp := by ring
              _ ≤ 8 * s₂ * P_exp + 22 * s₂ * P_exp :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_ge2) _
              _ = 30 * s₂ * P_exp := by ring
    have hSmid_d : (S_mid : ℝ) ≤ (d : ℝ) ^ (6 * s₂ * P_exp) := by
      calc (S_mid : ℝ) = ((M + 1 : ℕ) : ℝ) ^ (3 * ((2 * s₁) / s₂)) := by
            dsimp only [S_mid]; push_cast; rfl
        _ ≤ ((d : ℝ) ^ P_exp) ^ (3 * ((2 * s₁) / s₂)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R _
        _ = (d : ℝ) ^ (3 * ((2 * s₁) / s₂) * P_exp) := by rw [← pow_mul, mul_comm]
        _ ≤ (d : ℝ) ^ (6 * s₂ * P_exp) :=
            pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right P_exp (by omega))
    have hD_each : ∀ e : Fin c₆.midSum, ((D e).numTerms : ℝ) ≤ (d : ℝ) ^ (95 * s₂ * P_exp) := by
      intro e
      have hfac1 : (((F_max * F_max * R + 1) * (2 * F_max) + 1 : ℕ) : ℝ) ≤
          (d : ℝ) ^ (35 * s₂ * P_exp) := by
        have hpos : 1 ≤ (F_max * F_max * R + 1) * (2 * F_max) :=
          Nat.mul_pos (Nat.succ_pos _) (by omega)
        have h1 : (((F_max * F_max * R + 1) * (2 * F_max) + 1 : ℕ) : ℝ) ≤
            2 * (((F_max * F_max * R + 1 : ℕ) : ℝ) * (2 * (F_max : ℝ))) := by
          have hposR : (1 : ℝ) ≤ ((F_max * F_max * R + 1 : ℕ) : ℝ) * (2 * (F_max : ℝ)) := by
            exact_mod_cast hpos
          push_cast at hposR ⊢
          linarith
        calc (((F_max * F_max * R + 1) * (2 * F_max) + 1 : ℕ) : ℝ)
            ≤ (d : ℝ) * ((d : ℝ) ^ (30 * s₂ * P_exp) * ((d : ℝ) * (d : ℝ) ^ (7 * s₂))) :=
              h1.trans (mul_le_mul hd_ge2 (mul_le_mul hFFR1_d
                (mul_le_mul hd_ge2 hF_d (by positivity) (by positivity))
                (by positivity) (by positivity)) (by positivity) (by positivity))
          _ = (d : ℝ) ^ (2 + 7 * s₂ + 30 * s₂ * P_exp) := by
              rw [← pow_succ', ← pow_add, ← pow_succ']; ring_nf
          _ ≤ (d : ℝ) ^ (35 * s₂ * P_exp) := by
              refine pow_le_pow_right₀ (by linarith) ?_
              calc 2 + 7 * s₂ + 30 * s₂ * P_exp
                  ≤ 10 * s₂ + 30 * s₂ * P_exp := by omega
                _ = 5 * s₂ * 2 + 30 * s₂ * P_exp := by ring
                _ ≤ 5 * s₂ * P_exp + 30 * s₂ * P_exp :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_ge2) _
                _ = 35 * s₂ * P_exp := by ring
      have hfac2 : ((S_mid * 2 ^ F_max * ((F_max + 1) * (F_max * F_max * R + 1)) : ℕ) : ℝ) ≤
          (d : ℝ) ^ (60 * s₂ * P_exp) := by
        calc ((S_mid * 2 ^ F_max * ((F_max + 1) * (F_max * F_max * R + 1)) : ℕ) : ℝ)
            = (S_mid : ℝ) * ((2 ^ F_max : ℕ) : ℝ) *
                (((F_max + 1 : ℕ) : ℝ) * ((F_max * F_max * R + 1 : ℕ) : ℝ)) := by
              push_cast; rfl
          _ ≤ (d : ℝ) ^ (6 * s₂ * P_exp) * (d : ℝ) ^ (33 * s₂) *
                ((d : ℝ) ^ (8 * s₂) * (d : ℝ) ^ (30 * s₂ * P_exp)) :=
              mul_le_mul (mul_le_mul hSmid_d h2F_d (by positivity) (by positivity))
                (mul_le_mul hF1_d hFFR1_d (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = (d : ℝ) ^ (41 * s₂ + 36 * s₂ * P_exp) := by
              rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
          _ ≤ (d : ℝ) ^ (60 * s₂ * P_exp) := by
              refine pow_le_pow_right₀ (by linarith) ?_
              calc 41 * s₂ + 36 * s₂ * P_exp
                  ≤ 48 * s₂ + 36 * s₂ * P_exp := by omega
                _ = 24 * s₂ * 2 + 36 * s₂ * P_exp := by ring
                _ ≤ 24 * s₂ * P_exp + 36 * s₂ * P_exp :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_ge2) _
                _ = 60 * s₂ * P_exp := by ring
      have hnumR : ((D e).numTerms : ℝ) ≤
          (((F_max * F_max * R + 1) * (2 * F_max) + 1 : ℕ) : ℝ) *
            ((S_mid * 2 ^ F_max * ((F_max + 1) * (F_max * F_max * R + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hD_num e
      calc ((D e).numTerms : ℝ)
          ≤ (d : ℝ) ^ (35 * s₂ * P_exp) * (d : ℝ) ^ (60 * s₂ * P_exp) :=
            hnumR.trans (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
        _ = (d : ℝ) ^ (95 * s₂ * P_exp) := by rw [← pow_add]; ring_nf
    have hmidS_d : (c₆.midSum : ℝ) ≤ (d : ℝ) ^ (2 * P_exp) := by
      calc (c₆.midSum : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hmidS
        _ ≤ ((d : ℝ) ^ P_exp) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R 2
        _ = (d : ℝ) ^ (2 * P_exp) := by rw [← pow_mul, mul_comm]
    have hlower_d : ((∑ e : Fin c₆.midSum, (D e).numTerms : ℕ) : ℝ) ≤
        (d : ℝ) ^ (97 * s₂ * P_exp) := by
      calc ((∑ e : Fin c₆.midSum, (D e).numTerms : ℕ) : ℝ)
          = ∑ e : Fin c₆.midSum, ((D e).numTerms : ℝ) := by push_cast; rfl
        _ ≤ ∑ _e : Fin c₆.midSum, (d : ℝ) ^ (95 * s₂ * P_exp) :=
            Finset.sum_le_sum fun e _ => hD_each e
        _ = (c₆.midSum : ℝ) * (d : ℝ) ^ (95 * s₂ * P_exp) := by simp
        _ ≤ (d : ℝ) ^ (2 * P_exp) * (d : ℝ) ^ (95 * s₂ * P_exp) :=
            mul_le_mul_of_nonneg_right hmidS_d (by positivity)
        _ = (d : ℝ) ^ (2 * P_exp + 95 * s₂ * P_exp) := (pow_add _ _ _).symm
        _ ≤ (d : ℝ) ^ (97 * s₂ * P_exp) := by
            refine pow_le_pow_right₀ (by linarith) ?_
            calc 2 * P_exp + 95 * s₂ * P_exp
                = (2 + 95 * s₂) * P_exp := by ring
              _ ≤ (97 * s₂) * P_exp := Nat.mul_le_mul_right _ (by omega)
    have hupP_d : (c₆.upperProd : ℝ) ≤ (d : ℝ) ^ (97 * s₂ * P_exp) := by
      have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : d + 1 ≤ d ^ 2 := by
          calc d + 1 ≤ 2 * d := by omega
            _ ≤ d * d := Nat.mul_le_mul_right d hd
            _ = d ^ 2 := by ring
        exact_mod_cast this
      calc (c₆.upperProd : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (3 * (d / s₁)) := by
            exact_mod_cast hupP
        _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ P_exp) ^ (3 * (d / s₁)) :=
            mul_le_mul hd1_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hM1R _) (by positivity)
              (by positivity)
        _ = (d : ℝ) ^ (2 + 3 * (d / s₁) * P_exp) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (d : ℝ) ^ (97 * s₂ * P_exp) := by
            refine pow_le_pow_right₀ (by linarith) ?_
            calc 2 + 3 * (d / s₁) * P_exp
                ≤ 1 * P_exp + 24 * s₂ * P_exp :=
                  Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
              _ = (1 + 24 * s₂) * P_exp := by ring
              _ ≤ (97 * s₂) * P_exp := Nat.mul_le_mul_right _ (by omega)
    have hmid_le : (c₆.midSum : ℝ) ≤ (d : ℝ) ^ (97 * s₂ * P_exp) :=
      hmidS_d.trans (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (by omega)))
    have hdeg_sum_pow :
        ((∑ i : Fin c₅.lower, (c₅.lowerTerm i).deg : ℕ) : ℝ) ≤ (d : ℝ) ^ (127 * s₂ * P_exp) := by
      have hterm_le :
          ∀ i : Fin c₅.lower, ((c₅.lowerTerm i).deg : ℝ) ≤ (d : ℝ) ^ (30 * s₂ * P_exp) := by
        intro i
        have hi1 : (c₅.lowerTerm i).deg ≤ F_max * F_max * R + 1 := by
          change ((D (finSigmaFinEquiv.symm i).1).terms (finSigmaFinEquiv.symm i).2).deg ≤
            F_max * F_max * R + 1
          exact (hD_deg _ _).trans (Nat.le_succ _)
        exact (Nat.cast_le.mpr hi1).trans hFFR1_d
      have hlower_eq : c₅.lower = ∑ e : Fin c₆.midSum, (D e).numTerms := rfl
      calc ((∑ i : Fin c₅.lower, (c₅.lowerTerm i).deg : ℕ) : ℝ)
          = ∑ i : Fin c₅.lower, ((c₅.lowerTerm i).deg : ℝ) := by push_cast; rfl
        _ ≤ ∑ _i : Fin c₅.lower, (d : ℝ) ^ (30 * s₂ * P_exp) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (c₅.lower : ℝ) * (d : ℝ) ^ (30 * s₂ * P_exp) := by simp
        _ ≤ (d : ℝ) ^ (97 * s₂ * P_exp) * (d : ℝ) ^ (30 * s₂ * P_exp) := by
            rw [hlower_eq]
            exact mul_le_mul_of_nonneg_right hlower_d (by positivity)
        _ = (d : ℝ) ^ (127 * s₂ * P_exp) := by rw [← pow_add]; ring_nf
    have hpow_mono : (d : ℝ) ^ (97 * s₂ * P_exp) ≤ (d : ℝ) ^ (127 * s₂ * P_exp) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have htotal_pow :
        ((c₅.size + ∑ i : Fin c₅.lower, (c₅.lowerTerm i).deg : ℕ) : ℝ) ≤
          (d : ℝ) ^ (2 + 127 * s₂ * P_exp) := by
      rw [Nat.cast_add, DepthFiveCircuit.ofDepthSix_size, Nat.cast_add, Nat.cast_add]
      have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd_ge2 2
      calc ((∑ e : Fin c₆.midSum, (D e).numTerms : ℕ) : ℝ) + (c₆.midSum : ℝ) +
              (c₆.upperProd : ℝ) + ((∑ i : Fin c₅.lower, (c₅.lowerTerm i).deg : ℕ) : ℝ)
          ≤ 4 * (d : ℝ) ^ (127 * s₂ * P_exp) := by linarith
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ (127 * s₂ * P_exp) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (d : ℝ) ^ (2 + 127 * s₂ * P_exp) := (pow_add _ _ _).symm
    refine htotal_pow.trans ?_
    conv_lhs => rw [← Real.exp_log hd_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right ?_ hlogd_pos.le
    push_cast [A]
    have hmul : (s₂ : ℝ) * (P_exp : ℝ) ≤ t * (P_exp : ℝ) :=
      mul_le_mul_of_nonneg_right hs₂_le (by positivity)
    have h1 : (2 : ℝ) ≤ 200 * 4 * t := by linarith
    have h2 : 127 * ((s₂ : ℝ) * (P_exp : ℝ)) ≤ 200 * ((P_exp : ℝ) * t) := by
      have hnn : 0 ≤ t * (P_exp : ℝ) := by positivity
      linarith
    linarith

end DepthFiveAssembly

end Papers.arxiv_1507_00177
