module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.MaxSATEval
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Tactic.Linarith

/-!
# Main Theorem (`mainthm`, Section 5.2) and Non-Vacuity Witnesses

This module completes the formalization of Jianer Chen and Chao Xu, *Dealing With 4-Variables by
Resolution: An Improved MaxSAT Algorithm* (`arXiv:1503.02920`), proving the headline complexity
theorem on multi-tape Turing machines unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Theorem `mainthm` (Main Theorem / Theorem 5.5, Section 5.2)**: General parameterized unweighted
  MaxSAT (`Cslib.Complexity.MaxSATThreshold`) is decidable (and witness-solvable via
  `maxSatSolve`) in time `O*(1.3248 ^ k)` (`(13248 / 10000 : ℝ) ^ k * (|enc| + 1) ^ e`).

It also provides concrete, non-degenerate joint non-vacuity witnesses for `IsSimplified`,
`IsIrreducible`, `IsSCReduced`, `Bounded4SetCover`, `SimplifiedMaxSAT`, and `MaxSATThreshold`.

## Main definitions

* `Papers.arxiv_1503_02920.maxSatRoot`: cleaned root node for `maxSatScheme`.
* `Papers.arxiv_1503_02920.maxSatEffK`, `Papers.arxiv_1503_02920.maxSatFuel`: capped effective
  parameter and polynomial-time binary fuel `10 * ((21705 ^ k) >>> (14 * k) + 1)`.
* `Papers.arxiv_1503_02920.maxSatDec`, `Papers.arxiv_1503_02920.maxSatSolve`: decision oracle and
  constructive self-reduction solver returning an explicit satisfying assignment
  `Option (List (ℕ × Bool))`.

## Main results

* `Papers.arxiv_1503_02920.theorem_mainthm`,
  `Papers.arxiv_1503_02920.theorem_mainthm_search`: `O*((13248 / 10000) ^ k)` decision and
  witness-producing algorithms for `Cslib.Complexity.MaxSATThreshold`.
* `Papers.arxiv_1503_02920.witness_simplified_and_irreducible`: concrete 4-variable, 7-clause
  witness for `IsSimplified`, `IsIrreducible`, `SimplifiedMaxSAT`, and `MaxSATThreshold`.
* `Papers.arxiv_1503_02920.witness_reduced_setCover`: concrete 6-element, 6-set 3-uniform witness
  for `IsSCReduced` and `Bounded4SetCover`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding-length bounds, root, binary fuel, and `theorem_mainthm` -/

private theorem length_encList_nat_le_mul {M : ℕ} {l : List ℕ}
    (hl : ∀ e ∈ l, (encNat e).length ≤ M) :
    (encList encNat l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a r ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hl a List.mem_cons_self
    have hr := ih fun e he => hl e (List.mem_cons_of_mem a he)
    have hmul : (r.length + 1) * (2 * M + 1) = r.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private theorem length_encNatSetList_le_mul {M : ℕ} {ss : List (List ℕ)}
    (hs : ∀ A ∈ ss, (encList encNat A).length ≤ M) :
    (encNatSetList ss).length ≤ ss.length * (2 * M + 1) := by
  induction ss with
  | nil => simp [encNatSetList, encList_nil]
  | cons A R ih =>
    simp only [encNatSetList, encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hs A List.mem_cons_self
    have hr : (encList (encList encNat) R).length ≤ R.length * (2 * M + 1) :=
      ih fun B hB => hs B (List.mem_cons_of_mem A hB)
    have hmul : (R.length + 1) * (2 * M + 1) = R.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private theorem maxSatInv_encoding_bounds (F₀ : CNF ℕ) (k₀ : ℕ) (hk₀ : k₀ ≤ F₀.length) :
    let B := 1000 * ((encCNF F₀).length + 1) ^ 3 + 50
    (∀ x, (maxSatInv F₀ k₀).node x →
      (encSum (encPair encCNF encNat) encSetSystem x).length ≤ B) ∧
    (∀ x f, (maxSatInv F₀ k₀).frame x f →
      (encPair (encSum (encPair encCNF encNat) encSetSystem)
        (encPair encNat (encOption encNat)) (x, f)).length ≤ B) ∧
    (∀ y, (maxSatInv F₀ k₀).value y → (encOption encNat y).length ≤ B) := by
  set L := (encCNF F₀).length
  have hF0_len : F₀.length ≤ L := length_le_length_encList (encClause encNat) F₀
  have hL1 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hL_le : L ≤ (L + 1) ^ 3 := (Nat.le_succ L).trans (Nat.le_self_pow (by norm_num) _)
  have hL2_le : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hnat_le_L : ∀ n ≤ 2 * F₀.length + 2, (encNat n).length ≤ L + 4 := fun n hn => by
    have hlt : n < 2 ^ (L + 4) := by
      have h1 : L < 2 ^ L := Nat.lt_two_pow_self
      have h2 : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hlt
  have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
      (encSum (encPair encCNF encNat) encSetSystem x).length ≤ 60 * (L + 1) ^ 3 + 10 := by
    intro x hx
    cases x with
    | inl p =>
      rcases p with ⟨F, k⟩
      obtain ⟨hwf, hlen, hvars, hk⟩ := hx
      have hFlen : (encCNF F).length ≤ 25 * (L + 1) ^ 3 := length_encCNF_le_of_inv hwf hlen hvars
      have hklen : (encNat k).length ≤ L + 4 := hnat_le_L k (by omega)
      rw [length_encSum]; dsimp only [Sum.elim]
      rw [length_encPair]; dsimp only
      omega
    | inr S =>
      obtain ⟨hSnorm, hSg, hSs, hSmax⟩ := hx
      have he_len : ∀ e ∈ S.ground, (encNat e).length ≤ L + 4 := fun e he =>
        hnat_le_L e ((le_scMaxElem he).trans (by omega))
      have hgl : (encList encNat S.ground).length ≤ L * (2 * (L + 4) + 1) :=
        (length_encList_nat_le_mul he_len).trans (Nat.mul_le_mul_right _ (hSg.trans hF0_len))
      have hA_len : ∀ A ∈ S.sets, (encList encNat A).length ≤ 4 * (2 * (L + 4) + 1) :=
        fun A hA =>
          (length_encList_nat_le_mul fun e he => he_len e ((hSnorm.2 A hA).2.2 e he)).trans
            (Nat.mul_le_mul_right _ (hSnorm.2 A hA).2.1)
      have hsl : (encNatSetList S.sets).length ≤ L * (2 * (4 * (2 * (L + 4) + 1)) + 1) :=
        (length_encNatSetList_le_mul hA_len).trans (Nat.mul_le_mul_right _ (hSs.trans hF0_len))
      rw [length_encSum]; dsimp only [Sum.elim]
      rw [encSetSystem_apply, length_encPair]; dsimp only
      nlinarith
  refine ⟨fun x hx => (hnode x hx).trans (by omega), fun x f hf => ?_, fun y hy => ?_⟩
  · have hnx : (maxSatInv F₀ k₀).node x := by
      cases x with
      | inl p => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
      | inr S => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    have hxl := hnode x hnx
    have hf1 : (encNat f.1).length ≤ 4 := by
      have hle8 : f.1 ≤ 8 := by
        cases x <;> [exact hf.2.2.2.2.1; exact hf.2.2.2.2.1.trans (by omega)]
      have hlt : f.1 < 2 ^ 4 := by omega
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hlt
    have hf2 : (encOption encNat f.2).length ≤ L + 5 := by
      cases h2 : f.2 with
      | none => simp [encOption_none]
      | some c =>
        simp only [encOption_some, List.length_cons]
        have hcle : c ≤ 2 * F₀.length + 2 := by
          cases x with
          | inl p => have := hf.2.2.2.2.2 c h2; omega
          | inr S => have := hf.2.2.2.2.2 c h2; omega
        have := hnat_le_L c hcle; omega
    rw [length_encPair, length_encPair]; dsimp only
    omega
  · cases y with
    | none => simp [encOption_none]
    | some c =>
      simp only [encOption_some, List.length_cons]
      have := hnat_le_L c (by have := hy c rfl; omega)
      omega

/-- Root node for `theorem_mainthm`: cleans `q.formula` and replaces trivial out-of-range targets
`q.target > (cleanCNF q.formula).length` with the empty formula and target `0`. -/
@[expose] def maxSatRoot (q : MaxSATQuery) : (CNF ℕ × ℕ) ⊕ SetSystem :=
  let F₀ := cleanCNF q.formula
  Sum.inl (if q.target ≤ F₀.length then (F₀, q.target) else ([], 0))

private theorem computableInPolyTime_maxSatRoot :
    ComputableInPolyTime maxSatRoot encMaxSATQuery
      (encSum (encPair encCNF encNat) encSetSystem) := by
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => cleanCNF q.formula)
      encMaxSATQuery encCNF :=
    computableInPolyTime_cleanCNF.comp
      (encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery)))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
  unfold maxSatRoot
  exact (sumInl (encPair encCNF encNat) encSetSystem).comp
    (ComputableInPolyTime.ite_decide (binary_le' hk hlenB) (hF.prod hk) (const ([], 0)))

/-- Effective parameter `k` capped at `(cleanCNF q.formula).length`, computable in unary. -/
@[expose] def maxSatEffK (q : MaxSATQuery) : ℕ :=
  if q.target ≤ (cleanCNF q.formula).length then q.target else 0

private theorem countP_range_lt_eq {m t : ℕ} (ht : t ≤ m) :
    (List.range (m + 1)).countP (fun j => decide (j < t)) = t := by
  rw [List.countP_eq_length_filter]
  have hfilt : (List.range (m + 1)).filter (fun j => decide (j < t)) = List.range t := by
    have hsplit : List.range (m + 1) = List.range t ++ (List.range (m + 1 - t)).map (· + t) := by
      have h1 : m + 1 = t + (m + 1 - t) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1
      apply List.map_congr_left
      intro x _; omega
    rw [hsplit, List.filter_append]
    have hleft : (List.range t).filter (fun j => decide (j < t)) = List.range t :=
      List.filter_eq_self.mpr fun j hj => decide_eq_true (List.mem_range.mp hj)
    have hright :
        ((List.range (m + 1 - t)).map (· + t)).filter (fun j => decide (j < t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
      simp
    rw [hleft, hright, List.append_nil]
  rw [hfilt, List.length_range]

private theorem computableInPolyTime_maxSatEffK_unary :
    ComputableInPolyTime maxSatEffK encMaxSATQuery encUnary := by
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => cleanCNF q.formula)
      encMaxSATQuery encCNF :=
    computableInPolyTime_cleanCNF.comp
      (encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery)))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenU : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encUnary :=
    (length_list (encClause encNat)).comp hF
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp hlenU
  have hrange : ComputableInPolyTime
      (fun q : MaxSATQuery => List.range ((cleanCNF q.formula).length + 1))
      encMaxSATQuery (encList encUnary) :=
    unary_range' (unary_add' hlenU (const 1))
  have hcnt : ComputableInPolyTime
      (fun q : MaxSATQuery =>
        (List.range ((cleanCNF q.formula).length + 1)).countP (fun j => decide (j < q.target)))
      encMaxSATQuery encUnary :=
    countPWithInput hrange
      (binary_lt' (unary_to_binary.comp (snd encMaxSATQuery encUnary))
        (hk.comp (fst encMaxSATQuery encUnary)))
  have h := ComputableInPolyTime.ite_decide (binary_le' hk hlenB) hcnt (const 0)
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatEffK
  split_ifs with hle
  · exact (countP_range_lt_eq hle).symm
  · rfl

/-- Exact polynomial-time binary fuel for `maxSatScheme`: `10 * ((21705 ^ k) >>> (14 * k) + 1)`. -/
@[expose] def maxSatFuel (q : MaxSATQuery) : ℕ :=
  let k := maxSatEffK q
  10 * ((21705 ^ k) >>> (14 * k) + 1)

private theorem computableInPolyTime_maxSatFuel :
    ComputableInPolyTime maxSatFuel encMaxSATQuery encNat := by
  unfold maxSatFuel
  have hkU := computableInPolyTime_maxSatEffK_unary
  have hpow := binary_pow' (const 21705) hkU
  have hsh := binary_shiftRight' hpow (unary_to_binary.comp (unary_mul' (const 14) hkU))
  exact binary_mul' (const 10) (binary_add' hsh (const 1))

private theorem maxSatFuel_ge (q : MaxSATQuery) :
    10 * mainBase ^ maxSatEffK q ≤ (maxSatFuel q : ℝ) := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 2 ^ (14 * k) := Nat.shiftRight_eq_div_pow _ _
  have h16384 : (2 ^ (14 * k) : ℕ) = 16384 ^ k := by rw [pow_mul]; norm_num
  have hlt : 21705 ^ k < (21705 ^ k / 16384 ^ k + 1) * 16384 ^ k := by
    have hpos : 0 < 16384 ^ k := by positivity
    have := Nat.div_add_mod (21705 ^ k) (16384 ^ k)
    have := Nat.mod_lt (21705 ^ k) hpos
    nlinarith
  have hr : ((21705 ^ k : ℕ) : ℝ) <
      (((21705 ^ k / 16384 ^ k + 1 : ℕ) : ℝ)) * ((16384 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hposR : (0 : ℝ) < 16384 ^ k := by positivity
  have hbase : mainBase ^ k < ((21705 ^ k / 16384 ^ k + 1 : ℕ) : ℝ) := by
    rw [mainBase_eq_rat, div_pow, div_lt_iff₀ hposR]
    simpa [Nat.cast_pow] using hr
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv, h16384]
  rw [hfeq]
  push_cast at hbase ⊢
  linarith

private theorem maxSatFuel_le (q : MaxSATQuery) :
    (maxSatFuel q : ℝ) ≤ 20 * mainBase ^ maxSatEffK q := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 2 ^ (14 * k) := Nat.shiftRight_eq_div_pow _ _
  have h16384 : (2 ^ (14 * k) : ℕ) = 16384 ^ k := by rw [pow_mul]; norm_num
  have hle : (21705 ^ k / 16384 ^ k) * 16384 ^ k ≤ 21705 ^ k :=
    Nat.div_mul_le_self (21705 ^ k) (16384 ^ k)
  have hr : ((21705 ^ k / 16384 ^ k : ℕ) : ℝ) * (16384 : ℝ) ^ k ≤ (21705 : ℝ) ^ k := by
    have : (((21705 ^ k / 16384 ^ k) * 16384 ^ k : ℕ) : ℝ) ≤ ((21705 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hle
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hposR : (0 : ℝ) < 16384 ^ k := by positivity
  have hq : ((21705 ^ k / 16384 ^ k : ℕ) : ℝ) ≤ mainBase ^ k := by
    rw [mainBase_eq_rat, div_pow, le_div_iff₀ hposR]
    exact hr
  have h1 : (1 : ℝ) ≤ mainBase ^ k := one_le_pow₀ one_lt_mainBase.le
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv, h16384]
  rw [hfeq]
  push_cast
  linarith

private theorem length_encNat_maxSatFuel_le (q : MaxSATQuery) :
    (encNat (maxSatFuel q)).length ≤ maxSatEffK q + 5 := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 16384 ^ k := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
  have hle2 : 21705 ^ k / 16384 ^ k ≤ 2 ^ k := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity : 0 < 16384 ^ k)]
    have hpow : 21705 ^ k ≤ (2 * 16384) ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [mul_pow, Nat.mul_comm] at hpow
    omega
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv]
  have hlt : maxSatFuel q < 2 ^ (k + 5) := by
    rw [hfeq]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2 : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
    omega
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hlt

private theorem maxSatEffK_le_encLen (q : MaxSATQuery) :
    maxSatEffK q ≤ (encMaxSATQuery q).length := by
  have hclean : (cleanCNF q.formula).length ≤ (encCNF q.formula).length := by
    have h1 : (cleanCNF q.formula).length ≤ q.formula.length :=
      (List.length_filter_le _ _).trans (by simp [List.length_map])
    exact h1.trans (length_le_length_encList (encClause encNat) q.formula)
  have hqF : (encCNF q.formula).length ≤ (encMaxSATQuery q).length := by
    simp only [encMaxSATQuery_apply, encMaxSATQueryFields]
    exact length_le_encPair_left encCNF encNat (q.formula, q.target)
  unfold maxSatEffK
  split_ifs with hle
  · omega
  · exact Nat.zero_le _

/-- Decision oracle realizing `MaxSATThreshold` via `maxSatScheme.run`. -/
@[expose] def maxSatDec (q : MaxSATQuery) : Bool :=
  decide (q.target ≤ (cleanCNF q.formula).length) &&
    (maxSatScheme.run maxSatFuel maxSatRoot q == some (some 1))

private theorem exists_maxSatDec_factorTime :
    ∃ c : NativeCertificate maxSatDec encMaxSATQuery encBool,
      c.FactorTimePolySpace (fun q => maxSatFuel q + 1) ∧
      (∀ q : MaxSATQuery, maxSatDec q = true ↔ q ∈ MaxSATThreshold) := by
  let cfuel := NativeCertificate.ofPolyTime computableInPolyTime_maxSatFuel
  let croot := NativeCertificate.ofPolyTime computableInPolyTime_maxSatRoot
  let cleaf := NativeCertificate.ofPolyTime maxSatScheme_leaf_polyTime
  let cert := maxSatScheme.certificate maxSatScheme_polyTime cleaf cfuel croot
  obtain ⟨K, hK⟩ := Scheme.certificate_le maxSatScheme_polyTime cleaf
  obtain ⟨cLT, dLT, hLT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    maxSatScheme_leaf_polyTime).1.exists_le
  obtain ⟨cLS, dLS, hLS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    maxSatScheme_leaf_polyTime).2.exists_le
  obtain ⟨cFT, dFT, hFT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatFuel).1.exists_le
  obtain ⟨cFS, dFS, hFS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatFuel).2.exists_le
  obtain ⟨cRT, dRT, hRT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatRoot).1.exists_le
  obtain ⟨cRS, dRS, hRS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatRoot).2.exists_le
  let Lq : MaxSATQuery → ℕ := fun q => (encMaxSATQuery q).length
  let Fb : MaxSATQuery → ℕ := fun q => 1000 * (Lq q + 1) ^ 3 + 50
  let Hb : MaxSATQuery → ℕ := fun q => 111 * Lq q + 2
  let TLb : MaxSATQuery → ℕ := fun q => cLT * (Fb q + 1) ^ dLT
  let SLb : MaxSATQuery → ℕ := fun q => cLS * (Fb q + 1) ^ dLS
  let clockB : MaxSATQuery → ℕ := fun q => Lq q + 5
  let Tpoly : MaxSATQuery → ℕ := fun q =>
    cFT * (Lq q + 1) ^ dFT + cRT * (Lq q + 1) ^ dRT + 2 * Lq q +
      (K * ((Hb q + 1) * (Fb q + 1)) ^ K + TLb q + (clockB q + 1) ^ 2)
  let Spoly : MaxSATQuery → ℕ := fun q =>
    cFS * (Lq q + 1) ^ dFS + cRS * (Lq q + 1) ^ dRS + 2 * Lq q +
      K * ((Hb q + 1) * (Fb q + 1)) ^ K + SLb q + clockB q
  have hTpoly : PolyBounded Lq Tpoly := by
    have hFb : PolyBounded Lq Fb :=
      ((PolyBounded.const 1000).mul ((PolyBounded.self.add (.const 1)).pow 3)).add (.const 50)
    have hHb : PolyBounded Lq Hb := ((PolyBounded.const 111).mul .self).add (.const 2)
    have hTLb : PolyBounded Lq TLb :=
      (PolyBounded.const cLT).mul ((hFb.add (.const 1)).pow dLT)
    have hclk : PolyBounded Lq clockB := PolyBounded.self.add (.const 5)
    exact ((((PolyBounded.of_forall_le cFT dFT fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRT dRT fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K)).add
        hTLb).add ((hclk.add (.const 1)).pow 2)))
  have hSpoly : PolyBounded Lq Spoly := by
    have hFb : PolyBounded Lq Fb :=
      ((PolyBounded.const 1000).mul ((PolyBounded.self.add (.const 1)).pow 3)).add (.const 50)
    have hHb : PolyBounded Lq Hb := ((PolyBounded.const 111).mul .self).add (.const 2)
    have hSLb : PolyBounded Lq SLb :=
      (PolyBounded.const cLS).mul ((hFb.add (.const 1)).pow dLS)
    have hclk : PolyBounded Lq clockB := PolyBounded.self.add (.const 5)
    exact (((((PolyBounded.of_forall_le cFS dFS fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRS dRS fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K))).add
      hSLb).add hclk
  have hrootEval : ∀ q : MaxSATQuery,
      let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
      let k₀ := maxSatEffK q
      ∃ N H : ℕ,
        maxSatRoot q = Sum.inl (F₀, k₀) ∧
        (encCNF F₀).length ≤ Lq q ∧
        k₀ ≤ F₀.length ∧
        maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl (F₀, k₀)) (yesVal (F₀, k₀)) N H ∧
        (N : ℝ) ≤ 5 * mainBase ^ k₀ - 1 ∧
        H ≤ Hb q := fun q => by
    let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
    let k₀ := maxSatEffK q
    have hroot_eq : maxSatRoot q = Sum.inl (F₀, k₀) := by
      unfold maxSatRoot
      dsimp only [F₀, k₀, maxSatEffK]
      split_ifs <;> rfl
    have hwf₀ : WellFormedCNF F₀ := by
      dsimp only [F₀]; split_ifs
      · exact wellFormedCNF_cleanCNF q.formula
      · intro c hc; cases hc
    have hk₀_le : k₀ ≤ F₀.length := by
      dsimp only [F₀, k₀, maxSatEffK]; split_ifs with h <;> [exact h; exact le_rfl]
    have hF₀_enc : (encCNF F₀).length ≤ Lq q := by
      have hqF : (encCNF q.formula).length ≤ Lq q := by
        simp only [Lq, encMaxSATQuery_apply, encMaxSATQueryFields]
        exact length_le_encPair_left encCNF encNat (q.formula, q.target)
      have hclean_enc : (encCNF (cleanCNF q.formula)).length ≤ (encCNF q.formula).length := by
        change (encList (encClause encNat) (cleanCNF q.formula)).length ≤
          (encList (encClause encNat) q.formula).length
        rw [cleanCNF_eq_filter_map]
        exact (length_encList_sublist _ List.filter_sublist).trans
          (length_encList_map_le _ _ fun c _ => by
            rw [cleanClause_eq_eraseDups]
            exact length_encList_sublist _ (List.eraseDups_sublist c))
      dsimp only [F₀]; split_ifs
      · exact hclean_enc.trans hqF
      · simp [encCNF, encList_nil]
    obtain ⟨N, H, heval, hN, hH⟩ := maxSatScheme_eval (F₀ := F₀) (k₀ := k₀) k₀ (F₀, k₀) le_rfl
      ⟨hwf₀, le_rfl, fun _ hv => hv, le_rfl⟩
    have hkL := maxSatEffK_le_encLen q
    exact ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, hN, hH.trans (by dsimp only [Hb, Lq, k₀]; omega)⟩
  have hcertFT : cert.FactorTimePolySpace (fun q => maxSatFuel q + 1) := by
    have hSpace : PolyBounded Lq cert.space := by
      refine hSpoly.mono fun q => ?_
      let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
      let k₀ := maxSatEffK q
      obtain ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, _, hHle⟩ := hrootEval q
      obtain ⟨hb1, hb2, hb3⟩ := maxSatInv_encoding_bounds F₀ k₀ hk₀_le
      have hFb_ge : 1000 * ((encCNF F₀).length + 1) ^ 3 + 50 ≤ Fb q := by
        dsimp only [Fb, Lq, F₀] at hF₀_enc ⊢
        have := Nat.pow_le_pow_left (Nat.add_le_add_right hF₀_enc 1) 3
        omega
      have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
          (encSum (encPair encCNF encNat) encSetSystem x).length ≤ Fb q ∧
          (maxSatScheme.isLeaf x = true → cleaf.time x ≤ TLb q ∧ cleaf.space x ≤ SLb q) :=
        fun x hx => by
          have hxl := (hb1 x hx).trans hFb_ge
          refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
          · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
          · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
      have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
        hroot_eq.symm ▸ heval
      have hres := (hK cfuel croot (maxSatInv F₀ k₀) (Fb q) (TLb q) (SLb q) hnode
        (fun x f hf => (hb2 x f hf).trans hFb_ge)
        (fun y hy => (hb3 y hy).trans hFb_ge) q (yesVal (F₀, k₀)) N H heval').2
      have hclk : (encNat (maxSatFuel q)).length ≤ clockB q :=
        (length_encNat_maxSatFuel_le q).trans (by
          have := maxSatEffK_le_encLen q; dsimp only [clockB, Lq]; omega)
      have hpowH : K * ((H + 1) * (Fb q + 1)) ^ K ≤ K * ((Hb q + 1) * (Fb q + 1)) ^ K :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
      have hfs := hFS q; have hrs := hRS q
      dsimp only [cert, Spoly, cfuel, croot, Lq] at hres hfs hrs ⊢
      omega
    refine NativeCertificate.FactorTimePolySpace.of_polyBounded hTpoly hSpace fun q => ?_
    let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
    let k₀ := maxSatEffK q
    obtain ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, _, hHle⟩ := hrootEval q
    obtain ⟨hb1, hb2, hb3⟩ := maxSatInv_encoding_bounds F₀ k₀ hk₀_le
    have hFb_ge : 1000 * ((encCNF F₀).length + 1) ^ 3 + 50 ≤ Fb q := by
      dsimp only [Fb, Lq, F₀] at hF₀_enc ⊢
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hF₀_enc 1) 3
      omega
    have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
        (encSum (encPair encCNF encNat) encSetSystem x).length ≤ Fb q ∧
        (maxSatScheme.isLeaf x = true → cleaf.time x ≤ TLb q ∧ cleaf.space x ≤ SLb q) :=
      fun x hx => by
        have hxl := (hb1 x hx).trans hFb_ge
        refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
        · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
        · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
    have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
      hroot_eq.symm ▸ heval
    have hres := (hK cfuel croot (maxSatInv F₀ k₀) (Fb q) (TLb q) (SLb q) hnode
      (fun x f hf => (hb2 x f hf).trans hFb_ge)
      (fun y hy => (hb3 y hy).trans hFb_ge) q (yesVal (F₀, k₀)) N H heval').1
    have hclk : (encNat (maxSatFuel q)).length ≤ clockB q :=
      (length_encNat_maxSatFuel_le q).trans (by
        have := maxSatEffK_le_encLen q; dsimp only [clockB, Lq]; omega)
    have hpowH : K * ((H + 1) * (Fb q + 1)) ^ K ≤ K * ((Hb q + 1) * (Fb q + 1)) ^ K :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
    have hclkSq : ((encNat (maxSatFuel q)).length + 1) ^ 2 ≤ (clockB q + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hclk 1) 2
    have hft := hFT q; have hrt := hRT q
    dsimp only [cert, cfuel, croot, Lq] at hres hft hrt ⊢
    set F1 := maxSatFuel q + 1
    have hF1_ge1 : 1 ≤ F1 := Nat.succ_pos _
    set A1 := cFT * ((encMaxSATQuery q).length + 1) ^ dFT +
      cRT * ((encMaxSATQuery q).length + 1) ^ dRT + 2 * (encMaxSATQuery q).length
    set A2 := K * ((Hb q + 1) * (Fb q + 1)) ^ K + TLb q + (clockB q + 1) ^ 2
    have hA1 : cfuel.time q + croot.time q + 2 * (encMaxSATQuery q).length ≤ A1 := by
      dsimp only [A1, cfuel, croot]; omega
    have hA2 : K * ((H + 1) * (Fb q + 1)) ^ K + TLb q +
        ((encNat (maxSatFuel q)).length + 1) ^ 2 ≤ A2 := by
      dsimp only [A2]; omega
    have hmul : F1 * (K * ((H + 1) * (Fb q + 1)) ^ K + TLb q +
        ((encNat (maxSatFuel q)).length + 1) ^ 2) ≤ F1 * A2 :=
      Nat.mul_le_mul_left F1 hA2
    have hA1_le : A1 ≤ F1 * A1 := Nat.le_mul_of_pos_left A1 hF1_ge1
    have hsum : A1 + F1 * A2 ≤ F1 * (A1 + A2) :=
      calc A1 + F1 * A2 ≤ F1 * A1 + F1 * A2 := Nat.add_le_add_right hA1_le _
        _ = F1 * (A1 + A2) := (Nat.mul_add F1 A1 A2).symm
    exact hres.trans ((Nat.add_le_add hA1 hmul).trans hsum)
  let post : MaxSATQuery × Option (Option ℕ) → Bool := fun p =>
    decide (p.1.target ≤ (cleanCNF p.1.formula).length) && (p.2 == some (some 1))
  have hpost : ComputableInPolyTime post
      (encPair encMaxSATQuery (encOption (encOption encNat))) encBool := by
    let eIn := encPair encMaxSATQuery (encOption (encOption encNat))
    have hF : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => cleanCNF p.1.formula) eIn encCNF :=
      computableInPolyTime_cleanCNF.comp (encMaxSATQuery_formula_polyTime (fst encMaxSATQuery _))
    have hk : ComputableInPolyTime (fun p : MaxSATQuery × Option (Option ℕ) => p.1.target)
        eIn encNat :=
      encMaxSATQuery_target_polyTime (fst encMaxSATQuery _)
    have hlenB : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => (cleanCNF p.1.formula).length) eIn encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
    unfold post
    exact bool_and' (binary_le' hk hlenB)
      (ComputableInPolyTime.beq (snd encMaxSATQuery _) (const (some (some 1))))
  let cPair :=
    (NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).prod cert
  have hPair : cPair.FactorTimePolySpace (fun q => maxSatFuel q + 1) := by
    have h1 := (NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).mono
      fun q => Nat.succ_pos (maxSatFuel q)
    exact h1.prod_same hcertFT
  let cRaw := (NativeCertificate.ofPolyTime hpost).comp cPair
  have hRaw : cRaw.FactorTimePolySpace (fun q => maxSatFuel q + 1) :=
    hPair.comp_ofPolyTime (fun q => Nat.succ_pos _) hpost
  let cDec : NativeCertificate maxSatDec encMaxSATQuery encBool := cRaw.congr fun _ => rfl
  refine ⟨cDec, hRaw, fun q => ?_⟩
  let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
  let k₀ := maxSatEffK q
  obtain ⟨N, H, hroot_eq, _, _, heval, hN, _⟩ := hrootEval q
  have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
    hroot_eq.symm ▸ heval
  have hrun : maxSatScheme.run maxSatFuel maxSatRoot q = some (yesVal (F₀, k₀)) := by
    apply Scheme.run_eq_some heval'
    have hfuel := maxSatFuel_ge q
    have h1 : 1 ≤ N := heval.one_le
    have hR : ((2 * N - 1 : ℕ) : ℝ) ≤ (maxSatFuel q : ℝ) := by
      have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      rw [hsub]; linarith
    exact_mod_cast hR
  change maxSatDec q = true ↔ q ∈ MaxSATThreshold
  rw [maxSatDec, hrun]
  rcases q with ⟨F, k⟩
  simp only [← yesInstance_iff_mem_maxSATThreshold, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  by_cases hkl : k ≤ (cleanCNF F).length
  · have hF₀ : F₀ = cleanCNF F := by simp only [F₀, hkl, ↓reduceIte]
    have hk₀ : k₀ = k := by simp [k₀, maxSatEffK, hkl]
    rw [hF₀, hk₀, Option.some.injEq, yesVal_eq_some_one_iff, yesInstance_cleanCNF_iff]
    simp [hkl]
  · have hlt : (cleanCNF F).length < k := by omega
    have hNo : ¬ YesInstance F k := fun hY =>
      not_yesInstance_of_length_lt hlt ((yesInstance_cleanCNF_iff F k).mpr hY)
    simp [hkl, hNo]

/-- **Main Theorem (`mainthm`, Section 5.2)**: Parameterized unweighted MaxSAT
(`Cslib.Complexity.MaxSATThreshold`) is decidable in time `O*((13248 / 10000) ^ k)` on a
multi-tape Turing machine, unconditionally under standard Lean axioms. -/
theorem theorem_mainthm :
    ∃ e : ℕ, Cslib.Complexity.DecidableInTimeO MaxSATThreshold encMaxSATQuery
      (fun q => (13248 / 10000 : ℝ) ^ q.target * ((encMaxSATQuery q).length + 1) ^ e) := by
  obtain ⟨cDec, hcDec, hiff⟩ := exists_maxSatDec_factorTime
  obtain ⟨e, hcomp⟩ := hcDec.computableInO
  refine ⟨e, Cslib.Complexity.DecidableInTimeO.mono
    (Cslib.Complexity.DecidableInTimeO.of_computableInO hcomp
      (fun q => (hiff q).symm) (fun q => le_rfl))
    21 (fun q => ?_) (fun q => by positivity)⟩
  have hfuel_le := maxSatFuel_le q
  have hk_le : maxSatEffK q ≤ q.target := by
    unfold maxSatEffK; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have hpow_le : mainBase ^ maxSatEffK q ≤ (13248 / 10000 : ℝ) ^ q.target := by
    calc mainBase ^ maxSatEffK q
        ≤ mainBase ^ q.target := pow_le_pow_right₀ one_lt_mainBase.le hk_le
      _ ≤ (13248 / 10000 : ℝ) ^ q.target :=
        pow_le_pow_left₀ (by linarith [one_lt_mainBase]) mainBase_le_13248 q.target
  have h1 : (1 : ℝ) ≤ mainBase ^ maxSatEffK q := one_le_pow₀ one_lt_mainBase.le
  have hK : ((maxSatFuel q + 1 : ℕ) : ℝ) ≤ 21 * (13248 / 10000 : ℝ) ^ q.target := by
    push_cast; linarith
  have hpoly_nn : (0 : ℝ) ≤ (((encMaxSATQuery q).length + 1 : ℕ) : ℝ) ^ e := by positivity
  have hmul := mul_le_mul_of_nonneg_right hK hpoly_nn
  push_cast at hmul ⊢
  linarith [show (0 : ℝ) ≤ 21 by norm_num]

/-! ### Constructive search solver (`theorem_mainthm_search`) -/

private abbrev MSFindState := (MaxSATQuery × (List (ℕ × Bool) × List ℕ)) × Bool

private abbrev encMSFindState : MSFindState ↪ List Bool :=
  encPair (encPair encMaxSATQuery (encPair (encList (encPair encNat encBool)) (encList encNat)))
    encBool

private def maxSatFindInitPost (p : MaxSATQuery × Bool) : MSFindState :=
  let F₀ := cleanCNF p.1.formula
  ((⟨F₀, p.1.target⟩, ([], F₀.distinctVars)), p.2)

private def maxSatFindInit (q : MaxSATQuery) : MSFindState :=
  maxSatFindInitPost (q, maxSatDec q)

private def maxSatFindQueryT (st : MSFindState) : MaxSATQuery :=
  let F := st.1.1.formula
  let k := st.1.1.target
  let v := st.1.2.2.headD 0
  ⟨assignLit F (v, true), k - litOcc F (v, true)⟩

private def maxSatFindPost (p : MSFindState × Bool) : MSFindState :=
  let st := p.1
  if !st.2 || st.1.2.2.isEmpty then st
  else
    let F := st.1.1.formula
    let k := st.1.1.target
    let ρ := st.1.2.1
    let v := st.1.2.2.headD 0
    let rest := st.1.2.2.tail
    let b := p.2
    ((⟨assignLit F (v, b), k - litOcc F (v, b)⟩, ((v, b) :: ρ, rest)), true)

private def maxSatFindStep (st : MSFindState) : MSFindState :=
  maxSatFindPost (st, maxSatDec (maxSatFindQueryT st))

private def maxSatFindFinish (st : MSFindState) : Option (List (ℕ × Bool)) :=
  if st.2 then some st.1.2.1 else none

/-- Constructive search solver for `MaxSATThreshold` (Figure 2, Section 5.2, Theorem 5.5):
decides `q ∈ MaxSATThreshold` and constructs an explicit satisfying assignment
`List (ℕ × Bool)` via self-reduction over `maxSatDec`. -/
def maxSatSolve (q : MaxSATQuery) : Option (List (ℕ × Bool)) :=
  maxSatFindFinish
    (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q))

private theorem length_encList_le_elem_ms {α : Type} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a r ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem length_encCNF_cleanCNF_le_ms (F : CNF ℕ) :
    (encCNF (cleanCNF F)).length ≤ (encCNF F).length := by
  change (encList (encClause encNat) (cleanCNF F)).length ≤
    (encList (encClause encNat) F).length
  rw [cleanCNF_eq_filter_map]
  exact (length_encList_sublist _ List.filter_sublist).trans
    (length_encList_map_le _ _ fun c _ => by
      rw [cleanClause_eq_eraseDups]
      exact length_encList_sublist _ (List.eraseDups_sublist c))

private theorem evalPartial_cons_eq_ms (ρ : List (ℕ × Bool)) (v : ℕ) (b : Bool) :
    evalPartial ((v, b) :: ρ) v = some b := by
  change (((((v, b) :: ρ).find? (fun p => decide (p.1 = v))).map Prod.snd)) = some b
  simp

private theorem evalPartial_cons_ne_ms (ρ : List (ℕ × Bool)) {v w : ℕ} (b : Bool) (hne : v ≠ w) :
    evalPartial ((v, b) :: ρ) w = evalPartial ρ w := by
  change (((((v, b) :: ρ).find? (fun p => decide (p.1 = w))).map Prod.snd)) =
    ((ρ.find? (fun p => decide (p.1 = w))).map Prod.snd)
  simp [hne]

private theorem setLit_evalAssoc_eq {ρ : List (ℕ × Bool)} {v : ℕ} {b : Bool}
    (h : evalPartial ρ v = some b) :
    setLit (evalAssoc ρ) (v, b) = evalAssoc ρ :=
  setLit_self_eq (evalAssoc ρ) (by
    rw [Literal.eval_eq_true_iff]
    change (evalPartial ρ v).getD false = b
    rw [h, Option.getD_some])

private theorem maxSatFind_backward
    (hDec : ∀ q : MaxSATQuery, maxSatDec q = true ↔ q ∈ MaxSATThreshold) :
    ∀ (m : ℕ) (st : MSFindState),
      st.2 = true → st.1.2.2.length = m →
      WellFormedCNF st.1.1.formula →
      (∀ c ∈ st.1.1.formula, ∀ l ∈ c, l.1 ∈ st.1.2.2) →
      st.1.2.2.Nodup →
      (∀ p ∈ st.1.2.1, p.1 ∉ st.1.2.2) →
      YesInstance st.1.1.formula st.1.1.target →
      (maxSatFindStep^[m] st).2 = true ∧
      (∀ x, x ∉ st.1.2.2 →
        evalPartial (maxSatFindStep^[m] st).1.2.1 x = evalPartial st.1.2.1 x) ∧
      st.1.1.target ≤ satCount (evalAssoc (maxSatFindStep^[m] st).1.2.1) st.1.1.formula := by
  intro m
  induction m with
  | zero =>
    intro st hok hlen hwf hvars _ _ hYes
    have hnil : st.1.2.2 = [] := List.length_eq_zero_iff.mp hlen
    have hF : st.1.1.formula = [] := by
      by_contra hne
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      have hcne := (hwf c hc).2
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hcne
      have hmem := hvars c hc l hl
      rw [hnil] at hmem
      simp at hmem
    obtain ⟨σ, hσ⟩ := hYes
    have hsat0 : satCount σ st.1.1.formula = 0 := by rw [hF]; rfl
    have hk0 : st.1.1.target = 0 := by omega
    refine ⟨hok, fun _ _ => rfl, by omega⟩
  | succ m ih =>
    intro st hok hlen hwf hvars hnd hdisj hYes
    obtain ⟨v, rest, hvs⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_eq_add_one hlen)
    have hrest_len : rest.length = m := by rw [hvs, List.length_cons] at hlen; omega
    have hnd' := (List.nodup_cons.mp (hvs ▸ hnd))
    have hv_notin : v ∉ rest := hnd'.1
    have hrest_nd : rest.Nodup := hnd'.2
    set b := maxSatDec (maxSatFindQueryT st)
    have hq_eq : maxSatFindQueryT st =
        ⟨assignLit st.1.1.formula (v, true),
          st.1.1.target - litOcc st.1.1.formula (v, true)⟩ := by
      simp [maxSatFindQueryT, hvs]
    have hstep_eq : maxSatFindStep st =
        ((⟨assignLit st.1.1.formula (v, b),
           st.1.1.target - litOcc st.1.1.formula (v, b)⟩,
          ((v, b) :: st.1.2.1, rest)), true) := by
      change maxSatFindPost (st, b) = _
      unfold maxSatFindPost
      simp only [hok, Bool.not_true, hvs, List.isEmpty_cons, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons]
    have hYes_next :
        YesInstance (assignLit st.1.1.formula (v, b))
          (st.1.1.target - litOcc st.1.1.formula (v, b)) := by
      cases hb : b
      · have hnotT : maxSatDec ⟨assignLit st.1.1.formula (v, true),
            st.1.1.target - litOcc st.1.1.formula (v, true)⟩ ≠ true := by
          rw [← hq_eq]; change b ≠ true; rw [hb]; simp
        have hnotY : ¬ YesInstance (assignLit st.1.1.formula (v, true))
            (st.1.1.target - litOcc st.1.1.formula (v, true)) := by
          intro hYT
          apply hnotT
          rw [hDec]
          exact (yesInstance_iff_mem_maxSATThreshold _ _).mp hYT
        obtain ⟨σ, hσ⟩ := hYes
        have hsig_v : σ v = false := by
          by_contra hvt
          have hvt' : σ v = true := Bool.eq_true_of_not_eq_false hvt
          apply hnotY
          exact (yesInstance_assignLit_iff _ _ _).mpr ⟨σ, by simp [Literal.eval, hvt'], hσ⟩
        exact (yesInstance_assignLit_iff _ _ _).mpr ⟨σ, by simp [Literal.eval, hsig_v], hσ⟩
      · have hT : maxSatDec (maxSatFindQueryT st) = true := hb
        rw [hq_eq, hDec] at hT
        exact (yesInstance_iff_mem_maxSATThreshold _ _).mpr hT
    have hvars_next : ∀ c ∈ assignLit st.1.1.formula (v, b), ∀ l ∈ c, l.1 ∈ rest := by
      intro c hc l hl
      obtain ⟨_, c₀, hc₀, hzb, rfl⟩ := mem_assignLit_iff.mp hc
      have hlf := List.mem_filter.mp hl
      have hl_mem := hvars c₀ hc₀ l hlf.1
      rw [hvs, List.mem_cons] at hl_mem
      rcases hl_mem with rfl | hr
      · exfalso
        cases hb_val : b <;> cases hb' : l.2
        · exact hzb (by rw [hb_val, ← hb']; exact hlf.1)
        · exact (decide_eq_true_eq.mp hlf.2) (by
            rw [hb_val]; simp only [Std.Sat.Literal.negate]; exact Prod.ext rfl hb')
        · exact (decide_eq_true_eq.mp hlf.2) (by
            rw [hb_val]; simp only [Std.Sat.Literal.negate]; exact Prod.ext rfl hb')
        · exact hzb (by rw [hb_val, ← hb']; exact hlf.1)
      · exact hr
    have hdisj_next : ∀ p ∈ (v, b) :: st.1.2.1, p.1 ∉ rest := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hv_notin
      · exact fun hmem => hdisj p hp (hvs ▸ List.mem_cons_of_mem v hmem)
    rw [Function.iterate_succ_apply, hstep_eq]
    obtain ⟨hok_end, hpres, hsat_next⟩ :=
      ih ((⟨assignLit st.1.1.formula (v, b), st.1.1.target - litOcc st.1.1.formula (v, b)⟩,
        ((v, b) :: st.1.2.1, rest)), true) rfl hrest_len (wellFormedCNF_assignLit hwf _)
        hvars_next hrest_nd hdisj_next hYes_next
    have hv_end : evalPartial (maxSatFindStep^[m]
        ((⟨assignLit st.1.1.formula (v, b),
           st.1.1.target - litOcc st.1.1.formula (v, b)⟩,
          ((v, b) :: st.1.2.1, rest)), true)).1.2.1 v = some b := by
      rw [hpres v hv_notin, evalPartial_cons_eq_ms]
    have hsat_cur :
        st.1.1.target ≤
          satCount (evalAssoc (maxSatFindStep^[m]
            ((⟨assignLit st.1.1.formula (v, b),
               st.1.1.target - litOcc st.1.1.formula (v, b)⟩,
              ((v, b) :: st.1.2.1, rest)), true)).1.2.1) st.1.1.formula := by
      have hcongr := satCount_assignLit
        (evalAssoc (maxSatFindStep^[m]
          ((⟨assignLit st.1.1.formula (v, b),
             st.1.1.target - litOcc st.1.1.formula (v, b)⟩,
            ((v, b) :: st.1.2.1, rest)), true)).1.2.1)
        st.1.1.formula (v, b)
      rw [setLit_evalAssoc_eq hv_end] at hcongr
      dsimp only at hsat_next
      omega
    refine ⟨hok_end, fun x hx => ?_, hsat_cur⟩
    have hx_rest : x ∉ rest := fun hm => hx (hvs ▸ List.mem_cons_of_mem v hm)
    have hxv : v ≠ x := fun heq => hx (hvs ▸ heq ▸ List.mem_cons_self)
    rw [hpres x hx_rest, evalPartial_cons_ne_ms _ _ hxv]

/-- Exact specification of `maxSatSolve`: returns `none` iff `q ∉ MaxSATThreshold`, and otherwise
returns an explicit assignment `ρ` satisfying `q.target ≤ satCount (evalAssoc ρ) q.formula`. -/
theorem maxSatSolve_spec (q : MaxSATQuery) :
    match maxSatSolve q with
    | none => q ∉ MaxSATThreshold
    | some ρ => q ∈ MaxSATThreshold ∧ q.target ≤ satCount (evalAssoc ρ) q.formula := by
  obtain ⟨_, _, hDecEq⟩ := exists_maxSatDec_factorTime
  by_cases hdec : maxSatDec q = true
  · have hmem : q ∈ MaxSATThreshold := (hDecEq q).mp hdec
    have hYes0 : YesInstance (cleanCNF q.formula) q.target :=
      (yesInstance_cleanCNF_iff q.formula q.target).mpr
        ((yesInstance_iff_mem_maxSATThreshold _ _).mpr hmem)
    have hinit : maxSatFindInit q =
        ((⟨cleanCNF q.formula, q.target⟩, ([], (cleanCNF q.formula).distinctVars)), true) := by
      simp [maxSatFindInit, maxSatFindInitPost, hdec]
    obtain ⟨hok_end, _, hsat_clean⟩ := maxSatFind_backward hDecEq
      (cleanCNF q.formula).distinctVars.length (maxSatFindInit q)
      (by rw [hinit]) (by rw [hinit]) (wellFormedCNF_cleanCNF q.formula)
      (fun c hc l hl => by
        rw [hinit]
        exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩))
      (by rw [hinit]; exact CNF.nodup_distinctVars _)
      (fun _ hp => by rw [hinit] at hp; simp at hp)
      (by rw [hinit]; exact hYes0)
    unfold maxSatSolve maxSatFindFinish
    rw [hok_end]
    simp only [↓reduceIte]
    have hsat_orig : q.target ≤ satCount
        (evalAssoc (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length]
          (maxSatFindInit q)).1.2.1) q.formula := by
      have := satCount_cleanCNF
        (evalAssoc (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length]
          (maxSatFindInit q)).1.2.1) q.formula
      have hinit_f : (maxSatFindInit q).1.1 = ⟨cleanCNF q.formula, q.target⟩ := by rw [hinit]
      rw [hinit_f] at hsat_clean
      dsimp only at hsat_clean
      omega
    exact ⟨hmem, hsat_orig⟩
  · have hdecf : maxSatDec q = false := Bool.eq_false_iff.mpr hdec
    have hnotMem : q ∉ MaxSATThreshold := fun hmem => hdec ((hDecEq q).mpr hmem)
    have hinit : maxSatFindInit q =
        ((⟨cleanCNF q.formula, q.target⟩, ([], (cleanCNF q.formula).distinctVars)), false) := by
      simp [maxSatFindInit, maxSatFindInitPost, hdecf]
    have hfix : maxSatFindStep (maxSatFindInit q) = maxSatFindInit q := by
      rw [hinit]; simp [maxSatFindStep, maxSatFindPost]
    have hiter_f : (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length]
        (maxSatFindInit q)).2 = false := by
      rw [Function.iterate_fixed hfix _, hinit]
    unfold maxSatSolve maxSatFindFinish
    rw [hiter_f]
    exact hnotMem

/-- **Main Theorem (`mainthm`, Section 5.2, Figure 2 search version)**: Given a MaxSAT query
`q = (F, k)`, `maxSatSolve q` decides membership in `MaxSATThreshold` and, whenever `q ∈
MaxSATThreshold`, constructs an explicit assignment `ρ : List (ℕ × Bool)` satisfying
`q.target ≤ satCount (evalAssoc ρ) q.formula` in time `O*((13248 / 10000) ^ k)` and polynomial
space on a multi-tape Turing machine. -/
theorem theorem_mainthm_search :
    ∃ (solve : MaxSATQuery → Option (List (ℕ × Bool))) (e c : ℕ) (t s : MaxSATQuery → ℕ),
      ComputableInO solve encMaxSATQuery (encOption (encList (encPair encNat encBool))) t s ∧
      (∀ q : MaxSATQuery, (t q : ℝ) ≤
        c * ((13248 / 10000 : ℝ) ^ q.target * ((encMaxSATQuery q).length + 1) ^ e) + c) ∧
      (∀ q : MaxSATQuery, s q ≤ c * ((encMaxSATQuery q).length + 1) ^ e + c) ∧
      (∀ q : MaxSATQuery,
        match solve q with
        | none => q ∉ MaxSATThreshold
        | some ρ => q ∈ MaxSATThreshold ∧ q.target ≤ satCount (evalAssoc ρ) q.formula) := by
  obtain ⟨cDec, hcDec, hDecEq⟩ := exists_maxSatDec_factorTime
  have hInitPost : ComputableInPolyTime maxSatFindInitPost
      (encPair encMaxSATQuery encBool) encMSFindState := by
    have hF0 : ComputableInPolyTime
        (fun p : MaxSATQuery × Bool => cleanCNF p.1.formula)
        (encPair encMaxSATQuery encBool) encCNF :=
      computableInPolyTime_cleanCNF.comp
        (encMaxSATQuery_formula_polyTime (fst encMaxSATQuery encBool))
    have hk0 : ComputableInPolyTime (fun p : MaxSATQuery × Bool => p.1.target)
        (encPair encMaxSATQuery encBool) encNat :=
      encMaxSATQuery_target_polyTime (fst encMaxSATQuery encBool)
    have hdv : ComputableInPolyTime
        (fun p : MaxSATQuery × Bool => (cleanCNF p.1.formula).distinctVars)
        (encPair encMaxSATQuery encBool) (encList encNat) :=
      (CNF.computableInPolyTime_distinctVars encNat).comp hF0
    have hq0 : ComputableInPolyTime
        (fun p : MaxSATQuery × Bool => (⟨cleanCNF p.1.formula, p.1.target⟩ : MaxSATQuery))
        (encPair encMaxSATQuery encBool) encMaxSATQuery :=
      (encMaxSATQuery_mk_polyTime hF0 hk0)
    have hst := ((hq0.prod
      ((const (encOut := encList (encPair encNat encBool)) ([] : List (ℕ × Bool))).prod hdv)).prod
      (snd encMaxSATQuery encBool))
    exact hst.of_enc_eq fun _ => rfl
  have hQueryT : ComputableInPolyTime maxSatFindQueryT encMSFindState encMaxSATQuery := by
    have hF : ComputableInPolyTime (fun st : MSFindState => st.1.1.formula)
        encMSFindState encCNF :=
      encMaxSATQuery_formula_polyTime ((fst _ _).comp (fst _ encBool))
    have hk : ComputableInPolyTime (fun st : MSFindState => st.1.1.target)
        encMSFindState encNat :=
      encMaxSATQuery_target_polyTime ((fst _ _).comp (fst _ encBool))
    have hv : ComputableInPolyTime (fun st : MSFindState => st.1.2.2.headD 0)
        encMSFindState encNat := by fun_prop
    have hz : ComputableInPolyTime (fun st : MSFindState => (st.1.2.2.headD 0, true))
        encMSFindState (encPair encNat encBool) := hv.prod (const true)
    have hF' := computableInPolyTime_assignLit' hF hz
    have hk' := binary_sub' hk (computableInPolyTime_litOcc' hF hz)
    exact (encMaxSATQuery_mk_polyTime hF' hk').of_enc_eq fun _ => rfl
  have hPost :
      ComputableInPolyTime maxSatFindPost (encPair encMSFindState encBool) encMSFindState := by
    let eIn := encPair encMSFindState encBool
    have hcond : ComputableInPolyTime
        (fun p : MSFindState × Bool => !p.1.2 || p.1.1.2.2.isEmpty) eIn encBool := by fun_prop
    have hF : ComputableInPolyTime (fun p : MSFindState × Bool => p.1.1.1.formula) eIn encCNF :=
      encMaxSATQuery_formula_polyTime ((fst _ _).comp ((fst _ encBool).comp (fst _ encBool)))
    have hk : ComputableInPolyTime (fun p : MSFindState × Bool => p.1.1.1.target) eIn encNat :=
      encMaxSATQuery_target_polyTime ((fst _ _).comp ((fst _ encBool).comp (fst _ encBool)))
    have hρ : ComputableInPolyTime (fun p : MSFindState × Bool => p.1.1.2.1)
        eIn (encList (encPair encNat encBool)) := by fun_prop
    have hv : ComputableInPolyTime (fun p : MSFindState × Bool => p.1.1.2.2.headD 0)
        eIn encNat := by fun_prop
    have hrest : ComputableInPolyTime (fun p : MSFindState × Bool => p.1.1.2.2.tail)
        eIn (encList encNat) := by fun_prop
    have hz : ComputableInPolyTime (fun p : MSFindState × Bool => (p.1.1.2.2.headD 0, p.2))
        eIn (encPair encNat encBool) := hv.prod (snd encMSFindState encBool)
    have hF' := computableInPolyTime_assignLit' hF hz
    have hk' := binary_sub' hk (computableInPolyTime_litOcc' hF hz)
    have hρ' := (cons (encPair encNat encBool)).comp (hz.prod hρ)
    have hnext := ((encMaxSATQuery_mk_polyTime hF' hk').prod (hρ'.prod hrest)).prod
      (const (encOut := encBool) true)
    exact (ComputableInPolyTime.ite hcond (fst encMSFindState encBool) hnext).of_enc_eq fun p =>
      congrArg _ (by unfold maxSatFindPost; rfl)
  have hFinish : ComputableInPolyTime maxSatFindFinish encMSFindState
      (encOption (encList (encPair encNat encBool))) := by
    have hcond : ComputableInPolyTime (fun st : MSFindState => st.2) encMSFindState encBool := by
      fun_prop
    have hsome : ComputableInPolyTime (fun st : MSFindState => some st.1.2.1)
        encMSFindState (encOption (encList (encPair encNat encBool))) := by fun_prop
    exact (ComputableInPolyTime.ite hcond hsome (const none)).of_enc_eq fun _ => rfl
  have hCount : ComputableInPolyTime
      (fun q : MaxSATQuery => (cleanCNF q.formula).distinctVars.length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((length_list encNat).comp
      ((CNF.computableInPolyTime_distinctVars encNat).comp
        (computableInPolyTime_cleanCNF.comp (encMaxSATQuery_formula_polyTime
          (id' (encIn := encMaxSATQuery))))))
  let cInit : NativeCertificate maxSatFindInit encMaxSATQuery encMSFindState :=
    ((NativeCertificate.ofPolyTime hInitPost).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encMaxSATQuery))).prod cDec)).congr
      fun _ => rfl
  let cStep : NativeCertificate maxSatFindStep encMSFindState encMSFindState :=
    ((NativeCertificate.ofPolyTime hPost).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encMSFindState))).prod
        (cDec.comp (NativeCertificate.ofPolyTime hQueryT)))).congr
      fun _ => rfl
  let cLoop := NativeCertificate.iterate (NativeCertificate.ofPolyTime hCount) cInit cStep
  let cSolve : NativeCertificate maxSatSolve encMaxSATQuery
      (encOption (encList (encPair encNat encBool))) :=
    ((NativeCertificate.ofPolyTime hFinish).comp cLoop).congr fun _ => rfl
  let Kms : MaxSATQuery → ℕ := fun q => 10 * ((21705 ^ q.target) >>> (14 * q.target) + 1) + 1
  have hKms_ge1 : ∀ q, 1 ≤ Kms q := fun _ => Nat.le_add_left _ _
  have hKms_of_le : ∀ {q₀ q' : MaxSATQuery},
      q'.target ≤ q₀.target → maxSatFuel q' + 1 ≤ 2 * Kms q₀ := fun {q₀ q'} htle => by
    have hfuel' := maxSatFuel_le q'
    have hk_le : maxSatEffK q' ≤ q₀.target := by
      unfold maxSatEffK; split_ifs <;> omega
    have hpow' : mainBase ^ maxSatEffK q' ≤ mainBase ^ q₀.target :=
      pow_le_pow_right₀ one_lt_mainBase.le hk_le
    have hdiv : mainBase ^ q₀.target <
        ((21705 ^ q₀.target >>> (14 * q₀.target) + 1 : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hpow_pos : (0 : ℝ) < ((2 ^ (14 * q₀.target) : ℕ) : ℝ) := by positivity
      have hmul : 21705 ^ q₀.target <
          (21705 ^ q₀.target / 2 ^ (14 * q₀.target) + 1) * 2 ^ (14 * q₀.target) := by
        have := Nat.lt_div_mul_add (a := 21705 ^ q₀.target) (b := 2 ^ (14 * q₀.target))
          (Nat.pow_pos (by omega : 0 < 2))
        linarith
      have hmulR : ((21705 ^ q₀.target : ℕ) : ℝ) <
          ((21705 ^ q₀.target / 2 ^ (14 * q₀.target) + 1 : ℕ) : ℝ) *
            ((2 ^ (14 * q₀.target) : ℕ) : ℝ) := by
        exact_mod_cast hmul
      have hq : ((21705 ^ q₀.target : ℕ) : ℝ) / ((2 ^ (14 * q₀.target) : ℕ) : ℝ) <
          ((21705 ^ q₀.target / 2 ^ (14 * q₀.target) + 1 : ℕ) : ℝ) :=
        (div_lt_iff₀ hpow_pos).mpr hmulR
      have hb : mainBase ^ q₀.target =
          ((21705 ^ q₀.target : ℕ) : ℝ) / ((2 ^ (14 * q₀.target) : ℕ) : ℝ) := by
        rw [mainBase_eq_rat, show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num, div_pow, ← pow_mul]
        push_cast; rfl
      exact hb.symm ▸ hq
    have hK_eq : ((2 * Kms q₀ : ℕ) : ℝ) =
        20 * ((21705 ^ q₀.target >>> (14 * q₀.target) + 1 : ℕ) : ℝ) + 2 := by
      change ((2 * (10 * (21705 ^ q₀.target >>> (14 * q₀.target) + 1) + 1) : ℕ) : ℝ) = _
      push_cast; ring
    norm_num at hK_eq
    have hR : ((maxSatFuel q' + 1 : ℕ) : ℝ) ≤ ((2 * Kms q₀ : ℕ) : ℝ) := by
      push_cast at hdiv ⊢; linarith
    exact_mod_cast hR
  have hcInitFT : cInit.FactorTimePolySpace Kms := by
    have hpair := ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).mono
      fun q => Nat.succ_pos (maxSatFuel q)).prod_same hcDec
    have hcomp := hpair.comp_ofPolyTime (fun q => Nat.succ_pos _) hInitPost
    exact hcomp.mono_const 2 fun q => hKms_of_le le_rfl
  have hcStepFT :
      cStep.FactorTimePolySpace (fun st => maxSatFuel (maxSatFindQueryT st) + 1) := by
    have hsub := hcDec.comp_polyPre hQueryT (fun _ => Nat.succ_pos _)
    have hpair := ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encMSFindState))).mono
      fun _ => Nat.succ_pos _).prod_same hsub
    exact hpair.comp_ofPolyTime (fun _ => Nat.succ_pos _) hPost
  obtain ⟨CS, dS, hCS⟩ := hcStepFT
  obtain ⟨CI, dI, hCI⟩ := hcInitFT
  obtain ⟨cN, dN, hCN⟩ := (NativeCertificate.ofPolyTime_isPolynomial hCount).1.exists_le
  obtain ⟨cNS, dNS, hCNS⟩ := (NativeCertificate.ofPolyTime_isPolynomial hCount).2.exists_le
  obtain ⟨cFT, dFT, hFT⟩ := (NativeCertificate.ofPolyTime_isPolynomial hFinish).1.exists_le
  obtain ⟨cFS, dFS, hFS⟩ := (NativeCertificate.ofPolyTime_isPolynomial hFinish).2.exists_le
  have hstate_inv : ∀ (q₀ : MaxSATQuery) (j : ℕ), j ≤ (cleanCNF q₀.formula).distinctVars.length →
      let st := maxSatFindStep^[j] (maxSatFindInit q₀)
      st.1.1.target ≤ q₀.target ∧
      (encMSFindState st).length ≤ 50 * ((encMaxSATQuery q₀).length + 1) ^ 2 + 20 := by
    intro q₀ j hj
    set F₀ := cleanCNF q₀.formula
    have hinv_step : ∀ j ≤ F₀.distinctVars.length,
        let st := maxSatFindStep^[j] (maxSatFindInit q₀)
        st.1.1.target ≤ q₀.target ∧
        (encCNF st.1.1.formula).length ≤ (encCNF F₀).length ∧
        (∀ p ∈ st.1.2.1, p.1 ∈ F₀.distinctVars) ∧
        st.1.2.1.length ≤ j ∧
        st.1.2.2.Sublist F₀.distinctVars := fun j => by
      induction j with
      | zero =>
        intro _
        rw [Function.iterate_zero_apply]
        exact ⟨le_rfl, le_rfl, fun _ h => absurd h List.not_mem_nil, le_rfl, List.Sublist.refl _⟩
      | succ j ih =>
        intro hj
        obtain ⟨hk, hF, hmem, hlen, hsub⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set st := maxSatFindStep^[j] (maxSatFindInit q₀)
        unfold maxSatFindStep maxSatFindPost
        dsimp only
        split_ifs with hstop
        · exact ⟨hk, hF, hmem, by omega, hsub⟩
        · have hne : st.1.2.2 ≠ [] := List.isEmpty_eq_false_iff.mp (by
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hstop
            exact Bool.eq_false_of_ne_true hstop.2)
          obtain ⟨v, rest, hvs⟩ := List.exists_cons_of_ne_nil hne
          have hv_eq : st.1.2.2.headD 0 = v := by rw [hvs, List.headD_cons]
          have hv_mem : v ∈ F₀.distinctVars := hsub.subset (by rw [hvs]; exact List.mem_cons_self)
          have hrest_sub : st.1.2.2.tail.Sublist F₀.distinctVars := by
            rw [hvs, List.tail_cons]
            rw [hvs] at hsub
            exact (List.sublist_cons_self v rest).trans hsub
          refine ⟨(Nat.sub_le _ _).trans hk,
            (length_encCNF_assignLit_le _ _).trans hF, fun p hp => ?_,
            by simp [List.length_cons]; omega, hrest_sub⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hv_eq ▸ hv_mem
          · exact hmem p hp
    obtain ⟨hk, hF, hmem, hlen, hsub⟩ := hinv_step j hj
    set st := maxSatFindStep^[j] (maxSatFindInit q₀)
    set L := (encMaxSATQuery q₀).length
    have hqF_enc : (encCNF q₀.formula).length ≤ L := by
      simp only [L, encMaxSATQuery_apply, encMaxSATQueryFields]
      exact length_le_encPair_left encCNF encNat (q₀.formula, q₀.target)
    have hF0_enc : (encCNF F₀).length ≤ L :=
      (length_encCNF_cleanCNF_le_ms q₀.formula).trans hqF_enc
    have hv_len : ∀ v ∈ F₀.distinctVars, (encNat v).length ≤ L := fun v hv => by
      obtain ⟨c, hcF, b, hlb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
      have h1 : (encNat v).length ≤ (encPair encNat encBool (v, b)).length :=
        length_le_encPair_left encNat encBool (v, b)
      have h2 : (encPair encNat encBool (v, b)).length ≤ (encClause encNat c).length :=
        SizedListEncoding.length_elem_le (encA := encPair encNat encBool) (encL := encClause encNat)
          c (v, b) hlb
      have h3 : (encClause encNat c).length ≤ (encCNF F₀).length :=
        SizedListEncoding.length_elem_le (encA := encClause encNat)
          (encL := encList (encClause encNat)) F₀ c hcF
      exact h1.trans (h2.trans (h3.trans hF0_enc))
    have hdv_le : F₀.distinctVars.length ≤ L := by
      rw [CNF.length_distinctVars]
      exact (CNF.numVars_le_length_vars F₀).trans ((SAT.length_vars_le F₀).trans hF0_enc)
    have hk_enc : (encNat st.1.1.target).length ≤ L := by
      have hk0 : (encNat q₀.target).length ≤ L := by
        simp only [L, encMaxSATQuery_apply, encMaxSATQueryFields]
        exact length_le_encPair_right encCNF encNat (q₀.formula, q₀.target)
      exact (length_encNat_mono hk).trans hk0
    have hρ_enc : (encList (encPair encNat encBool) st.1.2.1).length ≤ 5 * (L + 1) ^ 2 := by
      have hp_len : ∀ p ∈ st.1.2.1, (encPair encNat encBool p).length ≤ 2 * L + 2 := fun p hp => by
        rw [length_encPair]
        have hb : (encBool p.2).length = 1 := by cases p.2 <;> rfl
        have hv := hv_len p.1 (hmem p hp)
        omega
      have h1 := length_encList_le_elem_ms (encPair encNat encBool) st.1.2.1 hp_len
      have h2 : st.1.2.1.length ≤ L := hlen.trans (hj.trans hdv_le)
      have h3 : st.1.2.1.length * (2 * (2 * L + 2) + 1) ≤ L * (2 * (2 * L + 2) + 1) :=
        Nat.mul_le_mul_right _ h2
      nlinarith
    have hvs_enc : (encList encNat st.1.2.2).length ≤ 3 * (L + 1) ^ 2 := by
      have hsub_len := length_encList_sublist encNat hsub
      have h1 := length_encList_le_elem_ms encNat F₀.distinctVars hv_len
      have h2 : F₀.distinctVars.length * (2 * L + 1) ≤ L * (2 * L + 1) :=
        Nat.mul_le_mul_right _ hdv_le
      nlinarith
    have henc_st : (encMSFindState st).length ≤ 50 * (L + 1) ^ 2 + 20 := by
      change (encPair (encPair encMaxSATQuery
        (encPair (encList (encPair encNat encBool)) (encList encNat))) encBool st).length ≤ _
      rw [length_encPair, length_encPair, length_encPair]
      have hq_enc : (encMaxSATQuery st.1.1).length ≤ 3 * L + 1 := by
        change (encPair encCNF encNat (st.1.1.formula, st.1.1.target)).length ≤ _
        rw [length_encPair]
        have := hF.trans hF0_enc
        dsimp only
        omega
      have hb_enc : (encBool st.2).length = 1 := by cases st.2 <;> rfl
      have hL_le : L ≤ (L + 1) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hk, henc_st⟩
  have hcSolve_FT : cSolve.FactorTimePolySpace Kms := by
    let Lq : MaxSATQuery → ℕ := fun q => (encMaxSATQuery q).length
    let Fb : MaxSATQuery → ℕ := fun q => 50 * (Lq q + 1) ^ 2 + 20
    have hFb : PolyBounded Lq Fb :=
      ((PolyBounded.const 50).mul ((PolyBounded.self.add (.const 1)).pow 2)).add (.const 20)
    have hdv_poly : PolyBounded Lq (fun q => (cleanCNF q.formula).distinctVars.length) :=
      PolyBounded.of_forall_le 1 1 fun q => by
        have hF0 : (encCNF (cleanCNF q.formula)).length ≤ Lq q := by
          have hqF : (encCNF q.formula).length ≤ Lq q := by
            simp only [Lq, encMaxSATQuery_apply, encMaxSATQueryFields]
            exact length_le_encPair_left encCNF encNat (q.formula, q.target)
          exact (length_encCNF_cleanCNF_le_ms q.formula).trans hqF
        have hdv : (cleanCNF q.formula).distinctVars.length ≤
            (encCNF (cleanCNF q.formula)).length := by
          rw [CNF.length_distinctVars]
          exact (CNF.numVars_le_length_vars _).trans (SAT.length_vars_le _)
        simp only [pow_one, one_mul]; omega
    let Tpoly : MaxSATQuery → ℕ := fun q =>
      cN * (Lq q + 1) ^ dN +
      CI * (Lq q + 1) ^ dI +
      ((cleanCNF q.formula).distinctVars.length + 1) *
        (2 * CS * (Fb q + 1) ^ dS + Fb q + (Lq q + 2) ^ 2) +
      cFT * (Fb q + 1) ^ dFT
    have hTpoly : PolyBounded Lq Tpoly :=
      (((PolyBounded.of_forall_le cN dN fun _ => le_rfl).add
        (PolyBounded.of_forall_le CI dI fun _ => le_rfl)).add
        ((hdv_poly.add (.const 1)).mul
          ((((PolyBounded.const (2 * CS)).mul ((hFb.add (.const 1)).pow dS)).add hFb).add
            ((PolyBounded.self.add (.const 2)).pow 2)))).add
        ((PolyBounded.const cFT).mul ((hFb.add (.const 1)).pow dFT))
    let Spoly : MaxSATQuery → ℕ := fun q =>
      cNS * (Lq q + 1) ^ dNS +
      CI * (Lq q + 1) ^ dI +
      CS * (Fb q + 1) ^ dS + Fb q + (Lq q + 1) +
      cFS * (Fb q + 1) ^ dFS
    have hSpoly : PolyBounded Lq Spoly :=
      (((((PolyBounded.of_forall_le cNS dNS fun _ => le_rfl).add
        (PolyBounded.of_forall_le CI dI fun _ => le_rfl)).add
        ((PolyBounded.const CS).mul ((hFb.add (.const 1)).pow dS))).add hFb).add
        (PolyBounded.self.add (.const 1))).add
        ((PolyBounded.const cFS).mul ((hFb.add (.const 1)).pow dFS))
    have hclk : ∀ q : MaxSATQuery,
        (encNat (cleanCNF q.formula).distinctVars.length).length ≤
          (encMaxSATQuery q).length + 1 := fun q => by
      have hF0 : (encCNF (cleanCNF q.formula)).length ≤ (encMaxSATQuery q).length := by
        have hqF : (encCNF q.formula).length ≤ (encMaxSATQuery q).length := by
          simp only [encMaxSATQuery_apply, encMaxSATQueryFields]
          exact length_le_encPair_left encCNF encNat (q.formula, q.target)
        exact (length_encCNF_cleanCNF_le_ms q.formula).trans hqF
      have hdv : (cleanCNF q.formula).distinctVars.length ≤ (encMaxSATQuery q).length := by
        rw [CNF.length_distinctVars]
        exact (CNF.numVars_le_length_vars _).trans ((SAT.length_vars_le _).trans hF0)
      have hnat_le : (encNat (cleanCNF q.formula).distinctVars.length).length ≤
          (cleanCNF q.formula).distinctVars.length := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr Nat.lt_two_pow_self
      exact hnat_le.trans (hdv.trans (Nat.le_succ _))
    have hSpace : PolyBounded (fun q => (encMaxSATQuery q).length) cSolve.space := by
      refine hSpoly.mono fun q => ?_
      have hroundS : NativeCertificate.maxRoundSpace cStep
          (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) ≤
          CS * (Fb q + 1) ^ dS := by
        apply NativeCertificate.maxRoundSpace_le
        intro j hj
        obtain ⟨_, henc⟩ := hstate_inv q j hj
        exact (hCS _).2.trans
          (Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (Nat.add_le_add_right henc 1) dS))
      have hmaxL : NativeCertificate.maxStateLength encMSFindState maxSatFindStep
          (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) ≤ Fb q := by
        apply NativeCertificate.maxStateLength_le
        intro j hj
        exact (hstate_inv q j hj).2
      have hfinS : (NativeCertificate.ofPolyTime hFinish).space
          (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q)) ≤
          cFS * (Fb q + 1) ^ dFS := by
        have := (hstate_inv q (cleanCNF q.formula).distinctVars.length le_rfl).2
        exact (hFS _).trans
          (Nat.mul_le_mul_left cFS (Nat.pow_le_pow_left (Nat.add_le_add_right this 1) dFS))
      have hnS := hCNS q
      have hiS := (hCI q).2
      have hclkS := hclk q
      change cLoop.space q + (NativeCertificate.ofPolyTime hFinish).space
        (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q)) ≤ Spoly q
      simp only [cLoop, NativeCertificate.iterate_space, Spoly, Lq]
      omega
    have ht : ∀ q : MaxSATQuery, cSolve.time q ≤ Kms q * Tpoly q := fun q => by
      have hroundT : NativeCertificate.maxRoundTime cStep
          (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) ≤
          Kms q * (2 * CS * (Fb q + 1) ^ dS) := by
        apply NativeCertificate.maxRoundTime_le
        intro j hj
        obtain ⟨hk_j, henc⟩ := hstate_inv q j hj
        set st := maxSatFindStep^[j] (maxSatFindInit q)
        have ht_step := (hCS st).1
        have hqt_le : (maxSatFindQueryT st).target ≤ q.target :=
          (Nat.sub_le _ _).trans hk_j
        have hfuel := hKms_of_le hqt_le
        have h1 : CS * (maxSatFuel (maxSatFindQueryT st) + 1) *
            ((encMSFindState st).length + 1) ^ dS ≤
            CS * (2 * Kms q) * (Fb q + 1) ^ dS :=
          Nat.mul_le_mul (Nat.mul_le_mul_left CS hfuel)
            (Nat.pow_le_pow_left (Nat.add_le_add_right henc 1) dS)
        have h2 : CS * (2 * Kms q) * (Fb q + 1) ^ dS = Kms q * (2 * CS * (Fb q + 1) ^ dS) := by
          ring
        exact ht_step.trans (h1.trans_eq h2)
      have hmaxL : NativeCertificate.maxStateLength encMSFindState maxSatFindStep
          (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) ≤ Fb q := by
        apply NativeCertificate.maxStateLength_le
        intro j hj
        exact (hstate_inv q j hj).2
      have hfinT : (NativeCertificate.ofPolyTime hFinish).time
          (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q)) ≤
          cFT * (Fb q + 1) ^ dFT := by
        have := (hstate_inv q (cleanCNF q.formula).distinctVars.length le_rfl).2
        exact (hFT _).trans
          (Nat.mul_le_mul_left cFT (Nat.pow_le_pow_left (Nat.add_le_add_right this 1) dFT))
      have hK1 := hKms_ge1 q
      have hnT : (NativeCertificate.ofPolyTime hCount).time q ≤
          Kms q * (cN * ((encMaxSATQuery q).length + 1) ^ dN) :=
        (hCN q).trans (Nat.le_mul_of_pos_left _ hK1)
      have hiT : cInit.time q ≤ Kms q * (CI * ((encMaxSATQuery q).length + 1) ^ dI) := by
        have := (hCI q).1
        rwa [mul_comm CI (Kms q), mul_assoc] at this
      have hclkS : ((encNat (cleanCNF q.formula).distinctVars.length).length + 1) ^ 2 ≤
          ((encMaxSATQuery q).length + 2) ^ 2 :=
        Nat.pow_le_pow_left (by have := hclk q; omega) 2
      have hmaxL_k : NativeCertificate.maxStateLength encMSFindState maxSatFindStep
          (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) ≤ Kms q * Fb q :=
        hmaxL.trans (Nat.le_mul_of_pos_left _ hK1)
      have hclk_k : ((encNat (cleanCNF q.formula).distinctVars.length).length + 1) ^ 2 ≤
          Kms q * ((encMaxSATQuery q).length + 2) ^ 2 :=
        hclkS.trans (Nat.le_mul_of_pos_left _ hK1)
      have hfin_k : (NativeCertificate.ofPolyTime hFinish).time
          (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q)) ≤
          Kms q * (cFT * (Fb q + 1) ^ dFT) :=
        hfinT.trans (Nat.le_mul_of_pos_left _ hK1)
      change cLoop.time q + (NativeCertificate.ofPolyTime hFinish).time
        (maxSatFindStep^[(cleanCNF q.formula).distinctVars.length] (maxSatFindInit q)) ≤
        Kms q * Tpoly q
      simp only [cLoop, NativeCertificate.iterate_time, Tpoly, Lq]
      have hbody :
          ((cleanCNF q.formula).distinctVars.length + 1) *
            (NativeCertificate.maxRoundTime cStep (cleanCNF q.formula).distinctVars.length
              (maxSatFindInit q) +
            NativeCertificate.maxStateLength encMSFindState maxSatFindStep
              (cleanCNF q.formula).distinctVars.length (maxSatFindInit q) +
            ((encNat (cleanCNF q.formula).distinctVars.length).length + 1) ^ 2) ≤
          Kms q * (((cleanCNF q.formula).distinctVars.length + 1) *
            (2 * CS * (Fb q + 1) ^ dS + Fb q + ((encMaxSATQuery q).length + 2) ^ 2)) := by
        calc _ ≤ ((cleanCNF q.formula).distinctVars.length + 1) *
                (Kms q * (2 * CS * (Fb q + 1) ^ dS) + Kms q * Fb q +
                  Kms q * ((encMaxSATQuery q).length + 2) ^ 2) := by
              apply Nat.mul_le_mul_left
              exact Nat.add_le_add (Nat.add_le_add hroundT hmaxL_k) hclk_k
          _ = Kms q * (((cleanCNF q.formula).distinctVars.length + 1) *
                (2 * CS * (Fb q + 1) ^ dS + Fb q + ((encMaxSATQuery q).length + 2) ^ 2)) := by
              ring
      calc _ ≤ Kms q * (cN * ((encMaxSATQuery q).length + 1) ^ dN) +
              Kms q * (CI * ((encMaxSATQuery q).length + 1) ^ dI) +
              Kms q * (((cleanCNF q.formula).distinctVars.length + 1) *
                (2 * CS * (Fb q + 1) ^ dS + Fb q + ((encMaxSATQuery q).length + 2) ^ 2)) +
              Kms q * (cFT * (Fb q + 1) ^ dFT) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnT hiT) hbody) hfin_k
        _ = Kms q * Tpoly q := by dsimp only [Tpoly]; ring
    exact NativeCertificate.FactorTimePolySpace.of_polyBounded hTpoly hSpace ht
  obtain ⟨e, hcomp⟩ := hcSolve_FT.computableInO
  refine ⟨maxSatSolve, e, 21,
    fun q => Kms q * ((encMaxSATQuery q).length + 1) ^ e,
    fun q => ((encMaxSATQuery q).length + 1) ^ e,
    hcomp, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have hdiv : ((21705 ^ q.target) >>> (14 * q.target) : ℝ) ≤ mainBase ^ q.target := by
      rw [Nat.shiftRight_eq_div_pow]
      have hmul : (21705 ^ q.target / 2 ^ (14 * q.target)) * 2 ^ (14 * q.target) ≤
          21705 ^ q.target := Nat.div_mul_le_self _ _
      have hmulR : ((21705 ^ q.target / 2 ^ (14 * q.target) : ℕ) : ℝ) *
          ((2 ^ (14 * q.target) : ℕ) : ℝ) ≤ ((21705 ^ q.target : ℕ) : ℝ) := by
        exact_mod_cast hmul
      have hpos : (0 : ℝ) < ((2 ^ (14 * q.target) : ℕ) : ℝ) := by positivity
      have hb : mainBase ^ q.target =
          ((21705 ^ q.target : ℕ) : ℝ) / ((2 ^ (14 * q.target) : ℕ) : ℝ) := by
        rw [mainBase_eq_rat, show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num, div_pow, ← pow_mul]
        push_cast; rfl
      exact ((le_div_iff₀ hpos).mpr hmulR).trans_eq hb.symm
    have hpow_le : mainBase ^ q.target ≤ (13248 / 10000 : ℝ) ^ q.target :=
      pow_le_pow_left₀ (by linarith [one_lt_mainBase]) mainBase_le_13248 q.target
    have h1 : (1 : ℝ) ≤ mainBase ^ q.target := one_le_pow₀ one_lt_mainBase.le
    have hKmsR : (Kms q : ℝ) ≤ 21 * (13248 / 10000 : ℝ) ^ q.target := by
      change ((10 * ((21705 ^ q.target) >>> (14 * q.target) + 1) + 1 : ℕ) : ℝ) ≤ _
      push_cast; linarith
    have hpoly_nn : (0 : ℝ) ≤ (((encMaxSATQuery q).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKmsR hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 21 by norm_num]
  · nlinarith [Nat.one_le_pow e ((encMaxSATQuery q).length + 1) (by omega)]
  · exact maxSatSolve_spec q

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate 4-variable, 7-clause simplified and irreducible CNF formula: three identical
positive 4-clauses on `{0, 1, 2, 3}` together with one negative unit clause per variable. -/
private def witnessSimpCNF : CNF ℕ :=
  [ [(0, true), (1, true), (2, true), (3, true)],
    [(0, true), (1, true), (2, true), (3, true)],
    [(0, true), (1, true), (2, true), (3, true)],
    [(0, false)], [(1, false)], [(2, false)], [(3, false)] ]

/-- Non-vacuity witness: there exists a concrete 4-variable, 7-clause CNF formula that is
simultaneously `IsSimplified` and `IsIrreducible`, belongs to `SimplifiedMaxSAT` (and hence
`MaxSATThreshold`) at target `6`, and fails `MaxSATThreshold` at target `7`. -/
theorem witness_simplified_and_irreducible :
    ∃ F : CNF ℕ, F.length = 7 ∧
      IsSimplified F ∧
      IsIrreducible F ∧
      (⟨F, 6⟩ : MaxSATQuery) ∈ SimplifiedMaxSAT ∧
      (⟨F, 7⟩ : MaxSATQuery) ∉ MaxSATThreshold := by
  refine ⟨witnessSimpCNF, rfl, ?_, ?_, ?_, ?_⟩
  · exact (isSimplifiedBool_eq_true_iff witnessSimpCNF).mp (by decide)
  · have hred : reduceAll witnessSimpCNF 6 = (witnessSimpCNF, 6) := by decide
    have hspec := (reduceAll_spec witnessSimpCNF 6).2.2.2.2.2
    rw [hred] at hspec
    exact (hspec.resolve_left (by decide)).1
  · refine ⟨(isSimplifiedBool_eq_true_iff witnessSimpCNF).mp (by decide),
      (yesInstance_iff_mem_maxSATThreshold _ _).mp ?_⟩
    refine ⟨fun x => decide (x = 0), ?_⟩
    decide
  · intro h
    obtain ⟨σ, hσ⟩ := (yesInstance_iff_mem_maxSATThreshold _ _).mpr h
    have hcnt : satCount σ witnessSimpCNF ≤ 6 := by
      rw [satCount_eq_countP]
      unfold witnessSimpCNF
      simp only [List.countP_cons, List.countP_nil, Clause.eval_cons, Clause.eval_nil,
        Literal.eval, Bool.or_false]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> decide
    omega

/-- Non-degenerate reduced 3-uniform bounded-4 Set Cover instance (`|U| = 6`, `|𝒞| = 6`, cyclic
3-subsets so every element has frequency 3, component size is 6 > 5, and optimal cover size 2). -/
private def witnessReducedSC : SetSystem :=
  ⟨[0, 1, 2, 3, 4, 5],
   [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 0], [5, 0, 1]]⟩

/-- Non-vacuity witness: there exists a concrete 6-element, 6-set 3-uniform Set Cover instance that
is `IsSCReduced`, lies in `Bounded4SetCover` at budget `2`, and fails at budget `1`. -/
theorem witness_reduced_setCover :
    ∃ S : SetSystem, S.ground.length = 6 ∧
      IsSCReduced S ∧
      (S, 2) ∈ Bounded4SetCover ∧
      (S, 1) ∉ Bounded4SetCover := by
  refine ⟨witnessReducedSC, rfl, ?_, ?_, ?_⟩
  · have hnorm : NormalizedSC witnessReducedSC :=
      (isNormalizedSCBool_eq_true_iff witnessReducedSC).mp (by decide)
    have hstep : scReduceStep witnessReducedSC = none := by decide
    have hspec := scReduceStep_spec hnorm
    rw [hstep] at hspec
    exact hspec
  · refine ⟨by decide, ?_⟩
    rw [mem_SetCover_iff_optCoverSize]
    let C : Finset (Fin witnessReducedSC.sets.length) := {⟨0, by decide⟩, ⟨3, by decide⟩}
    have hC : witnessReducedSC.IsCover C := by
      intro u hu
      simp only [witnessReducedSC, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
    exact ⟨⟨C, hC⟩, (SetSystem.optCoverSize_le hC).trans (by decide)⟩
  · rintro ⟨_, h⟩
    rw [mem_SetCover_iff_optCoverSize] at h
    obtain ⟨hcov, hle⟩ := h
    obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
    have hcard1 : C.card ≤ 1 := hcard.symm ▸ hle
    by_cases hem : C = ∅
    · subst hem
      obtain ⟨i, hi, _⟩ := hC 0 (by decide)
      simp at hi
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hCe : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj =>
        Finset.card_le_one.mp hcard1 j hj i hi⟩
      subst hCe
      fin_cases i
      · obtain ⟨j, hj, h3⟩ := hC 3 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h3
      · obtain ⟨j, hj, h4⟩ := hC 4 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h4
      · obtain ⟨j, hj, h5⟩ := hC 5 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h5
      · obtain ⟨j, hj, h0⟩ := hC 0 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h0
      · obtain ⟨j, hj, h1⟩ := hC 1 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h1
      · obtain ⟨j, hj, h2⟩ := hC 2 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h2

end Papers.arxiv_1503_02920
