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

public import Papers.arxiv_1503_02920.PolyTimeMaxSAT
public import Papers.arxiv_1503_02920.PolyTimeSetCoverSearch
import CslibFrontier.Algorithms.Recursion.StackRecursionTree
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Simplified MaxSAT (`chenthm1`) and Unified MaxSAT Evaluation Bounds

This module proves Theorem 5.4 (`theorem_chenthm1` and constructive witness version
`theorem_chenthm1_search`, Section 5.1) for `SimplifiedMaxSAT` in time `O*(1.3226 ^ k)` on a
multi-tape Turing machine, and establishes the ancestor-relative invariant `maxSatInv` and exact
evaluation/tree-size/stack-depth theorem `maxSatScheme_eval` for the unified general MaxSAT
recursion scheme `maxSatScheme`.

## Main definitions

* `Papers.arxiv_1503_02920.simpRoot`: normalized Set Cover root for `theorem_chenthm1`.
* `Papers.arxiv_1503_02920.simpSolve`: constructive solver for `SimplifiedMaxSAT` returning a
  satisfying assignment `Option (List (ℕ × Bool))`.
* `Papers.arxiv_1503_02920.maxSatInv`: ancestor-relative invariant for `maxSatScheme`.
* `Papers.arxiv_1503_02920.yesVal`: semantic answer encoding (`some 1` for Yes, `some 0` for No).

## Main results

* `Papers.arxiv_1503_02920.theorem_chenthm1`,
  `Papers.arxiv_1503_02920.theorem_chenthm1_search`: `O*((13226 / 10000) ^ k)` decision and
  witness-producing algorithms for `SimplifiedMaxSAT` on a multi-tape Turing machine.
* `Papers.arxiv_1503_02920.maxSatScheme_eval`: exactness, `(N : ℝ) ≤ 5 * mainBase ^ k - 1`, and
  stack-depth bound `H ≤ 111 * k + 2` for `maxSatScheme`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Cslib.BranchingVector
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Theorem `chenthm1` (Section 5.1 Simplified MaxSAT in `O*(1.3226 ^ k)`) -/

/-- Normalized Set Cover root for simplified MaxSAT: returns `toSetSystem q.formula` when `q` is a
simplified instance in the non-Yannakakis regime `1000 * (2 * m + n) < 3658 * k` with `k ≤ m`, and
the empty set system otherwise. -/
@[expose] def simpRoot (q : MaxSATQuery) : SetSystem :=
  if isSimplifiedBool q.formula && decide (q.target ≤ q.formula.length) &&
      decide (1000 * (2 * q.formula.length + q.formula.numVars) < 3658 * q.target) then
    toSetSystem q.formula
  else ⟨[], []⟩

private theorem computableInPolyTime_simpRoot :
    ComputableInPolyTime simpRoot encMaxSATQuery encSetSystem := by
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => q.formula) encMaxSATQuery encCNF :=
    encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => q.formula.length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
  have hnvB : ComputableInPolyTime (fun q : MaxSATQuery => q.formula.numVars)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((CNF.computableInPolyTime_numVars encNat).comp hF)
  have hc1 : ComputableInPolyTime (fun q : MaxSATQuery => isSimplifiedBool q.formula)
      encMaxSATQuery encBool :=
    computableInPolyTime_isSimplifiedBool.comp hF
  have hc2 : ComputableInPolyTime (fun q : MaxSATQuery => decide (q.target ≤ q.formula.length))
      encMaxSATQuery encBool :=
    binary_le' hk hlenB
  have hc3 : ComputableInPolyTime
      (fun q : MaxSATQuery =>
        decide (1000 * (2 * q.formula.length + q.formula.numVars) < 3658 * q.target))
      encMaxSATQuery encBool :=
    binary_lt' (binary_mul' (const 1000) (binary_add' (binary_mul' (const 2) hlenB) hnvB))
      (binary_mul' (const 3658) hk)
  unfold simpRoot
  exact ComputableInPolyTime.ite (encC := encBool)
    (bool_and' (bool_and' hc1 hc2) hc3)
    (computableInPolyTime_toSetSystem.comp hF)
    (const (⟨[], []⟩ : SetSystem))

private theorem simpRoot_normalized (q : MaxSATQuery) : NormalizedSC (simpRoot q) := by
  unfold simpRoot
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact toSetSystem_normalized ((isSimplifiedBool_eq_true_iff q.formula).mp h.1.1)
  · exact ⟨List.nodup_nil, fun _ hA => by simp at hA⟩

/-- **Theorem `chenthm1` (Theorem 5.4, Section 5.1)**: Parameterized MaxSAT on simplified instances
is decidable in time `O*((13226 / 10000) ^ k)` on a multi-tape Turing machine. -/
theorem theorem_chenthm1 :
    ∃ e : ℕ, Cslib.Complexity.DecidableInTimeO SimplifiedMaxSAT encMaxSATQuery
      (fun q => (13226 / 10000 : ℝ) ^ q.target * ((encMaxSATQuery q).length + 1) ^ e) := by
  let cfuel := NativeCertificate.ofPolyTime
    (computableInPolyTime_scFuel.comp computableInPolyTime_simpRoot)
  let croot := NativeCertificate.ofPolyTime computableInPolyTime_simpRoot
  let cleaf := NativeCertificate.ofPolyTime scScheme_leaf_polyTime
  let cRun := scScheme.certificate scScheme_polyTime cleaf cfuel croot
  have hRun := scScheme_certificate_factorTime computableInPolyTime_simpRoot simpRoot_normalized
  let post : MaxSATQuery × Option (Option ℕ) → Bool := fun p =>
    if isSimplifiedBool p.1.formula && decide (p.1.target ≤ p.1.formula.length) then
      if decide (3658 * p.1.target ≤ 1000 * (2 * p.1.formula.length + p.1.formula.numVars)) then
        true
      else match p.2 with
        | some (some t) => decide (t ≤ p.1.formula.length - p.1.target)
        | _ => false
    else false
  have hpost : ComputableInPolyTime post
      (encPair encMaxSATQuery (encOption (encOption encNat))) encBool := by
    let eIn := encPair encMaxSATQuery (encOption (encOption encNat))
    have hF : ComputableInPolyTime (fun p : MaxSATQuery × Option (Option ℕ) => p.1.formula)
        eIn encCNF :=
      encMaxSATQuery_formula_polyTime (fst encMaxSATQuery _)
    have hk : ComputableInPolyTime (fun p : MaxSATQuery × Option (Option ℕ) => p.1.target)
        eIn encNat :=
      encMaxSATQuery_target_polyTime (fst encMaxSATQuery _)
    have hlenB : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => p.1.formula.length) eIn encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
    have hnvB : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => p.1.formula.numVars) eIn encNat :=
      unary_to_binary.comp ((CNF.computableInPolyTime_numVars encNat).comp hF)
    have hcondOuter : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) =>
          isSimplifiedBool p.1.formula && decide (p.1.target ≤ p.1.formula.length))
        eIn encBool :=
      bool_and' (computableInPolyTime_isSimplifiedBool.comp hF) (binary_le' hk hlenB)
    have hcondYana : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) =>
          decide (3658 * p.1.target ≤ 1000 * (2 * p.1.formula.length + p.1.formula.numVars)))
        eIn encBool :=
      binary_le' (binary_mul' (const 3658) hk)
        (binary_mul' (const 1000) (binary_add' (binary_mul' (const 2) hlenB) hnvB))
    have hsub := binary_sub' hlenB hk
    have hmatch : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) =>
          p.2.elim false fun o => o.elim false fun t =>
            decide (t ≤ p.1.formula.length - p.1.target))
        eIn encBool := by
      apply optionElimWithInput
        (body := fun (p : MaxSATQuery × Option (Option ℕ)) (o : Option ℕ) =>
          o.elim false fun t => decide (t ≤ p.1.formula.length - p.1.target))
        (snd encMaxSATQuery _) (const false)
      apply optionElimWithInput
        (body := fun (q : (MaxSATQuery × Option (Option ℕ)) × Option ℕ) (t : ℕ) =>
          decide (t ≤ q.1.1.formula.length - q.1.1.target))
        (snd eIn (encOption encNat)) (const false)
      exact binary_le' (snd (encPair eIn (encOption encNat)) encNat)
        (hsub.comp ((fst eIn (encOption encNat)).comp (fst _ encNat)))
    have h := ComputableInPolyTime.ite (encC := encBool) hcondOuter
      (ComputableInPolyTime.ite (encC := encBool) hcondYana (const true) hmatch)
      (const false)
    refine h.of_enc_eq fun p => congrArg _ ?_
    unfold post
    split_ifs
    · rfl
    · cases p.2 with
      | none => rfl
      | some o => cases o <;> rfl
    · rfl
  let cPair :=
    (NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).prod cRun
  have hPair : cPair.FactorTimePolySpace (fun q => scFuel (simpRoot q) + 1) := by
    have h1 := (NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).mono
      fun q => Nat.succ_pos (scFuel (simpRoot q))
    exact h1.prod_same hRun
  let cDec := (NativeCertificate.ofPolyTime hpost).comp cPair
  have hDec : cDec.FactorTimePolySpace (fun q => scFuel (simpRoot q) + 1) :=
    hPair.comp_ofPolyTime (fun q => Nat.succ_pos _) hpost
  obtain ⟨e, hcomp⟩ := hDec.computableInO
  refine ⟨e, Cslib.Complexity.DecidableInTimeO.mono
    (Cslib.Complexity.DecidableInTimeO.of_computableInO hcomp
      (fun q => ?_)
      (fun q => le_rfl)) 9 (fun q => ?_) (fun q => by positivity)⟩
  · have hrun := scScheme_run_eq simpRoot_normalized q
    change q ∈ SimplifiedMaxSAT ↔
      post (q, scScheme.run (fun x => scFuel (simpRoot x)) simpRoot q) = true
    rw [hrun]
    rcases q with ⟨F, k⟩
    unfold post
    rw [simplifiedMaxSAT_iff]
    simp only [← yesInstance_iff_mem_maxSATThreshold]
    by_cases hS : isSimplifiedBool F = true
    · have hS' : IsSimplified F := (isSimplifiedBool_eq_true_iff F).mp hS
      by_cases hkl : k ≤ F.length
      · by_cases hy : 3658 * k ≤ 1000 * (2 * F.length + F.numVars)
        · simp only [hS, hkl, decide_true, Bool.and_self, ↓reduceIte, hy, iff_true]
          refine ⟨hS', (lemma_yana hS' ?_).2⟩
          have hr : ((3658 * k : ℕ) : ℝ) ≤ ((1000 * (2 * F.length + F.numVars) : ℕ) : ℝ) := by
            exact_mod_cast hy
          push_cast at hr; linarith
        · have hlt : 1000 * (2 * F.length + F.numVars) < 3658 * k := by omega
          have hroot : simpRoot ⟨F, k⟩ = toSetSystem F := by
            simp [simpRoot, hS, hkl, hlt]
          rw [hroot]
          simp only [hS, hkl, decide_true, Bool.and_self, ↓reduceIte, hy, decide_false,
            Bool.false_eq_true]
          rw [isSimplified_yesInstance_iff_scOpt hS']
          cases hsc : scOpt (toSetSystem F) with
          | none =>
            simp only [Bool.false_eq_true, iff_false]
            rintro ⟨_, _, t, ht, _⟩; cases ht
          | some t =>
            simp only [decide_eq_true_eq]
            exact ⟨fun ⟨_, _, t', ht', hle⟩ => by cases ht'; exact hle,
              fun hle => ⟨hS', hkl, t, rfl, hle⟩⟩
      · have hklf : decide (k ≤ F.length) = false := decide_eq_false hkl
        simp only [hS, hklf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, iff_false]
        rintro ⟨_, hYes⟩
        exact not_yesInstance_of_length_lt (by omega) hYes
    · have hSf : isSimplifiedBool F = false := Bool.eq_false_iff.mpr hS
      have hnotS : ¬ IsSimplified F := fun h => hS ((isSimplifiedBool_eq_true_iff F).mpr h)
      simp [hSf, hnotS]
  · have hfuel_le := scFuel_le (simpRoot q)
    have hsc_le : scBase ^ scMeasure (simpRoot q) ≤ (13226 / 10000 : ℝ) ^ q.target := by
      unfold simpRoot
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact scBase_pow_toSetSystem_le ((isSimplifiedBool_eq_true_iff q.formula).mp h.1.1) h.2
      · simp only [scMeasure_empty, pow_zero]
        exact one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ scBase ^ scMeasure (simpRoot q) := one_le_pow₀ scBase_gt_one.le
    have hK : ((scFuel (simpRoot q) + 1 : ℕ) : ℝ) ≤ 9 * (13226 / 10000 : ℝ) ^ q.target := by
      push_cast; linarith
    have hpoly_nn : (0 : ℝ) ≤ (((encMaxSATQuery q).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hK hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 9 by norm_num]

/-- Witness-producing solver for `SimplifiedMaxSAT` (Section 5.1, Theorem 5.4): uses `yanaAssign`
when `1.829 * k ≤ m + n / 2` and otherwise constructs an assignment via `scMinCover (simpRoot q)`
and `assignmentListOfCover`. -/
@[expose] def simpSolve (q : MaxSATQuery) : Option (List (ℕ × Bool)) :=
  if isSimplifiedBool q.formula && decide (q.target ≤ q.formula.length) then
    if decide (3658 * q.target ≤ 1000 * (2 * q.formula.length + q.formula.numVars)) then
      some (yanaAssign q.formula)
    else
      match scMinCover (simpRoot q) with
      | none => none
      | some C =>
        if decide (C.length ≤ q.formula.length - q.target) then
          some (assignmentListOfCover q.formula C)
        else none
  else none

/-- **Theorem `chenthm1` (Theorem 5.4, Section 5.1, search version)**: Given a MaxSAT query
`q = (F, k)`, `simpSolve q` decides membership in `SimplifiedMaxSAT` and, whenever `q ∈
SimplifiedMaxSAT`, returns an explicit assignment `ρ : List (ℕ × Bool)` satisfying
`q.target ≤ satCount (evalAssoc ρ) q.formula` in time `O*((13226 / 10000) ^ k)` and polynomial
space on a multi-tape Turing machine. -/
theorem theorem_chenthm1_search :
    ∃ (solve : MaxSATQuery → Option (List (ℕ × Bool))) (e c : ℕ) (t s : MaxSATQuery → ℕ),
      ComputableInO solve encMaxSATQuery (encOption (encList (encPair encNat encBool))) t s ∧
      (∀ q : MaxSATQuery, (t q : ℝ) ≤
        c * ((13226 / 10000 : ℝ) ^ q.target * ((encMaxSATQuery q).length + 1) ^ e) + c) ∧
      (∀ q : MaxSATQuery, s q ≤ c * ((encMaxSATQuery q).length + 1) ^ e + c) ∧
      (∀ q : MaxSATQuery,
        match solve q with
        | none => q ∉ SimplifiedMaxSAT
        | some ρ => q ∈ SimplifiedMaxSAT ∧ q.target ≤ satCount (evalAssoc ρ) q.formula) := by
  obtain ⟨cMin, hcMin⟩ := exists_scMinCover_factorTime
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => q.formula) encMaxSATQuery encCNF :=
    encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => q.formula.length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
  have hnvB : ComputableInPolyTime (fun q : MaxSATQuery => q.formula.numVars)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((CNF.computableInPolyTime_numVars encNat).comp hF)
  have hcondOuter : ComputableInPolyTime
      (fun q : MaxSATQuery =>
        isSimplifiedBool q.formula && decide (q.target ≤ q.formula.length))
      encMaxSATQuery encBool :=
    bool_and' (computableInPolyTime_isSimplifiedBool.comp hF) (binary_le' hk hlenB)
  have hcondYana : ComputableInPolyTime
      (fun q : MaxSATQuery =>
        decide (3658 * q.target ≤ 1000 * (2 * q.formula.length + q.formula.numVars)))
      encMaxSATQuery encBool :=
    binary_le' (binary_mul' (const 3658) hk)
      (binary_mul' (const 1000) (binary_add' (binary_mul' (const 2) hlenB) hnvB))
  have hYanaSome : ComputableInPolyTime (fun q : MaxSATQuery => some (yanaAssign q.formula))
      encMaxSATQuery (encOption (encList (encPair encNat encBool))) :=
    (optionSome (encList (encPair encNat encBool))).comp
      (computableInPolyTime_yanaAssign.comp hF)
  have hpostSearch : ComputableInPolyTime
      (fun p : MaxSATQuery × Option (List ℕ) =>
        p.2.elim none fun C =>
          if decide (C.length ≤ p.1.formula.length - p.1.target) then
            some (assignmentListOfCover p.1.formula C)
          else none)
      (encPair encMaxSATQuery (encOption (encList encNat)))
      (encOption (encList (encPair encNat encBool))) := by
    let eIn := encPair encMaxSATQuery (encOption (encList encNat))
    let eWithC := encPair eIn (encList encNat)
    have hF' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        r.1.1.formula) eWithC encCNF :=
      hF.comp ((fst encMaxSATQuery (encOption (encList encNat))).comp (fst eIn (encList encNat)))
    have hk' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        r.1.1.target) eWithC encNat :=
      hk.comp ((fst encMaxSATQuery (encOption (encList encNat))).comp (fst eIn (encList encNat)))
    have hlenF' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        r.1.1.formula.length) eWithC encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hF')
    have hlenC' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        r.2.length) eWithC encNat :=
      unary_to_binary.comp ((length_list encNat).comp (snd eIn (encList encNat)))
    have hle' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        decide (r.2.length ≤ r.1.1.formula.length - r.1.1.target)) eWithC encBool :=
      binary_le' hlenC' (binary_sub' hlenF' hk')
    have hassign0 : ComputableInPolyTime
        (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
          assignmentListOfCover r.1.1.formula r.2)
        eWithC (encList (encPair encNat encBool)) :=
      (computableInPolyTime_assignmentListOfCover.comp
        (hF'.prod (snd eIn (encList encNat)))).of_enc_eq fun _ => congrArg _ rfl
    have hassign' : ComputableInPolyTime (fun r : (MaxSATQuery × Option (List ℕ)) × List ℕ =>
        some (assignmentListOfCover r.1.1.formula r.2))
        eWithC (encOption (encList (encPair encNat encBool))) :=
      ((optionSome (encList (encPair encNat encBool))).comp hassign0).of_enc_eq fun _ =>
        congrArg _ rfl
    exact optionElimWithInput (snd encMaxSATQuery (encOption (encList encNat)))
      (const none) (ComputableInPolyTime.ite hle' hassign' (const none))
  let K : MaxSATQuery → ℕ := fun q => scFactorBound (simpRoot q)
  have hK1 : ∀ q, 1 ≤ K q := fun _ => Nat.le_add_left _ _
  have hcMinPre :
      (cMin.comp (NativeCertificate.ofPolyTime computableInPolyTime_simpRoot)).FactorTimePolySpace
        K :=
    hcMin.comp_polyPre computableInPolyTime_simpRoot fun q => Nat.le_add_left _ _
  have hcPair :
      ((NativeCertificate.ofPolyTime (id' (encIn := encMaxSATQuery))).prod
        (cMin.comp
          (NativeCertificate.ofPolyTime computableInPolyTime_simpRoot))).FactorTimePolySpace
        K := by
    have h1 := (NativeCertificate.FactorTimePolySpace.ofPolyTime
      (id' (encIn := encMaxSATQuery))).mono (fun q => hK1 q)
    exact h1.prod_same hcMinPre
  have hcSearch :
      ((NativeCertificate.ofPolyTime hpostSearch).comp
        ((NativeCertificate.ofPolyTime (id' (encIn := encMaxSATQuery))).prod
          (cMin.comp (NativeCertificate.ofPolyTime
            computableInPolyTime_simpRoot)))).FactorTimePolySpace K :=
    hcPair.comp_ofPolyTime hK1 hpostSearch
  let cInner := NativeCertificate.branch
    (NativeCertificate.ofPolyTime hcondYana)
    (NativeCertificate.ofPolyTime hYanaSome)
    ((NativeCertificate.ofPolyTime hpostSearch).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encMaxSATQuery))).prod
        (cMin.comp (NativeCertificate.ofPolyTime computableInPolyTime_simpRoot))))
  have hcInner : cInner.FactorTimePolySpace K := by
    refine NativeCertificate.FactorTimePolySpace.branch ?_ ?_ (fun _ _ => le_rfl) hcSearch
    · exact (NativeCertificate.FactorTimePolySpace.ofPolyTime hcondYana).mono fun q => hK1 q
    · exact (NativeCertificate.FactorTimePolySpace.ofPolyTime hYanaSome).mono fun q => hK1 q
  let cRaw := NativeCertificate.branch
    (NativeCertificate.ofPolyTime hcondOuter)
    cInner
    (NativeCertificate.ofPolyTime (const (encIn := encMaxSATQuery)
      (none : Option (List (ℕ × Bool)))))
  let cSolve : NativeCertificate simpSolve encMaxSATQuery
      (encOption (encList (encPair encNat encBool))) :=
    cRaw.congr fun q => by
      unfold simpSolve
      split_ifs
      · rfl
      · dsimp only [Function.comp_apply]
        cases scMinCover (simpRoot q) <;> rfl
      · rfl
  have hcSolve : cSolve.FactorTimePolySpace K := by
    change cRaw.FactorTimePolySpace K
    refine NativeCertificate.FactorTimePolySpace.branch ?_ hcInner (fun _ _ => le_rfl) ?_
    · exact (NativeCertificate.FactorTimePolySpace.ofPolyTime hcondOuter).mono fun q => hK1 q
    · exact (NativeCertificate.FactorTimePolySpace.ofPolyTime (const _)).mono fun q => hK1 q
  obtain ⟨e, hcomp⟩ := hcSolve.computableInO
  refine ⟨simpSolve, e, 9,
    fun q => K q * ((encMaxSATQuery q).length + 1) ^ e,
    fun q => ((encMaxSATQuery q).length + 1) ^ e,
    hcomp, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have hKscR : (K q : ℝ) ≤ 9 * (13226 / 10000 : ℝ) ^ q.target := by
      have hb := scFactorBound_le_scBase (simpRoot q)
      have hsc_le : scBase ^ (60 * (simpRoot q).ground.length + 90 * (simpRoot q).sets.length) ≤
          (13226 / 10000 : ℝ) ^ q.target := by
        unfold simpRoot
        split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hS' : IsSimplified q.formula := (isSimplifiedBool_eq_true_iff q.formula).mp h.1.1
          have hg :
              (toSetSystem q.formula).ground.length = q.formula.length - q.formula.numVars := by
            rw [toSetSystem_ground_length hS']
          have hs : (toSetSystem q.formula).sets.length = q.formula.numVars := by
            rw [toSetSystem_sets_length]
          have hnv : q.formula.numVars ≤ q.formula.length := isSimplified_numVars_le_length hS'
          have hexp : 60 * (toSetSystem q.formula).ground.length +
              90 * (toSetSystem q.formula).sets.length ≤ 110 * q.target := by
            rw [hg, hs]; omega
          have hpow1 : scBase ^ (60 * (toSetSystem q.formula).ground.length +
              90 * (toSetSystem q.formula).sets.length) ≤ scBase ^ (110 * q.target) :=
            pow_le_pow_right₀ scBase_gt_one.le hexp
          have h110 : scBase ^ 110 ≤ (13226 / 10000 : ℝ) := by
            rw [scBase_eq_rat]; norm_num
          calc scBase ^ (60 * (toSetSystem q.formula).ground.length +
                90 * (toSetSystem q.formula).sets.length)
              ≤ scBase ^ (110 * q.target) := hpow1
            _ = (scBase ^ 110) ^ q.target := by rw [pow_mul]
            _ ≤ (13226 / 10000 : ℝ) ^ q.target :=
              pow_le_pow_left₀ (by positivity) h110 q.target
        · simp only [List.length_nil, mul_zero, add_zero, pow_zero]
          exact one_le_pow₀ (by norm_num)
      exact hb.trans (by linarith)
    have hpoly_nn : (0 : ℝ) ≤ (((encMaxSATQuery q).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKscR hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 9 by norm_num]
  · nlinarith [Nat.one_le_pow e ((encMaxSATQuery q).length + 1) (by omega)]
  · rcases q with ⟨F, k⟩
    unfold simpSolve
    rw [simplifiedMaxSAT_iff]
    simp only [← yesInstance_iff_mem_maxSATThreshold]
    by_cases hS : isSimplifiedBool F = true
    · have hS' : IsSimplified F := (isSimplifiedBool_eq_true_iff F).mp hS
      by_cases hkl : k ≤ F.length
      · by_cases hy : 3658 * k ≤ 1000 * (2 * F.length + F.numVars)
        · simp only [hS, hkl, decide_true, Bool.and_self, ↓reduceIte, hy]
          have hr : (1829 / 1000 : ℝ) * k ≤ F.length + (F.numVars : ℝ) / 2 := by
            have hr0 : ((3658 * k : ℕ) : ℝ) ≤ ((1000 * (2 * F.length + F.numVars) : ℕ) : ℝ) :=
              by exact_mod_cast hy
            push_cast at hr0; linarith
          obtain ⟨hsat, hYes⟩ := lemma_yana hS' hr
          exact ⟨⟨hS', hYes⟩, hsat⟩
        · have hlt : 1000 * (2 * F.length + F.numVars) < 3658 * k := by omega
          have hroot : simpRoot ⟨F, k⟩ = toSetSystem F := by
            simp [simpRoot, hS, hkl, hlt]
          have h4 : ∀ A ∈ (toSetSystem F).sets, A.length ≤ 4 := fun A hA =>
            ((toSetSystem_normalized hS').2 A hA).2.1
          have hcovSC : (toSetSystem F).Coverable := toSetSystem_coverable hS'
          have hspec := scMinCover_spec (toSetSystem F) h4
          simp only [hS, hkl, decide_true, Bool.and_self, ↓reduceIte, hy, decide_false,
            Bool.false_eq_true, hroot]
          cases hsc : scMinCover (toSetSystem F) with
          | none =>
            rw [hsc] at hspec
            exact absurd hcovSC hspec
          | some C =>
            rw [hsc] at hspec
            obtain ⟨_, hCcov, _, hCmin⟩ := hspec
            have hopt := lemma_chennew_assoc hS' hCcov hCmin
            have heq := maxSatOpt_eq_sub_optCoverSize hS'
            have hmax_le : maxSatOpt F ≤ F.length :=
              hopt ▸ satCount_le_length (evalAssoc (assignmentListOfCover F C)) F
            by_cases hC : C.length ≤ F.length - k
            · simp only [hC, decide_true, ↓reduceIte]
              have hsat : k ≤ satCount (evalAssoc (assignmentListOfCover F C)) F := by
                rw [hopt]; omega
              exact ⟨⟨hS', ⟨evalAssoc (assignmentListOfCover F C), hsat⟩⟩, hsat⟩
            · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte]
              rintro ⟨_, ⟨σ, hσ⟩⟩
              have hle := satCount_le_maxSatOpt σ F
              omega
      · have hklf : decide (k ≤ F.length) = false := decide_eq_false hkl
        simp only [hS, hklf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rintro ⟨_, hYes⟩
        exact not_yesInstance_of_length_lt (by omega) hYes
    · have hSf : isSimplifiedBool F = false := Bool.eq_false_iff.mpr hS
      have hnotS : ¬ IsSimplified F := fun h => hS ((isSimplifiedBool_eq_true_iff F).mpr h)
      simp [hSf, hnotS]

/-! ### Part 2: Unified Invariant and `maxSatScheme_eval` -/

/-- Ancestor-relative invariant for `maxSatScheme` starting from a well-formed root `(F₀, k₀)`. -/
@[expose] def maxSatInv (F₀ : CNF ℕ) (k₀ : ℕ) :
    Invariant ((CNF ℕ × ℕ) ⊕ SetSystem) (ℕ × Option ℕ) (Option ℕ) where
  node
    | Sum.inl (F, k) =>
      WellFormedCNF F ∧ F.length ≤ F₀.length ∧ (∀ v ∈ F.vars, v ∈ F₀.vars) ∧ k ≤ k₀
    | Sum.inr S =>
      NormalizedSC S ∧ S.ground.length ≤ F₀.length ∧ S.sets.length ≤ F₀.length ∧
      scMaxElem S + S.ground.length ≤ 2 * F₀.length
  frame
    | Sum.inl (F, k), a =>
      WellFormedCNF F ∧ F.length ≤ F₀.length ∧ (∀ v ∈ F.vars, v ∈ F₀.vars) ∧ k ≤ k₀ ∧
      a.1 ≤ 8 ∧ (∀ c, a.2 = some c → c ≤ 1)
    | Sum.inr S, a =>
      NormalizedSC S ∧ S.ground.length ≤ F₀.length ∧ S.sets.length ≤ F₀.length ∧
      scMaxElem S + S.ground.length ≤ 2 * F₀.length ∧
      a.1 ≤ 1 ∧ (∀ c, a.2 = some c → c ≤ F₀.length + 2)
  value y := ∀ c, y = some c → c ≤ F₀.length + 1

/-- Semantic output value of `maxSatScheme` on a MaxSAT node: `some 1` for a Yes-instance and
`some 0` for a No-instance. -/
@[expose] noncomputable def yesVal (p : CNF ℕ × ℕ) : Option ℕ := by
  classical exact if YesInstance p.1 p.2 then some 1 else some 0

theorem yesVal_eq_ite (p : CNF ℕ × ℕ) :
    yesVal p = by classical exact if YesInstance p.1 p.2 then some 1 else some 0 := rfl

theorem yesVal_eq_some_one_iff (p : CNF ℕ × ℕ) :
    yesVal p = some 1 ↔ YesInstance p.1 p.2 := by
  classical
  unfold yesVal
  split_ifs with h <;> simp [h]

private theorem lift_scLoop {F₀ : CNF ℕ} {k₀ : ℕ} {S₀ : SetSystem}
    (hS0g : S₀.ground.length ≤ F₀.length) (hS0s : S₀.sets.length ≤ F₀.length)
    (hS0m : scMaxElem S₀ + S₀.ground.length ≤ 2 * F₀.length) :
    ∀ {S a a' n h}, scScheme.Loop (scInv S₀) S a a' n h →
      maxSatScheme.Loop (maxSatInv F₀ k₀) (Sum.inr S) a a' n h := by
  have hNode : ∀ S, (scInv S₀).node S → (maxSatInv F₀ k₀).node (Sum.inr S) := fun S h =>
    ⟨h.1, h.2.1.trans hS0g, h.2.2.1.trans hS0s, h.2.2.2.trans hS0m⟩
  have hFrame : ∀ S a, (scInv S₀).frame S a → (maxSatInv F₀ k₀).frame (Sum.inr S) a := fun S a h =>
    ⟨h.1, h.2.1.trans hS0g, h.2.2.1.trans hS0s, h.2.2.2.1.trans hS0m, h.2.2.2.2.1,
      fun c hc => (h.2.2.2.2.2 c hc).trans (by omega)⟩
  have hVal : ∀ y, (scInv S₀).value y → (maxSatInv F₀ k₀).value y := fun y hy c hc =>
    (hy c hc).trans (by omega)
  intro S a a' n h hloop
  induction hloop with
  | done hn =>
    exact Scheme.Loop.done (by simp [maxSatScheme_next_inr, hn])
  | leaf hf hn hnd hl hv _ ih =>
    exact Scheme.Loop.leaf (hFrame _ _ hf) (by simp [maxSatScheme_next_inr, hn]) (hNode _ hnd)
      hl (hVal _ hv) ih
  | call hf hn hnd hl _ hv _ ih1 ih2 =>
    exact Scheme.Loop.call (hFrame _ _ hf) (by simp [maxSatScheme_next_inr, hn]) (hNode _ hnd)
      hl ih1 (hVal _ hv) ih2

private theorem lift_scEval {F₀ : CNF ℕ} {k₀ : ℕ} {S₀ : SetSystem}
    (hS0g : S₀.ground.length ≤ F₀.length) (hS0s : S₀.sets.length ≤ F₀.length)
    (hS0m : scMaxElem S₀ + S₀.ground.length ≤ 2 * F₀.length)
    {S y n h} (he : scScheme.Eval (scInv S₀) S y n h) :
    maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inr S) y n h := by
  obtain ⟨hnd, hv, ⟨hl, rfl, rfl, rfl⟩ | ⟨hl, b, n', h', hloop, rfl, rfl, rfl⟩⟩ := he
  · exact Scheme.Eval.leaf ⟨hnd.1, hnd.2.1.trans hS0g, hnd.2.2.1.trans hS0s, hnd.2.2.2.trans hS0m⟩
      hl (fun c hc => (hv c hc).trans (by omega))
  · exact Scheme.Eval.call ⟨hnd.1, hnd.2.1.trans hS0g, hnd.2.2.1.trans hS0s, hnd.2.2.2.trans hS0m⟩
      hl (lift_scLoop hS0g hS0s hS0m hloop) (fun c hc => (hv c hc).trans (by omega))

private theorem scMaxElem_toSetSystem_le (F : CNF ℕ) :
    scMaxElem (toSetSystem F) ≤ (toSetSystem F).ground.length := by
  have hmem : ∀ e ∈ (toSetSystem F).ground, e ≤ (toSetSystem F).ground.length := fun e he => by
    simp only [toSetSystem_ground, List.mem_range, List.length_range] at he ⊢; omega
  have hfold : ∀ (l : List ℕ) (init m : ℕ), (∀ e ∈ l, e ≤ m) → init ≤ m →
      l.foldl max init ≤ m := by
    intro l
    induction l with
    | nil => intro init m _ hi; exact hi
    | cons a r ih =>
      intro init m ha hi
      simp only [List.foldl_cons]
      exact ih (max init a) m (fun e he => ha e (List.mem_cons_of_mem a he))
        (max_le hi (ha a List.mem_cons_self))
  exact hfold (toSetSystem F).ground 0 (toSetSystem F).ground.length hmem (Nat.zero_le _)

private theorem forall₂_getD {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (a₀ : α) (b₀ : β) {i : ℕ} (hi : i < l₁.length) :
    R (l₁.getD i a₀) (l₂.getD i b₀) := by
  induction h generalizing i with
  | nil => cases hi
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem sum_mainBase_pow_le {bs : List (CNF ℕ × ℕ)} {vec : List ℕ} {k' : ℕ}
    (hadd : List.Forall₂ (fun b d => b.2 + d ≤ k') bs vec) :
    (∑ i ∈ Finset.range bs.length, mainBase ^ (bs.getD i ([], 0)).2) ≤
      mainBase ^ k' * charSum vec mainBase := by
  have hpos : 0 < mainBase := by linarith [one_lt_mainBase]
  rw [charSum_eq_sum_inv_pow vec hpos.le]
  induction hadd with
  | nil => simp
  | @cons b d bs' ds' hbd hrest ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
      List.map_cons, List.sum_cons, mul_add]
    have hterm : mainBase ^ b.2 ≤ mainBase ^ k' * mainBase⁻¹ ^ d := by
      have h1 : mainBase ^ (b.2 + d) ≤ mainBase ^ k' :=
        pow_le_pow_right₀ one_lt_mainBase.le hbd
      have h2 : mainBase ^ b.2 * mainBase ^ d ≤ mainBase ^ k' := by rwa [← pow_add]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ mainBase⁻¹ ^ d)
      have hcancel : mainBase ^ b.2 * mainBase ^ d * mainBase⁻¹ ^ d = mainBase ^ b.2 := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, mul_one]
      linarith
    linarith

/-- Exactness, tree-size bound `(N : ℝ) ≤ 5 * mainBase ^ k - 1`, and stack-depth bound
`H ≤ 111 * k + 2` for `maxSatScheme` on any MaxSAT node satisfying `maxSatInv F₀ k₀`. -/
theorem maxSatScheme_eval {F₀ : CNF ℕ} {k₀ : ℕ} :
    ∀ (m : ℕ) (p : CNF ℕ × ℕ), p.2 ≤ m → (maxSatInv F₀ k₀).node (Sum.inl p) →
      ∃ N H : ℕ, maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl p) (yesVal p) N H ∧
        (N : ℝ) ≤ 5 * mainBase ^ p.2 - 1 ∧ H ≤ 111 * p.2 + 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hpm hnode
    rcases p with ⟨F, k⟩
    dsimp only at hpm ⊢
    obtain ⟨hwfF, hlenF, hvarsF, hkF⟩ := hnode
    have hval_ok : (maxSatInv F₀ k₀).value (yesVal (F, k)) := by
      intro c hc
      classical
      unfold yesVal at hc
      split_ifs at hc <;> cases hc <;> omega
    have hpow_ge1 : (1 : ℝ) ≤ mainBase ^ k := one_le_pow₀ one_lt_mainBase.le
    rcases hred_eq : reduceAll F k with ⟨F', k'⟩
    have hspec := reduceAll_spec F k
    rw [hred_eq] at hspec
    obtain ⟨hwf', hiff_red, hk'_le, hlen'_le, hvars'_sub, hstop_or_irred⟩ := hspec
    dsimp only at hwf' hiff_red hk'_le hlen'_le hvars'_sub hstop_or_irred
    have hclean_len : (cleanCNF F).length ≤ F.length :=
      (List.length_filter_le _ _).trans (by simp [List.length_map])
    have hclean_vars : ∀ v ∈ (cleanCNF F).vars, v ∈ F.vars := fun v hv => by
      obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.mp hv
      have hc' := List.mem_of_mem_filter hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      exact CNF.mem_vars.mpr ⟨c₀, hc₀, b, List.mem_eraseDups.mp hlb⟩
    have hlen'_F0 : F'.length ≤ F₀.length := hlen'_le.trans (hclean_len.trans hlenF)
    have hvars'_F0 : ∀ v ∈ F'.vars, v ∈ F₀.vars := fun v hv =>
      hvarsF v (hclean_vars v (hvars'_sub v hv))
    by_cases htriv : k' = 0 ∨ 2 * k' ≤ F'.length ∨ F'.length < k'
    · -- Trivial base case leaf
      have hisLeaf : maxSatScheme.isLeaf (Sum.inl (F, k)) = true := by
        simp [maxSatScheme_isLeaf_inl, maxSatInlIsLeaf_eq, maxSatTrivialStop_eq, hred_eq, htriv]
      have hleaf : maxSatScheme.leaf (Sum.inl (F, k)) = yesVal (F, k) := by
        classical
        simp only [maxSatScheme_leaf_inl, maxSatInlLeaf_eq, hred_eq, yesVal]
        by_cases hy : k' = 0 ∨ 2 * k' ≤ F'.length
        · have hYes : YesInstance F k := hiff_red.mpr (by
            rcases hy with rfl | h2
            · exact ⟨fun _ => false, Nat.zero_le _⟩
            · exact yesInstance_of_two_mul_le_length hwf' h2)
          simp [hy, hYes]
        · have hlt : F'.length < k' := by omega
          have hNo : ¬ YesInstance F k := fun hY =>
            not_yesInstance_of_length_lt hlt (hiff_red.mp hY)
          simp [hy, hlt, hNo]
      refine ⟨1, 0, ?_, by push_cast; linarith, Nat.zero_le _⟩
      rw [← hleaf]
      exact Scheme.Eval.leaf ⟨hwfF, hlenF, hvarsF, hkF⟩ hisLeaf (hleaf ▸ hval_ok)
    · -- Non-trivial: `F'` is `IsIrreducible F'`, `0 < k'`, `k' ≤ F'.length`
      have hF'_irred : IsIrreducible F' := (hstop_or_irred.resolve_left htriv).1
      have htrivF : maxSatTrivialStop F' k' = false := decide_eq_false htriv
      cases hbr : branchStep F' k' with
      | none =>
        -- Simplified regime (Section 5.1)
        set Fs := flipToSimplified F'
        have hSimp : IsSimplified Fs := isSimplified_flipToSimplified hF'_irred hbr
        have hiff_Fs : YesInstance Fs k' ↔ YesInstance F' k' :=
          flipToSimplified_yesInstance_iff F' k'
        have hFs_len : Fs.length = F'.length := flipToSimplified_length F'
        by_cases hyana : 3658 * k' ≤ 1000 * (2 * Fs.length + Fs.numVars)
        · -- Yannakakis leaf (`lemma_yana`)
          have hisLeaf : maxSatScheme.isLeaf (Sum.inl (F, k)) = true := by
            simp [maxSatScheme_isLeaf_inl, maxSatInlIsLeaf_eq, hred_eq, htrivF, hbr, Fs, hyana]
          have hYes : YesInstance F k := hiff_red.mpr (hiff_Fs.mp (lemma_yana hSimp (by
            have hr : ((3658 * k' : ℕ) : ℝ) ≤
                ((1000 * (2 * Fs.length + Fs.numVars) : ℕ) : ℝ) := by
              exact_mod_cast hyana
            push_cast at hr; linarith)).2)
          have hleaf : maxSatScheme.leaf (Sum.inl (F, k)) = yesVal (F, k) := by
            classical
            have h1 : ¬ (k' = 0 ∨ 2 * k' ≤ F'.length) := fun h =>
              htriv (h.elim Or.inl (Or.inr ∘ Or.inl))
            have h2 : ¬ (F'.length < k') := fun h => htriv (Or.inr (Or.inr h))
            simp [maxSatScheme_leaf_inl, maxSatInlLeaf_eq, hred_eq, h1, h2, yesVal, hYes]
          refine ⟨1, 0, ?_, by push_cast; linarith, Nat.zero_le _⟩
          rw [← hleaf]
          exact Scheme.Eval.leaf ⟨hwfF, hlenF, hvarsF, hkF⟩ hisLeaf (hleaf ▸ hval_ok)
        · -- Set Cover delegation to `Sum.inr (toSetSystem Fs)`
          have hsmall : 1000 * (2 * Fs.length + Fs.numVars) < 3658 * k' := by omega
          set S := toSetSystem Fs
          have hSnorm : NormalizedSC S := toSetSystem_normalized hSimp
          have hSg : S.ground.length ≤ F₀.length := by
            have h1 : S.ground.length = Fs.length - Fs.numVars := toSetSystem_ground_length hSimp
            omega
          have hSs : S.sets.length ≤ F₀.length := by
            have h1 : S.sets.length = Fs.numVars := toSetSystem_sets_length Fs
            have h2 := isSimplified_numVars_le_length hSimp
            omega
          have hSm : scMaxElem S + S.ground.length ≤ 2 * F₀.length := by
            have h1 : scMaxElem S ≤ S.ground.length := scMaxElem_toSetSystem_le Fs
            omega
          obtain ⟨Ns, Hs, heval_sc, hNs, hHs⟩ :=
            scScheme_eval (S₀ := S) (scMeasure S) S le_rfl ⟨hSnorm, le_rfl, le_rfl, le_rfl⟩
          have heval_inr : maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inr S) (scOpt S) Ns Hs :=
            lift_scEval hSg hSs hSm heval_sc
          have hisLeaf : maxSatScheme.isLeaf (Sum.inl (F, k)) = false := by
            simp [maxSatScheme_isLeaf_inl, maxSatInlIsLeaf_eq, hred_eq, htrivF, hbr, Fs, hyana]
          have hnext0 : maxSatScheme.next (Sum.inl (F, k)) (0, some 0) = some (Sum.inr S) := by
            simp [maxSatScheme_next_inl, maxSatInlNext_eq, hred_eq, hbr, S, Fs]
          have habs_val :
              maxSatScheme.absorb (Sum.inl (F, k)) (0, some 0) (scOpt S) = (1, yesVal (F, k)) := by
            classical
            simp only [maxSatScheme_absorb_inl, maxSatInlAbsorb_eq, hred_eq, hbr, yesVal]
            congr 1
            have hk'_le_len : k' ≤ Fs.length := by omega
            have hiff_sc := isSimplified_yesInstance_iff_scOpt (k := k') hSimp
            cases hsc : scOpt S with
            | none =>
              have hNo : ¬ YesInstance F k := fun hY => by
                obtain ⟨_, t, ht, _⟩ := hiff_sc.mp (hiff_Fs.mpr (hiff_red.mp hY))
                rw [hsc] at ht; cases ht
              simp [hNo]
            | some t =>
              by_cases htle : t ≤ F'.length - k'
              · have hYes : YesInstance F k := hiff_red.mpr (hiff_Fs.mp (hiff_sc.mpr
                  ⟨hk'_le_len, t, hsc, by omega⟩))
                simp [htle, hYes]
              · have hNo : ¬ YesInstance F k := fun hY => by
                  obtain ⟨_, t', ht', hle'⟩ := hiff_sc.mp (hiff_Fs.mpr (hiff_red.mp hY))
                  rw [hsc, Option.some.injEq] at ht'; subst ht'; omega
                simp [htle, hNo]
          have hnext1 : maxSatScheme.next (Sum.inl (F, k)) (1, yesVal (F, k)) = none := by
            simp [maxSatScheme_next_inl, maxSatInlNext_eq, hred_eq, hbr]
          have hf0 : (maxSatInv F₀ k₀).frame (Sum.inl (F, k)) (0, some 0) :=
            ⟨hwfF, hlenF, hvarsF, hkF, by omega, fun c hc => by cases hc; omega⟩
          have hloop : maxSatScheme.Loop (maxSatInv F₀ k₀) (Sum.inl (F, k))
              (maxSatScheme.start (Sum.inl (F, k))) (1, yesVal (F, k)) (Ns + 0) (max Hs 0) :=
            Scheme.Loop.child hf0 hnext0 heval_inr
              (habs_val.symm ▸ Scheme.Loop.done hnext1)
          have hfin : maxSatScheme.finish (Sum.inl (F, k)) (1, yesVal (F, k)) = yesVal (F, k) := rfl
          have heval_F : maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl (F, k)) (yesVal (F, k))
              (Ns + 0 + 1) (max Hs 0 + 1) := by
            rw [← hfin]
            exact Scheme.Eval.call ⟨hwfF, hlenF, hvarsF, hkF⟩ hisLeaf hloop (hfin.symm ▸ hval_ok)
          have hmeas_le : scMeasure S ≤ 110 * k' := toSetSystem_scMeasure_le_110_mul hSimp hsmall
          have hsc_pow : scBase ^ scMeasure S ≤ mainBase ^ k := by
            calc scBase ^ scMeasure S
                ≤ (13226 / 10000 : ℝ) ^ k' := scBase_pow_toSetSystem_le hSimp hsmall
              _ ≤ mainBase ^ k' := pow_le_pow_left₀ (by norm_num) simplified_base_le_mainBase k'
              _ ≤ mainBase ^ k := pow_le_pow_right₀ one_lt_mainBase.le hk'_le
          refine ⟨Ns + 0 + 1, max Hs 0 + 1, heval_F, ?_, by omega⟩
          push_cast
          linarith
      | some bs =>
        -- Branching regime (B-Rules 1–14)
        obtain ⟨hcb, vec, hvb, hcs⟩ := branchStep_sound hF'_irred hbr
        by_cases hzero : bs.any (fun b => decide (b.2 = 0)) = true
        · -- Early Yes-leaf via `ValidBranching.yes_of_mem_zero`
          obtain ⟨b₀, hb₀, hb₀z⟩ := List.any_eq_true.mp hzero
          have hYes : YesInstance F k :=
            hiff_red.mpr (hvb.yes_of_mem_zero hb₀ (decide_eq_true_eq.mp hb₀z))
          have hisLeaf : maxSatScheme.isLeaf (Sum.inl (F, k)) = true := by
            simp [maxSatScheme_isLeaf_inl, maxSatInlIsLeaf_eq, hred_eq, htrivF, hbr, hzero]
          have hleaf : maxSatScheme.leaf (Sum.inl (F, k)) = yesVal (F, k) := by
            classical
            have h1 : ¬ (k' = 0 ∨ 2 * k' ≤ F'.length) := fun h =>
              htriv (h.elim Or.inl (Or.inr ∘ Or.inl))
            have h2 : ¬ (F'.length < k') := fun h => htriv (Or.inr (Or.inr h))
            simp [maxSatScheme_leaf_inl, maxSatInlLeaf_eq, hred_eq, h1, h2, yesVal, hYes]
          refine ⟨1, 0, ?_, by push_cast; linarith, Nat.zero_le _⟩
          rw [← hleaf]
          exact Scheme.Eval.leaf ⟨hwfF, hlenF, hvarsF, hkF⟩ hisLeaf (hleaf ▸ hval_ok)
        · -- Recursive branching over all `i < bs.length`
          have hzeroF : bs.any (fun b => decide (b.2 = 0)) = false := Bool.eq_false_iff.mpr hzero
          have hpos_bs : ∀ b ∈ bs, 0 < b.2 := fun b hb => by
            have h0 : b.2 ≠ 0 := by simpa using List.any_eq_false.mp hzeroF b hb
            omega
          have hadd : List.Forall₂ (fun b d => b.2 + d ≤ k') bs vec := hvb.add_le_of_pos hpos_bs
          have hlen_eq : bs.length = vec.length := hadd.length_eq
          have hbs_ne : 1 ≤ bs.length := by
            have hv := hvb.1.1
            have : 0 < vec.length := List.length_pos_iff.mpr hv
            omega
          have hbs_le8 : bs.length ≤ 8 := branchStep_length_le hbr
          have hchild_drop : ∀ i < bs.length, (bs.getD i ([], 0)).2 + 1 ≤ k' := fun i hi => by
            have hi' : i < vec.length := hlen_eq ▸ hi
            have hrel := forall₂_getD hadd ([], 0) 0 hi
            have hdpos : 0 < vec.getD i 0 := by
              rw [List.getD_eq_getElem _ _ hi']
              exact hvb.1.2 vec[i] (List.getElem_mem hi')
            omega
          have hchild_eval : ∀ i < bs.length,
              ∃ Ni Hi : ℕ,
                maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl (bs.getD i ([], 0)))
                  (yesVal (bs.getD i ([], 0))) Ni Hi ∧
                (Ni : ℝ) ≤ 5 * mainBase ^ (bs.getD i ([], 0)).2 - 1 ∧
                Hi ≤ 111 * (bs.getD i ([], 0)).2 + 2 := fun i hi => by
            set bi := bs.getD i ([], 0)
            have hmem : bi ∈ bs := by
              simp only [bi, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
            obtain ⟨hwfb, hlenb, hvarsb⟩ := hcb bi hmem
            have hdrop : bi.2 + 1 ≤ k' := hchild_drop i hi
            have hbi_k0 : bi.2 ≤ k₀ := by omega
            exact ih bi.2 (by omega) bi le_rfl
              ⟨hwfb, hlenb.trans hlen'_F0, fun v hv => hvars'_F0 v (hvarsb v hv), hbi_k0⟩
          classical
          choose Nch Hch hEvalCh hNch hHch using hchild_eval
          let N_fn : ℕ → ℕ := fun i => if h : i < bs.length then Nch i h else 0
          let H_fn : ℕ → ℕ := fun i => if h : i < bs.length then Hch i h else 0
          let acc : ℕ → ℕ × Option ℕ := fun c =>
            (c, if ∃ i < c, ∃ _ : i < bs.length, YesInstance (bs.getD i ([], 0)).1
                (bs.getD i ([], 0)).2 then some 1 else some 0)
          have hHmax : ∀ i < bs.length, H_fn i ≤ 111 * k + 1 := fun i hi => by
            simp only [H_fn, hi, ↓reduceDIte]
            have h1 := hHch i hi
            have h2 := hchild_drop i hi
            omega
          obtain ⟨Hloop, hHloop_le, hloop⟩ := Scheme.Loop.counted (R := maxSatScheme)
            (I := maxSatInv F₀ k₀) (x := Sum.inl (F, k))
            (acc := acc) (child := fun i => Sum.inl (bs.getD i ([], 0)))
            (val := fun i => yesVal (bs.getD i ([], 0)))
            (nodes := N_fn) (height := H_fn) bs.length (111 * k + 1)
            (fun i hi => by
              simp only [maxSatScheme_next_inl, maxSatInlNext_eq, hred_eq, hbr, acc,
                List.getElem?_eq_getElem hi, Option.map_some, List.getD_eq_getElem _ _ hi])
            (by
              simp only [maxSatScheme_next_inl, maxSatInlNext_eq, hred_eq, hbr, acc,
                List.getElem?_eq_none le_rfl, Option.map_none])
            (fun i hi => by
              simp only [maxSatScheme_absorb_inl, maxSatInlAbsorb_eq, hred_eq, hbr, acc, yesVal]
              congr 1
              by_cases hprev : ∃ j < i, ∃ _ : j < bs.length,
                  YesInstance (bs.getD j ([], 0)).1 (bs.getD j ([], 0)).2
              · have hnext : ∃ j < i + 1, ∃ _ : j < bs.length,
                    YesInstance (bs.getD j ([], 0)).1 (bs.getD j ([], 0)).2 := by
                  obtain ⟨j, hji, hjb, hjy⟩ := hprev; exact ⟨j, by omega, hjb, hjy⟩
                simp only [hprev, hnext, ↓reduceIte, beq_self_eq_true, Bool.true_or]
              · by_cases hcur : YesInstance (bs.getD i ([], 0)).1 (bs.getD i ([], 0)).2
                · have hnext : ∃ j < i + 1, ∃ _ : j < bs.length,
                      YesInstance (bs.getD j ([], 0)).1 (bs.getD j ([], 0)).2 :=
                    ⟨i, Nat.lt_succ_self i, hi, hcur⟩
                  simp only [hprev, hcur, hnext, ↓reduceIte, beq_self_eq_true, Bool.or_true]
                · have hnext : ¬ ∃ j < i + 1, ∃ _ : j < bs.length,
                      YesInstance (bs.getD j ([], 0)).1 (bs.getD j ([], 0)).2 := by
                    rintro ⟨j, hji, hjb, hjy⟩
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hji) with hlt | rfl
                    · exact hprev ⟨j, hlt, hjb, hjy⟩
                    · exact hcur hjy
                  simp only [hprev, hcur, hnext, ↓reduceIte]
                  rfl)
            (fun i hi => by
              simp only [N_fn, H_fn, hi, ↓reduceDIte]
              exact hEvalCh i hi)
            (fun i hi => by
              refine ⟨hwfF, hlenF, hvarsF, hkF, by dsimp only [acc]; omega, fun c hc => ?_⟩
              dsimp only [acc] at hc
              split_ifs at hc <;> cases hc <;> omega)
            hHmax
          have hacc0 : acc 0 = maxSatScheme.start (Sum.inl (F, k)) := by
            simp [acc, maxSatScheme_start_inl]
          have hfin : maxSatScheme.finish (Sum.inl (F, k)) (acc bs.length) = yesVal (F, k) := by
            simp only [maxSatScheme_finish_inl, acc, yesVal]
            have hiff_all : (∃ i < bs.length, ∃ _ : i < bs.length,
                YesInstance (bs.getD i ([], 0)).1 (bs.getD i ([], 0)).2) ↔ YesInstance F k := by
              rw [hiff_red, hvb.2.1]
              constructor
              · rintro ⟨i, hi, _, hy⟩
                refine ⟨bs.getD i ([], 0), ?_, hy⟩
                rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
              · rintro ⟨b, hb, hy⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
                exact ⟨i, hi, hi, by rwa [List.getD_eq_getElem _ _ hi]⟩
            by_cases hY : YesInstance F k
            · have hE := hiff_all.mpr hY
              simp only [hY, hE, ↓reduceIte]
            · have hE := mt hiff_all.mp hY
              simp only [hY, hE, ↓reduceIte]
          have hisLeaf : maxSatScheme.isLeaf (Sum.inl (F, k)) = false := by
            simp [maxSatScheme_isLeaf_inl, maxSatInlIsLeaf_eq, hred_eq, htrivF, hbr, hzeroF]
          have heval_F : maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl (F, k)) (yesVal (F, k))
              ((∑ i ∈ Finset.range bs.length, N_fn i) + 1) (Hloop + 1) := by
            rw [← hfin]
            exact Scheme.Eval.call ⟨hwfF, hlenF, hvarsF, hkF⟩ hisLeaf (hacc0 ▸ hloop)
              (hfin.symm ▸ hval_ok)
          refine ⟨(∑ i ∈ Finset.range bs.length, N_fn i) + 1, Hloop + 1, heval_F, ?_, by omega⟩
          have hsum_N : (∑ i ∈ Finset.range bs.length, (N_fn i : ℝ)) ≤
              5 * (∑ i ∈ Finset.range bs.length, mainBase ^ (bs.getD i ([], 0)).2) -
                (bs.length : ℝ) := by
            have hle_each : ∀ i ∈ Finset.range bs.length,
                (N_fn i : ℝ) ≤ 5 * mainBase ^ (bs.getD i ([], 0)).2 - 1 := fun i hi => by
              have hilt := Finset.mem_range.mp hi
              simp only [N_fn, hilt, ↓reduceDIte]
              exact hNch i hilt
            calc (∑ i ∈ Finset.range bs.length, (N_fn i : ℝ))
                ≤ ∑ i ∈ Finset.range bs.length, (5 * mainBase ^ (bs.getD i ([], 0)).2 - 1) :=
                  Finset.sum_le_sum hle_each
              _ = 5 * (∑ i ∈ Finset.range bs.length, mainBase ^ (bs.getD i ([], 0)).2) -
                    (bs.length : ℝ) := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                    Finset.card_range, nsmul_eq_mul, mul_one]
          have hpow_mono : mainBase ^ k' ≤ mainBase ^ k :=
            pow_le_pow_right₀ one_lt_mainBase.le hk'_le
          rcases Nat.eq_or_lt_of_le hbs_ne with hlen1 | hlen2
          · -- Single-branch case (`bs.length = 1`)
            have hdrop0 : (bs.getD 0 ([], 0)).2 + 1 ≤ k' := hchild_drop 0 (by omega)
            have hpow0 : mainBase ^ (bs.getD 0 ([], 0)).2 ≤ mainBase ^ k * mainBase⁻¹ := by
              have h1 : mainBase ^ ((bs.getD 0 ([], 0)).2 + 1) ≤ mainBase ^ k :=
                pow_le_pow_right₀ one_lt_mainBase.le (by omega)
              have hpos : 0 < mainBase := by linarith [one_lt_mainBase]
              rw [pow_succ] at h1
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ mainBase⁻¹)
              rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at h2
              exact h2
            have h5inv : (5 : ℝ) * mainBase⁻¹ ≤ 4 := five_mul_mainBase_inv_le_four
            rw [← hlen1] at hsum_N ⊢
            simp only [Finset.sum_range_one] at hsum_N ⊢
            push_cast at hsum_N ⊢
            nlinarith
          · -- Multi-branch case (`2 ≤ bs.length`)
            have hcs_main : charSum vec mainBase ≤ 1 := by
              have hρ_pos : 0 < branchingRoot [3, 2] :=
                lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [3, 2])
              have hant := charSum_antitone vec hρ_pos branchingRoot_three_two_lt_mainBase.le
              linarith
            have hpow_sum := sum_mainBase_pow_le hadd
            have hmain_pos : (0 : ℝ) ≤ mainBase ^ k' :=
              pow_nonneg (by linarith [one_lt_mainBase]) k'
            have hge2 : (2 : ℝ) ≤ (bs.length : ℝ) := by exact_mod_cast hlen2
            push_cast
            nlinarith

end Papers.arxiv_1503_02920
