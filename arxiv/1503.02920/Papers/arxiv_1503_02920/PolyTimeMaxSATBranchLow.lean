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

public import Papers.arxiv_1503_02920.PolyTimeMaxSATReduce
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Certificates for MaxSAT Branching Rules (B-Rules 1–6)

This module certifies that Section 4 branching rules `bRule1Step` through `bRule6Step` (including
the B-Rule 2 subroutines and shared two-clause extraction helper `extractTwoWithLit`) are
computable in polynomial time on multi-tape Turing machines.

## Main results

* `Papers.arxiv_1503_02920.computableInPolyTime_extractTwoWithLit`,
  `Papers.arxiv_1503_02920.computableInPolyTime_branchOnLit`,
  `Papers.arxiv_1503_02920.computableInPolyTime_bRule1Step` through
  `Papers.arxiv_1503_02920.computableInPolyTime_bRule6Step`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Shared two-clause extraction helper -/

/-- Extract the first two clauses containing literal `z`. -/
@[expose] def extractTwoWithLit (F : CNF ℕ) (z : Literal ℕ) :
    Option (Clause ℕ × (Clause ℕ × CNF ℕ)) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | some (c₂, rest2) => some (c₁, (c₂, rest2))
    | none => none
  | none => none

/-- `extractTwoWithLit` is polynomial-time. -/
theorem computableInPolyTime_extractTwoWithLit :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => extractTwoWithLit p.1 p.2)
      (encPair encCNF (encPair encNat encBool))
      (encOption (encPair (encClause encNat) (encPair (encClause encNat) encCNF))) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair encCNF eL
  let eCR := encPair eC encCNF
  have he1 : ComputableInPolyTime
      (fun p : CNF ℕ × Literal ℕ => extractClause (fun c => decide (p.2 ∈ c)) p.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput (fst encCNF eL) (by fun_prop)
  have he2 : ComputableInPolyTime
      (fun q : (CNF ℕ × Literal ℕ) × (Clause ℕ × CNF ℕ) =>
        extractClause (fun c => decide (q.1.2 ∈ c)) q.2.2)
      (encPair eIn eCR) (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((snd eC encCNF).comp (snd _ _)) (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : (CNF ℕ × Literal ℕ) × (Clause ℕ × CNF ℕ)) (r2 : Clause ℕ × CNF ℕ) =>
      some (q.2.1, r2))
    he2 (const none) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × Literal ℕ) (r1 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (p.2 ∈ c)) r1.2).elim none fun r2 => some (r1.1, r2))
    he1 (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold extractTwoWithLit
  cases extractClause (fun c => decide (p.2 ∈ c)) p.1 with
  | none => rfl
  | some r1 =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (p.2 ∈ c)) r1.2 <;> rfl

/-- Equivalence between nested `extractClause` matches and `extractTwoWithLit`. -/
theorem extractTwoWithLit_elim_eq {α : Type*} (F : CNF ℕ) (z : Literal ℕ)
    (d : α) (f : Clause ℕ → Clause ℕ → CNF ℕ → α) :
    (match extractClause (fun c => decide (z ∈ c)) F with
     | some (c₁, rest1) =>
       match extractClause (fun c => decide (z ∈ c)) rest1 with
       | some (c₂, rest2) => f c₁ c₂ rest2
       | none => d
     | none => d) =
    (extractTwoWithLit F z).elim d fun r => f r.1 r.2.1 r.2.2 := by
  unfold extractTwoWithLit
  cases extractClause (fun c => decide (z ∈ c)) F with
  | none => rfl
  | some r1 =>
    rcases r1 with ⟨c₁, rest1⟩
    dsimp only
    cases extractClause (fun c => decide (z ∈ c)) rest1 with
    | none => rfl
    | some r2 => rcases r2 with ⟨c₂, rest2⟩; rfl

/-! ### B-Rule 1 -/

/-- `branchOnLit` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_branchOnLit :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => branchOnLit p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encList (encPair encCNF encNat)) := by
  simp only [branchOnLit_eq]
  fun_prop

/-- `bRule1Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule1Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule1Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (6 ≤ varDeg p.1 z.1 ∨ (litOcc p.1 z = 3 ∧ litOcc p.1 z.negate = 2))))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => some (branchOnLit p.1 p.2 z))
    hf (const none) (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (6 ≤ varDeg p.1 z.1 ∨ (litOcc p.1 z = 3 ∧ litOcc p.1 z.negate = 2))) with
    | some z => some (branchOnLit p.1 p.2 z)
    | none => none) = _
  cases findLit p.1 (fun z =>
      decide (6 ≤ varDeg p.1 z.1 ∨ (litOcc p.1 z = 3 ∧ litOcc p.1 z.negate = 2))) <;> rfl

/-! ### B-Rule 2 -/

private abbrev B2Case3aIn : Type :=
  ((CNF ℕ × CNF ℕ) × (ℕ × (Literal ℕ × Literal ℕ))) × (Clause ℕ × (Clause ℕ × Clause ℕ))

private theorem computableInPolyTime_bRule2Case3a :
    ComputableInPolyTime
      (fun p : B2Case3aIn =>
        bRule2Case3a p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encCNF encCNF)
          (encPair encNat (encPair (encPair encNat encBool) (encPair encNat encBool))))
        (encPair (encClause encNat) (encPair (encClause encNat) (encClause encNat))))
      (encList (encPair encCNF encNat)) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair (encPair (encPair encCNF encCNF) (encPair encNat (encPair eL eL)))
    (encPair eC (encPair eC eC))
  let eOut := encList (encPair encCNF encNat)
  have hbase : ComputableInPolyTime
      (fun p : B2Case3aIn =>
        let F := p.1.1.1; let k := p.1.2.1; let z := p.1.2.2.1; let y₁ := p.1.2.2.2
        let others := p.2.1.filter (· ≠ y₁)
        let w₂ := others.headD y₁
        let w₃ := (others.filter (· ≠ w₂)).headD y₁
        let lits := [y₁, z.negate, w₂.negate, w₃.negate]
        [(assignLits F lits, k - satByLits F lits), (assignLit F y₁.negate, k - 2)])
      eIn eOut := by
    dsimp only
    fun_prop
  have hf3 : ComputableInPolyTime
      (fun p : B2Case3aIn => p.2.2.1.find? (fun u =>
        decide (p.2.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)))
      eIn (encOption eL) :=
    findWithInput ((fst eC eC).comp ((snd eC (encPair eC eC)).comp (snd _ _))) (by fun_prop)
  have hs3 := optionElimWithInput
    (body := fun (p : B2Case3aIn) (u : Literal ℕ) =>
      [reduceOnce (assignLit p.1.1.1 u) (p.1.2.1 - 2),
       reduceOnce (assignLit p.1.1.1 u.negate) (p.1.2.1 - 2)])
    hf3 hbase (by fun_prop)
  have hf2 : ComputableInPolyTime
      (fun p : B2Case3aIn => p.2.1.find? (fun u =>
        decide (p.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)))
      eIn (encOption eL) :=
    findWithInput ((fst eC (encPair eC eC)).comp (snd _ _)) (by fun_prop)
  have hs2 := optionElimWithInput
    (body := fun (p : B2Case3aIn) (u : Literal ℕ) =>
      [reduceOnce (assignLit p.1.1.1 u) (p.1.2.1 - 2),
       reduceOnce (assignLit p.1.1.1 u.negate) (p.1.2.1 - 2)])
    hf2 hs3 (by fun_prop)
  have hf1 : ComputableInPolyTime
      (fun p : B2Case3aIn => p.2.2.2.find? (fun a =>
        decide (litOcc p.1.1.1 a = 2 ∧ litOcc p.1.1.1 a.negate = 2) &&
        p.2.2.2.any (fun b => decide (b ≠ a) &&
          p.1.1.2.all (fun c => !decide (b.negate ∈ c) || decide (a.negate ∈ c)))))
      eIn (encOption eL) :=
    findWithInput ((snd eC eC).comp ((snd eC (encPair eC eC)).comp (snd _ _))) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : B2Case3aIn) (a : Literal ℕ) =>
      [reduceOnce (assignLit p.1.1.1 a) (p.1.2.1 - 2),
       reduceOnce (assignLit p.1.1.1 a.negate) (p.1.2.1 - 2)])
    hf1 hs2 (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match p.2.2.2.find? (fun a =>
      decide (litOcc p.1.1.1 a = 2 ∧ litOcc p.1.1.1 a.negate = 2) &&
      p.2.2.2.any (fun b => decide (b ≠ a) &&
        p.1.1.2.all (fun c => !decide (b.negate ∈ c) || decide (a.negate ∈ c)))) with
    | some a =>
      [reduceOnce (assignLit p.1.1.1 a) (p.1.2.1 - 2),
       reduceOnce (assignLit p.1.1.1 a.negate) (p.1.2.1 - 2)]
    | none =>
      match p.2.1.find? (fun u =>
          decide (p.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)) with
      | some u =>
        [reduceOnce (assignLit p.1.1.1 u) (p.1.2.1 - 2),
         reduceOnce (assignLit p.1.1.1 u.negate) (p.1.2.1 - 2)]
      | none =>
        match p.2.2.1.find? (fun u =>
            decide (p.2.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)) with
        | some u =>
          [reduceOnce (assignLit p.1.1.1 u) (p.1.2.1 - 2),
           reduceOnce (assignLit p.1.1.1 u.negate) (p.1.2.1 - 2)]
        | none =>
          let others := p.2.1.filter (· ≠ p.1.2.2.2)
          let w₂ := others.headD p.1.2.2.2
          let w₃ := (others.filter (· ≠ w₂)).headD p.1.2.2.2
          let lits := [p.1.2.2.2, p.1.2.2.1.negate, w₂.negate, w₃.negate]
          [(assignLits p.1.1.1 lits, p.1.2.1 - satByLits p.1.1.1 lits),
           (assignLit p.1.1.1 p.1.2.2.2.negate, p.1.2.1 - 2)]) = _
  cases p.2.2.2.find? (fun a =>
      decide (litOcc p.1.1.1 a = 2 ∧ litOcc p.1.1.1 a.negate = 2) &&
      p.2.2.2.any (fun b => decide (b ≠ a) &&
        p.1.1.2.all (fun c => !decide (b.negate ∈ c) || decide (a.negate ∈ c)))) with
  | some a => rfl
  | none =>
    dsimp only [Option.elim]
    cases p.2.1.find? (fun u =>
        decide (p.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)) with
    | some u => rfl
    | none =>
      dsimp only [Option.elim]
      cases p.2.2.1.find? (fun u =>
          decide (p.2.2.1.length = 2 ∧ litOcc p.1.1.1 u = 2 ∧ litOcc p.1.1.1 u.negate = 2)) <;> rfl

private abbrev B2Case3bIn : Type :=
  ((CNF ℕ × CNF ℕ) × (ℕ × Literal ℕ)) × (Clause ℕ × Clause ℕ)

private theorem computableInPolyTime_bRule2Case3b :
    ComputableInPolyTime
      (fun p : B2Case3bIn =>
        bRule2Case3b p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encCNF encCNF) (encPair encNat (encPair encNat encBool)))
        (encPair (encClause encNat) (encClause encNat)))
      (encList (encPair encCNF encNat)) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair (encPair (encPair encCNF encCNF) (encPair encNat eL)) (encPair eC eC)
  let eOut := encList (encPair encCNF encNat)
  have hthrees : ComputableInPolyTime
      (fun p : B2Case3bIn =>
        let F := p.1.1.1; let k := p.1.2.1; let z := p.1.2.2
        let threes := p.2.1.filter (fun y => decide (litOcc F y = 3))
        let y₂ := threes.headD z
        let y₃ := (threes.filter (· ≠ y₂)).headD z
        let y₁ := (p.2.1.filter (fun y => decide (y ≠ y₂ ∧ y ≠ y₃))).headD z
        let lits := [y₁, z.negate, y₂.negate, y₃.negate]
        [(assignLits F lits, k - satByLits F lits), (assignLit F y₁.negate, k - 1)])
      eIn eOut := by
    dsimp only; fun_prop
  have hfours : ComputableInPolyTime
      (fun p : B2Case3bIn =>
        let F := p.1.1.1; let k := p.1.2.1; let z := p.1.2.2
        let fours := p.2.1.filter (fun y => decide (litOcc F y = 4))
        let y₁ := fours.headD z
        let y₂ := (fours.filter (· ≠ y₁)).headD z
        [(assignLits F [y₁, z.negate], k - satByLits F [y₁, z.negate]),
         (assignLits F [y₁.negate, y₂, z.negate],
           k - satByLits F [y₁.negate, y₂, z.negate]),
         reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)])
      eIn eOut := by
    dsimp only; fun_prop
  have hcond3 : ComputableInPolyTime
      (fun p : B2Case3bIn =>
        decide (2 ≤ (p.2.1.filter (fun y => decide (litOcc p.1.1.1 y = 3))).length))
      eIn encBool := by fun_prop
  have hsub3 := ComputableInPolyTime.ite_decide hcond3 hthrees hfours
  have hf2 : ComputableInPolyTime
      (fun p : B2Case3bIn => p.2.1.find? (fun y => decide (y ∈ p.2.2))) eIn (encOption eL) :=
    findWithInput ((fst eC eC).comp (snd _ _)) (by fun_prop)
  have hsub2 := optionElimWithInput
    (body := fun (p : B2Case3bIn) (y : Literal ℕ) =>
      [reduceOnce (assignLit p.1.1.1 y) (p.1.2.1 - litOcc p.1.1.1 y),
       reduceOnce (assignLit p.1.1.1 y.negate) (p.1.2.1 - 1)])
    hf2 (const []) (by fun_prop)
  have hcond2 : ComputableInPolyTime
      (fun p : B2Case3bIn => decide (p.2.1.length = 2 ∨ p.2.2.length = 2)) eIn encBool := by
    fun_prop
  have hmid := ComputableInPolyTime.ite_decide hcond2 hsub2 hsub3
  have hf1 : ComputableInPolyTime
      (fun p : B2Case3bIn => p.2.1.find? (fun y => decide (y ∈ p.2.2 ∧ litOcc p.1.1.2 y = 0)))
      eIn (encOption eL) :=
    findWithInput ((fst eC eC).comp (snd _ _)) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : B2Case3bIn) (y : Literal ℕ) => [(assignLit p.1.1.1 y.negate, p.1.2.1 - 1)])
    hf1 hmid (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match p.2.1.find? (fun y => decide (y ∈ p.2.2 ∧ litOcc p.1.1.2 y = 0)) with
    | some y => [(assignLit p.1.1.1 y.negate, p.1.2.1 - 1)]
    | none =>
      if p.2.1.length = 2 ∨ p.2.2.length = 2 then
        match p.2.1.find? (fun y => decide (y ∈ p.2.2)) with
        | some y =>
          [reduceOnce (assignLit p.1.1.1 y) (p.1.2.1 - litOcc p.1.1.1 y),
           reduceOnce (assignLit p.1.1.1 y.negate) (p.1.2.1 - 1)]
        | none => []
      else
        let threes := p.2.1.filter (fun y => decide (litOcc p.1.1.1 y = 3))
        if 2 ≤ threes.length then
          let y₂ := threes.headD p.1.2.2
          let y₃ := (threes.filter (· ≠ y₂)).headD p.1.2.2
          let y₁ := (p.2.1.filter (fun y => decide (y ≠ y₂ ∧ y ≠ y₃))).headD p.1.2.2
          let lits := [y₁, p.1.2.2.negate, y₂.negate, y₃.negate]
          [(assignLits p.1.1.1 lits, p.1.2.1 - satByLits p.1.1.1 lits),
           (assignLit p.1.1.1 y₁.negate, p.1.2.1 - 1)]
        else
          let fours := p.2.1.filter (fun y => decide (litOcc p.1.1.1 y = 4))
          let y₁ := fours.headD p.1.2.2
          let y₂ := (fours.filter (· ≠ y₁)).headD p.1.2.2
          [(assignLits p.1.1.1 [y₁, p.1.2.2.negate],
              p.1.2.1 - satByLits p.1.1.1 [y₁, p.1.2.2.negate]),
           (assignLits p.1.1.1 [y₁.negate, y₂, p.1.2.2.negate],
              p.1.2.1 - satByLits p.1.1.1 [y₁.negate, y₂, p.1.2.2.negate]),
           reduceOnce (assignLits p.1.1.1 [y₁.negate, y₂.negate]) (p.1.2.1 - 2)]) = _
  cases p.2.1.find? (fun y => decide (y ∈ p.2.2 ∧ litOcc p.1.1.2 y = 0)) with
  | some y => rfl
  | none =>
    dsimp only [Option.elim]
    split_ifs with hlen
    · cases p.2.1.find? (fun y => decide (y ∈ p.2.2)) <;> rfl
    · rfl
    · rfl

private def bRule2Core (F : CNF ℕ) (k : ℕ) (z : Literal ℕ)
    (c₁ c₂ c₃ : Clause ℕ) (rest : CNF ℕ) : List (CNF ℕ × ℕ) :=
  let c₁' := c₁.filter (· ≠ z)
  let c₂' := c₂.filter (· ≠ z)
  let c₃' := c₃.filter (· ≠ z.negate)
  let L := (c₁' ++ c₂' ++ c₃').eraseDups
  let S := rest.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
  let pool := (c₁' ++ c₂').eraseDups
  if 4 ≤ S.length then
    [(assignLits F (z :: L.map Std.Sat.Literal.negate), k - (2 + S.length)),
     (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest), k - 1)]
  else
    match pool.find? (fun y => decide (litOcc F y.negate = 1 ∧ [y.negate] ∉ F)) with
    | some y =>
      match extractClause (fun c => decide (y.negate ∈ c)) F with
      | some (cNeg, _) =>
        let lits := y.negate :: (cNeg.filter (· ≠ y.negate)).map Std.Sat.Literal.negate
        [reduceOnce (assignLit F y) (k - litOcc F y),
         (assignLits F lits, k - satByLits F lits)]
      | none => []
    | none =>
      match pool.find? (fun y => decide (litOcc F y = 2 ∧ litOcc F y.negate = 2)) with
      | some y₁ => bRule2Case3a F rest k z y₁ c₁' c₂' pool
      | none => bRule2Case3b F rest k z c₁' c₂'

private abbrev B2CoreIn : Type :=
  ((CNF ℕ × ℕ) × Literal ℕ) × ((Clause ℕ × Clause ℕ) × (Clause ℕ × CNF ℕ))

private theorem computableInPolyTime_bRule2Core :
    ComputableInPolyTime
      (fun p : B2CoreIn =>
        bRule2Core p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encCNF encNat) (encPair encNat encBool))
        (encPair (encPair (encClause encNat) (encClause encNat))
          (encPair (encClause encNat) encCNF)))
      (encList (encPair encCNF encNat)) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair (encPair (encPair encCNF encNat) eL)
    (encPair (encPair eC eC) (encPair eC encCNF))
  let eOut := encList (encPair encCNF encNat)
  have hc1' : ComputableInPolyTime (fun p : B2CoreIn => p.2.1.1.filter (· ≠ p.1.2)) eIn eC := by
    fun_prop
  have hc2' : ComputableInPolyTime (fun p : B2CoreIn => p.2.1.2.filter (· ≠ p.1.2)) eIn eC := by
    fun_prop
  have hc3' : ComputableInPolyTime
      (fun p : B2CoreIn => p.2.2.1.filter (· ≠ p.1.2.negate)) eIn eC := by fun_prop
  have hpool : ComputableInPolyTime
      (fun p : B2CoreIn => (p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups)
      eIn eC := by fun_prop
  have hS : ComputableInPolyTime
      (fun p : B2CoreIn =>
        p.2.2.2.filter (fun c =>
          ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2) ++
            p.2.2.1.filter (· ≠ p.1.2.negate)).eraseDups).any (fun y => decide (y.negate ∈ c))))
      eIn encCNF := by fun_prop
  have h3b : ComputableInPolyTime
      (fun p : B2CoreIn =>
        bRule2Case3b p.1.1.1 p.2.2.2 p.1.1.2 p.1.2
          (p.2.1.1.filter (· ≠ p.1.2)) (p.2.1.2.filter (· ≠ p.1.2)))
      eIn eOut := by
    simpa only [Function.comp_def] using computableInPolyTime_bRule2Case3b.comp
      (((((fst encCNF encNat).comp ((fst _ _).comp (fst _ _))).prod
          ((snd eC encCNF).comp ((snd _ _).comp (snd _ _)))).prod
        (((snd encCNF encNat).comp ((fst _ _).comp (fst _ _))).prod
          ((snd _ _).comp (fst _ _)))).prod
        (hc1'.prod hc2'))
  have hf3a : ComputableInPolyTime
      (fun p : B2CoreIn =>
        ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups).find?
          (fun y => decide (litOcc p.1.1.1 y = 2 ∧ litOcc p.1.1.1 y.negate = 2)))
      eIn (encOption eL) :=
    findWithInput hpool (by fun_prop)
  have h3aBody : ComputableInPolyTime
      (fun q : B2CoreIn × Literal ℕ =>
        bRule2Case3a q.1.1.1.1 q.1.2.2.2 q.1.1.1.2 q.1.1.2 q.2
          (q.1.2.1.1.filter (· ≠ q.1.1.2)) (q.1.2.1.2.filter (· ≠ q.1.1.2))
          ((q.1.2.1.1.filter (· ≠ q.1.1.2) ++ q.1.2.1.2.filter (· ≠ q.1.1.2)).eraseDups))
      (encPair eIn eL) eOut := by
    simpa only [Function.comp_def] using computableInPolyTime_bRule2Case3a.comp
      (((((fst encCNF encNat).comp ((fst _ _).comp ((fst _ _).comp (fst eIn eL)))).prod
          ((snd eC encCNF).comp ((snd _ _).comp ((snd _ _).comp (fst eIn eL))))).prod
        (((snd encCNF encNat).comp ((fst _ _).comp ((fst _ _).comp (fst eIn eL)))).prod
          (((snd _ _).comp ((fst _ _).comp (fst eIn eL))).prod (snd eIn eL)))).prod
        ((hc1'.comp (fst eIn eL)).prod
          ((hc2'.comp (fst eIn eL)).prod (hpool.comp (fst eIn eL)))))
  have h3 := optionElimWithInput
    (body := fun (p : B2CoreIn) (y₁ : Literal ℕ) =>
      bRule2Case3a p.1.1.1 p.2.2.2 p.1.1.2 p.1.2 y₁
        (p.2.1.1.filter (· ≠ p.1.2)) (p.2.1.2.filter (· ≠ p.1.2))
        ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups))
    hf3a h3b h3aBody
  have hf2 : ComputableInPolyTime
      (fun p : B2CoreIn =>
        ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups).find?
          (fun y => decide (litOcc p.1.1.1 y.negate = 1 ∧ [y.negate] ∉ p.1.1.1)))
      eIn (encOption eL) :=
    findWithInput hpool (by fun_prop)
  have heNeg : ComputableInPolyTime
      (fun q : B2CoreIn × Literal ℕ => extractClause (fun c => decide (q.2.negate ∈ c)) q.1.1.1.1)
      (encPair eIn eL) (encOption (encPair eC encCNF)) :=
    computableInPolyTime_extractClauseWithInput
      ((fst encCNF encNat).comp ((fst _ _).comp ((fst _ _).comp (fst eIn eL)))) (by fun_prop)
  have h2Body := optionElimWithInput
    (body := fun (q : B2CoreIn × Literal ℕ) (r : Clause ℕ × CNF ℕ) =>
      let lits := q.2.negate :: (r.1.filter (· ≠ q.2.negate)).map Std.Sat.Literal.negate
      [reduceOnce (assignLit q.1.1.1.1 q.2) (q.1.1.1.2 - litOcc q.1.1.1.1 q.2),
       (assignLits q.1.1.1.1 lits, q.1.1.1.2 - satByLits q.1.1.1.1 lits)])
    heNeg (const []) (by dsimp only; fun_prop)
  have h23 := optionElimWithInput
    (body := fun (p : B2CoreIn) (y : Literal ℕ) =>
      (extractClause (fun c => decide (y.negate ∈ c)) p.1.1.1).elim [] fun r =>
        let lits := y.negate :: (r.1.filter (· ≠ y.negate)).map Std.Sat.Literal.negate
        [reduceOnce (assignLit p.1.1.1 y) (p.1.1.2 - litOcc p.1.1.1 y),
         (assignLits p.1.1.1 lits, p.1.1.2 - satByLits p.1.1.1 lits)])
    hf2 h3 h2Body
  have hSlenB : ComputableInPolyTime
      (fun p : B2CoreIn =>
        (p.2.2.2.filter (fun c =>
          ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2) ++
            p.2.2.1.filter (· ≠ p.1.2.negate)).eraseDups).any
            (fun y => decide (y.negate ∈ c)))).length)
      eIn encNat :=
    unary_to_binary.comp ((length_list eC).comp hS)
  have h1Branch : ComputableInPolyTime
      (fun p : B2CoreIn =>
        let L := (p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2) ++
          p.2.2.1.filter (· ≠ p.1.2.negate)).eraseDups
        let S := p.2.2.2.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
        [(assignLits p.1.1.1 (p.1.2 :: L.map Std.Sat.Literal.negate),
            p.1.1.2 - (2 + S.length)),
         (cleanCNF (resolvent (p.2.1.1.filter (· ≠ p.1.2)) (p.2.2.1.filter (· ≠ p.1.2.negate)) ::
            resolvent (p.2.1.2.filter (· ≠ p.1.2)) (p.2.2.1.filter (· ≠ p.1.2.negate)) ::
            p.2.2.2), p.1.1.2 - 1)])
      eIn eOut := by
    have hF : ComputableInPolyTime (fun p : B2CoreIn => p.1.1.1) eIn encCNF :=
      (fst encCNF encNat).comp ((fst _ _).comp (fst _ _))
    have hk : ComputableInPolyTime (fun p : B2CoreIn => p.1.1.2) eIn encNat :=
      (snd encCNF encNat).comp ((fst _ _).comp (fst _ _))
    have hfstB : ComputableInPolyTime
        (fun p : B2CoreIn =>
          (assignLits p.1.1.1 (p.1.2 ::
            ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2) ++
              p.2.2.1.filter (· ≠ p.1.2.negate)).eraseDups).map Std.Sat.Literal.negate),
           p.1.1.2 - (2 + (p.2.2.2.filter (fun c =>
            ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2) ++
              p.2.2.1.filter (· ≠ p.1.2.negate)).eraseDups).any
              (fun y => decide (y.negate ∈ c)))).length)))
        eIn (encPair encCNF encNat) :=
      (computableInPolyTime_assignLits' hF
        (by fun_prop)).prod (binary_sub' hk (binary_add' (const 2) hSlenB))
    have hsndB : ComputableInPolyTime
        (fun p : B2CoreIn =>
          (cleanCNF (resolvent (p.2.1.1.filter (· ≠ p.1.2)) (p.2.2.1.filter (· ≠ p.1.2.negate)) ::
            resolvent (p.2.1.2.filter (· ≠ p.1.2)) (p.2.2.1.filter (· ≠ p.1.2.negate)) ::
            p.2.2.2), p.1.1.2 - 1))
        eIn (encPair encCNF encNat) := by fun_prop
    dsimp only
    simpa only [Function.comp_def] using (cons (encPair encCNF encNat)).comp
      (hfstB.prod ((cons (encPair encCNF encNat)).comp (hsndB.prod (const []))))
  have h := ComputableInPolyTime.ite_decide (binary_le' (const 4) hSlenB) h1Branch h23
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold bRule2Core
  dsimp only
  split_ifs with hlen
  · rfl
  · cases ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups).find?
        (fun y => decide (litOcc p.1.1.1 y.negate = 1 ∧ [y.negate] ∉ p.1.1.1)) with
    | some y =>
      dsimp only [Option.elim]
      cases extractClause (fun c => decide (y.negate ∈ c)) p.1.1.1 <;> rfl
    | none =>
      dsimp only [Option.elim]
      cases ((p.2.1.1.filter (· ≠ p.1.2) ++ p.2.1.2.filter (· ≠ p.1.2)).eraseDups).find?
          (fun y => decide (litOcc p.1.1.1 y = 2 ∧ litOcc p.1.1.1 y.negate = 2)) <;> rfl

/-- `bRule2OnLit` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule2OnLit :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => bRule2OnLit p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encList (encPair encCNF encNat)) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair (encPair encCNF encNat) eL
  let eT2 := encPair eC (encPair eC encCNF)
  let eCR := encPair eC encCNF
  have he12 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ => extractTwoWithLit p.1.1 p.2) eIn (encOption eT2) :=
    computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst _ _)).prod (snd _ _))
  have he3 : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        extractClause (fun c => decide (q.1.2.negate ∈ c)) q.2.2.2)
      (encPair eIn eT2) (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput
      ((snd eC encCNF).comp ((snd eC eCR).comp (snd eIn eT2))) (by fun_prop)
  have hbody3 : ComputableInPolyTime
      (fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ))) ×
          (Clause ℕ × CNF ℕ) =>
        bRule2Core q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2.1 q.2.1 q.2.2)
      (encPair (encPair eIn eT2) eCR) (encList (encPair encCNF encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_bRule2Core.comp
      (((fst eIn eT2).comp (fst _ _)).prod
        ((((fst eC eCR).comp ((snd eIn eT2).comp (fst _ _))).prod
          ((fst eC encCNF).comp ((snd eC eCR).comp ((snd eIn eT2).comp (fst _ _))))).prod
          (snd _ _)))
  have hinner := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)))
        (r3 : Clause ℕ × CNF ℕ) =>
      bRule2Core q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2.1 r3.1 r3.2)
    he3 (const []) hbody3
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r12 : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      (extractClause (fun c => decide (p.2.negate ∈ c)) r12.2.2).elim [] fun r3 =>
        bRule2Core p.1.1 p.1.2 p.2 r12.1 r12.2.1 r3.1 r3.2)
    he12 (const []) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
    | none => []
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (p.2 ∈ c)) rest1 with
      | none => []
      | some (c₂, rest2) =>
        match extractClause (fun c => decide (p.2.negate ∈ c)) rest2 with
        | none => []
        | some (c₃, rest) => bRule2Core p.1.1 p.1.2 p.2 c₁ c₂ c₃ rest) = _
  unfold extractTwoWithLit
  cases extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (p.2 ∈ c)) r1.2 with
    | none => rfl
    | some r2 =>
      dsimp only [Option.elim]
      cases extractClause (fun c => decide (p.2.negate ∈ c)) r2.2 <;> rfl

/-- `bRule2Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule2Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule2Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => some (bRule2OnLit p.1 p.2 z))
    hf (const none) (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1)) with
    | some z => some (bRule2OnLit p.1 p.2 z)
    | none => none) = _
  cases findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1)) <;> rfl

/-! ### B-Rules 3–6 -/

/-- `bRule3Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule3Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule3Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eCR := encPair (encClause encNat) encCNF
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1 ∧ [z.negate] ∉ p.1)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have he : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ => extractClause (fun c => decide (q.2.negate ∈ c)) q.1.1)
      (encPair eIn eL) (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((fst encCNF encNat).comp (fst eIn eL))
      (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × CNF ℕ) =>
      let lits := q.2.negate :: (r.1.filter (· ≠ q.2.negate)).map Std.Sat.Literal.negate
      some [(assignLit q.1.1 q.2, q.1.2 - litOcc q.1.1 q.2),
            (assignLits q.1.1 lits, q.1.2 - satByLits q.1.1 lits)])
    he (const none) (by dsimp only; fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (extractClause (fun c => decide (z.negate ∈ c)) p.1).elim none fun r =>
        let lits := z.negate :: (r.1.filter (· ≠ z.negate)).map Std.Sat.Literal.negate
        some [(assignLit p.1 z, p.2 - litOcc p.1 z),
              (assignLits p.1 lits, p.2 - satByLits p.1 lits)])
    hf (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1 ∧ [z.negate] ∉ p.1)) with
    | none => none
    | some z =>
      match extractClause (fun c => decide (z.negate ∈ c)) p.1 with
      | none => none
      | some (cNeg, _) =>
        let lits := z.negate :: (cNeg.filter (· ≠ z.negate)).map Std.Sat.Literal.negate
        some [(assignLit p.1 z, p.2 - litOcc p.1 z),
              (assignLits p.1 lits, p.2 - satByLits p.1 lits)]) = _
  cases findLit p.1 (fun z =>
      decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1 ∧ [z.negate] ∉ p.1)) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (z.negate ∈ c)) p.1 <;> rfl

/-- `bRule4Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule4Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule4Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
        p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hfc : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        q.1.1.find? (fun c => decide (c.length = 2 ∧ q.2 ∈ c)))
      (encPair eIn eL) (encOption eC) :=
    findWithInput (encA := eC) ((fst encCNF encNat).comp (fst eIn eL)) (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (c : Clause ℕ) =>
      let y := (c.filter (· ≠ q.2)).headD q.2
      some [(assignLit q.1.1 q.2, q.1.2 - litOcc q.1.1 q.2),
            (assignLits q.1.1 [q.2.negate, y], q.1.2 - satByLits q.1.1 [q.2.negate, y])])
    hfc (const none) (by dsimp only; fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (p.1.find? (fun c => decide (c.length = 2 ∧ z ∈ c))).elim none fun c =>
        let y := (c.filter (· ≠ z)).headD z
        some [(assignLit p.1 z, p.2 - litOcc p.1 z),
              (assignLits p.1 [z.negate, y], p.2 - satByLits p.1 [z.negate, y])])
    hf (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z => decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
      p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
    | none => none
    | some z =>
      match p.1.find? (fun c : Clause ℕ => decide (c.length = 2 ∧ z ∈ c)) with
      | none => none
      | some c =>
        let y := (c.filter (· ≠ z)).headD z
        some [(assignLit p.1 z, p.2 - litOcc p.1 z),
              (assignLits p.1 [z.negate, y], p.2 - satByLits p.1 [z.negate, y])]) = _
  cases findLit p.1 (fun z =>
      decide (3 ≤ litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
      p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    cases p.1.find? (fun c => decide (c.length = 2 ∧ z ∈ c)) <;> rfl

/-- `bRule5Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule5Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule5Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eT2 := encPair eC (encPair eC encCNF)
  have htest2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          r.1.any (fun y₁ => decide (y₁ ≠ q.2 ∧ varDeg q.1.1 y₁.1 = 4) &&
            r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1))))
      (encPair eIn eL) encBool :=
    optionElimWithInput
      (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        r.1.any (fun y₁ => decide (y₁ ≠ q.2 ∧ varDeg q.1.1 y₁.1 = 4) &&
          r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1))))
      (computableInPolyTime_extractTwoWithLit.comp
        (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
      (const false) (by fun_prop)
  have hpred : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        decide (litOcc q.1.1 q.2 = 2 ∧ litOcc q.1.1 q.2.negate = 2) &&
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          r.1.any (fun y₁ => decide (y₁ ≠ q.2 ∧ varDeg q.1.1 y₁.1 = 4) &&
            r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1))))
      (encPair eIn eL) encBool :=
    bool_and' (by fun_prop) htest2
  have hf := computableInPolyTime_findLitWithInput
    (p := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg p.1 y₁.1 = 4) &&
          r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1))))
    (fst encCNF encNat) hpred
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      some [reduceOnce (assignLit p.1 z) (p.2 - 2), (assignLit p.1 z.negate, p.2 - 2)])
    hf (const none) (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg p.1 y₁.1 = 4) &&
            c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
        | none => false
      | none => false) with
    | none => none
    | some z => some [reduceOnce (assignLit p.1 z) (p.2 - 2), (assignLit p.1 z.negate, p.2 - 2)]) =
      _
  have hfind :
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) p.1 with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg p.1 y₁.1 = 4) &&
              c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
          | none => false
        | none => false) =
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        (extractTwoWithLit p.1 z).elim false fun r =>
          r.1.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg p.1 y₁.1 = 4) &&
            r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1)))) :=
    congrArg (findLit p.1) (funext fun z =>
      congrArg (decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) && ·)
        (extractTwoWithLit_elim_eq p.1 z false _))
  erw [hfind]
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg p.1 y₁.1 = 4) &&
          r.2.1.any (fun y₂ => decide (y₂.1 = y₁.1)))) <;> rfl

/-- `bRule6Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule6Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule6Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eT2 := encPair eC (encPair eC encCNF)
  have htest2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          r.1.any (fun y => decide (y ≠ q.2 ∧ y ∈ r.2.1)))
      (encPair eIn eL) encBool :=
    optionElimWithInput
      (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        r.1.any (fun y => decide (y ≠ q.2 ∧ y ∈ r.2.1)))
      (computableInPolyTime_extractTwoWithLit.comp
        (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
      (const false) (by fun_prop)
  have hpred : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        decide (litOcc q.1.1 q.2 = 2 ∧ litOcc q.1.1 q.2.negate = 2) &&
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          r.1.any (fun y => decide (y ≠ q.2 ∧ y ∈ r.2.1)))
      (encPair eIn eL) encBool :=
    bool_and' (by fun_prop) htest2
  have hf := computableInPolyTime_findLitWithInput
    (p := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y => decide (y ≠ z ∧ y ∈ r.2.1)))
    (fst encCNF encNat) hpred
  have hfy : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        q.2.1.find? (fun y => decide (y ≠ q.1.2 ∧ y ∈ q.2.2.1)))
      (encPair (encPair eIn eL) eT2) (encOption eL) :=
    findWithInput ((fst eC (encPair eC encCNF)).comp (snd _ _)) (by fun_prop)
  have hbodyY := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)))
        (y : Literal ℕ) =>
      some [reduceOnce (assignLit q.1.1.1 y) (q.1.1.2 - 4),
            (assignLit q.1.1.1 y.negate, q.1.1.2 - 1)])
    hfy (const none) (by fun_prop)
  have hbodyZ := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      (r.1.find? (fun y => decide (y ≠ q.2 ∧ y ∈ r.2.1))).elim none fun y =>
        some [reduceOnce (assignLit q.1.1 y) (q.1.2 - 4), (assignLit q.1.1 y.negate, q.1.2 - 1)])
    (computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
    (const none) hbodyY
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (extractTwoWithLit p.1 z).elim none fun r =>
        (r.1.find? (fun y => decide (y ≠ z ∧ y ∈ r.2.1))).elim none fun y =>
          some [reduceOnce (assignLit p.1 y) (p.2 - 4), (assignLit p.1 y.negate, p.2 - 1)])
    hf (const none) hbodyZ
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
        | none => false
      | none => false) with
    | none => none
    | some z =>
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          match c₁.find? (fun y => decide (y ≠ z ∧ y ∈ c₂)) with
          | some y => some [reduceOnce (assignLit p.1 y) (p.2 - 4), (assignLit p.1 y.negate, p.2 -
            1)]
          | none => none
        | none => none
      | none => none) = _
  have hfind :
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) p.1 with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
          | none => false
        | none => false) =
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        (extractTwoWithLit p.1 z).elim false fun r =>
          r.1.any (fun y => decide (y ≠ z ∧ y ∈ r.2.1))) :=
    congrArg (findLit p.1) (funext fun z =>
      congrArg (decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) && ·)
        (extractTwoWithLit_elim_eq p.1 z false _))
  erw [hfind]
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y => decide (y ≠ z ∧ y ∈ r.2.1))) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    refine (extractTwoWithLit_elim_eq p.1 z none _).trans ?_
    cases extractTwoWithLit p.1 z with
    | none => rfl
    | some r =>
      dsimp only [Option.elim]
      cases r.1.find? (fun y => decide (y ≠ z ∧ y ∈ r.2.1)) <;> rfl


/-! ### Certified polynomial-time B-Rules 2–6 -/

/-- Certified **Lemma `br2` (B-Rule 2)**: `bRule2Step` runs in polynomial time and witnesses
`lemma_br2`. -/
theorem lemma_br2_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule2Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) ∧
    (∀ {F : CNF ℕ} (_hF : IsR1to6Irreducible F) (_hb1 : NoBRule1 F)
        {x : ℕ} (_hx : IsDegVar F x 3) (k : ℕ),
      ∃ bs vec, bRule2Step F k = some bs ∧ ChildrenBounded F bs ∧
        (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
        ValidBranching F k bs vec ∧ NotInferior vec [6, 1] ∧ NotInferior vec [3, 2]) :=
  ⟨computableInPolyTime_bRule2Step, fun {_F} hF hb1 {_x} hx k => lemma_br2 hF hb1 hx k⟩

/-- Certified **Lemma `br3` (B-Rule 3)**: `bRule3Step` runs in polynomial time and witnesses
`lemma_br3`. -/
theorem lemma_br3_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule3Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) ∧
    (∀ {F : CNF ℕ} (_hF : IsR1to6Irreducible F) {z : Literal ℕ}
        (_h3 : 3 ≤ litOcc F z) (_h1 : litOcc F z.negate = 1) (_hnu : [z.negate] ∉ F) (k : ℕ),
      ∃ bs, bRule3Step F k = some bs ∧ ChildrenBounded F bs ∧
        ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2]) :=
  ⟨computableInPolyTime_bRule3Step, fun {_F} hF {_z} h3 h1 hnu k => lemma_br3 hF h3 h1 hnu k⟩

/-- Certified **Lemma `br4` (B-Rule 4)**: `bRule4Step` runs in polynomial time and witnesses
`lemma_br4`. -/
theorem lemma_br4_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule4Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) ∧
    (∀ {F : CNF ℕ} (_hF : IsR1to6Irreducible F) {z : Literal ℕ}
        (_h3 : 3 ≤ litOcc F z) (_h1 : litOcc F z.negate = 1) {c : Clause ℕ} (_hc : c ∈ F)
        (_hzc : z ∈ c) (_hlen : c.length = 2) (k : ℕ),
      ∃ bs, bRule4Step F k = some bs ∧ ChildrenBounded F bs ∧
        ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2]) :=
  ⟨computableInPolyTime_bRule4Step, fun {_F} hF {_z} h3 h1 {_c} hc hzc hlen k =>
    lemma_br4 hF h3 h1 hc hzc hlen k⟩

/-- Certified **Lemma `br5` (B-Rule 5)**: `bRule5Step` runs in polynomial time and witnesses
`lemma_br5`. -/
theorem lemma_br5_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule5Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) ∧
    (∀ {F : CNF ℕ} (_hF : IsR1to6Irreducible F) {z y₁ y₂ : Literal ℕ}
        {c₁ c₂ : Clause ℕ} {rest : CNF ℕ} (_hz : IsIJLiteral F z 2 2)
        (_hperm : F.Perm (c₁ :: c₂ :: rest)) (_hzc1 : z ∈ c₁) (_hzc2 : z ∈ c₂)
        (_hy1 : y₁ ∈ c₁) (_hy2 : y₂ ∈ c₂) (_hy1_ne : y₁ ≠ z) (_hvar : y₁.1 = y₂.1)
        (_hdeg4 : varDeg F y₁.1 = 4) (k : ℕ),
      ∃ bs, bRule5Step F k = some bs ∧ ChildrenBounded F bs ∧
        ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2]) :=
  ⟨computableInPolyTime_bRule5Step,
    fun {_F} hF {_z _y₁ _y₂ _c₁ _c₂ _rest} hz hp hz1 hz2 hy1 hy2 hne hv hd k =>
      lemma_br5 hF hz hp hz1 hz2 hy1 hy2 hne hv hd k⟩

/-- Certified **Lemma `br6` (B-Rule 6)**: `bRule6Step` runs in polynomial time and witnesses
`lemma_br6`. -/
theorem lemma_br6_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule6Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) ∧
    (∀ {F : CNF ℕ} (_hF : IsIrreducible F) (_hb1 : NoBRule1 F) (_hb2 : NoBRule2 F)
        (_hb5 : NoBRule5 F) {z y : Literal ℕ} {c₁ c₂ : Clause ℕ} {rest : CNF ℕ}
        (_hz : IsIJLiteral F z 2 2) (_hperm : F.Perm (c₁ :: c₂ :: rest)) (_hzc1 : z ∈ c₁)
        (_hzc2 : z ∈ c₂) (_hy1 : y ∈ c₁) (_hy_ne : y ≠ z) (_hy2 : y ∈ c₂) (k : ℕ),
      ∃ bs, bRule6Step F k = some bs ∧ ChildrenBounded F bs ∧
        ValidBranching F k bs [5, 1] ∧ NotInferior [5, 1] [3, 2]) :=
  ⟨computableInPolyTime_bRule6Step,
    fun {_F} hF hb1 hb2 hb5 {_z _y _c₁ _c₂ _rest} hz hp hz1 hz2 hy1 hne hy2 k =>
      lemma_br6 hF hb1 hb2 hb5 hz hp hz1 hz2 hy1 hne hy2 k⟩

end Papers.arxiv_1503_02920
