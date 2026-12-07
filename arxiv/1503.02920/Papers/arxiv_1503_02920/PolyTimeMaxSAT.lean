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

public import Papers.arxiv_1503_02920.PolyTimeSetCover
public import Papers.arxiv_1503_02920.PolyTimeMaxSATBranch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Unified Explicit-Stack MaxSAT + Set Cover Scheme (`maxSatScheme`)

This module defines the unified explicit-stack depth-first branching scheme `maxSatScheme` for
Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`). Nodes belong to `(CNF ℕ × ℕ) ⊕ SetSystem`:

* `Sum.inl (F, k)` runs `reduceAll F k` (kernelization + R-Rules 1–7), stops at trivial bases
  (`k' = 0`, `2 * k' ≤ m'`, `m' < k'`), branches via `branchStep` (B-Rules 1–14, stopping early as
  a Yes-leaf whenever any child reaches target `0`), or transitions at simplified instances to the
  Section 5.1 Yannakakis bound (`lemma_yana`) or the bounded-4 Set Cover subproblem `Sum.inr
  (toSetSystem (flipToSimplified F'))`.
* `Sum.inr S` delegates directly to `scScheme` (`PolyTimeSetCover`).

## Main definitions

* `Papers.arxiv_1503_02920.maxSatTrivialStop`, `maxSatInlIsLeaf`, `maxSatInlLeaf`,
  `maxSatInlNext`, `maxSatInlAbsorb`: components of the MaxSAT side of the unified scheme.
* `Papers.arxiv_1503_02920.maxSatScheme`: unified explicit-stack branching scheme.

## Main results

* `Papers.arxiv_1503_02920.maxSatScheme_leaf_polyTime`,
  `Papers.arxiv_1503_02920.maxSatScheme_polyTime`: polynomial-time Turing-machine certificates
  for every field of `maxSatScheme`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.StackRecursion
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Helper lemma for binary-indexed list lookup via `zipIdx` -/

private theorem find?_zipIdx_map_fst {α : Type*} (l : List α) (k n : ℕ) :
    ((l.zipIdx k).find? (fun e => decide (e.2 = n))).map Prod.fst =
      if k ≤ n then l[n - k]? else none := by
  induction l generalizing k with
  | nil => simp
  | cons a r ih =>
    rw [List.zipIdx_cons, List.find?_cons]
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hne : decide (k = n) = false := decide_eq_false hkn
      simp only [hne, ih]
      split_ifs with h1 h2
      · have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]; rfl
      · omega
      · omega
      · rfl

private theorem find?_zipIdx_elim {α β : Type*} (l : List α) (n : ℕ) (f : α → β) :
    ((l.zipIdx).find? (fun e => decide (e.2 = n))).elim none (fun e => some (f e.1)) =
      (l[n]?).map f := by
  have h := find?_zipIdx_map_fst l 0 n
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rw [← h]
  cases (l.zipIdx).find? (fun e => decide (e.2 = n)) <;> rfl

/-! ### Components of the unified MaxSAT + Set Cover scheme -/

/-- Trivial MaxSAT termination test: `k' = 0`, `2 * k' ≤ m'`, or `m' < k'`. -/
@[expose] def maxSatTrivialStop (F' : CNF ℕ) (k' : ℕ) : Bool :=
  decide (k' = 0 ∨ 2 * k' ≤ F'.length ∨ F'.length < k')

/-- Leaf predicate on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlIsLeaf (p : CNF ℕ × ℕ) : Bool :=
  let r := reduceAll p.1 p.2
  if maxSatTrivialStop r.1 r.2 then true
  else match branchStep r.1 r.2 with
    | some bs => bs.any (fun b => decide (b.2 = 0))
    | none =>
      let Fs := flipToSimplified r.1
      decide (3658 * r.2 ≤ 1000 * (2 * Fs.length + Fs.numVars))

/-- Leaf value on MaxSAT nodes `Sum.inl (F, k)` (`some 1` = Yes, `some 0` = No). -/
@[expose] def maxSatInlLeaf (p : CNF ℕ × ℕ) : Option ℕ :=
  let r := reduceAll p.1 p.2
  if r.2 = 0 ∨ 2 * r.2 ≤ r.1.length then some 1
  else if r.1.length < r.2 then some 0
  else some 1

/-- Child generator on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlNext (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    Option ((CNF ℕ × ℕ) ⊕ SetSystem) :=
  let r := reduceAll p.1 p.2
  match branchStep r.1 r.2 with
  | some bs => (bs[a.1]?).map Sum.inl
  | none =>
    if a.1 == 0 then some (Sum.inr (toSetSystem (flipToSimplified r.1)))
    else none

/-- Child-result absorption on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlAbsorb (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    ℕ × Option ℕ :=
  let r := reduceAll p.1 p.2
  match branchStep r.1 r.2 with
  | some _ =>
    (a.1 + 1, if a.2 == some 1 || y == some 1 then some 1 else some 0)
  | none =>
    (1, match y with
      | none => some 0
      | some t => if decide (t ≤ r.1.length - r.2) then some 1 else some 0)

/-- Unified explicit-stack depth-first scheme combining Section 2–4 MaxSAT reduction/branching
with Section 5.1 simplified-instance Set Cover delegation (`scScheme`). -/
@[expose] def maxSatScheme :
    Scheme ((CNF ℕ × ℕ) ⊕ SetSystem) (ℕ × Option ℕ) (Option ℕ) where
  isLeaf := Sum.elim maxSatInlIsLeaf scScheme.isLeaf
  leaf := Sum.elim maxSatInlLeaf scScheme.leaf
  start := Sum.elim (fun _ => (0, some 0)) scScheme.start
  next x a := x.elim (fun p => maxSatInlNext p a) (fun S => (scScheme.next S a).map Sum.inr)
  absorb x a y := x.elim (fun p => maxSatInlAbsorb p a y) (fun S => scScheme.absorb S a y)
  finish x a := x.elim (fun _ => a.2) (fun S => scScheme.finish S a)

/-! ### Polynomial-time certificates for `maxSatScheme` -/

private theorem computableInPolyTime_maxSatTrivialStop :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => maxSatTrivialStop p.1 p.2)
      (encPair encCNF encNat) encBool := by
  let eIn := encPair encCNF encNat
  have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length) eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp (fst encCNF encNat))
  have h1 := decide_eq' (snd encCNF encNat) (const 0)
  have h2 := binary_le' (binary_mul' (const 2) (snd encCNF encNat)) hlenB
  have h3 := binary_lt' hlenB (snd encCNF encNat)
  have h := bool_or.comp (h1.prod (bool_or.comp (h2.prod h3)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatTrivialStop
  simp [Bool.decide_or]

private theorem computableInPolyTime_maxSatInlIsLeaf :
    ComputableInPolyTime maxSatInlIsLeaf (encPair encCNF encNat) encBool := by
  let eIn := encPair encCNF encNat
  let eBs := encList (encPair encCNF encNat)
  have hred := computableInPolyTime_reduceAll
  have htriv : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => maxSatTrivialStop (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2)
      eIn encBool :=
    computableInPolyTime_maxSatTrivialStop.comp hred
  have hbr : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => branchStep (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hyana : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        let Fs := flipToSimplified (reduceAll p.1 p.2).1
        decide (3658 * (reduceAll p.1 p.2).2 ≤ 1000 * (2 * Fs.length + Fs.numVars)))
      eIn encBool := by
    have hFs : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => flipToSimplified (reduceAll p.1 p.2).1) eIn encCNF :=
      computableInPolyTime_flipToSimplified.comp ((fst encCNF encNat).comp hred)
    have hlenB : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (flipToSimplified (reduceAll p.1 p.2).1).length) eIn encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hFs)
    have hnvB : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (flipToSimplified (reduceAll p.1 p.2).1).numVars) eIn encNat :=
      unary_to_binary.comp ((CNF.computableInPolyTime_numVars encNat).comp hFs)
    have hk' : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).2) eIn encNat :=
      (snd encCNF encNat).comp hred
    dsimp only
    exact binary_le' (binary_mul' (const 3658) hk')
      (binary_mul' (const 1000) (binary_add' (binary_mul' (const 2) hlenB) hnvB))
  have hany : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × List (CNF ℕ × ℕ) => q.2.any (fun b => decide (b.2 = 0)))
      (encPair eIn eBs) encBool := by
    fun_prop
  have hbrCase := optionElimWithInput
    (body := fun (_ : CNF ℕ × ℕ) (bs : List (CNF ℕ × ℕ)) => bs.any (fun b => decide (b.2 = 0)))
    hbr hyana hany
  have h := ComputableInPolyTime.ite (encC := encBool) htriv (const true) hbrCase
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatInlIsLeaf
  dsimp only
  split_ifs with hstop
  · rfl
  · cases branchStep (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2 <;> rfl

private theorem computableInPolyTime_maxSatInlLeaf :
    ComputableInPolyTime maxSatInlLeaf (encPair encCNF encNat) (encOption encNat) := by
  let eIn := encPair encCNF encNat
  have hred := computableInPolyTime_reduceAll
  have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).1.length)
      eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp ((fst encCNF encNat).comp hred))
  have hk' : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).2) eIn encNat :=
    (snd encCNF encNat).comp hred
  have hcond1 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        decide ((reduceAll p.1 p.2).2 = 0 ∨
          2 * (reduceAll p.1 p.2).2 ≤ (reduceAll p.1 p.2).1.length))
      eIn encBool := by
    have h := bool_or.comp
      ((decide_eq' hk' (const 0)).prod (binary_le' (binary_mul' (const 2) hk') hlenB))
    refine h.of_enc_eq fun p => congrArg _ ?_
    simp [Bool.decide_or]
  have hcond2 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => decide ((reduceAll p.1 p.2).1.length < (reduceAll p.1 p.2).2))
      eIn encBool :=
    binary_lt' hlenB hk'
  have h : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        if (reduceAll p.1 p.2).2 = 0 ∨ 2 * (reduceAll p.1 p.2).2 ≤ (reduceAll p.1 p.2).1.length
        then some 1
        else if (reduceAll p.1 p.2).1.length < (reduceAll p.1 p.2).2 then some 0 else some 1)
      eIn (encOption encNat) :=
    ComputableInPolyTime.ite_decide hcond1 (const (some 1))
      (ComputableInPolyTime.ite_decide hcond2 (const (some 0)) (const (some 1)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatInlLeaf
  rfl

private theorem computableInPolyTime_maxSatInlNext :
    ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) => maxSatInlNext q.1 q.2)
      (encPair (encPair encCNF encNat) (encPair encNat (encOption encNat)))
      (encOption (encSum (encPair encCNF encNat) encSetSystem)) := by
  let eP := encPair encCNF encNat
  let eA := encPair encNat (encOption encNat)
  let eIn := encPair eP eA
  let eN := encSum eP encSetSystem
  let eBs := encList eP
  have hred : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) => reduceAll q.1.1 q.1.2) eIn eP :=
    computableInPolyTime_reduceAll.comp (fst eP eA)
  have hbr : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) =>
        branchStep (reduceAll q.1.1 q.1.2).1 (reduceAll q.1.1 q.1.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hnone : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) =>
        if q.2.1 == 0 then
          some (Sum.inr (toSetSystem (flipToSimplified (reduceAll q.1.1 q.1.2).1)))
        else none)
      eIn (encOption eN) :=
    ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.beq ((fst encNat (encOption encNat)).comp (snd eP eA)) (const 0))
      ((optionSome eN).comp ((sumInr eP encSetSystem).comp
        (computableInPolyTime_toSetSystem.comp
          (computableInPolyTime_flipToSimplified.comp ((fst encCNF encNat).comp hred)))))
      (const none)
  have hfind : ComputableInPolyTime
      (fun w : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × List (CNF ℕ × ℕ) =>
        w.2.zipIdx.find? (fun e => decide (e.2 = w.1.2.1)))
      (encPair eIn eBs) (encOption (encPair eP encUnary)) :=
    findWithInput ((zipIdx eP).comp (snd eIn eBs))
      (decide_eq'
        (unary_to_binary.comp
          ((snd eP encUnary).comp (snd (encPair eIn eBs) (encPair eP encUnary))))
        ((fst encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst eIn eBs).comp (fst (encPair eIn eBs) (encPair eP encUnary))))))
  have hbody := optionElimWithInput
    (body := fun (_ : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × List (CNF ℕ × ℕ))
        (e : (CNF ℕ × ℕ) × ℕ) => some (Sum.inl e.1))
    hfind (const none)
    (by
      simpa only [Function.comp_def] using
        (optionSome eN).comp ((sumInl eP encSetSystem).comp
          ((fst eP encUnary).comp (snd (encPair eIn eBs) (encPair eP encUnary)))))
  have h := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × (ℕ × Option ℕ)) (bs : List (CNF ℕ × ℕ)) =>
      (bs.zipIdx.find? (fun e => decide (e.2 = q.2.1))).elim none fun e => some (Sum.inl e.1))
    hbr hnone hbody
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatInlNext
  dsimp only
  cases branchStep (reduceAll q.1.1 q.1.2).1 (reduceAll q.1.1 q.1.2).2 with
  | none => rfl
  | some bs => exact (find?_zipIdx_elim bs q.2.1 Sum.inl).symm

private theorem computableInPolyTime_maxSatInlAbsorb :
    ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => maxSatInlAbsorb q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encCNF encNat) (encPair encNat (encOption encNat)))
        (encOption encNat))
      (encPair encNat (encOption encNat)) := by
  let eP := encPair encCNF encNat
  let eA := encPair encNat (encOption encNat)
  let eIn := encPair (encPair eP eA) (encOption encNat)
  let eBs := encList eP
  have hred : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => reduceAll q.1.1.1 q.1.1.2) eIn eP :=
    computableInPolyTime_reduceAll.comp ((fst eP eA).comp (fst (encPair eP eA) (encOption encNat)))
  have hbr : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        branchStep (reduceAll q.1.1.1 q.1.1.2).1 (reduceAll q.1.1.1 q.1.1.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hlenB : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => (reduceAll q.1.1.1 q.1.1.2).1.length)
      eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp ((fst encCNF encNat).comp hred))
  have hk' : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => (reduceAll q.1.1.1 q.1.1.2).2)
      eIn encNat :=
    (snd encCNF encNat).comp hred
  have hnoneVal : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        q.2.elim (some 0) fun t =>
          if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
          then some 1 else some 0)
      eIn (encOption encNat) :=
    optionElimWithInput
      (body := fun (q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) (t : ℕ) =>
        if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
        then some 1 else some 0)
      (snd (encPair eP eA) (encOption encNat))
      (const (some 0))
      (ComputableInPolyTime.ite (encC := encBool)
        (binary_le' (snd eIn encNat)
          (binary_sub' (hlenB.comp (fst eIn encNat)) (hk'.comp (fst eIn encNat))))
        (const (some 1)) (const (some 0)))
  have hnone : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        (1, q.2.elim (some 0) fun t =>
          if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
          then some 1 else some 0))
      eIn eA :=
    (const 1).prod hnoneVal
  have hsome : ComputableInPolyTime
      (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) =>
        (w.1.1.2.1 + 1, if w.1.1.2.2 == some 1 || w.1.2 == some 1 then some 1 else some 0))
      (encPair eIn eBs) eA := by
    have hidx : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.1.2.1)
        (encPair eIn eBs) encNat := by
      simpa only [Function.comp_def] using
        (fst encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)))
    have ha2 : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.1.2.2)
        (encPair eIn eBs) (encOption encNat) := by
      simpa only [Function.comp_def] using
        (snd encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)))
    have hy : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.2)
        (encPair eIn eBs) (encOption encNat) := by
      simpa only [Function.comp_def] using
        (snd (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)
    exact (binary_add' hidx (const 1)).prod
      (ComputableInPolyTime.ite (encC := encBool)
        (bool_or.comp ((ComputableInPolyTime.beq ha2 (const (some 1))).prod
          (ComputableInPolyTime.beq hy (const (some 1)))))
        (const (some 1)) (const (some 0)))
  have h := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) (_ : List (CNF ℕ × ℕ)) =>
      (q.1.2.1 + 1, if q.1.2.2 == some 1 || q.2 == some 1 then some 1 else some 0))
    hbr hnone hsome
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatInlAbsorb
  dsimp only
  cases branchStep (reduceAll q.1.1.1 q.1.1.2).1 (reduceAll q.1.1.1 q.1.1.2).2 with
  | some bs => rfl
  | none =>
    dsimp only [Option.elim]
    cases q.2 <;> rfl

/-- `maxSatScheme.leaf` is polynomial-time. -/
theorem maxSatScheme_leaf_polyTime :
    ComputableInPolyTime maxSatScheme.leaf
      (encSum (encPair encCNF encNat) encSetSystem) (encOption encNat) :=
  sumElim computableInPolyTime_maxSatInlLeaf scScheme_leaf_polyTime

/-- All non-leaf components of `maxSatScheme` are polynomial-time. -/
theorem maxSatScheme_polyTime :
    maxSatScheme.PolyTime (encSum (encPair encCNF encNat) encSetSystem)
      (encPair encNat (encOption encNat)) (encOption encNat) := by
  let eP := encPair encCNF encNat
  let eN := encSum eP encSetSystem
  let eA := encPair encNat (encOption encNat)
  let eY := encOption encNat
  refine
    { isLeaf := sumElim computableInPolyTime_maxSatInlIsLeaf scScheme_polyTime.isLeaf
      start := sumElim ((const 0).prod (const (some 0))) scScheme_polyTime.start
      next := ?_
      absorb := ?_
      finish := ?_ }
  · -- next
    have hL : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × (CNF ℕ × ℕ) =>
          maxSatInlNext q.2 q.1.2)
        (encPair (encPair eN eA) eP) (encOption eN) := by
      simpa only [Function.comp_def] using computableInPolyTime_maxSatInlNext.comp
        ((snd (encPair eN eA) eP).prod ((snd eN eA).comp (fst (encPair eN eA) eP)))
    have hRsc : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          scScheme.next q.2 q.1.2)
        (encPair (encPair eN eA) encSetSystem) (encOption encSetSystem) := by
      simpa only [Function.comp_def] using scScheme_polyTime.next.comp
        ((snd (encPair eN eA) encSetSystem).prod
          ((snd eN eA).comp (fst (encPair eN eA) encSetSystem)))
    have hR : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          (scScheme.next q.2 q.1.2).map Sum.inr)
        (encPair (encPair eN eA) encSetSystem) (encOption eN) := by
      have hm := optionElimWithInput
        (body := fun (_ : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem)
            (T : SetSystem) => some (Sum.inr T))
        hRsc (const none)
        (by
          simpa only [Function.comp_def] using
            (optionSome eN).comp ((sumInr eP encSetSystem).comp (snd _ encSetSystem)))
      refine hm.of_enc_eq fun q => congrArg _ ?_
      cases scScheme.next q.2 q.1.2 <;> rfl
    exact sumElimWithInput
      (left := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (p : CNF ℕ × ℕ) =>
        maxSatInlNext p q.2)
      (right := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (S : SetSystem) =>
        (scScheme.next S q.2).map Sum.inr)
      (fst eN eA) hL hR
  · -- absorb
    have hL : ComputableInPolyTime
        (fun q : ((((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) × (CNF ℕ × ℕ) =>
          maxSatInlAbsorb q.2 q.1.1.2 q.1.2)
        (encPair (encPair (encPair eN eA) eY) eP) eA := by
      simpa only [Function.comp_def] using computableInPolyTime_maxSatInlAbsorb.comp
        (((snd _ eP).prod
          ((snd eN eA).comp ((fst (encPair eN eA) eY).comp (fst _ eP)))).prod
          ((snd (encPair eN eA) eY).comp (fst _ eP)))
    have hR : ComputableInPolyTime
        (fun q : ((((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) × SetSystem =>
          scScheme.absorb q.2 q.1.1.2 q.1.2)
        (encPair (encPair (encPair eN eA) eY) encSetSystem) eA := by
      simpa only [Function.comp_def] using scScheme_polyTime.absorb.comp
        (((snd _ encSetSystem).prod
          ((snd eN eA).comp ((fst (encPair eN eA) eY).comp (fst _ encSetSystem)))).prod
          ((snd (encPair eN eA) eY).comp (fst _ encSetSystem)))
    exact sumElimWithInput
      (left := fun (q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) (p : CNF ℕ × ℕ) =>
        maxSatInlAbsorb p q.1.2 q.2)
      (right := fun (q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) (S : SetSystem) =>
        scScheme.absorb S q.1.2 q.2)
      ((fst eN eA).comp (fst (encPair eN eA) eY)) hL hR
  · -- finish
    have hL : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × (CNF ℕ × ℕ) => q.1.2.2)
        (encPair (encPair eN eA) eP) eY := by
      simpa only [Function.comp_def] using
        (snd encNat eY).comp ((snd eN eA).comp (fst (encPair eN eA) eP))
    have hR : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          scScheme.finish q.2 q.1.2)
        (encPair (encPair eN eA) encSetSystem) eY := by
      simpa only [Function.comp_def] using scScheme_polyTime.finish.comp
        ((snd (encPair eN eA) encSetSystem).prod
          ((snd eN eA).comp (fst (encPair eN eA) encSetSystem)))
    exact sumElimWithInput
      (left := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (_ : CNF ℕ × ℕ) => q.2.2)
      (right := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (S : SetSystem) =>
        scScheme.finish S q.2)
      (fst eN eA) hL hR

theorem maxSatScheme_isLeaf_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.isLeaf (Sum.inl p) = maxSatInlIsLeaf p := rfl

theorem maxSatScheme_isLeaf_inr (S : SetSystem) :
    maxSatScheme.isLeaf (Sum.inr S) = scScheme.isLeaf S := rfl

theorem maxSatScheme_leaf_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.leaf (Sum.inl p) = maxSatInlLeaf p := rfl

theorem maxSatScheme_leaf_inr (S : SetSystem) :
    maxSatScheme.leaf (Sum.inr S) = scScheme.leaf S := rfl

theorem maxSatScheme_start_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.start (Sum.inl p) = (0, some 0) := rfl

theorem maxSatScheme_start_inr (S : SetSystem) :
    maxSatScheme.start (Sum.inr S) = scScheme.start S := rfl

theorem maxSatScheme_next_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatScheme.next (Sum.inl p) a = maxSatInlNext p a := rfl

theorem maxSatScheme_next_inr (S : SetSystem) (a : ℕ × Option ℕ) :
    maxSatScheme.next (Sum.inr S) a = (scScheme.next S a).map Sum.inr := rfl

theorem maxSatScheme_absorb_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatScheme.absorb (Sum.inl p) a y = maxSatInlAbsorb p a y := rfl

theorem maxSatScheme_absorb_inr (S : SetSystem) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatScheme.absorb (Sum.inr S) a y = scScheme.absorb S a y := rfl

theorem maxSatScheme_finish_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatScheme.finish (Sum.inl p) a = a.2 := rfl

theorem maxSatScheme_finish_inr (S : SetSystem) (a : ℕ × Option ℕ) :
    maxSatScheme.finish (Sum.inr S) a = scScheme.finish S a := rfl

theorem maxSatTrivialStop_eq (F' : CNF ℕ) (k' : ℕ) :
    maxSatTrivialStop F' k' = decide (k' = 0 ∨ 2 * k' ≤ F'.length ∨ F'.length < k') := rfl

theorem maxSatInlIsLeaf_eq (p : CNF ℕ × ℕ) :
    maxSatInlIsLeaf p =
      let r := reduceAll p.1 p.2
      if maxSatTrivialStop r.1 r.2 then true
      else match branchStep r.1 r.2 with
        | some bs => bs.any (fun b => decide (b.2 = 0))
        | none =>
          let Fs := flipToSimplified r.1
          decide (3658 * r.2 ≤ 1000 * (2 * Fs.length + Fs.numVars)) := rfl

theorem maxSatInlLeaf_eq (p : CNF ℕ × ℕ) :
    maxSatInlLeaf p =
      let r := reduceAll p.1 p.2
      if r.2 = 0 ∨ 2 * r.2 ≤ r.1.length then some 1
      else if r.1.length < r.2 then some 0
      else some 1 := rfl

theorem maxSatInlNext_eq (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatInlNext p a =
      let r := reduceAll p.1 p.2
      match branchStep r.1 r.2 with
      | some bs => (bs[a.1]?).map Sum.inl
      | none =>
        if a.1 == 0 then some (Sum.inr (toSetSystem (flipToSimplified r.1)))
        else none := rfl

theorem maxSatInlAbsorb_eq (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatInlAbsorb p a y =
      let r := reduceAll p.1 p.2
      match branchStep r.1 r.2 with
      | some _ =>
        (a.1 + 1, if a.2 == some 1 || y == some 1 then some 1 else some 0)
      | none =>
        (1, match y with
          | none => some 0
          | some t => if decide (t ≤ r.1.length - r.2) then some 1 else some 0) := rfl

/-! ### Polynomial-time TM certificates for Section 5.1 (`lemma_yana`, `lemma_chennew`) -/

/-- `evalPartial` on an association list `List (ℕ × Bool)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_evalPartial :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × ℕ => evalPartial p.1 p.2)
      (encPair (encList (encPair encNat encBool)) encNat) (encOption encBool) := by
  have h : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × ℕ => (p.1.find? (fun e => decide (e.1 = p.2))).map Prod.snd)
      (encPair (encList (encPair encNat encBool)) encNat) (encOption encBool) := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

/-- `evalAssoc` on an association list `List (ℕ × Bool)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_evalAssoc :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × ℕ => evalAssoc p.1 p.2)
      (encPair (encList (encPair encNat encBool)) encNat) encBool := by
  have h := optionElimWithInput
    (body := fun (_ : List (ℕ × Bool) × ℕ) (b : Bool) => b)
    computableInPolyTime_evalPartial (const false) (snd _ _)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (evalPartial p.1 p.2).getD false = _
  cases evalPartial p.1 p.2 <;> rfl

/-- Evaluating `satCount (evalAssoc ρ) F` on a CNF formula and an explicit association list is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_satCountEvalAssoc :
    ComputableInPolyTime (fun p : CNF ℕ × List (ℕ × Bool) => satCount (evalAssoc p.2) p.1)
      (encPair encCNF (encList (encPair encNat encBool))) encNat := by
  have hcnt : ComputableInPolyTime
      (fun p : CNF ℕ × List (ℕ × Bool) =>
        p.1.countP (fun c => c.any (fun l => evalAssoc p.2 l.1 == l.2)))
      (encPair encCNF (encList (encPair encNat encBool))) encUnary := by
    apply countPWithInput (by fun_prop)
    apply anyWithInput (by fun_prop)
    fun_prop
  refine (unary_to_binary.comp hcnt).of_enc_eq fun p => congrArg _ ?_
  rw [satCount_eq_countP]
  refine List.countP_congr fun c _ => ?_
  simp only [Clause.eval]
  rfl

private theorem computableInPolyTime_chosenVars :
    ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        (p.2.filter (fun i => decide (i < p.1.distinctVars.length))).map
          (fun i => p.1.distinctVars.getD i 0))
      (encPair encCNF (encList encNat)) (encList encNat) := by
  have hlen : ComputableInPolyTime
      (fun q : (CNF ℕ × List ℕ) × ℕ => q.1.1.distinctVars.length)
      (encPair (encPair encCNF (encList encNat)) encNat) encNat :=
    unary_to_binary.comp ((length_list encNat).comp
      ((CNF.computableInPolyTime_distinctVars encNat).comp
        ((fst encCNF (encList encNat)).comp (fst _ encNat))))
  have hfilt : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        p.2.filter (fun i => decide (i < p.1.distinctVars.length)))
      (encPair encCNF (encList encNat)) (encList encNat) := by
    apply filterWithInput (by fun_prop)
    exact binary_lt' (snd _ _) hlen
  have hfind : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ =>
        q.1.distinctVars.zipIdx.find? (fun e => decide (e.2 = q.2)))
      (encPair encCNF encNat) (encOption (encPair encNat encUnary)) :=
    findWithInput
      ((zipIdx encNat).comp
        ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNat)))
      (decide_eq'
        (unary_to_binary.comp
          ((snd encNat encUnary).comp (snd (encPair encCNF encNat) (encPair encNat encUnary))))
        ((snd encCNF encNat).comp (fst (encPair encCNF encNat) (encPair encNat encUnary))))
  have hget_raw : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ =>
        (q.1.distinctVars.zipIdx.find? (fun e => decide (e.2 = q.2))).elim 0
          (fun e => e.1))
      (encPair encCNF encNat) encNat :=
    optionElimWithInput hfind (const 0)
      ((fst encNat encUnary).comp (snd (encPair encCNF encNat) (encPair encNat encUnary)))
  have hget : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ => q.1.distinctVars.getD q.2 0)
      (encPair encCNF encNat) encNat := by
    refine hget_raw.of_enc_eq fun q => congrArg _ ?_
    have h1 : ((q.1.distinctVars.zipIdx.find? (fun e => decide (e.2 = q.2))).elim 0
        (fun e => e.1)) =
        ((q.1.distinctVars.zipIdx.find? (fun e => decide (e.2 = q.2))).elim none
          (fun e => some e.1)).getD 0 := by
      cases (q.1.distinctVars.zipIdx.find? (fun e => decide (e.2 = q.2))) <;> rfl
    have h2 := find?_zipIdx_elim q.1.distinctVars q.2 id
    simp only [id_eq] at h2
    rw [List.getD_eq_getElem?_getD, h1, h2]
    cases q.1.distinctVars[q.2]? <;> rfl
  exact mapWith hget (fst encCNF (encList encNat)) hfilt

/-- **`assignmentOfCover` (Lemma `chennew`) is polynomial-time**: evaluating the cover-induced
assignment on `((F, C), x)` runs in polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_assignmentOfCover :
    ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => assignmentOfCover q.1.1 q.1.2 q.2)
      (encPair (encPair encCNF (encList encNat)) encNat) encBool := by
  have h : ComputableInPolyTime
      (fun q : (CNF ℕ × List ℕ) × ℕ =>
        ((q.1.2.filter (fun i => decide (i < q.1.1.distinctVars.length))).map
          (fun i => q.1.1.distinctVars.getD i 0)).any (fun y => decide (y = q.2)))
      (encPair (encPair encCNF (encList encNat)) encNat) encBool := by
    apply anyWithInput (computableInPolyTime_chosenVars.comp (fst _ encNat))
    exact decide_eq' (snd _ encNat) ((snd _ encNat).comp (fst _ encNat))
  refine h.of_enc_eq fun q => congrArg _ ?_
  change decide (q.2 ∈ (q.1.2.filter (fun i => decide (i < q.1.1.distinctVars.length))).map
      (fun i => q.1.1.distinctVars.getD i 0)) =
    ((q.1.2.filter (fun i => decide (i < q.1.1.distinctVars.length))).map
      (fun i => q.1.1.distinctVars.getD i 0)).any (fun y => decide (y = q.2))
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true]
  exact ⟨fun h => ⟨q.2, h, rfl⟩, fun ⟨_, hy, hyq⟩ => hyq ▸ hy⟩

/-- **`assignmentListOfCover` (Lemma `chennew`) is polynomial-time**: constructing the explicit
variable-assignment list `(F, C) ↦ assignmentListOfCover F C` runs in polynomial time on a
multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_assignmentListOfCover :
    ComputableInPolyTime (fun p : CNF ℕ × List ℕ => assignmentListOfCover p.1 p.2)
      (encPair encCNF (encList encNat)) (encList (encPair encNat encBool)) := by
  have hmem : ComputableInPolyTime
      (fun q : List ℕ × ℕ => (q.2, q.1.any (fun y => decide (y = q.2))))
      (encPair (encList encNat) encNat) (encPair encNat encBool) := by
    refine (snd (encList encNat) encNat).prod ?_
    apply anyWithInput (fst (encList encNat) encNat)
    exact decide_eq' (snd _ encNat) ((snd (encList encNat) encNat).comp (fst _ encNat))
  have h := mapWith hmem computableInPolyTime_chosenVars
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF (encList encNat)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  change p.1.distinctVars.map (fun x => (x, decide (x ∈
      (p.2.filter (fun i => decide (i < p.1.distinctVars.length))).map
        (fun i => p.1.distinctVars.getD i 0)))) =
    p.1.distinctVars.map (fun x => (x,
      ((p.2.filter (fun i => decide (i < p.1.distinctVars.length))).map
        (fun i => p.1.distinctVars.getD i 0)).any (fun y => decide (y = x))))
  refine List.map_congr_left fun x _ => congrArg (Prod.mk x) ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, hy, hyx⟩ => hyx ▸ hy⟩

/-- Certified **Lemma `chennew` (Section 5.1, Lemma 5.3)**: `assignmentListOfCover` runs in
polynomial time on a multi-tape Turing machine and, from any minimum set cover `C` of
`toSetSystem F`, yields an optimal MaxSAT assignment `evalAssoc (assignmentListOfCover F C)`. -/
theorem lemma_chennew_polyTime :
    ComputableInPolyTime (fun p : CNF ℕ × List ℕ => assignmentListOfCover p.1 p.2)
      (encPair encCNF (encList encNat)) (encList (encPair encNat encBool)) ∧
    ∀ {F : CNF ℕ} (_hS : IsSimplified F) {C : List ℕ},
      (toSetSystem F).isCoverList C = true → C.length = (toSetSystem F).optCoverSize →
      IsOptimalAssignment F (evalAssoc (assignmentListOfCover F C)) :=
  ⟨computableInPolyTime_assignmentListOfCover,
    fun {_F} hS {_C} hcov hmin => lemma_chennew_assoc hS hcov hmin⟩

private def clauseFailScaled4 (ρ : List (ℕ × Bool)) (c : Clause ℕ) : ℕ :=
  if c.any (fun l => evalPartial ρ l.1 == some l.2) then 0
  else
    let rem := c.filter (fun l => (evalPartial ρ l.1).isNone)
    let w : Literal ℕ → ℕ := fun l => if l.2 then 1641 else 359
    let prod4 :=
      (if 0 < rem.length then w (rem.getD 0 (0, true)) else 1) *
      (if 1 < rem.length then w (rem.getD 1 (0, true)) else 1) *
      (if 2 < rem.length then w (rem.getD 2 (0, true)) else 1) *
      (if 3 < rem.length then w (rem.getD 3 (0, true)) else 1)
    let pow4 :=
      if rem.length == 0 then 2000 ^ 4
      else if rem.length == 1 then 2000 ^ 3
      else if rem.length == 2 then 2000 ^ 2
      else if rem.length == 3 then 2000
      else 1
    prod4 * pow4

private theorem clauseFailScaled4_eq {ρ : List (ℕ × Bool)} {c : Clause ℕ} (hc : c.length ≤ 4) :
    clauseFailScaled4 ρ c = clauseFailScaled ρ c := by
  unfold clauseFailScaled4
  change (if c.any (fun l => evalPartial ρ l.1 == some l.2) then 0 else _) =
    (if c.any (fun l => evalPartial ρ l.1 == some l.2) then 0 else
      let rem := c.filter (fun l => (evalPartial ρ l.1).isNone)
      (rem.map (fun l => if l.2 then 1641 else 359)).prod * 2000 ^ (4 - rem.length))
  split_ifs with hsat
  · rfl
  · set rem := c.filter (fun l => (evalPartial ρ l.1).isNone)
    have hrem : rem.length ≤ 4 := (List.length_filter_le _ _).trans hc
    rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | r⟩⟩⟩⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp at hrem; omega

private theorem computableInPolyTime_clauseFailScaled4 :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × Clause ℕ => clauseFailScaled4 p.1 p.2)
      (encPair (encList (encPair encNat encBool)) (encClause encNat)) encNat := by
  let eIn := encPair (encList (encPair encNat encBool)) (encClause encNat)
  have hsat : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × Clause ℕ =>
        p.2.any (fun l => evalPartial p.1 l.1 == some l.2))
      eIn encBool := by
    apply anyWithInput (snd _ (encClause encNat))
    fun_prop
  have hrem : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × Clause ℕ =>
        p.2.filter (fun l => (evalPartial p.1 l.1).isNone))
      eIn (encClause encNat) := by
    have hisNone : ComputableInPolyTime (fun o : Option Bool => o.isNone)
        (encOption encBool) encBool :=
      (optionElimWithInput (body := fun (_ : Option Bool) (_ : Bool) => false)
        id' (const true) (const false)).of_enc_eq fun o => by
        cases o <;> rfl
    apply filterWithInput (snd _ (encClause encNat))
    exact hisNone.comp (computableInPolyTime_evalPartial.comp
      (((fst _ _).comp (fst eIn (encPair encNat encBool))).prod
        ((fst encNat encBool).comp (snd eIn (encPair encNat encBool)))))
  have hrlen : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × Clause ℕ =>
        (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length)
      eIn encNat :=
    unary_to_binary.comp ((length_list (encPair encNat encBool)).comp hrem)
  have hlitW : ∀ idx : ℕ,
      ComputableInPolyTime
        (fun p : List (ℕ × Bool) × Clause ℕ =>
          if idx < (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length then
            if ((p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD idx (0, true)).2
            then (1641 : ℕ) else 359
          else 1)
        eIn encNat := fun idx => by
    have hget : ComputableInPolyTime
        (fun p : List (ℕ × Bool) × Clause ℕ =>
          (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD idx (0, true))
        eIn (encPair encNat encBool) :=
      listGetDWithInput hrem (const idx) (0, true)
    have hite := ComputableInPolyTime.ite (encC := encBool) (binary_lt' (const idx) hrlen)
      (ComputableInPolyTime.ite (encC := encBool)
        ((snd encNat encBool).comp hget)
        (const (encOut := encNat) 1641) (const (encOut := encNat) 359))
      (const (encOut := encNat) 1)
    exact hite.of_enc_eq fun p => congrArg _ (by
      simp only [Function.comp_apply, decide_eq_true_eq])
  have hprod : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × Clause ℕ =>
        (if 0 < (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length then
          if ((p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD 0 (0, true)).2
          then (1641 : ℕ) else 359
        else 1) *
        (if 1 < (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length then
          if ((p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD 1 (0, true)).2
          then (1641 : ℕ) else 359
        else 1) *
        (if 2 < (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length then
          if ((p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD 2 (0, true)).2
          then (1641 : ℕ) else 359
        else 1) *
        (if 3 < (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length then
          if ((p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).getD 3 (0, true)).2
          then (1641 : ℕ) else 359
        else 1))
      eIn encNat :=
    binary_mul' (binary_mul' (binary_mul' (hlitW 0) (hlitW 1)) (hlitW 2)) (hlitW 3)
  have hpow : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × Clause ℕ =>
        if (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length == 0 then 2000 ^ 4
        else if (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length == 1 then 2000 ^ 3
        else if (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length == 2 then 2000 ^ 2
        else if (p.2.filter (fun l => (evalPartial p.1 l.1).isNone)).length == 3 then 2000
        else 1)
      eIn encNat :=
    ComputableInPolyTime.ite (encC := encBool) (decide_eq' hrlen (const 0)) (const (2000 ^ 4))
      (ComputableInPolyTime.ite (encC := encBool) (decide_eq' hrlen (const 1)) (const (2000 ^ 3))
        (ComputableInPolyTime.ite (encC := encBool) (decide_eq' hrlen (const 2)) (const (2000 ^ 2))
          (ComputableInPolyTime.ite (encC := encBool) (decide_eq' hrlen (const 3))
            (const 2000) (const 1))))
  refine (ComputableInPolyTime.ite hsat (const 0) (binary_mul' hprod hpow)).of_enc_eq fun p =>
    congrArg _ ?_
  unfold clauseFailScaled4
  rfl

private def formulaFailScaled4 (ρ : List (ℕ × Bool)) (F₄ : CNF ℕ) : ℕ :=
  (F₄.map (clauseFailScaled4 ρ)).sum

private theorem formulaFailScaled4_eq {ρ : List (ℕ × Bool)} {F₄ : CNF ℕ}
    (h4 : ∀ c ∈ F₄, c.length ≤ 4) :
    formulaFailScaled4 ρ F₄ = formulaFailScaled ρ F₄ := by
  unfold formulaFailScaled4
  change (F₄.map (clauseFailScaled4 ρ)).sum = (F₄.map (clauseFailScaled ρ)).sum
  congr 1
  exact List.map_congr_left fun c hc => clauseFailScaled4_eq (h4 c hc)

private theorem computableInPolyTime_formulaFailScaled4 :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × CNF ℕ => formulaFailScaled4 p.1 p.2)
      (encPair (encList (encPair encNat encBool)) encCNF) encNat := by
  have hm := mapWith computableInPolyTime_clauseFailScaled4
    (fst (encList (encPair encNat encBool)) encCNF)
    (snd (encList (encPair encNat encBool)) encCNF)
  exact (binary_sum.comp hm).of_enc_eq fun _ => rfl

private abbrev YanaState := (CNF ℕ × List (ℕ × Bool)) × List ℕ

private abbrev encYanaState : YanaState ↪ List Bool :=
  encPair (encPair encCNF (encList (encPair encNat encBool))) (encList encNat)

private def yanaIterStep (st : YanaState) : YanaState :=
  if st.2.isEmpty then st
  else
    let v := st.2.headD 0
    let F₄ := st.1.1
    let ρ := st.1.2
    let ρ' :=
      if formulaFailScaled4 ((v, true) :: ρ) F₄ ≤ formulaFailScaled4 ((v, false) :: ρ) F₄ then
        (v, true) :: ρ
      else (v, false) :: ρ
    ((F₄, ρ'), st.2.tail)

private theorem computableInPolyTime_yana_projF :
    ComputableInPolyTime (fun st : YanaState => st.1.1) encYanaState encCNF :=
  (fst encCNF (encList (encPair encNat encBool))).comp
    (fst (encPair encCNF (encList (encPair encNat encBool))) (encList encNat))

private theorem computableInPolyTime_yana_projRho :
    ComputableInPolyTime (fun st : YanaState => st.1.2) encYanaState
      (encList (encPair encNat encBool)) :=
  (snd encCNF (encList (encPair encNat encBool))).comp
    (fst (encPair encCNF (encList (encPair encNat encBool))) (encList encNat))

private theorem computableInPolyTime_yana_projRem :
    ComputableInPolyTime (fun st : YanaState => st.2) encYanaState (encList encNat) :=
  snd (encPair encCNF (encList (encPair encNat encBool))) (encList encNat)

private theorem computableInPolyTime_yana_head :
    ComputableInPolyTime (fun st : YanaState => st.2.headD 0) encYanaState encNat :=
  (headD (encA := encNat) (encL := encList encNat) 0).comp computableInPolyTime_yana_projRem

private theorem computableInPolyTime_yana_extRho (b : Bool) :
    ComputableInPolyTime (fun st : YanaState => (st.2.headD 0, b) :: st.1.2)
      encYanaState (encList (encPair encNat encBool)) :=
  ((cons (encPair encNat encBool)).comp
    ((computableInPolyTime_yana_head.prod
      (const (encIn := encYanaState) (encOut := encBool) b)).prod
      computableInPolyTime_yana_projRho)).of_enc_eq fun _ => congrArg _ rfl

private theorem computableInPolyTime_yana_fail (b : Bool) :
    ComputableInPolyTime
      (fun st : YanaState => formulaFailScaled4 ((st.2.headD 0, b) :: st.1.2) st.1.1)
      encYanaState encNat :=
  (computableInPolyTime_formulaFailScaled4.comp
    ((computableInPolyTime_yana_extRho b).prod computableInPolyTime_yana_projF)).of_enc_eq
    fun _ => congrArg encNat rfl

private theorem computableInPolyTime_yana_le :
    ComputableInPolyTime
      (fun st : YanaState =>
        decide (formulaFailScaled4 ((st.2.headD 0, true) :: st.1.2) st.1.1 ≤
          formulaFailScaled4 ((st.2.headD 0, false) :: st.1.2) st.1.1))
      encYanaState encBool :=
  binary_le' (computableInPolyTime_yana_fail true) (computableInPolyTime_yana_fail false)

private theorem computableInPolyTime_yanaIterStep :
    ComputableInPolyTime yanaIterStep encYanaState encYanaState := by
  have hcond : ComputableInPolyTime (fun st : YanaState => st.2.isEmpty) encYanaState encBool :=
    (listIsEmpty' encNat).comp computableInPolyTime_yana_projRem
  have hρ' : ComputableInPolyTime
      (fun st : YanaState =>
        if formulaFailScaled4 ((st.2.headD 0, true) :: st.1.2) st.1.1 ≤
            formulaFailScaled4 ((st.2.headD 0, false) :: st.1.2) st.1.1 then
          (st.2.headD 0, true) :: st.1.2
        else (st.2.headD 0, false) :: st.1.2)
      encYanaState (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.ite (encC := encBool) computableInPolyTime_yana_le
      (computableInPolyTime_yana_extRho true)
      (computableInPolyTime_yana_extRho false)).of_enc_eq fun _ =>
      congrArg _ (by simp only [decide_eq_true_eq])
  have hstep : ComputableInPolyTime
      (fun st : YanaState =>
        ((st.1.1,
          if formulaFailScaled4 ((st.2.headD 0, true) :: st.1.2) st.1.1 ≤
              formulaFailScaled4 ((st.2.headD 0, false) :: st.1.2) st.1.1 then
            (st.2.headD 0, true) :: st.1.2
          else (st.2.headD 0, false) :: st.1.2), st.2.tail))
      encYanaState encYanaState :=
    (computableInPolyTime_yana_projF.prod hρ').prod
      ((listTail encNat).comp computableInPolyTime_yana_projRem)
  exact (ComputableInPolyTime.ite (encC := encBool) hcond
    (id' (encIn := encYanaState)) hstep).of_enc_eq fun st =>
    congrArg encYanaState (by unfold yanaIterStep; rfl)

private theorem foldl_yanaStep_eq_iterate (F₄ : CNF ℕ) (h4 : ∀ c ∈ F₄, c.length ≤ 4) :
    ∀ (vs : List ℕ) (ρ : List (ℕ × Bool)),
      (yanaIterStep^[vs.length] ((F₄, ρ), vs)).1.2 = vs.foldl (yanaStep F₄) ρ := fun vs => by
  induction vs with
  | nil => intro ρ; simp
  | cons v rest ih =>
    intro ρ
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : yanaIterStep ((F₄, ρ), v :: rest) = ((F₄, yanaStep F₄ ρ v), rest) := by
      unfold yanaIterStep
      change ((F₄,
          if formulaFailScaled4 ((v, true) :: ρ) F₄ ≤
              formulaFailScaled4 ((v, false) :: ρ) F₄ then
            (v, true) :: ρ
          else (v, false) :: ρ), rest) =
        ((F₄,
          if formulaFailScaled ((v, true) :: ρ) F₄ ≤
              formulaFailScaled ((v, false) :: ρ) F₄ then
            (v, true) :: ρ
          else (v, false) :: ρ), rest)
      simp only [formulaFailScaled4_eq h4]
    rw [hstep, ih (yanaStep F₄ ρ v), List.foldl_cons]

private theorem length_encList_le_elem {α : Type} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a r ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem length_encCNF_take4_le (F : CNF ℕ) :
    (encCNF (F.map (fun c => c.take 4))).length ≤ (encCNF F).length := by
  change (encList (encClause encNat) (F.map (fun c => c.take 4))).length ≤
    (encList (encClause encNat) F).length
  induction F with
  | nil => simp
  | cons c r ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    have hc : (encClause encNat (c.take 4)).length ≤ (encClause encNat c).length :=
      length_encList_sublist (encPair encNat encBool) (List.take_sublist 4 c)
    omega

/-- **`yanaAssign` (Lemma `yana`) is polynomial-time**: constructing the greedy derandomized
assignment `yanaAssign F` runs in polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_yanaAssign :
    ComputableInPolyTime yanaAssign encCNF (encList (encPair encNat encBool)) := by
  let count : CNF ℕ → ℕ := fun F => F.distinctVars.length
  let init : CNF ℕ → YanaState := fun F => ((F.map (fun c => c.take 4), []), F.distinctVars)
  let inv : CNF ℕ → ℕ → YanaState → Prop := fun F j st =>
    st.1.1 = F.map (fun c => c.take 4) ∧
    (∀ p ∈ st.1.2, p.1 ∈ F.distinctVars) ∧
    st.1.2.length ≤ j ∧
    st.2.Sublist F.distinctVars
  have hcount : ComputableInPolyTime count encCNF encUnary :=
    (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have hF4 : ComputableInPolyTime (fun F : CNF ℕ => F.map (fun c => c.take 4)) encCNF encCNF := by
    change ComputableInPolyTime
      (fun F : CNF ℕ => F.map (fun c => c.take (4 : ℕ))) encCNF (encList (encClause encNat))
    apply ComputableInPolyTime.map
    exact listTakeWithInput id' (const 4)
  have hinit : ComputableInPolyTime init encCNF encYanaState :=
    (hF4.prod (const ([] : List (ℕ × Bool)))).prod (CNF.computableInPolyTime_distinctVars encNat)
  have hpoly : PolyBounded (fun F : CNF ℕ => (encCNF F).length)
      (fun F => 30 * ((encCNF F).length + 1) ^ 2 + 20) :=
    ((PolyBounded.const 30).mul ((PolyBounded.self.add (.const 1)).pow 2)).add (.const 20)
  have hiter := ComputableInPolyTime.iterate_spec
    (count := count) (init := init) (step := yanaIterStep)
    hcount hinit computableInPolyTime_yanaIterStep inv
    (fun F => ⟨rfl, fun _ h => absurd h List.not_mem_nil, Nat.zero_le _, List.Sublist.refl _⟩)
    (fun F _ st _ ⟨hF, hmem, hlen, hsub⟩ => by
      unfold yanaIterStep
      split_ifs with hem
      · exact ⟨hF, hmem, hlen.trans (Nat.le_succ _), hsub⟩
      · have hne : st.2 ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_of_ne_true hem)
        obtain ⟨v, rest, hst2⟩ := List.exists_cons_of_ne_nil hne
        have hv_eq : st.2.headD 0 = v := by rw [hst2, List.headD_cons]
        have hv_mem : v ∈ F.distinctVars := hsub.subset (by rw [hst2]; exact List.mem_cons_self)
        have hrest_sub : st.2.tail.Sublist F.distinctVars := by
          rw [hst2, List.tail_cons]
          rw [hst2] at hsub
          exact (List.sublist_cons_self v rest).trans hsub
        dsimp only
        split_ifs
        · refine ⟨hF, fun p hp => ?_, by simp [List.length_cons]; omega, hrest_sub⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hv_eq ▸ hv_mem
          · exact hmem p hp
        · refine ⟨hF, fun p hp => ?_, by simp [List.length_cons]; omega, hrest_sub⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hv_eq ▸ hv_mem
          · exact hmem p hp)
    hpoly
    (fun F j st hj ⟨hF, hmem, hlen, hsub⟩ => by
      set L := (encCNF F).length
      have hv_len : ∀ v ∈ F.distinctVars, (encNat v).length ≤ L := fun v hv => by
        obtain ⟨c, hcF, b, hlb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
        have h1 : (encNat v).length ≤ (encPair encNat encBool (v, b)).length :=
          length_le_encPair_left encNat encBool (v, b)
        have h2 : (encPair encNat encBool (v, b)).length ≤ (encClause encNat c).length :=
          SizedListEncoding.length_elem_le (encA := encPair encNat encBool)
            (encL := encClause encNat) c (v, b) hlb
        have h3 : (encClause encNat c).length ≤ (encCNF F).length :=
          SizedListEncoding.length_elem_le (encA := encClause encNat)
            (encL := encList (encClause encNat)) F c hcF
        exact h1.trans (h2.trans h3)
      have hdv_le : F.distinctVars.length ≤ L := by
        rw [CNF.length_distinctVars]
        exact (CNF.numVars_le_length_vars F).trans (SAT.length_vars_le F)
      have hF4_len : (encCNF st.1.1).length ≤ L := by
        rw [hF]; exact length_encCNF_take4_le F
      have hp_len : ∀ p ∈ st.1.2, (encPair encNat encBool p).length ≤ 2 * L + 2 := fun p hp => by
        rw [length_encPair]
        have hb : (encBool p.2).length = 1 := by cases p.2 <;> rfl
        have hv := hv_len p.1 (hmem p hp)
        omega
      have hρ_len : (encList (encPair encNat encBool) st.1.2).length ≤
          5 * (L + 1) ^ 2 := by
        have h1 := length_encList_le_elem (encPair encNat encBool) st.1.2 hp_len
        have h2 : st.1.2.length ≤ L := by dsimp only [count] at hj; omega
        have h3 : st.1.2.length * (2 * (2 * L + 2) + 1) ≤ L * (2 * (2 * L + 2) + 1) :=
          Nat.mul_le_mul_right _ h2
        nlinarith
      have hvs_len : (encList encNat st.2).length ≤ 3 * (L + 1) ^ 2 := by
        have hsub_len := length_encList_sublist encNat hsub
        have h1 := length_encList_le_elem encNat F.distinctVars hv_len
        have h2 : F.distinctVars.length * (2 * L + 1) ≤ L * (2 * L + 1) :=
          Nat.mul_le_mul_right _ hdv_le
        nlinarith
      change (encPair (encPair encCNF (encList (encPair encNat encBool)))
        (encList encNat) st).length ≤ _
      rw [length_encPair, length_encPair]
      nlinarith)
  have hres : ComputableInPolyTime
      (fun F : CNF ℕ => (yanaIterStep^[count F] (init F)).1.2)
      encCNF (encList (encPair encNat encBool)) :=
    (snd _ _).comp ((fst _ _).comp hiter.1)
  refine hres.of_enc_eq fun F => congrArg _ ?_
  have h4 : ∀ c ∈ F.map (fun c : Clause ℕ => c.take 4), c.length ≤ 4 := fun c hc => by
    obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
    exact List.length_take_le 4 c₀
  change F.distinctVars.foldl (yanaStep (F.map fun c => c.take 4)) [] =
    (yanaIterStep^[F.distinctVars.length]
      ((F.map (fun c => c.take 4), []), F.distinctVars)).1.2
  exact (foldl_yanaStep_eq_iterate (F.map (fun c => c.take 4)) h4 F.distinctVars []).symm

/-- Certified **Lemma `yana` (Section 5.1, Lemma 5.1)**: `yanaAssign` runs in polynomial time on a
multi-tape Turing machine and, whenever `m + n / 2 ≥ 1.829 * k`, produces an assignment
`evalAssoc (yanaAssign F)` satisfying at least `k` clauses of `F`. -/
theorem lemma_yana_polyTime :
    ComputableInPolyTime yanaAssign encCNF (encList (encPair encNat encBool)) ∧
    ∀ {F : CNF ℕ} {k : ℕ}, IsSimplified F →
      (1829 / 1000 : ℝ) * k ≤ F.length + (F.numVars : ℝ) / 2 →
      k ≤ satCount (evalAssoc (yanaAssign F)) F ∧ YesInstance F k :=
  ⟨computableInPolyTime_yanaAssign, fun hS hbound => lemma_yana hS hbound⟩

end Papers.arxiv_1503_02920
