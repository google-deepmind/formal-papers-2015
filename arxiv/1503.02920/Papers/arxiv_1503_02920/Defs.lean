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

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ThresholdSearch
public import CslibFrontier.Foundations.Data.BranchingVector
public import CslibFrontier.Logics.Propositional.CNF.Tautology
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.Restrict
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions and Branching Complexity for Parameterized MaxSAT

This module formalizes the foundational definitions and branching-vector calculus of Section 2 of
Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`), built on `Cslib.Logic.PL.CNF`, `Cslib.Complexity.MaxSATThreshold`, and
`Cslib.BranchingVector.charSum`.

## Main definitions

* `Papers.arxiv_1503_02920.satCount`, `maxSatOpt`, `IsOptimalAssignment`, `YesInstance`:
  MaxSAT clause satisfaction count, exact optimum, optimal assignments, and threshold instances.
* `Papers.arxiv_1503_02920.WellFormedCNF`, `cleanCNF`, `litOcc`, `IsIJLiteral`, `varDeg`:
  well-formed CNF formulas (duplicate-free, nonempty clauses) and literal/variable degree notions.
* `Papers.arxiv_1503_02920.assignLit`, `assignLits`, `resolvent`:
  formula restriction by literals and clause resolution.
* `Papers.arxiv_1503_02920.branchingRoot`, `NotInferior`, `ValidBranching`:
  unique branching-complexity root `ρ(t) ≥ 1`, inferiority comparison, and sound branching steps.

## Main results

* `Papers.arxiv_1503_02920.exists_optimal_assignment`: every CNF formula attains `maxSatOpt`.
* `Papers.arxiv_1503_02920.satCount_assignLit`, `satCount_assignLits`: exact satisfaction-count
  accounting under literal restrictions.
* `Papers.arxiv_1503_02920.branchingRoot_lt_of_forall₂_exists_lt`,
  `branchingRoot_lt_of_unbalanced`: monotonicity and balance inequalities for branching vectors.
* Exact plastic-number identities `ρ(5,1) = ρ(8,4,2) = ρ(6,5,2) = ρ(5,4,3) = ρ(3,2) < 1.3248` and
  dominance bounds for `(6,1)`, `(4,2)`, `(3,3)`, `(5,6,3)`, and `(10,5,6,10,5,6)`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.BranchingVector

/-! ### Satisfaction counts, optima, and well-formed CNF formulas -/

/-- Number of clauses in a CNF formula `F` satisfied by an assignment `σ` (with multiplicity). -/
@[expose] def satCount (σ : ℕ → Bool) (F : CNF ℕ) : ℕ :=
  F.countP (Clause.eval σ)

/-- `(F, k)` is a Yes-instance of MaxSAT iff some assignment satisfies at least `k` clauses. -/
@[expose] def YesInstance (F : CNF ℕ) (k : ℕ) : Prop :=
  ∃ σ : ℕ → Bool, k ≤ satCount σ F

/-- `YesInstance F k` coincides with membership of `⟨F, k⟩` in `Cslib.Complexity.MaxSATThreshold`.
-/
theorem yesInstance_iff_mem_maxSATThreshold (F : CNF ℕ) (k : ℕ) :
    YesInstance F k ↔ (⟨F, k⟩ : MaxSATQuery) ∈ MaxSATThreshold :=
  (mem_MaxSATThreshold_iff (q := ⟨F, k⟩)).symm

/-- Remove duplicate literals from a clause (preserving first occurrences). -/
@[expose] def cleanClause (c : Clause ℕ) : Clause ℕ :=
  c.eraseDups

/-- Remove duplicate literals from each clause and drop empty clauses. -/
@[expose] def cleanCNF (F : CNF ℕ) : CNF ℕ :=
  (F.map cleanClause).filter (fun c => !c.isEmpty)

/-- A CNF formula is well-formed if every clause is nonempty and contains each literal at most
once. -/
@[expose] def WellFormedCNF (F : CNF ℕ) : Prop :=
  ∀ c ∈ F, c.Nodup ∧ c ≠ []

theorem satCount_nil (σ : ℕ → Bool) : satCount σ [] = 0 := rfl

theorem satCount_cons (σ : ℕ → Bool) (c : Clause ℕ) (F : CNF ℕ) :
    satCount σ (c :: F) = (if c.eval σ then 1 else 0) + satCount σ F := by
  simp only [satCount, List.countP_cons]
  split_ifs <;> omega

theorem satCount_append (σ : ℕ → Bool) (F₁ F₂ : CNF ℕ) :
    satCount σ (F₁ ++ F₂) = satCount σ F₁ + satCount σ F₂ := by
  simp only [satCount, List.countP_append]

theorem satCount_le_length (σ : ℕ → Bool) (F : CNF ℕ) : satCount σ F ≤ F.length :=
  List.countP_le_length

theorem satCount_congr {σ τ : ℕ → Bool} {F : CNF ℕ} (h : ∀ v ∈ F.vars, σ v = τ v) :
    satCount σ F = satCount τ F :=
  CNF.countP_eval_congr h

private theorem nodup_eraseDups_clause (c : Clause ℕ) : c.eraseDups.Nodup :=
  List.nodup_eraseDups c

theorem eval_cleanClause (σ : ℕ → Bool) (c : Clause ℕ) :
    Clause.eval σ (cleanClause c) = Clause.eval σ c := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [cleanClause, List.mem_eraseDups]

theorem satCount_cleanCNF (σ : ℕ → Bool) (F : CNF ℕ) :
    satCount σ (cleanCNF F) = satCount σ F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hcons : cleanCNF (c :: F) =
        if (cleanClause c).isEmpty then cleanCNF F else cleanClause c :: cleanCNF F := by
      simp only [cleanCNF, List.map_cons, List.filter_cons]
      cases (cleanClause c).isEmpty <;> rfl
    rw [hcons, satCount_cons]
    cases hc : (cleanClause c).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, satCount_cons, eval_cleanClause, ih]
    · have hempty : cleanClause c = [] := List.isEmpty_iff.mp hc
      have heval : Clause.eval σ c = false := by
        rw [← eval_cleanClause, hempty, Clause.eval_nil]
      simp only [↓reduceIte, heval, Bool.false_eq_true, Nat.zero_add, ih]

theorem wellFormedCNF_cleanCNF (F : CNF ℕ) : WellFormedCNF (cleanCNF F) := by
  intro c hc
  simp only [cleanCNF, List.mem_filter, List.mem_map, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hc
  obtain ⟨⟨c₀, _, rfl⟩, hne⟩ := hc
  exact ⟨nodup_eraseDups_clause c₀, hne⟩

theorem yesInstance_cleanCNF_iff (F : CNF ℕ) (k : ℕ) :
    YesInstance (cleanCNF F) k ↔ YesInstance F k := by
  simp only [YesInstance, satCount_cleanCNF]

/-- Maximum number of clauses of `F` simultaneously satisfiable by any Boolean assignment. -/
noncomputable def maxSatOpt (F : CNF ℕ) : ℕ :=
  sSup {m : ℕ | ∃ σ : ℕ → Bool, satCount σ F = m}

/-- An assignment `σ` is optimal for `F` if it satisfies `maxSatOpt F` clauses. -/
@[expose] def IsOptimalAssignment (F : CNF ℕ) (σ : ℕ → Bool) : Prop :=
  satCount σ F = maxSatOpt F

private theorem satCount_set_nonempty (F : CNF ℕ) :
    {m : ℕ | ∃ σ : ℕ → Bool, satCount σ F = m}.Nonempty :=
  ⟨satCount (fun _ => false) F, fun _ => false, rfl⟩

private theorem satCount_set_bddAbove (F : CNF ℕ) :
    BddAbove {m : ℕ | ∃ σ : ℕ → Bool, satCount σ F = m} :=
  ⟨F.length, fun _ ⟨σ, hσ⟩ => hσ ▸ satCount_le_length σ F⟩

/-- Every assignment satisfies at most `maxSatOpt F` clauses of `F`. -/
theorem satCount_le_maxSatOpt (σ : ℕ → Bool) (F : CNF ℕ) : satCount σ F ≤ maxSatOpt F :=
  le_csSup (satCount_set_bddAbove F) ⟨σ, rfl⟩

/-- Every CNF formula has an optimal assignment attaining `maxSatOpt F`. -/
theorem exists_optimal_assignment (F : CNF ℕ) : ∃ σ : ℕ → Bool, IsOptimalAssignment F σ :=
  Nat.sSup_mem (satCount_set_nonempty F) (satCount_set_bddAbove F)

/-- `maxSatOpt F ≤ F.length`. -/
theorem maxSatOpt_le_length (F : CNF ℕ) : maxSatOpt F ≤ F.length :=
  csSup_le (satCount_set_nonempty F) fun _ ⟨σ, hσ⟩ => hσ ▸ satCount_le_length σ F

/-- `(F, k)` is a Yes-instance iff `k ≤ maxSatOpt F`. -/
theorem yesInstance_iff_le_maxSatOpt (F : CNF ℕ) (k : ℕ) :
    YesInstance F k ↔ k ≤ maxSatOpt F := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact hσ.trans (satCount_le_maxSatOpt σ F)
  · intro hk
    obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    exact ⟨σ, hk.trans hσ.symm.le⟩

/-- If `maxSatOpt F₁ = maxSatOpt F₂ + d`, then `(F₁, k)` is a Yes-instance iff `(F₂, k - d)` is. -/
theorem yesInstance_iff_of_maxSatOpt_eq_add {F₁ F₂ : CNF ℕ} {d : ℕ}
    (h : maxSatOpt F₁ = maxSatOpt F₂ + d) (k : ℕ) :
    YesInstance F₁ k ↔ YesInstance F₂ (k - d) := by
  rw [yesInstance_iff_le_maxSatOpt, yesInstance_iff_le_maxSatOpt, h, Nat.sub_le_iff_le_add]

theorem maxSatOpt_cleanCNF (F : CNF ℕ) : maxSatOpt (cleanCNF F) = maxSatOpt F := by
  unfold maxSatOpt
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, satCount_cleanCNF]

/-! ### Literal occurrences, variable degrees, and clause operations -/

/-- Number of clauses in `F` containing the literal `z`. -/
@[expose] def litOcc (F : CNF ℕ) (z : Literal ℕ) : ℕ :=
  F.countP (fun c => decide (z ∈ c))

/-- `z` is an `(i, j)`-literal in `F` if `z` appears in `i` clauses and `z.negate` in `j`. -/
@[expose] def IsIJLiteral (F : CNF ℕ) (z : Literal ℕ) (i j : ℕ) : Prop :=
  litOcc F z = i ∧ litOcc F z.negate = j

/-- Degree of variable `x` in `F`: total number of occurrences of `(x, true)` and `(x, false)`. -/
@[expose] def varDeg (F : CNF ℕ) (x : ℕ) : ℕ :=
  litOcc F (x, true) + litOcc F (x, false)

/-- Variable `x` is an `h`-variable in `F`. -/
@[expose] def IsDegVar (F : CNF ℕ) (x h : ℕ) : Prop :=
  varDeg F x = h

/-- Variable `x` is an `h⁺`-variable in `F`. -/
@[expose] def IsDegGeVar (F : CNF ℕ) (x h : ℕ) : Prop :=
  h ≤ varDeg F x

/-- Number of unit clauses `[z]` in `F`. -/
@[expose] def unitOcc (F : CNF ℕ) (z : Literal ℕ) : ℕ :=
  F.countP (fun c => decide (c = [z]))

/-- Total size (sum of clause lengths) of a CNF formula `F`. -/
@[expose] def formulaSize (F : CNF ℕ) : ℕ :=
  (F.map List.length).sum

/-- Resolution of two clauses `c₁` and `c₂`: their duplicate-free union. -/
@[expose] def resolvent (c₁ c₂ : Clause ℕ) : Clause ℕ :=
  (c₁ ++ c₂).eraseDups

theorem litOcc_nil (z : Literal ℕ) : litOcc [] z = 0 := rfl

theorem litOcc_cons (c : Clause ℕ) (F : CNF ℕ) (z : Literal ℕ) :
    litOcc (c :: F) z = (if z ∈ c then 1 else 0) + litOcc F z := by
  simp only [litOcc, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

theorem litOcc_append (F₁ F₂ : CNF ℕ) (z : Literal ℕ) :
    litOcc (F₁ ++ F₂) z = litOcc F₁ z + litOcc F₂ z := by
  simp only [litOcc, List.countP_append]

theorem litOcc_pos_iff (F : CNF ℕ) (z : Literal ℕ) :
    0 < litOcc F z ↔ ∃ c ∈ F, z ∈ c := by
  simp only [litOcc, List.countP_pos_iff, decide_eq_true_eq]

theorem litOcc_eq_zero_iff (F : CNF ℕ) (z : Literal ℕ) :
    litOcc F z = 0 ↔ ∀ c ∈ F, z ∉ c := by
  simp only [litOcc, List.countP_eq_zero, decide_eq_true_eq]

theorem varDeg_eq_litOcc_add_negate (F : CNF ℕ) (z : Literal ℕ) :
    varDeg F z.1 = litOcc F z + litOcc F z.negate := by
  rcases z with ⟨x, b⟩
  cases b
  · simp [varDeg, Std.Sat.Literal.negate, Nat.add_comm]
  · simp [varDeg, Std.Sat.Literal.negate]

theorem varDeg_pos_iff (F : CNF ℕ) (x : ℕ) :
    0 < varDeg F x ↔ x ∈ F.vars := by
  rw [varDeg, CNF.mem_vars]
  simp only [Nat.add_pos_iff_pos_or_pos, litOcc_pos_iff]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, hc, true, h⟩
    · exact ⟨c, hc, false, h⟩
  · rintro ⟨c, hc, b, h⟩
    cases b
    · exact Or.inr ⟨c, hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩

theorem eval_resolvent (σ : ℕ → Bool) (c₁ c₂ : Clause ℕ) :
    Clause.eval σ (resolvent c₁ c₂) = (Clause.eval σ c₁ || Clause.eval σ c₂) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff,
    Clause.eval_eq_true_iff]
  simp only [resolvent, List.mem_eraseDups, List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, hσ⟩
    · exact Or.inl ⟨l, hl, hσ⟩
    · exact Or.inr ⟨l, hl, hσ⟩
  · rintro (⟨l, hl, hσ⟩ | ⟨l, hl, hσ⟩)
    · exact ⟨l, Or.inl hl, hσ⟩
    · exact ⟨l, Or.inr hl, hσ⟩

theorem nodup_resolvent (c₁ c₂ : Clause ℕ) : (resolvent c₁ c₂).Nodup :=
  nodup_eraseDups_clause _

/-! ### Single-literal and multi-literal assignment -/

/-- Set literal `z` to `true` in `F`: remove clauses satisfied by `z`, erase `z.negate` from the
remaining clauses, and drop any clauses that become empty. -/
@[expose] def assignLit (F : CNF ℕ) (z : Literal ℕ) : CNF ℕ :=
  ((F.filter (fun c => decide (z ∉ c))).map (fun c => c.filter (· ≠ z.negate))).filter
    (fun c => !c.isEmpty)

/-- Sequentially assign every literal in `ls` to `true` in `F`. -/
@[expose] def assignLits (F : CNF ℕ) (ls : List (Literal ℕ)) : CNF ℕ :=
  ls.foldl assignLit F

/-- A list of literals is consistent if it contains no complementary pair `l` and `l.negate`. -/
@[expose] def ConsistentLits (ls : List (Literal ℕ)) : Prop :=
  ∀ l ∈ ls, l.negate ∉ ls

/-- Update an assignment `σ` so that literal `z` evaluates to `true`. -/
@[expose] def setLit (σ : ℕ → Bool) (z : Literal ℕ) : ℕ → Bool :=
  Function.update σ z.1 z.2

theorem assignLit_nil (z : Literal ℕ) : assignLit [] z = [] := rfl

theorem assignLit_cons (c : Clause ℕ) (F : CNF ℕ) (z : Literal ℕ) :
    assignLit (c :: F) z =
      if z ∈ c then assignLit F z
      else
        let c' := c.filter (· ≠ z.negate)
        if c'.isEmpty then assignLit F z else c' :: assignLit F z := by
  simp only [assignLit, List.filter_cons]
  by_cases hz : z ∈ c
  · simp [hz]
  · simp only [hz, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.filter_cons]
    cases (c.filter (· ≠ z.negate)).isEmpty <;> rfl

theorem assignLits_nil (F : CNF ℕ) : assignLits F [] = F := rfl

theorem assignLits_cons (F : CNF ℕ) (z : Literal ℕ) (ls : List (Literal ℕ)) :
    assignLits F (z :: ls) = assignLits (assignLit F z) ls := rfl

theorem eval_setLit_self (σ : ℕ → Bool) (z : Literal ℕ) :
    Literal.eval (setLit σ z) z = true := by
  simp [setLit, Literal.eval_eq_true_iff]

theorem eval_setLit_negate (σ : ℕ → Bool) (z : Literal ℕ) :
    Literal.eval (setLit σ z) z.negate = false := by
  rw [Literal.eval_negate, eval_setLit_self]; rfl

theorem setLit_eq_of_ne (σ : ℕ → Bool) {z : Literal ℕ} {v : ℕ} (hv : v ≠ z.1) :
    setLit σ z v = σ v := by
  simp [setLit, Function.update_of_ne hv]

theorem setLit_self_eq (σ : ℕ → Bool) {z : Literal ℕ} (h : Literal.eval σ z = true) :
    setLit σ z = σ := by
  funext v
  by_cases hv : v = z.1
  · subst hv
    rw [setLit, Function.update_self, ← (Literal.eval_eq_true_iff σ z).mp h]
  · exact setLit_eq_of_ne σ hv

/-- Updating `σ` to make `z` true decreases `satCount` by at most `litOcc F z.negate`. -/
theorem satCount_setLit_add_litOcc_negate (σ : ℕ → Bool) (F : CNF ℕ) (z : Literal ℕ) :
    satCount σ F ≤ satCount (setLit σ z) F + litOcc F z.negate := by
  induction F with
  | nil => simp [satCount, litOcc]
  | cons c F ih =>
    rw [satCount_cons, satCount_cons, litOcc_cons]
    by_cases hneg : z.negate ∈ c
    · simp only [hneg, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hneg, ↓reduceIte, Nat.zero_add]
      have hmono : (if c.eval σ = true then 1 else 0) ≤
          if c.eval (setLit σ z) = true then 1 else 0 := by
        by_cases hsat : c.eval σ = true
        · have hsat' : c.eval (setLit σ z) = true := by
            rw [Clause.eval_eq_true_iff] at hsat ⊢
            obtain ⟨l, hl, hσl⟩ := hsat
            refine ⟨l, hl, ?_⟩
            by_cases hv : l.1 = z.1
            · by_cases hb : l.2 = z.2
              · rw [hv, hb, setLit, Function.update_self]
              · have hlneg : l = z.negate := by
                  rcases l with ⟨v₁, b₁⟩
                  rcases z with ⟨v₂, b₂⟩
                  simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hv hb ⊢
                  exact ⟨hv, by cases b₁ <;> cases b₂ <;> simp_all⟩
                exact absurd (hlneg ▸ hl) hneg
            · rw [setLit_eq_of_ne σ hv, hσl]
          simp [hsat, hsat']
        · simp [hsat]
      omega

/-- Tighter flip inequality: if `c₀ ∈ F` is unsatisfied by `σ` and contains `z`, then flipping
`z` to `true` gains at least `1` and loses at most `litOcc F z.negate`. -/
theorem satCount_le_satCount_setLit_of_unsat {σ : ℕ → Bool} {F : CNF ℕ} {z : Literal ℕ}
    {c₀ : Clause ℕ} (hc₀ : c₀ ∈ F) (hz : z ∈ c₀) (hunsat : c₀.eval σ = false)
    (hocc : litOcc F z.negate ≤ 1) :
    satCount σ F ≤ satCount (setLit σ z) F := by
  obtain ⟨F₁, F₂, rfl⟩ := List.append_of_mem hc₀
  simp only [satCount_append, satCount_cons, litOcc_append, litOcc_cons] at hocc ⊢
  have hsat₀ : c₀.eval (setLit σ z) = true := by
    rw [Clause.eval_eq_true_iff]
    exact ⟨z, hz, by simp [setLit]⟩
  have h1 := satCount_setLit_add_litOcc_negate σ F₁ z
  have h2 := satCount_setLit_add_litOcc_negate σ F₂ z
  simp only [hunsat, Bool.false_eq_true, ↓reduceIte, hsat₀]
  omega

private theorem eval_filter_ne_negate (σ : ℕ → Bool) {c : Clause ℕ} {z : Literal ℕ} (hz : z ∉ c) :
    Clause.eval σ (c.filter (· ≠ z.negate)) = c.eval (setLit σ z) := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨hl, hne⟩, hσ⟩
    refine ⟨l, hl, ?_⟩
    by_cases hv : l.1 = z.1
    · by_cases hb : l.2 = z.2
      · exact absurd (Prod.ext hv hb ▸ hl) hz
      · exfalso
        apply hne
        rcases l with ⟨v₁, b₁⟩
        rcases z with ⟨v₂, b₂⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hv hb ⊢
        exact ⟨hv, by cases b₁ <;> cases b₂ <;> simp_all⟩
    · rw [setLit_eq_of_ne σ hv, hσ]
  · rintro ⟨l, hl, hσ⟩
    have hv : l.1 ≠ z.1 := by
      intro heq
      rw [heq, setLit, Function.update_self] at hσ
      exact hz (Prod.ext heq hσ.symm ▸ hl)
    have hne : l ≠ z.negate := fun heq => hv (by rw [heq]; rfl)
    rw [setLit_eq_of_ne σ hv] at hσ
    exact ⟨l, ⟨hl, hne⟩, hσ⟩

/-- Exact clause-count identity for `assignLit`: setting `z = true` satisfies `litOcc F z` clauses
and reduces the remaining formula to `assignLit F z`. -/
theorem satCount_assignLit (σ : ℕ → Bool) (F : CNF ℕ) (z : Literal ℕ) :
    satCount σ (assignLit F z) + litOcc F z = satCount (setLit σ z) F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [assignLit_cons, satCount_cons, litOcc_cons]
    by_cases hz : z ∈ c
    · have hsat : c.eval (setLit σ z) = true := by
        rw [Clause.eval_eq_true_iff]
        exact ⟨z, hz, by simp [setLit]⟩
      simp only [hz, ↓reduceIte, hsat]
      omega
    · have heval := eval_filter_ne_negate σ hz
      simp only [hz, ↓reduceIte]
      cases hempty : (c.filter (· ≠ z.negate)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, satCount_cons, heval]
        omega
      · have hnil : c.filter (· ≠ z.negate) = [] := List.isEmpty_iff.mp hempty
        have hfalse : c.eval (setLit σ z) = false := by
          rw [← heval, hnil, Clause.eval_nil]
        simp only [↓reduceIte, hfalse, Bool.false_eq_true]
        omega

/-- `assignLit` preserves well-formedness. -/
theorem wellFormedCNF_assignLit {F : CNF ℕ} (hF : WellFormedCNF F) (z : Literal ℕ) :
    WellFormedCNF (assignLit F z) := by
  intro c hc
  simp only [assignLit, List.mem_filter, List.mem_map, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hc
  obtain ⟨⟨c₀, ⟨hc₀, _⟩, rfl⟩, hne⟩ := hc
  exact ⟨(hF c₀ hc₀).1.filter _, hne⟩

/-- Every clause in `assignLit F z` is obtained from a clause in `F` not containing `z` by removing
`z.negate`. -/
theorem mem_assignLit_iff {F : CNF ℕ} {z : Literal ℕ} {c : Clause ℕ} :
    c ∈ assignLit F z ↔
      c ≠ [] ∧ ∃ c₀ ∈ F, z ∉ c₀ ∧ c = c₀.filter (· ≠ z.negate) := by
  simp only [assignLit, List.mem_filter, List.mem_map, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨c₀, ⟨hc₀, hz⟩, rfl⟩, hne⟩
    exact ⟨hne, c₀, hc₀, hz, rfl⟩
  · rintro ⟨hne, c₀, hc₀, hz, rfl⟩
    exact ⟨⟨c₀, ⟨hc₀, hz⟩, rfl⟩, hne⟩

/-- Literal `z` and `z.negate` no longer appear in `assignLit F z`. -/
theorem litOcc_assignLit_self (F : CNF ℕ) (z : Literal ℕ) :
    litOcc (assignLit F z) z = 0 := by
  rw [litOcc_eq_zero_iff]
  intro c hc
  obtain ⟨_, c₀, _, hz, rfl⟩ := mem_assignLit_iff.mp hc
  exact fun hmem => hz (List.mem_filter.mp hmem).1

theorem litOcc_assignLit_negate (F : CNF ℕ) (z : Literal ℕ) :
    litOcc (assignLit F z) z.negate = 0 := by
  rw [litOcc_eq_zero_iff]
  intro c hc
  obtain ⟨_, c₀, _, _, rfl⟩ := mem_assignLit_iff.mp hc
  simp [List.mem_filter]

/-- `assignLit` never increases the occurrence count of any literal `w`. -/
theorem litOcc_assignLit_le (F : CNF ℕ) (z w : Literal ℕ) :
    litOcc (assignLit F z) w ≤ litOcc F w := by
  induction F with
  | nil => simp [assignLit, litOcc]
  | cons c F ih =>
    rw [assignLit_cons, litOcc_cons]
    by_cases hz : z ∈ c
    · simp only [hz, ↓reduceIte]
      omega
    · simp only [hz, ↓reduceIte]
      cases hempty : (c.filter (· ≠ z.negate)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons]
        have hsub : (if w ∈ c.filter (· ≠ z.negate) then 1 else 0) ≤ if w ∈ c then 1 else 0 := by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (List.mem_filter.mp h1).1 h2
          · omega
          · exact le_rfl
        omega
      · simp only [↓reduceIte]
        omega

/-- `assignLit` never increases variable degrees. -/
theorem varDeg_assignLit_le (F : CNF ℕ) (z : Literal ℕ) (x : ℕ) :
    varDeg (assignLit F z) x ≤ varDeg F x :=
  Nat.add_le_add (litOcc_assignLit_le F z (x, true)) (litOcc_assignLit_le F z (x, false))

/-- `assignLit` decreases formula length by at least `litOcc F z`. -/
theorem length_assignLit_le (F : CNF ℕ) (z : Literal ℕ) :
    (assignLit F z).length + litOcc F z ≤ F.length := by
  induction F with
  | nil => simp [assignLit, litOcc]
  | cons c F ih =>
    rw [assignLit_cons, litOcc_cons, List.length_cons]
    by_cases hz : z ∈ c
    · simp only [hz, ↓reduceIte]
      omega
    · simp only [hz, ↓reduceIte]
      cases (c.filter (· ≠ z.negate)).isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

/-- `maxSatOpt (assignLit F z) + litOcc F z ≤ maxSatOpt F`. -/
theorem maxSatOpt_assignLit_add_le (F : CNF ℕ) (z : Literal ℕ) :
    maxSatOpt (assignLit F z) + litOcc F z ≤ maxSatOpt F := by
  obtain ⟨σ, hσ⟩ := exists_optimal_assignment (assignLit F z)
  rw [← hσ, satCount_assignLit]
  exact satCount_le_maxSatOpt (setLit σ z) F

/-- Exact characterization of `YesInstance (assignLit F z) (k - litOcc F z)`. -/
theorem yesInstance_assignLit_iff (F : CNF ℕ) (z : Literal ℕ) (k : ℕ) :
    YesInstance (assignLit F z) (k - litOcc F z) ↔
      ∃ σ : ℕ → Bool, Literal.eval σ z = true ∧ k ≤ satCount σ F := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨setLit σ z, eval_setLit_self σ z, ?_⟩
    rw [← satCount_assignLit]
    omega
  · rintro ⟨σ, hz, hσ⟩
    refine ⟨σ, ?_⟩
    have hsat := satCount_assignLit σ F z
    rw [setLit_self_eq σ hz] at hsat
    omega

/-- Number of clauses in `F` satisfied by setting all literals in `ls` to `true`. -/
@[expose] def satByLits (F : CNF ℕ) (ls : List (Literal ℕ)) : ℕ :=
  F.countP (fun c => ls.any (fun l => decide (l ∈ c)))

theorem satByLits_nil (F : CNF ℕ) : satByLits F [] = 0 := by
  simp [satByLits]

/-- Exact `satByLits` step when `z.negate ∉ ls` (guaranteed by `ConsistentLits (z :: ls)`). -/
theorem satByLits_cons_of_notMem {F : CNF ℕ} {z : Literal ℕ} {ls : List (Literal ℕ)}
    (hneg : z.negate ∉ ls) :
    satByLits F (z :: ls) = litOcc F z + satByLits (assignLit F z) ls := by
  induction F with
  | nil => simp [satByLits, litOcc, assignLit]
  | cons c F ih =>
    rw [assignLit_cons, litOcc_cons]
    simp only [satByLits, List.countP_cons, List.any_cons] at ih ⊢
    by_cases hz : z ∈ c
    · simp only [hz, decide_true, Bool.true_or, ↓reduceIte]
      omega
    · simp only [hz, decide_false, Bool.false_or, ↓reduceIte]
      have hany : ls.any (fun l => decide (l ∈ c.filter (· ≠ z.negate))) =
          ls.any (fun l => decide (l ∈ c)) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        simp only [decide_eq_true_eq, List.mem_filter]
        constructor
        · rintro ⟨l, hl, hlc, _⟩; exact ⟨l, hl, hlc⟩
        · rintro ⟨l, hl, hlc⟩
          exact ⟨l, hl, hlc, fun heq => hneg (heq ▸ hl)⟩
      cases hempty : (c.filter (· ≠ z.negate)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, hany]
        omega
      · have hnil : c.filter (· ≠ z.negate) = [] := List.isEmpty_iff.mp hempty
        have hfalse : ls.any (fun l => decide (l ∈ c)) = false := by
          rw [← hany, hnil]
          simp
        simp only [↓reduceIte, hfalse, Bool.false_eq_true]
        omega

/-- `ConsistentLits` is preserved on tails. -/
theorem ConsistentLits.tail {z : Literal ℕ} {ls : List (Literal ℕ)}
    (h : ConsistentLits (z :: ls)) : ConsistentLits ls :=
  fun l hl hneg => h l (List.mem_cons_of_mem _ hl) (List.mem_cons_of_mem _ hneg)

theorem satCount_assignLits (F : CNF ℕ) {ls : List (Literal ℕ)} (hcons : ConsistentLits ls)
    (σ : ℕ → Bool) :
    satCount σ (assignLits F ls) + satByLits F ls =
      satCount (ls.foldr (fun l τ => setLit τ l) σ) F := by
  induction ls generalizing F with
  | nil => simp [assignLits, satByLits]
  | cons z ls ih =>
    have hneg : z.negate ∉ ls := fun hm =>
      hcons z List.mem_cons_self (List.mem_cons_of_mem _ hm)
    rw [assignLits_cons, List.foldr_cons, satByLits_cons_of_notMem hneg]
    have hih := ih (assignLit F z) hcons.tail
    have hstep := satCount_assignLit (ls.foldr (fun l τ => setLit τ l) σ) F z
    omega

theorem eval_foldr_setLit {ls : List (Literal ℕ)} (hcons : ConsistentLits ls) (σ : ℕ → Bool)
    {l : Literal ℕ} (hl : l ∈ ls) :
    Literal.eval (ls.foldr (fun z τ => setLit τ z) σ) l = true := by
  induction ls with
  | nil => cases hl
  | cons z ls ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact eval_setLit_self _ _
    · by_cases hv : l.1 = z.1
      · have hbe : l.2 = z.2 := by
          by_contra hne
          have hlneg : l = z.negate := by
            rcases l with ⟨v₁, b₁⟩
            rcases z with ⟨v₂, b₂⟩
            simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hv hne ⊢
            exact ⟨hv, by cases b₁ <;> cases b₂ <;> simp_all⟩
          exact hcons z List.mem_cons_self (List.mem_cons_of_mem _ (hlneg ▸ hl'))
        have heq : l = z := Prod.ext hv hbe
        subst heq
        exact eval_setLit_self _ _
      · rw [Literal.eval_eq_true_iff, setLit_eq_of_ne _ hv, ← Literal.eval_eq_true_iff]
        exact ih hcons.tail hl'

theorem foldr_setLit_eq_of_eval {ls : List (Literal ℕ)} {σ : ℕ → Bool}
    (h : ∀ l ∈ ls, Literal.eval σ l = true) :
    ls.foldr (fun z τ => setLit τ z) σ = σ := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    simp only [List.foldr_cons]
    rw [ih fun l hl => h l (List.mem_cons_of_mem _ hl)]
    exact setLit_self_eq σ (h z List.mem_cons_self)

/-- Exact characterization of `YesInstance (assignLits F ls) (k - satByLits F ls)` for any
consistent list of literals `ls`. -/
theorem yesInstance_assignLits_iff (F : CNF ℕ) {ls : List (Literal ℕ)} (hcons : ConsistentLits ls)
    (k : ℕ) :
    YesInstance (assignLits F ls) (k - satByLits F ls) ↔
      ∃ σ : ℕ → Bool, (∀ l ∈ ls, Literal.eval σ l = true) ∧ k ≤ satCount σ F := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨ls.foldr (fun z τ => setLit τ z) σ, fun l hl => eval_foldr_setLit hcons σ hl, ?_⟩
    rw [← satCount_assignLits F hcons σ]
    omega
  · rintro ⟨σ, hls, hσ⟩
    refine ⟨σ, ?_⟩
    have hsat := satCount_assignLits F hcons σ
    rw [foldr_setLit_eq_of_eval hls] at hsat
    omega

theorem wellFormedCNF_assignLits {F : CNF ℕ} (hF : WellFormedCNF F) (ls : List (Literal ℕ)) :
    WellFormedCNF (assignLits F ls) := by
  induction ls generalizing F with
  | nil => exact hF
  | cons z ls ih => exact ih (wellFormedCNF_assignLit hF z)

theorem litOcc_assignLits_le (F : CNF ℕ) (ls : List (Literal ℕ)) (w : Literal ℕ) :
    litOcc (assignLits F ls) w ≤ litOcc F w := by
  induction ls generalizing F with
  | nil => exact le_rfl
  | cons z ls ih => exact (ih (assignLit F z)).trans (litOcc_assignLit_le F z w)

theorem varDeg_assignLits_le (F : CNF ℕ) (ls : List (Literal ℕ)) (x : ℕ) :
    varDeg (assignLits F ls) x ≤ varDeg F x :=
  Nat.add_le_add (litOcc_assignLits_le F ls (x, true)) (litOcc_assignLits_le F ls (x, false))

/-! ### Branching vectors and branching complexity `ρ(t)` -/

/-- A branching vector `t` is valid if it is nonempty and every parameter drop is positive. -/
@[expose] def ValidBranchVec (t : List ℕ) : Prop :=
  t ≠ [] ∧ ∀ d ∈ t, 0 < d

instance (t : List ℕ) : Decidable (ValidBranchVec t) :=
  inferInstanceAs (Decidable (t ≠ [] ∧ ∀ d ∈ t, 0 < d))

theorem continuousOn_charSum (t : List ℕ) : ContinuousOn (charSum t) (Set.Ioi (0 : ℝ)) := by
  induction t with
  | nil =>
    have heq : charSum [] = fun _ : ℝ => (0 : ℝ) := funext charSum_nil
    rw [heq]
    exact continuousOn_const
  | cons d t ih =>
    have hterm : ContinuousOn (fun r : ℝ => r ^ (-(d : ℝ))) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ne_of_gt hx)
    have heq : charSum (d :: t) = fun r => r ^ (-(d : ℝ)) + charSum t r :=
      funext (charSum_cons d t)
    rw [heq]
    exact hterm.add ih

theorem strictAntiOn_charSum {t : List ℕ} (ht : ValidBranchVec t) :
    StrictAntiOn (charSum t) (Set.Ioi (0 : ℝ)) := by
  rcases ht with ⟨hne, hpos⟩
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [charSum_eq_sum_inv_pow t hr₁.le, charSum_eq_sum_inv_pow t hr₂.le]
  have hinv : r₂⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁ hlt
  have hinv_nonneg : 0 ≤ r₂⁻¹ := inv_nonneg.mpr hr₂.le
  induction t with
  | nil => exact absurd rfl hne
  | cons d t ih =>
    have hd : 0 < d := hpos d List.mem_cons_self
    have hpow : (r₂⁻¹) ^ d < (r₁⁻¹) ^ d :=
      pow_lt_pow_left₀ hinv hinv_nonneg hd.ne'
    simp only [List.map_cons, List.sum_cons]
    cases t with
    | nil => simpa using hpow
    | cons d' t' =>
      have hrest := ih (List.cons_ne_nil _ _) fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      linarith

theorem charSum_one (t : List ℕ) : charSum t 1 = (t.length : ℝ) := by
  induction t with
  | nil => simp [charSum]
  | cons d t ih =>
    rw [charSum_cons, Real.one_rpow, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

theorem charSum_le_of_pos {t : List ℕ} (hpos : ∀ d ∈ t, 0 < d) {r : ℝ} (hr : 1 ≤ r) :
    charSum t r ≤ (t.length : ℝ) * r⁻¹ := by
  rw [charSum_eq_sum_inv_pow t (by linarith)]
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hinv_nonneg : 0 ≤ r⁻¹ := by positivity
  induction t with
  | nil => simp
  | cons d t ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hpow : (r⁻¹) ^ d ≤ r⁻¹ := by
      calc (r⁻¹) ^ d ≤ (r⁻¹) ^ 1 := pow_le_pow_of_le_one hinv_nonneg hinv_le hd
        _ = r⁻¹ := pow_one _
    have hrest := ih fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Existence and uniqueness of the positive root `ρ(t) ≥ 1` of `charSum t r = 1`. -/
theorem existsUnique_branchingRoot {t : List ℕ} (ht : ValidBranchVec t) :
    ∃! r : ℝ, 1 ≤ r ∧ charSum t r = 1 := by
  have hlen : 1 ≤ t.length := List.length_pos_iff.mpr ht.1
  set M : ℝ := (t.length : ℝ) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ t.length := by exact_mod_cast hlen
    linarith
  have h1 : (1 : ℝ) ≤ charSum t 1 := by
    rw [charSum_one]; exact_mod_cast hlen
  have hM : charSum t M ≤ 1 := by
    refine (charSum_le_of_pos ht.2 hM1).trans ?_
    have hMpos : 0 < M := by linarith
    rw [mul_inv_le_iff₀ hMpos, one_mul]
    linarith
  have hcont : ContinuousOn (charSum t) (Set.Icc 1 M) :=
    (continuousOn_charSum t).mono fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hmem : (1 : ℝ) ∈ Set.Icc (charSum t M) (charSum t 1) := ⟨hM, h1⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hM1 hcont hmem
  refine ⟨r, ⟨hr_mem.1, hr_eq⟩, fun r' ⟨hr'1, hr'_eq⟩ => ?_⟩
  have hstrict := strictAntiOn_charSum ht
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_mem.1
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one hr'1
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · exact absurd (hr'_eq.trans hr_eq.symm) (ne_of_gt (hstrict hr'_pos hr_pos hlt))
  · exact heq
  · exact absurd (hr'_eq.trans hr_eq.symm) (ne_of_lt (hstrict hr_pos hr'_pos hgt))

/-- The branching complexity `ρ(t)` of a branching vector `t`: the unique real root `≥ 1` of
`∑_{d ∈ t} r ^ (-d) = 1` (defaulting to `1` on invalid vectors). -/
noncomputable def branchingRoot (t : List ℕ) : ℝ :=
  if h : ValidBranchVec t then (existsUnique_branchingRoot h).exists.choose else 1

theorem one_le_branchingRoot (t : List ℕ) : 1 ≤ branchingRoot t := by
  unfold branchingRoot
  split_ifs with h
  · exact (existsUnique_branchingRoot h).exists.choose_spec.1
  · exact le_rfl

theorem charSum_branchingRoot {t : List ℕ} (ht : ValidBranchVec t) :
    charSum t (branchingRoot t) = 1 := by
  simp only [branchingRoot, ht, ↓reduceDIte]
  exact (existsUnique_branchingRoot ht).exists.choose_spec.2

theorem branchingRoot_eq_of_charSum_eq_one {t : List ℕ} (ht : ValidBranchVec t) {r : ℝ}
    (hr : 1 ≤ r) (hchar : charSum t r = 1) :
    branchingRoot t = r :=
  ((existsUnique_branchingRoot ht).unique ⟨one_le_branchingRoot t, charSum_branchingRoot ht⟩
    ⟨hr, hchar⟩)

theorem one_lt_branchingRoot {t : List ℕ} (ht : ValidBranchVec t) (h2 : 2 ≤ t.length) :
    1 < branchingRoot t := by
  have hge := one_le_branchingRoot t
  rcases hge.eq_or_lt with heq | hlt
  · exfalso
    have h1 := charSum_branchingRoot ht
    rw [← heq, charSum_one] at h1
    have h2r : (2 : ℝ) ≤ t.length := by exact_mod_cast h2
    linarith
  · exact hlt

/-- For `r > 0`, `ρ(t) ≤ r ↔ charSum t r ≤ 1`. -/
theorem branchingRoot_le_iff {t : List ℕ} (ht : ValidBranchVec t) {r : ℝ} (hr : 0 < r) :
    branchingRoot t ≤ r ↔ charSum t r ≤ 1 := by
  have hρ_pos : 0 < branchingRoot t := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot t)
  have hstrict := strictAntiOn_charSum ht
  constructor
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact (charSum_branchingRoot ht).le
    · exact (hstrict hρ_pos hr hlt).le.trans (charSum_branchingRoot ht).le
  · intro hle
    by_contra hnot
    push Not at hnot
    have := hstrict hr hρ_pos hnot
    rw [charSum_branchingRoot ht] at this
    linarith

/-- For `r > 0`, `ρ(t) < r ↔ charSum t r < 1`. -/
theorem branchingRoot_lt_iff {t : List ℕ} (ht : ValidBranchVec t) {r : ℝ} (hr : 0 < r) :
    branchingRoot t < r ↔ charSum t r < 1 := by
  have hρ_pos : 0 < branchingRoot t := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot t)
  have hstrict := strictAntiOn_charSum ht
  constructor
  · intro hlt
    exact (hstrict hρ_pos hr hlt).trans_eq (charSum_branchingRoot ht)
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases hnot.eq_or_lt with rfl | hgt
    · rw [charSum_branchingRoot ht] at hlt; exact lt_irrefl _ hlt
    · have := hstrict hr hρ_pos hgt
      rw [charSum_branchingRoot ht] at this
      linarith

/-- A `t₁`-branching is not inferior to a `t₂`-branching iff `ρ(t₁) ≤ ρ(t₂)`. -/
@[expose] def NotInferior (t₁ t₂ : List ℕ) : Prop :=
  branchingRoot t₁ ≤ branchingRoot t₂

private theorem sum_pow_le_of_forall₂ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t₁ t₂ : List ℕ} (hle : List.Forall₂ (· ≤ ·) t₁ t₂) :
    (t₂.map fun d => q ^ d).sum ≤ (t₁.map fun d => q ^ d).sum := by
  induction hle with
  | nil => exact le_rfl
  | cons hab _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [pow_le_pow_of_le_one hq0 hq1 hab]

private theorem sum_pow_lt_of_forall₂ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t₁ t₂ : List ℕ} (hle : List.Forall₂ (· ≤ ·) t₁ t₂)
    (i : ℕ) (h1 : i < t₁.length) (h2 : i < t₂.length) (hilt : t₁[i] < t₂[i]) :
    (t₂.map fun d => q ^ d).sum < (t₁.map fun d => q ^ d).sum := by
  induction hle generalizing i with
  | nil => simp at h1
  | cons hab hrest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hilt
      have hlt := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hilt
      have hle' := sum_pow_le_of_forall₂ hq0.le hq1.le hrest
      linarith
    | succ j =>
      simp only [List.getElem_cons_succ, List.length_cons] at h1 h2 hilt
      have hpow := pow_le_pow_of_le_one hq0.le hq1.le hab
      have hlt := ih j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hilt
      linarith

/-- Section 2 monotonicity: larger parameter drops never worsen branching complexity. -/
theorem branchingRoot_le_of_forall₂ {t₁ t₂ : List ℕ}
    (ht₁ : ValidBranchVec t₁) (ht₂ : ValidBranchVec t₂)
    (hle : List.Forall₂ (· ≤ ·) t₁ t₂) :
    branchingRoot t₂ ≤ branchingRoot t₁ := by
  have hρ1 : 1 ≤ branchingRoot t₁ := one_le_branchingRoot t₁
  have hρ1_pos : 0 < branchingRoot t₁ := by linarith
  rw [branchingRoot_le_iff ht₂ hρ1_pos, ← charSum_branchingRoot ht₁,
    charSum_eq_sum_inv_pow t₂ hρ1_pos.le, charSum_eq_sum_inv_pow t₁ hρ1_pos.le]
  exact sum_pow_le_of_forall₂ (by positivity) (inv_le_one_of_one_le₀ hρ1) hle

/-- Section 2 bullet 1: strictly larger parameter drops strictly improve branching complexity
when there are at least 2 branches. -/
theorem branchingRoot_lt_of_forall₂_exists_lt {t₁ t₂ : List ℕ}
    (ht₁ : ValidBranchVec t₁) (ht₂ : ValidBranchVec t₂) (h2 : 2 ≤ t₁.length)
    (hle : List.Forall₂ (· ≤ ·) t₁ t₂)
    (hstrict : ∃ i, ∃ (h1 : i < t₁.length) (h2' : i < t₂.length), t₁[i] < t₂[i]) :
    branchingRoot t₂ < branchingRoot t₁ := by
  have hρ1_gt : 1 < branchingRoot t₁ := one_lt_branchingRoot ht₁ h2
  have hρ1_pos : 0 < branchingRoot t₁ := by linarith
  rw [branchingRoot_lt_iff ht₂ hρ1_pos, ← charSum_branchingRoot ht₁,
    charSum_eq_sum_inv_pow t₂ hρ1_pos.le, charSum_eq_sum_inv_pow t₁ hρ1_pos.le]
  obtain ⟨i, hi1, hi2, hilt⟩ := hstrict
  exact sum_pow_lt_of_forall₂ (by positivity) (inv_lt_one_of_one_lt₀ hρ1_gt) hle i hi1 hi2 hilt

/-- Section 2 bullet 2: among 2-branch vectors with equal sum, a more balanced vector has strictly
smaller branching complexity. -/
theorem branchingRoot_lt_of_unbalanced {d₁ d₂ d₁' d₂' : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₁' : 0 < d₁') (hd₂' : 0 < d₂')
    (hsum : d₁ + d₂ = d₁' + d₂') (hmax : max d₁' d₂' < max d₁ d₂) :
    branchingRoot [d₁', d₂'] < branchingRoot [d₁, d₂] := by
  have ht : ValidBranchVec [d₁, d₂] := ⟨by simp, by simp [hd₁, hd₂]⟩
  have ht' : ValidBranchVec [d₁', d₂'] := ⟨by simp, by simp [hd₁', hd₂']⟩
  have hρ_gt : 1 < branchingRoot [d₁, d₂] := one_lt_branchingRoot ht (by simp)
  have hρ_pos : 0 < branchingRoot [d₁, d₂] := by linarith
  rw [branchingRoot_lt_iff ht' hρ_pos, ← charSum_branchingRoot ht,
    charSum_eq_sum_inv_pow [d₁', d₂'] hρ_pos.le, charSum_eq_sum_inv_pow [d₁, d₂] hρ_pos.le]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set q : ℝ := (branchingRoot [d₁, d₂])⁻¹
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ hρ_gt
  set a : ℕ := min d₁ d₂
  set b : ℕ := max d₁ d₂
  set a' : ℕ := min d₁' d₂'
  set b' : ℕ := max d₁' d₂'
  have hab : q ^ d₁ + q ^ d₂ = q ^ a + q ^ b := by
    by_cases h : d₁ ≤ d₂
    · simp [a, b, min_eq_left h, max_eq_right h]
    · simp [a, b, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h), add_comm]
  have hab' : q ^ d₁' + q ^ d₂' = q ^ a' + q ^ b' := by
    by_cases h : d₁' ≤ d₂'
    · simp [a', b', min_eq_left h, max_eq_right h]
    · simp [a', b', min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h), add_comm]
  rw [hab, hab']
  have h1 : a < a' := by omega
  have h3 : b' < b := hmax
  have hdiff : b - b' = a' - a := by omega
  have hpow1 : q ^ a' = q ^ a * q ^ (a' - a) := by
    rw [← pow_add, Nat.add_sub_of_le h1.le]
  have hpow2 : q ^ b = q ^ b' * q ^ (a' - a) := by
    rw [← hdiff, ← pow_add, Nat.add_sub_of_le h3.le]
  have hpos_fac : 0 < 1 - q ^ (a' - a) := by
    have : q ^ (a' - a) < 1 := pow_lt_one₀ hq_pos.le hq_lt (by omega)
    linarith
  have hqa : q ^ b' < q ^ a := pow_lt_pow_right_of_lt_one₀ hq_pos hq_lt (by omega)
  nlinarith

/-! ### Exact plastic-number identities and concrete branching complexity bounds -/

/-- Exact dyadic base `21705 / 16384 = 1.32476806640625`, strictly between `ρ(3, 2)` and `1.3248`.
-/
@[expose] noncomputable def mainBase : ℝ := 21705 / 16384

theorem one_lt_mainBase : 1 < mainBase := by
  unfold mainBase; norm_num

theorem mainBase_lt_bound : mainBase < 1.3248 := by
  unfold mainBase; norm_num

theorem validBranchVec_three_two : ValidBranchVec [3, 2] := ⟨by simp, by simp⟩
theorem validBranchVec_five_one : ValidBranchVec [5, 1] := ⟨by simp, by simp⟩
theorem validBranchVec_eight_four_two : ValidBranchVec [8, 4, 2] := ⟨by simp, by simp⟩
theorem validBranchVec_six_five_two : ValidBranchVec [6, 5, 2] := ⟨by simp, by simp⟩
theorem validBranchVec_five_four_three : ValidBranchVec [5, 4, 3] := ⟨by simp, by simp⟩
theorem validBranchVec_six_one : ValidBranchVec [6, 1] := ⟨by simp, by simp⟩
theorem validBranchVec_four_two : ValidBranchVec [4, 2] := ⟨by simp, by simp⟩
theorem validBranchVec_three_three : ValidBranchVec [3, 3] := ⟨by simp, by simp⟩
theorem validBranchVec_five_six_three : ValidBranchVec [5, 6, 3] := ⟨by simp, by simp⟩
theorem validBranchVec_br13 : ValidBranchVec [10, 5, 6, 10, 5, 6] := ⟨by simp, by simp⟩

/-- At `r = ρ(3, 2)`, `r⁻¹ ^ 3 + r⁻¹ ^ 2 = 1`. -/
theorem plastic_inv_eq :
    (branchingRoot [3, 2])⁻¹ ^ 3 + (branchingRoot [3, 2])⁻¹ ^ 2 = 1 := by
  have h := charSum_branchingRoot validBranchVec_three_two
  have hpos : 0 ≤ branchingRoot [3, 2] := (one_le_branchingRoot _).trans' zero_le_one
  rw [charSum_eq_sum_inv_pow [3, 2] hpos] at h
  simpa using h

/-- `ρ(5, 1) = ρ(3, 2)`. -/
theorem branchingRoot_five_one : branchingRoot [5, 1] = branchingRoot [3, 2] := by
  set r := branchingRoot [3, 2]
  have hr1 : 1 ≤ r := one_le_branchingRoot [3, 2]
  have hr0 : 0 < r := by linarith
  refine branchingRoot_eq_of_charSum_eq_one validBranchVec_five_one hr1 ?_
  rw [charSum_eq_sum_inv_pow [5, 1] hr0.le]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_one]
  set q := r⁻¹
  have hq : q ^ 3 + q ^ 2 = 1 := plastic_inv_eq
  calc q ^ 5 + q = (q ^ 3 + q ^ 2 - 1) * (q ^ 2 - q + 1) + 1 := by ring
    _ = 1 := by rw [hq]; ring

/-- `ρ(8, 4, 2) = ρ(3, 2)`. -/
theorem branchingRoot_eight_four_two : branchingRoot [8, 4, 2] = branchingRoot [3, 2] := by
  set r := branchingRoot [3, 2]
  have hr1 : 1 ≤ r := one_le_branchingRoot [3, 2]
  have hr0 : 0 < r := by linarith
  refine branchingRoot_eq_of_charSum_eq_one validBranchVec_eight_four_two hr1 ?_
  rw [charSum_eq_sum_inv_pow [8, 4, 2] hr0.le]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set q := r⁻¹
  have hq : q ^ 3 + q ^ 2 = 1 := plastic_inv_eq
  have h51 : q ^ 5 + q = 1 := by
    calc q ^ 5 + q = (q ^ 3 + q ^ 2 - 1) * (q ^ 2 - q + 1) + 1 := by ring
      _ = 1 := by rw [hq]; ring
  calc q ^ 8 + (q ^ 4 + q ^ 2) = q ^ 3 * (q ^ 5 + q) + q ^ 2 := by ring
    _ = q ^ 3 * 1 + q ^ 2 := by rw [h51]
    _ = 1 := by linarith

/-- `ρ(6, 5, 2) = ρ(3, 2)`. -/
theorem branchingRoot_six_five_two : branchingRoot [6, 5, 2] = branchingRoot [3, 2] := by
  set r := branchingRoot [3, 2]
  have hr1 : 1 ≤ r := one_le_branchingRoot [3, 2]
  have hr0 : 0 < r := by linarith
  refine branchingRoot_eq_of_charSum_eq_one validBranchVec_six_five_two hr1 ?_
  rw [charSum_eq_sum_inv_pow [6, 5, 2] hr0.le]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set q := r⁻¹
  have hq : q ^ 3 + q ^ 2 = 1 := plastic_inv_eq
  calc q ^ 6 + (q ^ 5 + q ^ 2) = q ^ 3 * (q ^ 3 + q ^ 2) + q ^ 2 := by ring
    _ = q ^ 3 * 1 + q ^ 2 := by rw [hq]
    _ = 1 := by linarith

/-- `ρ(5, 4, 3) = ρ(3, 2)`. -/
theorem branchingRoot_five_four_three : branchingRoot [5, 4, 3] = branchingRoot [3, 2] := by
  set r := branchingRoot [3, 2]
  have hr1 : 1 ≤ r := one_le_branchingRoot [3, 2]
  have hr0 : 0 < r := by linarith
  refine branchingRoot_eq_of_charSum_eq_one validBranchVec_five_four_three hr1 ?_
  rw [charSum_eq_sum_inv_pow [5, 4, 3] hr0.le]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set q := r⁻¹
  have hq : q ^ 3 + q ^ 2 = 1 := plastic_inv_eq
  calc q ^ 5 + (q ^ 4 + q ^ 3) = q ^ 2 * (q ^ 3 + q ^ 2) + q ^ 3 := by ring
    _ = q ^ 2 * 1 + q ^ 3 := by rw [hq]
    _ = 1 := by linarith

/-- `charSum [3, 2] mainBase < 1`, so `ρ(3, 2) < mainBase < 1.3248`. -/
theorem charSum_three_two_mainBase_lt : charSum [3, 2] mainBase < 1 := by
  rw [charSum_eq_sum_inv_pow [3, 2] (by linarith [one_lt_mainBase])]
  unfold mainBase
  norm_num

theorem branchingRoot_three_two_lt_mainBase : branchingRoot [3, 2] < mainBase :=
  (branchingRoot_lt_iff validBranchVec_three_two (by linarith [one_lt_mainBase])).mpr
    charSum_three_two_mainBase_lt

theorem branchingRoot_three_two_lt : branchingRoot [3, 2] < 1.3248 :=
  branchingRoot_three_two_lt_mainBase.trans mainBase_lt_bound

/-- `1.2851 < ρ(6, 1) < 1.2852 < ρ(3, 2)`. -/
theorem branchingRoot_six_one_lt : branchingRoot [6, 1] < 1.2852 := by
  rw [branchingRoot_lt_iff validBranchVec_six_one (by norm_num),
    charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
  norm_num

theorem lt_branchingRoot_six_one : (1.2851 : ℝ) < branchingRoot [6, 1] := by
  by_contra hnot
  push Not at hnot
  have hle := (branchingRoot_le_iff validBranchVec_six_one (by norm_num)).mp hnot
  rw [charSum_eq_sum_inv_pow [6, 1] (by norm_num)] at hle
  norm_num at hle

theorem lt_branchingRoot_three_two : (1.3247 : ℝ) < branchingRoot [3, 2] := by
  by_contra hnot
  push Not at hnot
  have hle := (branchingRoot_le_iff validBranchVec_three_two (by norm_num)).mp hnot
  rw [charSum_eq_sum_inv_pow [3, 2] (by norm_num)] at hle
  norm_num at hle

theorem branchingRoot_six_one_lt_three_two :
    branchingRoot [6, 1] < branchingRoot [3, 2] :=
  branchingRoot_six_one_lt.trans (by linarith [lt_branchingRoot_three_two])

theorem branchingRoot_four_two_lt_six_one :
    branchingRoot [4, 2] < branchingRoot [6, 1] := by
  have hlt : branchingRoot [4, 2] < 1.2851 := by
    rw [branchingRoot_lt_iff validBranchVec_four_two (by norm_num),
      charSum_eq_sum_inv_pow [4, 2] (by norm_num)]
    norm_num
  exact hlt.trans lt_branchingRoot_six_one

theorem branchingRoot_three_three_lt_six_one :
    branchingRoot [3, 3] < branchingRoot [6, 1] := by
  have hlt : branchingRoot [3, 3] < 1.2851 := by
    rw [branchingRoot_lt_iff validBranchVec_three_three (by norm_num),
      charSum_eq_sum_inv_pow [3, 3] (by norm_num)]
    norm_num
  exact hlt.trans lt_branchingRoot_six_one

theorem branchingRoot_five_six_three_lt_six_one :
    branchingRoot [5, 6, 3] < branchingRoot [6, 1] := by
  have hlt : branchingRoot [5, 6, 3] < 1.2851 := by
    rw [branchingRoot_lt_iff validBranchVec_five_six_three (by norm_num),
      charSum_eq_sum_inv_pow [5, 6, 3] (by norm_num)]
    norm_num
  exact hlt.trans lt_branchingRoot_six_one

theorem branchingRoot_br13_lt_three_two :
    branchingRoot [10, 5, 6, 10, 5, 6] < branchingRoot [3, 2] := by
  have hlt : branchingRoot [10, 5, 6, 10, 5, 6] < 1.3247 := by
    rw [branchingRoot_lt_iff validBranchVec_br13 (by norm_num),
      charSum_eq_sum_inv_pow [10, 5, 6, 10, 5, 6] (by norm_num)]
    norm_num
  exact hlt.trans lt_branchingRoot_three_two

/-- Every vector in the B-Rule 2 family (`[1]`, `[6, 1]`, `[4, 2]`, `[3, 3]`, `[5, 6, 3]`)
satisfies `charSum v r ≤ charSum [6, 1] r` at `r = ρ(3, 2)` (and hence in B-Rule 13). -/
theorem charSum_le_six_one_at_three_two {v : List ℕ}
    (hv : v = [1] ∨ v = [6, 1] ∨ v = [4, 2] ∨ v = [3, 3] ∨ v = [5, 6, 3]) :
    charSum v (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2]) := by
  have hr1 : 1 ≤ branchingRoot [3, 2] := one_le_branchingRoot [3, 2]
  have hr0 : 0 < branchingRoot [3, 2] := by linarith
  have hgt : (1.3247 : ℝ) < branchingRoot [3, 2] := lt_branchingRoot_three_two
  have hlt : branchingRoot [3, 2] < 1.3248 := branchingRoot_three_two_lt
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [charSum_eq_sum_inv_pow [1] hr0.le, charSum_eq_sum_inv_pow [6, 1] hr0.le]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : 0 ≤ (branchingRoot [3, 2])⁻¹ ^ 6 := by positivity
    linarith
  · exact le_rfl
  · have h1 : charSum [4, 2] (branchingRoot [3, 2]) ≤ charSum [4, 2] 1.3247 :=
      charSum_antitone [4, 2] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.3248 ≤ charSum [6, 1] (branchingRoot [3, 2]) :=
      charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [4, 2] 1.3247 ≤ charSum [6, 1] 1.3248 := by
      rw [charSum_eq_sum_inv_pow [4, 2] (by norm_num), charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith
  · have h1 : charSum [3, 3] (branchingRoot [3, 2]) ≤ charSum [3, 3] 1.3247 :=
      charSum_antitone [3, 3] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.3248 ≤ charSum [6, 1] (branchingRoot [3, 2]) :=
      charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [3, 3] 1.3247 ≤ charSum [6, 1] 1.3248 := by
      rw [charSum_eq_sum_inv_pow [3, 3] (by norm_num), charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith
  · have h1 : charSum [5, 6, 3] (branchingRoot [3, 2]) ≤ charSum [5, 6, 3] 1.3247 :=
      charSum_antitone [5, 6, 3] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.3248 ≤ charSum [6, 1] (branchingRoot [3, 2]) :=
      charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [5, 6, 3] 1.3247 ≤ charSum [6, 1] 1.3248 := by
      rw [charSum_eq_sum_inv_pow [5, 6, 3] (by norm_num),
        charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith

/-- Combining two B-Rule 2 sub-branchings (shifted by `+ 4`) with two `6`-drop branches yields
a branching whose complexity is strictly below `ρ(3, 2)`. -/
theorem charSum_br13_combine {v₁ v₂ : List ℕ}
    (hv₁ : charSum v₁ (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2]))
    (hv₂ : charSum v₂ (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2])) :
    charSum ((v₁.map (· + 4)) ++ [6] ++ (v₂.map (· + 4)) ++ [6]) (branchingRoot [3, 2]) < 1 := by
  set r := branchingRoot [3, 2]
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [3, 2])
  have hshift (v : List ℕ) : charSum (v.map (· + 4)) r = r⁻¹ ^ 4 * charSum v r := by
    rw [charSum_eq_sum_inv_pow (v.map (· + 4)) hr0.le, charSum_eq_sum_inv_pow v hr0.le,
      ← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp_def, pow_add, mul_comm]
  have hbr13 : charSum [10, 5, 6, 10, 5, 6] r < 1 :=
    (branchingRoot_lt_iff validBranchVec_br13 hr0).mp branchingRoot_br13_lt_three_two
  have hbr13_eq : charSum [10, 5, 6, 10, 5, 6] r =
      r⁻¹ ^ 4 * charSum [6, 1] r + r⁻¹ ^ 6 + (r⁻¹ ^ 4 * charSum [6, 1] r + r⁻¹ ^ 6) := by
    rw [charSum_eq_sum_inv_pow [10, 5, 6, 10, 5, 6] hr0.le,
      charSum_eq_sum_inv_pow [6, 1] hr0.le]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  rw [charSum_append, charSum_append, charSum_append, hshift v₁, hshift v₂]
  have h6 : charSum [6] r = r⁻¹ ^ 6 := by
    rw [charSum_eq_sum_inv_pow [6] hr0.le]; simp
  rw [h6]
  have hpos4 : 0 ≤ r⁻¹ ^ 4 := by positivity
  nlinarith

theorem validBranchVec_br13_sorted : ValidBranchVec [10, 10, 6, 6, 5, 5] := ⟨by simp, by simp⟩

theorem lt_branchingRoot_br13_sorted : (1.32 : ℝ) < branchingRoot [10, 10, 6, 6, 5, 5] := by
  by_contra hnot
  push Not at hnot
  have hle := (branchingRoot_le_iff validBranchVec_br13_sorted (by norm_num)).mp hnot
  rw [charSum_eq_sum_inv_pow [10, 10, 6, 6, 5, 5] (by norm_num)] at hle
  norm_num at hle

theorem branchingRoot_br13_sorted_lt : branchingRoot [10, 10, 6, 6, 5, 5] < 1.321 := by
  rw [branchingRoot_lt_iff validBranchVec_br13_sorted (by norm_num),
    charSum_eq_sum_inv_pow [10, 10, 6, 6, 5, 5] (by norm_num)]
  norm_num

theorem branchingRoot_br13_sorted_lt_three_two :
    branchingRoot [10, 10, 6, 6, 5, 5] < branchingRoot [3, 2] :=
  branchingRoot_br13_sorted_lt.trans (by linarith [lt_branchingRoot_three_two])

/-- Every vector in the B-Rule 2 family (`[1]`, `[6, 1]`, `[4, 2]`, `[3, 3]`, `[5, 6, 3]`)
satisfies `charSum v r ≤ charSum [6, 1] r` at `r = ρ(10, 10, 6, 6, 5, 5)`. -/
theorem charSum_le_six_one_at_br13_sorted {v : List ℕ}
    (hv : v = [1] ∨ v = [6, 1] ∨ v = [4, 2] ∨ v = [3, 3] ∨ v = [5, 6, 3]) :
    charSum v (branchingRoot [10, 10, 6, 6, 5, 5]) ≤
      charSum [6, 1] (branchingRoot [10, 10, 6, 6, 5, 5]) := by
  set r := branchingRoot [10, 10, 6, 6, 5, 5]
  have hr1 : 1 ≤ r := one_le_branchingRoot [10, 10, 6, 6, 5, 5]
  have hr0 : 0 < r := by linarith
  have hgt : (1.32 : ℝ) < r := lt_branchingRoot_br13_sorted
  have hlt : r < 1.321 := branchingRoot_br13_sorted_lt
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [charSum_eq_sum_inv_pow [1] hr0.le, charSum_eq_sum_inv_pow [6, 1] hr0.le]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : 0 ≤ r⁻¹ ^ 6 := by positivity
    linarith
  · exact le_rfl
  · have h1 : charSum [4, 2] r ≤ charSum [4, 2] 1.32 := charSum_antitone [4, 2] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.321 ≤ charSum [6, 1] r := charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [4, 2] 1.32 ≤ charSum [6, 1] 1.321 := by
      rw [charSum_eq_sum_inv_pow [4, 2] (by norm_num), charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith
  · have h1 : charSum [3, 3] r ≤ charSum [3, 3] 1.32 := charSum_antitone [3, 3] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.321 ≤ charSum [6, 1] r := charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [3, 3] 1.32 ≤ charSum [6, 1] 1.321 := by
      rw [charSum_eq_sum_inv_pow [3, 3] (by norm_num), charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith
  · have h1 : charSum [5, 6, 3] r ≤ charSum [5, 6, 3] 1.32 :=
      charSum_antitone [5, 6, 3] (by norm_num) hgt.le
    have h2 : charSum [6, 1] 1.321 ≤ charSum [6, 1] r := charSum_antitone [6, 1] hr0 hlt.le
    have hnum : charSum [5, 6, 3] 1.32 ≤ charSum [6, 1] 1.321 := by
      rw [charSum_eq_sum_inv_pow [5, 6, 3] (by norm_num),
        charSum_eq_sum_inv_pow [6, 1] (by norm_num)]
      norm_num
    linarith

/-- Combining two B-Rule 2 sub-branchings (shifted by `+ 4`) with two `6`-drop branches yields
a branching whose complexity is bounded by `ρ(10, 10, 6, 6, 5, 5)`. -/
theorem charSum_br13_combine_sorted {v₁ v₂ : List ℕ}
    (hv₁ : charSum v₁ (branchingRoot [10, 10, 6, 6, 5, 5]) ≤
      charSum [6, 1] (branchingRoot [10, 10, 6, 6, 5, 5]))
    (hv₂ : charSum v₂ (branchingRoot [10, 10, 6, 6, 5, 5]) ≤
      charSum [6, 1] (branchingRoot [10, 10, 6, 6, 5, 5])) :
    charSum ((v₁.map (· + 4)) ++ [6] ++ (v₂.map (· + 4)) ++ [6])
      (branchingRoot [10, 10, 6, 6, 5, 5]) ≤ 1 := by
  set r := branchingRoot [10, 10, 6, 6, 5, 5]
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [10, 10, 6, 6, 5, 5])
  have hshift (v : List ℕ) : charSum (v.map (· + 4)) r = r⁻¹ ^ 4 * charSum v r := by
    rw [charSum_eq_sum_inv_pow (v.map (· + 4)) hr0.le, charSum_eq_sum_inv_pow v hr0.le,
      ← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp_def, pow_add, mul_comm]
  have hbr13 : charSum [10, 10, 6, 6, 5, 5] r = 1 :=
    charSum_branchingRoot validBranchVec_br13_sorted
  have hbr13_eq : charSum [10, 10, 6, 6, 5, 5] r =
      r⁻¹ ^ 4 * charSum [6, 1] r + r⁻¹ ^ 6 + (r⁻¹ ^ 4 * charSum [6, 1] r + r⁻¹ ^ 6) := by
    rw [charSum_eq_sum_inv_pow [10, 10, 6, 6, 5, 5] hr0.le,
      charSum_eq_sum_inv_pow [6, 1] hr0.le]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  rw [charSum_append, charSum_append, charSum_append, hshift v₁, hshift v₂]
  have h6 : charSum [6] r = r⁻¹ ^ 6 := by
    rw [charSum_eq_sum_inv_pow [6] hr0.le]; simp
  rw [h6]
  have hpos4 : 0 ≤ r⁻¹ ^ 4 := by positivity
  nlinarith

/-- Sound branching predicate: `(F, k)` is a Yes-instance iff at least one child `(Fᵢ, kᵢ)` is,
and each child drops the parameter by at least the corresponding positive entry `dᵢ` of `vec`
(in truncated natural-number subtraction, `kᵢ ≤ k - dᵢ`). -/
@[expose] def ValidBranching (F : CNF ℕ) (k : ℕ) (branches : List (CNF ℕ × ℕ))
    (vec : List ℕ) : Prop :=
  ValidBranchVec vec ∧
  (YesInstance F k ↔ ∃ b ∈ branches, YesInstance b.1 b.2) ∧
  List.Forall₂ (fun b d => b.2 ≤ k - d) branches vec

/-- Strengthening drops in a `ValidBranching` preserves soundness with the smaller drops. -/
theorem ValidBranching.mono_vec {F : CNF ℕ} {k : ℕ} {branches : List (CNF ℕ × ℕ)}
    {vec vec' : List ℕ} (h : ValidBranching F k branches vec)
    (hvalid : ValidBranchVec vec') (hle : List.Forall₂ (· ≤ ·) vec' vec) :
    ValidBranching F k branches vec' := by
  refine ⟨hvalid, h.2.1, ?_⟩
  have h1 := h.2.2
  clear h hvalid
  induction h1 generalizing vec' with
  | nil => cases hle; exact .nil
  | cons hbd _ ih =>
    cases hle with
    | cons hdd' hrest =>
      exact .cons (by omega) (ih hrest)

/-- If any child in a `ValidBranching` reaches parameter `0`, the parent is a Yes-instance. -/
theorem ValidBranching.yes_of_mem_zero {F : CNF ℕ} {k : ℕ} {branches : List (CNF ℕ × ℕ)}
    {vec : List ℕ} (h : ValidBranching F k branches vec) {b : CNF ℕ × ℕ}
    (hb : b ∈ branches) (h0 : b.2 = 0) : YesInstance F k :=
  h.2.1.mpr ⟨b, hb, fun _ => false, by omega⟩

/-- For every child with positive parameter `0 < b.2`, `b.2 + d ≤ k`. -/
theorem ValidBranching.add_le_of_pos {F : CNF ℕ} {k : ℕ} {branches : List (CNF ℕ × ℕ)}
    {vec : List ℕ} (h : ValidBranching F k branches vec)
    (hpos : ∀ b ∈ branches, 0 < b.2) :
    List.Forall₂ (fun b d => b.2 + d ≤ k) branches vec := by
  have h1 := h.2.2
  clear h
  induction h1 with
  | nil => exact .nil
  | @cons b d bs ds hbd _ ih =>
    have hb := hpos b List.mem_cons_self
    exact .cons (by omega) (ih fun x hx => hpos x (List.mem_cons_of_mem _ hx))

/-! ### Semantic characterization and equation API lemmas -/

theorem satCount_eq_countP (σ : ℕ → Bool) (F : CNF ℕ) :
    satCount σ F = F.countP (Clause.eval σ) := rfl

theorem yesInstance_iff (F : CNF ℕ) (k : ℕ) :
    YesInstance F k ↔ ∃ σ : ℕ → Bool, k ≤ satCount σ F := Iff.rfl

theorem cleanClause_eq_eraseDups (c : Clause ℕ) :
    cleanClause c = c.eraseDups := rfl

theorem cleanCNF_eq_filter_map (F : CNF ℕ) :
    cleanCNF F = (F.map cleanClause).filter (fun c => !c.isEmpty) := rfl

theorem wellFormedCNF_iff (F : CNF ℕ) :
    WellFormedCNF F ↔ ∀ c ∈ F, c.Nodup ∧ c ≠ [] := Iff.rfl

theorem isOptimalAssignment_iff (F : CNF ℕ) (σ : ℕ → Bool) :
    IsOptimalAssignment F σ ↔ satCount σ F = maxSatOpt F := Iff.rfl

theorem litOcc_eq_countP (F : CNF ℕ) (z : Literal ℕ) :
    litOcc F z = F.countP (fun c => decide (z ∈ c)) := rfl

theorem isIJLiteral_iff (F : CNF ℕ) (z : Literal ℕ) (i j : ℕ) :
    IsIJLiteral F z i j ↔ litOcc F z = i ∧ litOcc F z.negate = j := Iff.rfl

theorem varDeg_eq_add (F : CNF ℕ) (x : ℕ) :
    varDeg F x = litOcc F (x, true) + litOcc F (x, false) := rfl

theorem unitOcc_eq_countP (F : CNF ℕ) (z : Literal ℕ) :
    unitOcc F z = F.countP (fun c => decide (c = [z])) := rfl

theorem unitOcc_nil (z : Literal ℕ) : unitOcc [] z = 0 := rfl

theorem unitOcc_cons (c : Clause ℕ) (F : CNF ℕ) (z : Literal ℕ) :
    unitOcc (c :: F) z = (if c = [z] then 1 else 0) + unitOcc F z := by
  simp only [unitOcc, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

theorem resolvent_eq_eraseDups (c₁ c₂ : Clause ℕ) :
    resolvent c₁ c₂ = (c₁ ++ c₂).eraseDups := rfl

theorem assignLit_eq_filter_map (F : CNF ℕ) (z : Literal ℕ) :
    assignLit F z = ((F.filter (fun c => decide (z ∉ c))).map
      (fun c => c.filter (· ≠ z.negate))).filter (fun c => !c.isEmpty) := rfl

theorem setLit_eq_update (σ : ℕ → Bool) (z : Literal ℕ) :
    setLit σ z = Function.update σ z.1 z.2 := rfl

theorem satByLits_eq_countP (F : CNF ℕ) (ls : List (Literal ℕ)) :
    satByLits F ls = F.countP (fun c => ls.any (fun l => decide (l ∈ c))) := rfl

theorem satByLits_cons_clause (c : Clause ℕ) (F : CNF ℕ) (ls : List (Literal ℕ)) :
    satByLits (c :: F) ls =
      (if ls.any (fun l => decide (l ∈ c)) then 1 else 0) + satByLits F ls := by
  simp only [satByLits, List.countP_cons]
  cases ls.any (fun l => decide (l ∈ c)) <;> omega

theorem notInferior_iff (v₁ v₂ : List ℕ) :
    NotInferior v₁ v₂ ↔ branchingRoot v₁ ≤ branchingRoot v₂ := Iff.rfl

theorem mainBase_eq_rat : mainBase = 21705 / 16384 := rfl

theorem five_mul_mainBase_inv_le_four : (5 : ℝ) * mainBase⁻¹ ≤ 4 := by
  unfold mainBase; norm_num

theorem mainBase_le_13248 : mainBase ≤ 13248 / 10000 := by
  unfold mainBase; norm_num

end Papers.arxiv_1503_02920
