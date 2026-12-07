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

public import Papers.arxiv_1503_02920.BranchingHighB
public import Papers.arxiv_1503_02920.SetCoverMeasure
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Tactic.Linarith

/-!
# Simplified MaxSAT Instances, Derandomization, and Set Cover Reduction

This module formalizes Section 5.1 of Jianer Chen and Chao Xu, *Dealing With 4-Variables by
Resolution: An Improved MaxSAT Algorithm* (`arXiv:1503.02920`):

* `IsSimplified`: a well-formed CNF formula with no positive unit clauses in which every clause is
  unit or `4⁺` and every occurring variable `x` has `(x, true)` as a `(3, 1)`- or
  `(4, 1)`-singleton.
* `flipToSimplified`: single-pass polarity normalization turning any irreducible formula where
  `branchStep F k = none` into an equivalent simplified formula.
* `yanaAssign` and **`lemma_yana`** (Lemma `yana`, Section 5.1): exact integer-scaled
  (`2000^4`, `p = 359/2000 = 0.1795`) method-of-conditional-expectations derandomization showing
  that if `m + n/2 ≥ 1.829 * k`, then `yanaAssign F` satisfies at least `k` clauses.
* `toSetSystem`, `assignmentOfCover`, and **`lemma_chennew`** (Lemma `chennew`, Section 5.1):
  reduction of a simplified MaxSAT instance `F` to a bounded-4 Set Cover instance `toSetSystem F`
  with `|U| = m - n` and `|𝒞| = n`, proving `maxSatOpt F = F.length - optCoverSize (toSetSystem F)`
  and that any minimum set cover yields an optimal MaxSAT assignment.
* Exact `ℕ`-power arithmetic bridge (`scBase_pow_toSetSystem_le`) bounding the Set Cover recursion
  measure by `1.3226 ^ k ≤ mainBase ^ k ≤ 1.3248 ^ k` whenever `m + n/2 < 1.829 * k`.

## Main definitions

* `Papers.arxiv_1503_02920.IsSimplified`, `SimplifiedMaxSAT`, `flipToSimplified`.
* `Papers.arxiv_1503_02920.yanaAssign`, `evalAssoc`.
* `Papers.arxiv_1503_02920.nonUnitClauses`, `toSetSystem`, `assignmentOfCover`.

## Main results

* `Papers.arxiv_1503_02920.isSimplified_flipToSimplified`: irreducible formulas with no applicable
  branching rule normalize to simplified instances.
* `Papers.arxiv_1503_02920.lemma_yana`: Section 5.1 Yannakakis derandomization bound.
* `Papers.arxiv_1503_02920.lemma_chennew`: Section 5.1 Set Cover to MaxSAT optimality theorem.
* `Papers.arxiv_1503_02920.scBase_pow_toSetSystem_le`: `scBase ^ scMeasure (toSetSystem F) ≤
  (13226 / 10000 : ℝ) ^ k`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity

/-! ### Simplified instances and polarity normalization -/

/-- A CNF formula `F` is *simplified* (Section 5) if it is well-formed, contains no positive unit
clauses, every clause is either unit or a `4⁺`-clause, and every occurring variable `x` has
`(x, true)` as a `(3, 1)`- or `(4, 1)`-singleton. -/
@[expose] def IsSimplified (F : CNF ℕ) : Prop :=
  WellFormedCNF F ∧
  (∀ x : ℕ, [(x, true)] ∉ F) ∧
  (∀ c ∈ F, c.length = 1 ∨ 4 ≤ c.length) ∧
  (∀ x : ℕ, 0 < varDeg F x →
    (litOcc F (x, true) = 3 ∨ litOcc F (x, true) = 4) ∧ IsSingleton F (x, true))

/-- The decision problem of parameterized MaxSAT restricted to simplified instances. -/
@[expose] def SimplifiedMaxSAT : Set MaxSATQuery :=
  { q : MaxSATQuery | IsSimplified q.formula ∧ q ∈ MaxSATThreshold }

/-- Flip a literal `l` iff its variable's positive literal occurs exactly once in `F`. -/
@[expose] def flipLitIfSinglePos (F : CNF ℕ) (l : Literal ℕ) : Literal ℕ :=
  if litOcc F (l.1, true) = 1 then l.negate else l

/-- Single-pass polarity flip normalizing any irreducible formula with no applicable B-Rule into a
simplified formula. -/
@[expose] def flipToSimplified (F : CNF ℕ) : CNF ℕ :=
  F.map (fun c => c.map (flipLitIfSinglePos F))

theorem flipLitIfSinglePos_fst (F : CNF ℕ) (l : Literal ℕ) :
    (flipLitIfSinglePos F l).1 = l.1 := by
  unfold flipLitIfSinglePos
  split_ifs <;> rcases l with ⟨x, b⟩ <;> cases b <;> rfl

theorem flipLitIfSinglePos_invol (F : CNF ℕ) (l : Literal ℕ) :
    flipLitIfSinglePos F (flipLitIfSinglePos F l) = l := by
  unfold flipLitIfSinglePos
  rcases l with ⟨x, b⟩
  by_cases h : litOcc F (x, true) = 1
  · simp [h, Std.Sat.Literal.negate]
  · simp [h]

theorem flipLitIfSinglePos_injective (F : CNF ℕ) : Function.Injective (flipLitIfSinglePos F) := by
  intro l₁ l₂ h
  have := congrArg (flipLitIfSinglePos F) h
  simpa [flipLitIfSinglePos_invol] using this

theorem flipLitIfSinglePos_negate (F : CNF ℕ) (l : Literal ℕ) :
    flipLitIfSinglePos F l.negate = (flipLitIfSinglePos F l).negate := by
  unfold flipLitIfSinglePos
  rcases l with ⟨x, b⟩
  by_cases h : litOcc F (x, true) = 1
  · simp [h, Std.Sat.Literal.negate]
  · simp [h, Std.Sat.Literal.negate]

theorem flipToSimplified_length (F : CNF ℕ) : (flipToSimplified F).length = F.length :=
  List.length_map _

theorem flipToSimplified_vars (F : CNF ℕ) : (flipToSimplified F).vars = F.vars := by
  unfold flipToSimplified CNF.vars
  rw [List.map_flatten, List.map_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_def, List.map_map]
  apply List.map_congr_left
  intro l _
  exact flipLitIfSinglePos_fst F l

theorem flipToSimplified_satCount (F : CNF ℕ) (σ : ℕ → Bool) :
    satCount σ (flipToSimplified F) =
      satCount (fun x => if litOcc F (x, true) = 1 then !σ x else σ x) F := by
  rw [satCount_eq_countP]; unfold flipToSimplified
  rw [List.countP_map]
  congr 1; funext c
  dsimp only [Function.comp_def]
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hev⟩
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    refine ⟨l₀, hl₀, ?_⟩
    rcases l₀ with ⟨x, b⟩
    unfold flipLitIfSinglePos at hev
    by_cases h : litOcc F (x, true) = 1
    · simp only [h, ↓reduceIte, Std.Sat.Literal.negate] at hev ⊢
      cases b <;> cases hx : σ x <;> simp_all
    · simp only [h, ↓reduceIte] at hev ⊢
      exact hev
  · rintro ⟨l₀, hl₀, hev⟩
    refine ⟨flipLitIfSinglePos F l₀, List.mem_map.mpr ⟨l₀, hl₀, rfl⟩, ?_⟩
    rcases l₀ with ⟨x, b⟩
    unfold flipLitIfSinglePos
    by_cases h : litOcc F (x, true) = 1
    · simp only [h, ↓reduceIte, Std.Sat.Literal.negate] at hev ⊢
      cases b <;> cases hx : σ x <;> simp_all
    · simp only [h, ↓reduceIte] at hev ⊢
      exact hev

theorem flipToSimplified_yesInstance_iff (F : CNF ℕ) (k : ℕ) :
    YesInstance (flipToSimplified F) k ↔ YesInstance F k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [flipToSimplified_satCount] at hσ
    exact ⟨_, hσ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => if litOcc F (x, true) = 1 then !σ x else σ x, ?_⟩
    rw [flipToSimplified_satCount]
    have hfun : (fun x => if litOcc F (x, true) = 1 then
        !(if litOcc F (x, true) = 1 then !σ x else σ x)
        else (if litOcc F (x, true) = 1 then !σ x else σ x)) = σ := by
      funext x; by_cases h : litOcc F (x, true) = 1 <;> simp [h]
    rw [hfun]; exact hσ

theorem flipToSimplified_litOcc (F : CNF ℕ) (l : Literal ℕ) :
    litOcc (flipToSimplified F) l = litOcc F (flipLitIfSinglePos F l) := by
  rw [litOcc_eq_countP]; unfold flipToSimplified
  rw [List.countP_map]
  congr 1; funext c
  dsimp only [Function.comp_def]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    obtain ⟨l₀, hl₀, heq⟩ := List.mem_map.mp h
    have hinv := congrArg (flipLitIfSinglePos F) heq
    rw [flipLitIfSinglePos_invol] at hinv
    exact hinv ▸ hl₀
  · intro h
    exact List.mem_map.mpr ⟨flipLitIfSinglePos F l, h, flipLitIfSinglePos_invol F l⟩

theorem isSimplified_flipToSimplified {F : CNF ℕ} {k : ℕ}
    (hF : IsIrreducible F) (hno : branchStep F k = none) :
    IsSimplified (flipToSimplified F) := by
  obtain ⟨hlen, hdeg⟩ := branchStep_none_spec hF hno
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd, hne⟩ := hF.wf c₀ hc₀
    exact ⟨hnd.map (flipLitIfSinglePos_injective F), by simp [hne]⟩
  · intro x hmem
    obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hmem
    cases c₀ with
    | nil => simp at heq
    | cons l r =>
      cases r with
      | cons _ _ => simp at heq
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        have hl : l = flipLitIfSinglePos F (x, true) := by
          have := congrArg (flipLitIfSinglePos F) heq
          simpa [flipLitIfSinglePos_invol] using this
        subst hl
        have hxpos : 0 < varDeg F x := by
          rw [varDeg_eq_add]
          have hocc : 0 < litOcc F (flipLitIfSinglePos F (x, true)) :=
            (litOcc_pos_iff F _).mpr ⟨[flipLitIfSinglePos F (x, true)], hc₀, List.mem_cons_self⟩
          unfold flipLitIfSinglePos at hocc
          by_cases h1 : litOcc F (x, true) = 1
          · simp only [h1, ↓reduceIte, Std.Sat.Literal.negate] at hocc; omega
          · simp only [h1, ↓reduceIte] at hocc; omega
        rcases hdeg x hxpos with ⟨h34, ⟨_, hf1, hneg_u⟩⟩ | ⟨h34, ⟨_, ht1, hpos_u⟩⟩
        · have hne1 : litOcc F (x, true) ≠ 1 := by omega
          simp only [flipLitIfSinglePos, hne1, ↓reduceIte] at hc₀
          exact hF.noCompUnit (x, true) hc₀ hneg_u
        · have h1 : litOcc F (x, true) = 1 := ht1
          simp only [flipLitIfSinglePos, h1, ↓reduceIte, Std.Sat.Literal.negate] at hc₀
          exact hF.noCompUnit (x, false) hc₀ hpos_u
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    rw [List.length_map]
    exact hlen c₀ hc₀
  · intro x hx
    have hx_orig : 0 < varDeg F x := by
      rw [varDeg_eq_add] at hx ⊢
      rw [flipToSimplified_litOcc, flipToSimplified_litOcc] at hx
      unfold flipLitIfSinglePos at hx
      by_cases h1 : litOcc F (x, true) = 1
      · simp only [h1, ↓reduceIte, Std.Sat.Literal.negate] at hx; omega
      · simp only [h1, ↓reduceIte] at hx; omega
    rcases hdeg x hx_orig with ⟨h34, ⟨_, hf1, hneg_u⟩⟩ | ⟨h34, ⟨_, ht1, hpos_u⟩⟩
    · have hne1 : litOcc F (x, true) ≠ 1 := by omega
      have hocc_t : litOcc (flipToSimplified F) (x, true) = litOcc F (x, true) := by
        rw [flipToSimplified_litOcc]; simp [flipLitIfSinglePos, hne1]
      have hocc_f : litOcc (flipToSimplified F) (x, false) = 1 := by
        rw [flipToSimplified_litOcc]; simp only [flipLitIfSinglePos, hne1, ↓reduceIte]
        exact hf1
      have hu : [(x, false)] ∈ flipToSimplified F := by
        refine List.mem_map.mpr ⟨[(x, false)], hneg_u, ?_⟩
        simp [flipLitIfSinglePos, hne1]
      exact ⟨by omega, by omega, hocc_f, hu⟩
    · have h1 : litOcc F (x, true) = 1 := ht1
      have hocc_t : litOcc (flipToSimplified F) (x, true) = litOcc F (x, false) := by
        rw [flipToSimplified_litOcc]; simp [flipLitIfSinglePos, h1, Std.Sat.Literal.negate]
      have hocc_f : litOcc (flipToSimplified F) (x, false) = 1 := by
        rw [flipToSimplified_litOcc]; simp [flipLitIfSinglePos, h1, Std.Sat.Literal.negate]
      have hu : [(x, false)] ∈ flipToSimplified F := by
        refine List.mem_map.mpr ⟨[(x, true)], hpos_u, ?_⟩
        simp [flipLitIfSinglePos, h1, Std.Sat.Literal.negate]
      exact ⟨by omega, by omega, hocc_f, hu⟩

/-! ### Structural properties of simplified formulas -/

/-- Non-unit (`length ≥ 2`, hence `length ≥ 4` on simplified formulas) clauses of `F`. -/
@[expose] def nonUnitClauses (F : CNF ℕ) : CNF ℕ :=
  F.filter (fun c => decide (2 ≤ c.length))

theorem varDeg_pos_iff_mem_distinctVars {F : CNF ℕ} {x : ℕ} :
    0 < varDeg F x ↔ x ∈ F.distinctVars := by
  rw [CNF.mem_distinctVars, CNF.mem_vars]
  constructor
  · intro h
    rw [varDeg_eq_add] at h
    by_cases ht : 0 < litOcc F (x, true)
    · obtain ⟨c, hc, hmem⟩ := (litOcc_pos_iff F (x, true)).mp ht
      exact ⟨c, hc, true, hmem⟩
    · have hf : 0 < litOcc F (x, false) := by omega
      obtain ⟨c, hc, hmem⟩ := (litOcc_pos_iff F (x, false)).mp hf
      exact ⟨c, hc, false, hmem⟩
  · rintro ⟨c, hc, b, hmem⟩
    rw [varDeg_eq_add]
    cases b
    · have := (litOcc_pos_iff F (x, false)).mpr ⟨c, hc, hmem⟩; omega
    · have := (litOcc_pos_iff F (x, true)).mpr ⟨c, hc, hmem⟩; omega

theorem isSimplified_unit_clause_eq {F : CNF ℕ} (hS : IsSimplified F) {c : Clause ℕ}
    (hc : c ∈ F) (h1 : c.length = 1) :
    ∃ x ∈ F.distinctVars, c = [(x, false)] := by
  cases c with
  | nil => simp at h1
  | cons l r =>
    cases r with
    | cons _ _ => simp at h1
    | nil =>
      rcases l with ⟨x, b⟩
      cases b
      · refine ⟨x, varDeg_pos_iff_mem_distinctVars.mp ?_, rfl⟩
        rw [varDeg_eq_add]
        have := (litOcc_pos_iff F (x, false)).mpr ⟨[(x, false)], hc, List.mem_cons_self⟩
        omega
      · exact absurd hc (hS.2.1 x)

theorem isSimplified_count_unit {F : CNF ℕ} (hS : IsSimplified F) {x : ℕ}
    (hx : x ∈ F.distinctVars) : F.count [(x, false)] = 1 := by
  have hdeg := varDeg_pos_iff_mem_distinctVars.mpr hx
  obtain ⟨_, _, hf1, hmem⟩ := hS.2.2.2 x hdeg
  have hf1' : litOcc F (x, false) = 1 := hf1
  have hge1 : 1 ≤ F.count [(x, false)] := List.count_pos_iff.mpr hmem
  have hle1 : F.count [(x, false)] ≤ litOcc F (x, false) := by
    rw [litOcc_eq_countP]
    rw [List.count_eq_countP]
    exact List.countP_mono_left fun c _ h => by
      have heq : c = [(x, false)] := by simpa using h
      subst heq; simp
  omega

theorem isSimplified_unit_clauses_perm {F : CNF ℕ} (hS : IsSimplified F) :
    (F.filter (fun c => decide (c.length = 1))).Perm
      (F.distinctVars.map (fun x => [(x, false)])) := by
  have hnd_rhs : (F.distinctVars.map (fun x => [(x, false)])).Nodup :=
    F.nodup_distinctVars.map fun x y h => by simpa using h
  have hnd_lhs : (F.filter (fun c => decide (c.length = 1))).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hc : c ∈ F.filter (fun c => decide (c.length = 1))
    · have hcf := List.mem_filter.mp hc
      obtain ⟨x, hx, rfl⟩ := isSimplified_unit_clause_eq hS hcf.1 (decide_eq_true_eq.mp hcf.2)
      have hle : (F.filter (fun c => decide (c.length = 1))).count [(x, false)] ≤
          F.count [(x, false)] := List.Sublist.count_le _ List.filter_sublist
      rw [isSimplified_count_unit hS hx] at hle
      exact hle
    · rw [List.count_eq_zero.mpr hc]; exact Nat.zero_le 1
  rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
  intro c
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hcF, h1⟩
    obtain ⟨x, hx, rfl⟩ := isSimplified_unit_clause_eq hS hcF h1
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hdeg := varDeg_pos_iff_mem_distinctVars.mpr hx
    exact ⟨(hS.2.2.2 x hdeg).2.2.2, rfl⟩

theorem isSimplified_perm_split {F : CNF ℕ} (hS : IsSimplified F) :
    F.Perm (F.distinctVars.map (fun x => [(x, false)]) ++ nonUnitClauses F) := by
  have hpart : F.Perm (F.filter (fun c => decide (c.length = 1)) ++
      F.filter (fun c => !decide (c.length = 1))) := by
    clear hS
    induction F with
    | nil => simp
    | cons c r ih =>
      simp only [List.filter_cons]
      by_cases h1 : c.length = 1
      · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact ih.cons c
      · simp only [h1, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact (ih.cons c).trans List.perm_middle.symm
  have hnon : F.filter (fun c => !decide (c.length = 1)) = nonUnitClauses F := by
    unfold nonUnitClauses
    apply List.filter_congr; intro c hc
    rcases hS.2.2.1 c hc with h1 | h4
    · simp [h1]
    · have hne1 : c.length ≠ 1 := by omega
      have hge2 : 2 ≤ c.length := by omega
      simp [hne1, hge2]
  rw [hnon] at hpart
  exact hpart.trans ((isSimplified_unit_clauses_perm hS).append_right _)

theorem isSimplified_numVars_le_length {F : CNF ℕ} (hS : IsSimplified F) :
    F.numVars ≤ F.length := by
  have hlen := (isSimplified_perm_split hS).length_eq
  rw [List.length_append, List.length_map, CNF.length_distinctVars] at hlen
  omega

theorem isSimplified_nonUnit_length {F : CNF ℕ} (hS : IsSimplified F) :
    (nonUnitClauses F).length = F.length - F.numVars := by
  have hlen := (isSimplified_perm_split hS).length_eq
  rw [List.length_append, List.length_map, CNF.length_distinctVars] at hlen
  omega

theorem isSimplified_nonUnit_spec {F : CNF ℕ} (hS : IsSimplified F) {c : Clause ℕ}
    (hc : c ∈ nonUnitClauses F) :
    4 ≤ c.length ∧ c.Nodup ∧ (∀ l ∈ c, l.2 = true) ∧ (c.map Prod.fst).Nodup := by
  have hcf := List.mem_filter.mp hc
  have hge2 : 2 ≤ c.length := decide_eq_true_eq.mp hcf.2
  have hge4 : 4 ≤ c.length := by
    rcases hS.2.2.1 c hcf.1 with h1 | h4 <;> omega
  have hnd : c.Nodup := (hS.1 c hcf.1).1
  have hall_pos : ∀ l ∈ c, l.2 = true := fun l hl => by
    rcases l with ⟨x, b⟩
    cases b
    · exfalso
      have hx : 0 < varDeg F x := by
        rw [varDeg_eq_add]
        have := (litOcc_pos_iff F (x, false)).mpr ⟨c, hcf.1, hl⟩
        omega
      obtain ⟨_, _, hf1, hu⟩ := hS.2.2.2 x hx
      have hf1' : litOcc F (x, false) = 1 := hf1
      have hu' : [(x, false)] ∈ F := hu
      have hne : c ≠ [(x, false)] := fun h => by rw [h] at hge2; simp at hge2
      have hp := List.perm_cons_erase hu'
      have hce : c ∈ F.erase [(x, false)] := (List.mem_erase_of_ne hne).mpr hcf.1
      have hc2 : litOcc F (x, false) = 1 + litOcc (F.erase [(x, false)]) (x, false) := by
        simp only [litOcc_eq_countP]
        rw [hp.countP_eq, List.countP_cons, decide_eq_true List.mem_cons_self]
        simp [Nat.add_comm]
      have hpos : 0 < litOcc (F.erase [(x, false)]) (x, false) :=
        (litOcc_pos_iff _ _).mpr ⟨c, hce, hl⟩
      omega
    · rfl
  have hnd_vars : (c.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro l₁ hl₁ l₂ hl₂ heq
    exact Prod.ext heq ((hall_pos l₁ hl₁).trans (hall_pos l₂ hl₂).symm)
  exact ⟨hge4, hnd, hall_pos, hnd_vars⟩

theorem isSimplified_litOcc_pos_eq_nonUnit {F : CNF ℕ} (hS : IsSimplified F) (x : ℕ) :
    litOcc (nonUnitClauses F) (x, true) = litOcc F (x, true) := by
  have hp := isSimplified_perm_split hS
  have heq := litOcc_perm hp (x, true)
  rw [litOcc_append] at heq
  have hzero : litOcc (F.distinctVars.map (fun y => [(y, false)])) (x, true) = 0 := by
    rw [litOcc_eq_zero_iff]
    intro c hc
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    simp
  omega

/-! ### Lemma `yana`: Exact Integer-Scaled Derandomization (`p = 359 / 2000 = 0.1795`) -/

/-- Partial assignment lookup on an association list `ρ : List (ℕ × Bool)`. -/
@[expose] def evalPartial (ρ : List (ℕ × Bool)) (v : ℕ) : Option Bool :=
  (ρ.find? (fun p => decide (p.1 = v))).map Prod.snd

/-- Total Boolean assignment obtained from an association list `ρ` (defaulting unassigned variables
to `false`). -/
@[expose] def evalAssoc (ρ : List (ℕ × Bool)) (v : ℕ) : Bool :=
  (evalPartial ρ v).getD false

/-- Scaled conditional falsification probability `2000^4 * Pr[c = false | ρ]` for a clause `c` of
length `≤ 4` with distinct variables, under `Pr[x = true] = 359 / 2000`. -/
@[expose] def clauseFailScaled (ρ : List (ℕ × Bool)) (c : Clause ℕ) : ℕ :=
  if c.any (fun l => evalPartial ρ l.1 == some l.2) then 0
  else
    let rem := c.filter (fun l => (evalPartial ρ l.1).isNone)
    (rem.map (fun l => if l.2 then 1641 else 359)).prod * 2000 ^ (4 - rem.length)

/-- Sum of scaled falsification probabilities across a truncated formula `F₄`. -/
@[expose] def formulaFailScaled (ρ : List (ℕ × Bool)) (F₄ : CNF ℕ) : ℕ :=
  (F₄.map (clauseFailScaled ρ)).sum

/-- One greedy derandomization step for variable `v`. -/
@[expose] def yanaStep (F₄ : CNF ℕ) (ρ : List (ℕ × Bool)) (v : ℕ) : List (ℕ × Bool) :=
  if formulaFailScaled ((v, true) :: ρ) F₄ ≤ formulaFailScaled ((v, false) :: ρ) F₄ then
    (v, true) :: ρ
  else
    (v, false) :: ρ

/-- Deterministic polynomial-time assignment for Lemma `yana`: truncates clauses to length `≤ 4`
and greedily minimizes the conditional falsification expectation variable by variable. -/
@[expose] def yanaAssign (F : CNF ℕ) : List (ℕ × Bool) :=
  let F₄ := F.map (fun c => c.take 4)
  F.distinctVars.foldl (yanaStep F₄) []

private theorem evalPartial_cons_eq (ρ : List (ℕ × Bool)) (v : ℕ) (b : Bool) :
    evalPartial ((v, b) :: ρ) v = some b := by
  simp [evalPartial]

private theorem evalPartial_cons_ne (ρ : List (ℕ × Bool)) {v w : ℕ} (b : Bool) (hne : v ≠ w) :
    evalPartial ((v, b) :: ρ) w = evalPartial ρ w := by
  simp [evalPartial, hne]

private theorem clauseFailScaled_linear {ρ : List (ℕ × Bool)} {c : Clause ℕ} {v : ℕ}
    (hlen : c.length ≤ 4) (hnd : (c.map Prod.fst).Nodup) (hnone : evalPartial ρ v = none) :
    359 * clauseFailScaled ((v, true) :: ρ) c + 1641 * clauseFailScaled ((v, false) :: ρ) c =
      2000 * clauseFailScaled ρ c := by
  by_cases hsat : c.any (fun l => evalPartial ρ l.1 == some l.2) = true
  · have hsat_b : ∀ b : Bool,
        c.any (fun l => evalPartial ((v, b) :: ρ) l.1 == some l.2) = true := fun b => by
      obtain ⟨l, hl, heq⟩ := List.any_eq_true.mp hsat
      have hne : v ≠ l.1 := fun h => by
        rw [← h, hnone] at heq; simp at heq
      exact List.any_eq_true.mpr ⟨l, hl, by rw [evalPartial_cons_ne ρ b hne]; exact heq⟩
    simp [clauseFailScaled, hsat, hsat_b true, hsat_b false]
  · have hsat_f : c.any (fun l => evalPartial ρ l.1 == some l.2) = false := by
      cases h : c.any (fun l => evalPartial ρ l.1 == some l.2) <;> simp_all
    by_cases hv : ∃ l ∈ c, l.1 = v
    · obtain ⟨⟨x, b₀⟩, hl_mem, hx⟩ := hv
      dsimp only at hx; rw [hx] at hl_mem
      -- All other literals in `c` have variable `≠ v`
      have hother : ∀ l ∈ c.erase (v, b₀), l.1 ≠ v := fun l hl heq => by
        have hp := List.perm_cons_erase hl_mem
        have hnd' := (hp.map Prod.fst).nodup_iff.mp hnd
        rw [List.map_cons, List.nodup_cons] at hnd'
        exact hnd'.1 (List.mem_map.mpr ⟨l, hl, heq⟩)
      -- Helper: any literal `l ∈ c` with `l.1 ≠ v` is not satisfied under `(v, b) :: ρ`
      have hnot_other : ∀ b : Bool, ∀ l ∈ c.erase (v, b₀),
          (evalPartial ((v, b) :: ρ) l.1 == some l.2) = false := fun b l hl => by
        have hne : v ≠ l.1 := (hother l hl).symm
        rw [evalPartial_cons_ne ρ b hne]
        have hfa := List.any_eq_false.mp hsat_f l (List.mem_of_mem_erase hl)
        cases h : (evalPartial ρ l.1 == some l.2) <;> simp_all
      -- `sat` under `(v, b) :: ρ` holds iff `b = b₀`
      have hsat_eq : ∀ b : Bool,
          c.any (fun l => evalPartial ((v, b) :: ρ) l.1 == some l.2) = (b == b₀) := fun b => by
        have hp := List.perm_cons_erase hl_mem
        rw [hp.any_eq, List.any_cons, evalPartial_cons_eq]
        have hrest : (c.erase (v, b₀)).any (fun l => evalPartial ((v, b) :: ρ) l.1 == some l.2) =
            false := List.any_eq_false.mpr fun l hl => by simp [hnot_other b l hl]
        rw [hrest, Bool.or_false]
        cases b <;> cases b₀ <;> rfl
      -- Compare `rem` under `ρ` and under `(v, !b₀) :: ρ`
      let rem0 := c.filter (fun l => (evalPartial ρ l.1).isNone)
      let rem' := (c.erase (v, b₀)).filter (fun l => (evalPartial ρ l.1).isNone)
      have hrem_perm : rem0.Perm ((v, b₀) :: rem') := by
        have hp := (List.perm_cons_erase hl_mem).filter (fun l => (evalPartial ρ l.1).isNone)
        rw [List.filter_cons, hnone] at hp
        exact hp
      have hrem_b : ∀ b : Bool,
          (c.filter (fun l => (evalPartial ((v, b) :: ρ) l.1).isNone)).Perm rem' := fun b => by
        have hp := (List.perm_cons_erase hl_mem).filter
          (fun l => (evalPartial ((v, b) :: ρ) l.1).isNone)
        rw [List.filter_cons, evalPartial_cons_eq] at hp
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hp
        have hcongr : (c.erase (v, b₀)).filter (fun l => (evalPartial ((v, b) :: ρ) l.1).isNone) =
            rem' := by
          apply List.filter_congr; intro l hl
          rw [evalPartial_cons_ne ρ b (hother l hl).symm]
        rw [hcongr] at hp
        exact hp
      have hlen_rem0 : rem0.length ≤ 4 := (List.length_filter_le _ _).trans hlen
      have hlen_rel : rem0.length = rem'.length + 1 := by
        simpa [List.length_cons] using hrem_perm.length_eq
      have hpow : 2000 ^ (4 - rem'.length) = 2000 * 2000 ^ (4 - rem0.length) := by
        have hexp : 4 - rem'.length = (4 - rem0.length) + 1 := by omega
        rw [hexp, pow_succ, Nat.mul_comm]
      have hprod_perm : (rem0.map (fun l => if l.2 then 1641 else 359)).prod =
          (if b₀ then 1641 else 359) * (rem'.map (fun l => if l.2 then 1641 else 359)).prod := by
        rw [(hrem_perm.map _).prod_eq, List.map_cons, List.prod_cons]
      cases b₀
      · -- `b₀ = false`
        have htrue : clauseFailScaled ((v, true) :: ρ) c =
            (rem'.map (fun l => if l.2 then 1641 else 359)).prod * 2000 ^ (4 - rem'.length) := by
          unfold clauseFailScaled
          rw [hsat_eq true]
          have htf : (true == false) = false := rfl
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          rw [((hrem_b true).map _).prod_eq, (hrem_b true).length_eq]
        have hfalse : clauseFailScaled ((v, false) :: ρ) c = 0 := by
          unfold clauseFailScaled; rw [hsat_eq false]; simp
        have hcur : clauseFailScaled ρ c =
            359 * (rem'.map (fun l => if l.2 then 1641 else 359)).prod *
              2000 ^ (4 - rem0.length) := by
          unfold clauseFailScaled
          simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
          change (rem0.map _).prod * 2000 ^ (4 - rem0.length) = _
          rw [hprod_perm]; simp
        rw [htrue, hfalse, hcur, hpow]
        ring
      · -- `b₀ = true`
        have htrue : clauseFailScaled ((v, true) :: ρ) c = 0 := by
          unfold clauseFailScaled; rw [hsat_eq true]; simp
        have hfalse : clauseFailScaled ((v, false) :: ρ) c =
            (rem'.map (fun l => if l.2 then 1641 else 359)).prod * 2000 ^ (4 - rem'.length) := by
          unfold clauseFailScaled
          rw [hsat_eq false]
          have hft : (false == true) = false := rfl
          simp only [hft, Bool.false_eq_true, ↓reduceIte]
          rw [((hrem_b false).map _).prod_eq, (hrem_b false).length_eq]
        have hcur : clauseFailScaled ρ c =
            1641 * (rem'.map (fun l => if l.2 then 1641 else 359)).prod *
              2000 ^ (4 - rem0.length) := by
          unfold clauseFailScaled
          simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
          change (rem0.map _).prod * 2000 ^ (4 - rem0.length) = _
          rw [hprod_perm]; simp
        rw [htrue, hfalse, hcur, hpow]
        ring
    · -- `v` does not occur in `c`
      push Not at hv
      have hsame : ∀ b : Bool, clauseFailScaled ((v, b) :: ρ) c = clauseFailScaled ρ c := by
        intro b
        unfold clauseFailScaled
        have hany : c.any (fun l => evalPartial ((v, b) :: ρ) l.1 == some l.2) =
            c.any (fun l => evalPartial ρ l.1 == some l.2) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          constructor <;> rintro ⟨l, hl, h⟩ <;> refine ⟨l, hl, ?_⟩
          · rwa [evalPartial_cons_ne ρ b (hv l hl).symm] at h
          · rwa [evalPartial_cons_ne ρ b (hv l hl).symm]
        have hfilt : c.filter (fun l => (evalPartial ((v, b) :: ρ) l.1).isNone) =
            c.filter (fun l => (evalPartial ρ l.1).isNone) := by
          apply List.filter_congr; intro l hl
          rw [evalPartial_cons_ne ρ b (hv l hl).symm]
        rw [hany, hfilt]
      rw [hsame true, hsame false]; omega

private theorem formulaFailScaled_step_le {ρ : List (ℕ × Bool)} {F₄ : CNF ℕ} {v : ℕ}
    (hF₄ : ∀ c ∈ F₄, c.length ≤ 4 ∧ (c.map Prod.fst).Nodup)
    (hnone : evalPartial ρ v = none) :
    formulaFailScaled (yanaStep F₄ ρ v) F₄ ≤ formulaFailScaled ρ F₄ := by
  have hlin : 359 * formulaFailScaled ((v, true) :: ρ) F₄ +
      1641 * formulaFailScaled ((v, false) :: ρ) F₄ = 2000 * formulaFailScaled ρ F₄ := by
    unfold formulaFailScaled
    induction F₄ with
    | nil => simp
    | cons c r ih =>
      simp only [List.map_cons, List.sum_cons]
      have hc := hF₄ c List.mem_cons_self
      have h1 := clauseFailScaled_linear hc.1 hc.2 hnone
      have h2 := ih fun d hd => hF₄ d (List.mem_cons_of_mem _ hd)
      omega
  unfold yanaStep
  split_ifs <;> omega

private theorem evalPartial_foldl_yanaStep_none {F₄ : CNF ℕ} {vs : List ℕ} {ρ : List (ℕ × Bool)}
    {x : ℕ} (hx_not : x ∉ vs) (hx_ρ : evalPartial ρ x = none) :
    evalPartial (vs.foldl (yanaStep F₄) ρ) x = none := by
  induction vs generalizing ρ with
  | nil => exact hx_ρ
  | cons v r ih =>
    simp only [List.foldl_cons]
    have hne : v ≠ x := fun h => hx_not (h ▸ List.mem_cons_self)
    have hnot_r : x ∉ r := fun h => hx_not (List.mem_cons_of_mem _ h)
    apply ih hnot_r
    unfold yanaStep
    split_ifs <;> rw [evalPartial_cons_ne _ _ hne] <;> exact hx_ρ

private theorem evalPartial_foldl_yanaStep_some {F₄ : CNF ℕ} {vs : List ℕ} {ρ : List (ℕ × Bool)}
    {x : ℕ} (hx : x ∈ vs ∨ (evalPartial ρ x).isSome) :
    (evalPartial (vs.foldl (yanaStep F₄) ρ) x).isSome := by
  induction vs generalizing ρ with
  | nil =>
    rcases hx with h | h
    · cases h
    · exact h
  | cons v r ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hv : v = x
    · subst hv; right
      unfold yanaStep
      split_ifs <;> simp [evalPartial_cons_eq]
    · rcases hx with h | h
      · rcases List.mem_cons.mp h with rfl | hr
        · exact absurd rfl hv
        · exact Or.inl hr
      · right
        unfold yanaStep
        split_ifs <;> rw [evalPartial_cons_ne _ _ hv] <;> exact h

private theorem formulaFailScaled_foldl_le {F₄ : CNF ℕ} {vs : List ℕ} {ρ : List (ℕ × Bool)}
    (hF₄ : ∀ c ∈ F₄, c.length ≤ 4 ∧ (c.map Prod.fst).Nodup)
    (hnd : vs.Nodup) (hdisj : ∀ v ∈ vs, evalPartial ρ v = none) :
    formulaFailScaled (vs.foldl (yanaStep F₄) ρ) F₄ ≤ formulaFailScaled ρ F₄ := by
  induction vs generalizing ρ with
  | nil => exact le_rfl
  | cons v r ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hv_none := hdisj v List.mem_cons_self
    have hstep := formulaFailScaled_step_le hF₄ hv_none
    have hdisj' : ∀ w ∈ r, evalPartial (yanaStep F₄ ρ v) w = none := fun w hw => by
      have hne : v ≠ w := fun h => hnd.1 (h ▸ hw)
      unfold yanaStep
      split_ifs <;> rw [evalPartial_cons_ne _ _ hne] <;>
        exact hdisj w (List.mem_cons_of_mem _ hw)
    exact (ih hnd.2 hdisj').trans hstep

private theorem clauseFailScaled_of_total {ρ : List (ℕ × Bool)} {c : Clause ℕ}
    (htot : ∀ l ∈ c, (evalPartial ρ l.1).isSome) :
    clauseFailScaled ρ c = if Clause.eval (evalAssoc ρ) c then 0 else 2000 ^ 4 := by
  have hany : c.any (fun l => evalPartial ρ l.1 == some l.2) = Clause.eval (evalAssoc ρ) c := by
    rw [Bool.eq_iff_iff, List.any_eq_true, Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, h⟩ <;> refine ⟨l, hl, ?_⟩
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (htot l hl)
      rw [hb] at h
      have hbl : b = l.2 := by simpa using h
      simp [evalAssoc, hb, hbl]
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (htot l hl)
      simp only [evalAssoc, hb, Option.getD_some] at h
      simp [hb, h]
  unfold clauseFailScaled
  rw [hany]
  split_ifs
  · rfl
  · have hrem : c.filter (fun l => (evalPartial ρ l.1).isNone) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (htot l hl)
      simp [hb]
    simp [hrem]

/-- Exact `ℕ` version of Lemma `yana`: on a simplified formula `F`, if
`3658 * k ≤ 1000 * (2 * m + n)` (i.e. `m + n/2 ≥ 1.829 * k`), then `yanaAssign F` satisfies at
least `k` clauses of `F`. -/
theorem yanaAssign_satCount_ge_of_nat {F : CNF ℕ} {k : ℕ}
    (hS : IsSimplified F) (hbound : 3658 * k ≤ 1000 * (2 * F.length + F.numVars)) :
    k ≤ satCount (evalAssoc (yanaAssign F)) F := by
  set F₄ := F.map (fun c => c.take 4)
  have hF₄_spec : ∀ c ∈ F₄, c.length ≤ 4 ∧ (c.map Prod.fst).Nodup := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    refine ⟨by simp, ?_⟩
    rcases hS.2.2.1 c₀ hc₀ with h1 | h4
    · obtain ⟨x, _, rfl⟩ := isSimplified_unit_clause_eq hS hc₀ h1
      simp
    · have hnu : c₀ ∈ nonUnitClauses F := List.mem_filter.mpr ⟨hc₀, decide_eq_true (by omega)⟩
      have hnd := (isSimplified_nonUnit_spec hS hnu).2.2.2
      exact hnd.sublist (List.take_sublist 4 c₀ |>.map Prod.fst)
  -- Step 1: initial scaled falsification expectation on `ρ = []`
  have hinit : formulaFailScaled [] F₄ =
      F.numVars * (359 * 2000 ^ 3) + (F.length - F.numVars) * 1641 ^ 4 := by
    have hp := (isSimplified_perm_split hS).map (fun c => c.take 4)
    unfold formulaFailScaled
    rw [(hp.map (clauseFailScaled [])).sum_eq, List.map_append, List.map_append, List.sum_append]
    have hunit_sum : (((F.distinctVars.map (fun x => [(x, false)])).map (fun c => c.take 4)).map
        (clauseFailScaled [])).sum = F.numVars * (359 * 2000 ^ 3) := by
      rw [← CNF.length_distinctVars]
      induction F.distinctVars with
      | nil => simp
      | cons x r ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        have hc : clauseFailScaled [] ([(x, false)].take 4) = 359 * 2000 ^ 3 := by
          simp [clauseFailScaled, evalPartial]
        rw [hc]; ring
    have hnon_sum : (((nonUnitClauses F).map (fun c => c.take 4)).map
        (clauseFailScaled [])).sum = (F.length - F.numVars) * 1641 ^ 4 := by
      rw [← isSimplified_nonUnit_length hS]
      have hall : ∀ c ∈ nonUnitClauses F, clauseFailScaled [] (c.take 4) = 1641 ^ 4 := by
        intro c hc
        obtain ⟨h4, _, hpos, _⟩ := isSimplified_nonUnit_spec hS hc
        have hlen4 : (c.take 4).length = 4 := by simp [Nat.min_eq_left h4]
        have hrem : (c.take 4).filter (fun l => (evalPartial [] l.1).isNone) = c.take 4 := by
          apply List.filter_eq_self.mpr; intro l _; simp [evalPartial]
        have hany : (c.take 4).any (fun l => evalPartial [] l.1 == some l.2) = false := by
          apply List.any_eq_false.mpr; intro l _; simp [evalPartial]
        have hprod : ((c.take 4).map (fun l => if l.2 then 1641 else 359)).prod = 1641 ^ 4 := by
          have hconst : (c.take 4).map (fun l => if l.2 then 1641 else 359) =
              List.replicate 4 1641 := by
            apply List.eq_replicate_iff.mpr
            refine ⟨by rw [List.length_map, hlen4], fun y hy => ?_⟩
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
            have hl' := List.mem_of_mem_take hl
            simp [hpos l hl']
          rw [hconst, List.prod_replicate]
        unfold clauseFailScaled
        rw [hany]; simp only [Bool.false_eq_true, ↓reduceIte, hrem, hlen4, Nat.sub_self, pow_zero,
          Nat.mul_one, hprod]
      have haux : ∀ l : CNF ℕ, (∀ c ∈ l, clauseFailScaled [] (c.take 4) = 1641 ^ 4) →
          ((l.map (fun c => c.take 4)).map (clauseFailScaled [])).sum = l.length * 1641 ^ 4 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons c r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]; ring
      exact haux (nonUnitClauses F) hall
    rw [hunit_sum, hnon_sum]
  -- Step 2: foldl does not increase `formulaFailScaled`
  have hle_init : formulaFailScaled (yanaAssign F) F₄ ≤ formulaFailScaled [] F₄ :=
    formulaFailScaled_foldl_le hF₄_spec F.nodup_distinctVars fun _ _ => rfl
  -- Step 3: every literal of `F₄` is assigned, so `formulaFailScaled` counts unsat clauses
  have hfinal : formulaFailScaled (yanaAssign F) F₄ =
      (F.length - satCount (evalAssoc (yanaAssign F)) F₄) * 2000 ^ 4 := by
    have htot : ∀ c ∈ F₄, ∀ l ∈ c, (evalPartial (yanaAssign F) l.1).isSome := by
      intro c hc l hl
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hl₀ := List.mem_of_mem_take hl
      have hv : l.1 ∈ F.distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c₀, hc₀, l.2, hl₀⟩)
      exact evalPartial_foldl_yanaStep_some (Or.inl hv)
    have hlen_F4 : F₄.length = F.length := List.length_map _
    rw [← hlen_F4]
    unfold formulaFailScaled; rw [satCount_eq_countP]
    have haux : ∀ l : CNF ℕ, (∀ c ∈ l, ∀ x ∈ c, (evalPartial (yanaAssign F) x.1).isSome) →
        (l.map (clauseFailScaled (yanaAssign F))).sum =
        (l.length - l.countP (Clause.eval (evalAssoc (yanaAssign F)))) * 2000 ^ 4 := fun l => by
      induction l with
      | nil => intro _; simp
      | cons c r ih =>
        intro h
        have h1 := clauseFailScaled_of_total (h c List.mem_cons_self)
        have h2 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
        have hle := List.countP_le_length (p := Clause.eval (evalAssoc (yanaAssign F))) (l := r)
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, h1, h2]
        split_ifs <;> omega
    exact haux F₄ htot
  -- Step 4: `satCount σ F₄ ≤ satCount σ F` (since `c.take 4 ⊆ c`)
  have hsat_mono : satCount (evalAssoc (yanaAssign F)) F₄ ≤
      satCount (evalAssoc (yanaAssign F)) F := by
    rw [satCount_eq_countP]; dsimp only [F₄]
    rw [List.countP_map]
    exact List.countP_mono_left fun c _ h => by
      dsimp only [Function.comp_def] at h
      rw [Clause.eval_eq_true_iff] at h ⊢
      obtain ⟨l, hl, hev⟩ := h
      exact ⟨l, List.mem_of_mem_take hl, hev⟩
  -- Step 5: exact `ℕ` arithmetic!
  have hn_le : F.numVars ≤ F.length := isSimplified_numVars_le_length hS
  have hsat_le : satCount (evalAssoc (yanaAssign F)) F₄ ≤ F.length := by
    have := satCount_le_length (evalAssoc (yanaAssign F)) F₄
    simpa [F₄] using this
  -- `2000^4 = 16_000_000_000_000`, `359 * 2000^3 = 2_872_000_000_000`, `1641^4 = 7_251_607_212_961`
  have hpow1 : 2000 ^ 4 = 16000000000000 := by decide
  have hpow2 : 359 * 2000 ^ 3 = 2872000000000 := by decide
  have hpow3 : 1641 ^ 4 = 7251608080161 := by decide
  rw [hinit, hpow2, hpow3] at hle_init
  rw [hfinal, hpow1] at hle_init
  omega

/-- **Lemma `yana` (Section 5.1)**: For any simplified instance `(F, k)` with `m` clauses and `n`
variables satisfying `m + n / 2 ≥ 1.829 * k`, the deterministic polynomial-time assignment
`yanaAssign F` satisfies at least `k` clauses of `F` (so `(F, k)` is a Yes-instance). -/
theorem lemma_yana {F : CNF ℕ} {k : ℕ} (hS : IsSimplified F)
    (hbound : (1829 / 1000 : ℝ) * (k : ℝ) ≤ (F.length : ℝ) + (F.numVars : ℝ) / 2) :
    k ≤ satCount (evalAssoc (yanaAssign F)) F ∧ YesInstance F k := by
  have hnat : 3658 * k ≤ 1000 * (2 * F.length + F.numVars) := by
    have hr : ((3658 * k : ℕ) : ℝ) ≤ ((1000 * (2 * F.length + F.numVars) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  have hsat := yanaAssign_satCount_ge_of_nat hS hnat
  exact ⟨hsat, evalAssoc (yanaAssign F), hsat⟩

/-! ### Lemma `chennew`: Reduction of Simplified MaxSAT to Bounded-4 Set Cover -/

/-- Set of non-unit clause indices containing the positive literal `(x, true)`. -/
@[expose] def varClauseSet (F : CNF ℕ) (x : ℕ) : List ℕ :=
  let nu := nonUnitClauses F
  (List.range nu.length).filter (fun j => decide ((x, true) ∈ nu.getD j []))

/-- Reduction of a simplified CNF formula `F` to a bounded-4 `SetSystem`: ground elements are
non-unit clause indices `0, ..., m - n - 1`, and sets correspond to `x ∈ F.distinctVars`. -/
@[expose] def toSetSystem (F : CNF ℕ) : SetSystem :=
  ⟨List.range (nonUnitClauses F).length, F.distinctVars.map (varClauseSet F)⟩

/-- Construct a MaxSAT assignment from a set-cover index list `C : List ℕ` of `toSetSystem F`:
assigns `true` to each variable whose corresponding set index appears in `C`. -/
@[expose] def assignmentOfCover (F : CNF ℕ) (C : List ℕ) (x : ℕ) : Bool :=
  decide (x ∈ (C.filter (fun i => decide (i < F.distinctVars.length))).map
    (fun i => F.distinctVars.getD i 0))

/-- Explicit association-list representation of `assignmentOfCover F C`, suitable for multi-tape
Turing machine output. -/
@[expose] def assignmentListOfCover (F : CNF ℕ) (C : List ℕ) : List (ℕ × Bool) :=
  let chosen := (C.filter (fun i => decide (i < F.distinctVars.length))).map
    (fun i => F.distinctVars.getD i 0)
  F.distinctVars.map (fun x => (x, decide (x ∈ chosen)))

theorem evalAssoc_assignmentListOfCover (F : CNF ℕ) (C : List ℕ) (x : ℕ) :
    evalAssoc (assignmentListOfCover F C) x = assignmentOfCover F C x := by
  unfold evalAssoc evalPartial assignmentListOfCover assignmentOfCover
  set chosen := (C.filter (fun i => decide (i < F.distinctVars.length))).map
    (fun i => F.distinctVars.getD i 0)
  have hfind : ∀ (l : List ℕ),
      ((l.map (fun y => (y, decide (y ∈ chosen)))).find? (fun p => decide (p.1 = x))).map Prod.snd =
        if x ∈ l then some (decide (x ∈ chosen)) else none := fun l => by
    induction l with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.find?_cons]
      by_cases hy : y = x
      · subst hy; simp
      · rw [decide_eq_false hy]
        change Option.map Prod.snd
            (List.find? (fun p => decide (p.1 = x))
              (List.map (fun y => (y, decide (y ∈ chosen))) ys)) =
          if x ∈ y :: ys then some (decide (x ∈ chosen)) else none
        rw [ih]
        by_cases hmem : x ∈ ys <;> simp [hmem, Ne.symm hy]
  rw [hfind F.distinctVars]
  by_cases hx : x ∈ F.distinctVars
  · simp [hx]
  · simp only [hx, ↓reduceIte, Option.getD_none]
    symm
    rw [decide_eq_false_iff_not, List.mem_map]
    rintro ⟨i, hi, rfl⟩
    have hilt : i < F.distinctVars.length := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
    rw [List.getD_eq_getElem _ _ hilt] at hx
    exact hx (List.getElem_mem hilt)

theorem toSetSystem_ground_length {F : CNF ℕ} (hS : IsSimplified F) :
    (toSetSystem F).ground.length = F.length - F.numVars := by
  simp only [toSetSystem, List.length_range]
  exact isSimplified_nonUnit_length hS

theorem toSetSystem_sets_length (F : CNF ℕ) :
    (toSetSystem F).sets.length = F.numVars := by
  simp only [toSetSystem, List.length_map, CNF.length_distinctVars]

theorem varClauseSet_length {F : CNF ℕ} (x : ℕ) :
    (varClauseSet F x).length = litOcc (nonUnitClauses F) (x, true) := by
  unfold varClauseSet; rw [litOcc_eq_countP]
  set nu := nonUnitClauses F
  have haux : ∀ (l : CNF ℕ),
      ((List.range l.length).filter (fun j => decide ((x, true) ∈ l.getD j []))).length =
      l.countP (fun c => decide ((x, true) ∈ c)) := fun l => by
    induction l with
    | nil => simp
    | cons c r ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.getD_cons_zero,
        List.countP_cons]
      have hmap : ((List.range r.length).map (· + 1)).filter
          (fun j => decide ((x, true) ∈ (c :: r).getD j [])) =
          ((List.range r.length).filter
            (fun j => decide ((x, true) ∈ r.getD j []))).map (· + 1) := by
        rw [List.filter_map]; rfl
      rw [hmap]
      by_cases h : (x, true) ∈ c
      · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_map, ih]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_map, ih,
          Nat.add_zero]
  exact haux nu

theorem toSetSystem_normalized {F : CNF ℕ} (hS : IsSimplified F) :
    NormalizedSC (toSetSystem F) := by
  refine ⟨List.nodup_range, fun A hA => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
  refine ⟨List.nodup_range.filter _, ?_, fun j hj => List.mem_of_mem_filter hj⟩
  rw [varClauseSet_length, isSimplified_litOcc_pos_eq_nonUnit hS]
  have hdeg := varDeg_pos_iff_mem_distinctVars.mpr hx
  rcases (hS.2.2.2 x hdeg).1 with h3 | h4 <;> omega

theorem toSetSystem_coverable {F : CNF ℕ} (hS : IsSimplified F) :
    (toSetSystem F).Coverable := by
  refine ⟨Finset.univ, fun j hj => ?_⟩
  have hjlt : j < (nonUnitClauses F).length := List.mem_range.mp hj
  set c := (nonUnitClauses F)[j]
  have hc_mem : c ∈ nonUnitClauses F := List.getElem_mem hjlt
  obtain ⟨h4, _, hpos, _⟩ := isSimplified_nonUnit_spec hS hc_mem
  cases hc_eq : c with
  | nil => simp [hc_eq] at h4
  | cons l r =>
    have hl_mem : l ∈ c := by rw [hc_eq]; exact List.mem_cons_self
    have hlb : l.2 = true := hpos l hl_mem
    have hl_eq : l = (l.1, true) := Prod.ext rfl hlb
    have hx_mem : l.1 ∈ F.distinctVars := by
      have hcf := List.mem_of_mem_filter hc_mem
      exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hcf, true, hl_eq ▸ hl_mem⟩)
    obtain ⟨i, hilt, hget⟩ := List.getElem_of_mem hx_mem
    refine ⟨⟨i, hilt.trans_eq (List.length_map _).symm⟩, Finset.mem_univ _, ?_⟩
    simp only [toSetSystem, Fin.getElem_fin, List.getElem_map, hget, varClauseSet, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact ⟨hjlt, by rw [List.getD_eq_getElem _ _ hjlt]; exact hl_eq ▸ hl_mem⟩

theorem toSetSystem_scMeasure_le_bound {F : CNF ℕ} (hS : IsSimplified F) :
    scMeasure (toSetSystem F) ≤ 30 * (2 * F.length + F.numVars) := by
  have hle := scMeasure_le (toSetSystem F)
  rw [toSetSystem_ground_length hS, toSetSystem_sets_length] at hle
  have hn := isSimplified_numVars_le_length hS
  omega

theorem toSetSystem_scMeasure_le_110_mul {F : CNF ℕ} {k : ℕ}
    (hS : IsSimplified F) (hsmall : 1000 * (2 * F.length + F.numVars) < 3658 * k) :
    scMeasure (toSetSystem F) ≤ 110 * k := by
  have h1 := toSetSystem_scMeasure_le_bound hS
  omega

private theorem length_filter_add_not_simp {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

/-- Every cover index list `C` of `toSetSystem F` (`isCoverList = true`) produces an assignment
satisfying at least `F.length - C.length` clauses of `F`. -/
theorem satCount_assignmentOfCover_ge {F : CNF ℕ} (hS : IsSimplified F) {C : List ℕ}
    (hcov : (toSetSystem F).isCoverList C = true) :
    F.length - C.length ≤ satCount (assignmentOfCover F C) F := by
  obtain ⟨_, hcov2⟩ := (SetSystem.isCoverList_eq_true_iff (toSetSystem F) C).mp hcov
  set σ := assignmentOfCover F C
  have hp := isSimplified_perm_split hS
  have hsat_split : satCount σ F =
      satCount σ (F.distinctVars.map (fun x => [(x, false)])) +
      satCount σ (nonUnitClauses F) := by
    simp only [satCount_eq_countP]
    rw [hp.countP_eq, List.countP_append]
  have hsat_nu : satCount σ (nonUnitClauses F) = (nonUnitClauses F).length := by
    rw [satCount_eq_countP]
    rw [List.countP_eq_length]
    intro c hc
    obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨i, hiC, hilt, hj_in⟩ := hcov2 j (List.mem_range.mpr hjlt)
    have hilt' : i < F.distinctVars.length := by
      simpa only [toSetSystem, List.length_map] using hilt
    simp only [toSetSystem, List.getElem_map, varClauseSet, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hj_in
    have hmem_c : (F.distinctVars[i], true) ∈ (nonUnitClauses F)[j] := by
      have h2 := hj_in.2
      rwa [List.getD_eq_getElem _ _ hjlt] at h2
    rw [Clause.eval_eq_true_iff]
    refine ⟨(F.distinctVars[i], true), hmem_c, ?_⟩
    simp only [σ, assignmentOfCover, decide_eq_true_eq]
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hiC, decide_eq_true hilt'⟩, ?_⟩
    exact List.getD_eq_getElem _ _ hilt'
  have hsat_unit :
      F.numVars - C.length ≤ satCount σ (F.distinctVars.map (fun x => [(x, false)])) := by
    let chosen := (C.filter (fun i => decide (i < F.distinctVars.length))).map
      (fun i => F.distinctVars.getD i 0)
    have hchosen_len : chosen.length ≤ C.length := by
      simp only [chosen, List.length_map]; exact List.length_filter_le _ _
    have hunsat_le :
        (F.distinctVars.filter (fun x => decide (x ∈ chosen))).length ≤ chosen.length := by
      have hsub :
          (F.distinctVars.filter (fun x => decide (x ∈ chosen))).toFinset ⊆ chosen.toFinset := by
        intro x hx
        exact List.mem_toFinset.mpr
          (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (F.nodup_distinctVars.filter _)] at hcard
      exact hcard.trans (List.toFinset_card_le _)
    have hsat_eq : satCount σ (F.distinctVars.map (fun x => [(x, false)])) =
        (F.distinctVars.filter (fun x => decide (x ∉ chosen))).length := by
      rw [satCount_eq_countP]
      rw [List.countP_map, List.countP_eq_length_filter]
      congr 1; apply List.filter_congr; intro x _
      simp only [Function.comp_def, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
      rw [Bool.eq_iff_iff, Literal.eval_eq_true_iff]
      change (decide (x ∈ chosen) = false) ↔ decide (x ∉ chosen) = true
      by_cases hx : x ∈ chosen <;> simp [hx]
    have hsplit : (F.distinctVars.filter (fun x => decide (x ∈ chosen))).length +
        (F.distinctVars.filter (fun x => decide (x ∉ chosen))).length = F.distinctVars.length := by
      have hs := length_filter_add_not_simp F.distinctVars (fun x => decide (x ∈ chosen))
      have hnot : F.distinctVars.filter (fun x => !decide (x ∈ chosen)) =
          F.distinctVars.filter (fun x => decide (x ∉ chosen)) := by
        apply List.filter_congr; intro x _; by_cases hx : x ∈ chosen <;> simp [hx]
      rw [hnot] at hs; exact hs
    rw [CNF.length_distinctVars] at hsplit
    omega
  rw [hsat_split, hsat_nu, isSimplified_nonUnit_length hS]
  have hn := isSimplified_numVars_le_length hS
  omega

/-- Every simplified formula `F` admits an optimal assignment satisfying all non-unit clauses,
yielding a set cover of `toSetSystem F` of cardinality `F.length - maxSatOpt F`. -/
theorem exists_cover_of_maxSatOpt {F : CNF ℕ} (hS : IsSimplified F) :
    ∃ C : Finset (Fin (toSetSystem F).sets.length),
      (toSetSystem F).IsCover C ∧ C.card = F.length - maxSatOpt F := by
  have hfix : ∀ (n : ℕ) (σ : ℕ → Bool),
      (nonUnitClauses F).countP (fun c => !Clause.eval σ c) ≤ n →
      ∃ σ' : ℕ → Bool, satCount σ F ≤ satCount σ' F ∧
        ∀ c ∈ nonUnitClauses F, Clause.eval σ' c = true := fun n => by
    induction n with
    | zero =>
      intro σ h0
      refine ⟨σ, le_rfl, fun c hc => ?_⟩
      by_contra hne
      have hf : !Clause.eval σ c = true := by cases h : Clause.eval σ c <;> simp_all
      have hpos : 0 < (nonUnitClauses F).countP (fun c => !Clause.eval σ c) :=
        List.countP_pos_iff.mpr ⟨c, hc, hf⟩
      omega
    | succ n ih =>
      intro σ hle
      by_cases hall : ∀ c ∈ nonUnitClauses F, Clause.eval σ c = true
      · exact ⟨σ, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨c₀, hc₀, hunsat⟩ := hall
        obtain ⟨h4, _, hpos, _⟩ := isSimplified_nonUnit_spec hS hc₀
        cases hc_eq : c₀ with
        | nil => simp [hc_eq] at h4
        | cons l r =>
          have hl_mem : l ∈ c₀ := by rw [hc_eq]; exact List.mem_cons_self
          have hlb : l.2 = true := hpos l hl_mem
          have hl_eq : l = (l.1, true) := Prod.ext rfl hlb
          have hx_deg : 0 < varDeg F l.1 := by
            rw [varDeg_eq_add]
            have := (litOcc_pos_iff F (l.1, true)).mpr
              ⟨c₀, List.mem_of_mem_filter hc₀, hl_eq ▸ hl_mem⟩
            omega
          have hf1 : litOcc F (l.1, false) = 1 := (hS.2.2.2 l.1 hx_deg).2.2.1
          set τ := setLit σ (l.1, true)
          have hsat_ge : satCount σ F ≤ satCount τ F :=
            satCount_le_satCount_setLit_of_unsat (List.mem_of_mem_filter hc₀)
              (hl_eq ▸ hl_mem) (Bool.eq_false_iff.mpr hunsat)
              (by simpa [Std.Sat.Literal.negate] using hf1.le)
          have hnu_mono : ∀ c ∈ nonUnitClauses F,
              Clause.eval σ c = true → Clause.eval τ c = true := by
            intro c hc hcsat
            rw [Clause.eval_eq_true_iff] at hcsat ⊢
            obtain ⟨l', hl', hev⟩ := hcsat
            refine ⟨l', hl', ?_⟩
            have hl'b : l'.2 = true := (isSimplified_nonUnit_spec hS hc).2.2.1 l' hl'
            by_cases hv : l'.1 = l.1
            · have heq : l' = (l.1, true) := Prod.ext hv hl'b
              rw [heq]; exact eval_setLit_self σ (l.1, true)
            · rw [show τ l'.1 = σ l'.1 from setLit_eq_of_ne σ hv]
              exact hev
          have hc₀_sat : Clause.eval τ c₀ = true :=
            (Clause.eval_eq_true_iff τ c₀).mpr
              ⟨(l.1, true), hl_eq ▸ hl_mem, eval_setLit_self σ (l.1, true)⟩
          have hdrop : (nonUnitClauses F).countP (fun c => !Clause.eval τ c) <
              (nonUnitClauses F).countP (fun c => !Clause.eval σ c) := by
            have hp := List.perm_cons_erase hc₀
            rw [hp.countP_eq, hp.countP_eq, List.countP_cons, List.countP_cons, hc₀_sat,
              Bool.eq_false_iff.mpr hunsat]
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have hle_er : ((nonUnitClauses F).erase c₀).countP (fun c => !Clause.eval τ c) ≤
                ((nonUnitClauses F).erase c₀).countP (fun c => !Clause.eval σ c) :=
              List.countP_mono_left fun c hc h => by
                by_contra hne
                have hsat : Clause.eval σ c = true := by
                  cases hc_e : Clause.eval σ c
                  · rw [hc_e] at hne; exact absurd rfl hne
                  · rfl
                have hts := hnu_mono c (List.mem_of_mem_erase hc) hsat
                simp [hts] at h
            omega
          obtain ⟨σ', hle', hall'⟩ := ih τ (by omega)
          exact ⟨σ', hsat_ge.trans hle', hall'⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_optimal_assignment F
  obtain ⟨σ, hle_opt, hall_nu⟩ := hfix (nonUnitClauses F).length σ₀ List.countP_le_length
  have hopt_σ : satCount σ F = maxSatOpt F :=
    le_antisymm (satCount_le_maxSatOpt σ F) (hσ₀ ▸ hle_opt)
  let C : Finset (Fin (toSetSystem F).sets.length) :=
    Finset.univ.filter (fun i => σ (F.distinctVars.getD i.1 0) = true)
  refine ⟨C, fun j hj => ?_, ?_⟩
  · have hjlt : j < (nonUnitClauses F).length := List.mem_range.mp hj
    have hc_mem : (nonUnitClauses F)[j] ∈ nonUnitClauses F := List.getElem_mem hjlt
    have hsat := hall_nu _ hc_mem
    rw [Clause.eval_eq_true_iff] at hsat
    obtain ⟨l, hl_mem, hev⟩ := hsat
    have hlb : l.2 = true := (isSimplified_nonUnit_spec hS hc_mem).2.2.1 l hl_mem
    have hl_eq : l = (l.1, true) := Prod.ext rfl hlb
    have hσx : σ l.1 = true := by rw [hl_eq] at hev; exact hev
    have hx_mem : l.1 ∈ F.distinctVars :=
      CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨_, List.mem_of_mem_filter hc_mem, true, hl_eq ▸ hl_mem⟩)
    obtain ⟨i, hilt, hget⟩ := List.getElem_of_mem hx_mem
    refine ⟨⟨i, hilt.trans_eq (List.length_map _).symm⟩, ?_, ?_⟩
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ _ hilt, hget]; exact hσx
    · simp only [toSetSystem, Fin.getElem_fin, List.getElem_map, hget, varClauseSet,
        List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hjlt, by rw [List.getD_eq_getElem _ _ hjlt]; exact hl_eq ▸ hl_mem⟩
  · -- Show `C.card = F.length - maxSatOpt F`
    have hp := isSimplified_perm_split hS
    have hsat_split : satCount σ F =
        satCount σ (F.distinctVars.map (fun x => [(x, false)])) +
        (nonUnitClauses F).length := by
      simp only [satCount_eq_countP]
      rw [hp.countP_eq, List.countP_append, List.countP_eq_length.mpr hall_nu]
    have hcard_eq : C.card = (F.distinctVars.filter σ).length := by
      let f : Fin (toSetSystem F).sets.length → ℕ := fun i => F.distinctVars.getD i.1 0
      have hlen_eq : (toSetSystem F).sets.length = F.distinctVars.length := List.length_map _
      have hf_inj : Set.InjOn f (C : Set (Fin (toSetSystem F).sets.length)) := fun i _ j _ heq => by
        have hi : i.1 < F.distinctVars.length := hlen_eq ▸ i.2
        have hj : j.1 < F.distinctVars.length := hlen_eq ▸ j.2
        simp only [f, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
        have hfin : (⟨i.1, hi⟩ : Fin F.distinctVars.length) = ⟨j.1, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp F.nodup_distinctVars) heq
        exact Fin.ext (congrArg (fun k : Fin F.distinctVars.length => k.1) hfin)
      have himg : C.image f = (F.distinctVars.filter σ).toFinset := by
        ext x
        simp only [Finset.mem_image, C, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_filter]
        constructor
        · rintro ⟨i, hσi, rfl⟩
          have hi : i.1 < F.distinctVars.length := hlen_eq ▸ i.2
          simp only [f, List.getD_eq_getElem _ _ hi] at hσi ⊢
          exact ⟨List.getElem_mem hi, hσi⟩
        · rintro ⟨hx, hσx⟩
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
          refine ⟨⟨i, hlen_eq.symm ▸ hi⟩, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hi, hget]; exact hσx
          · simp only [f, List.getD_eq_getElem _ _ hi, hget]
      rw [← Finset.card_image_of_injOn hf_inj, himg,
        List.toFinset_card_of_nodup (F.nodup_distinctVars.filter _)]
    have hunit_sat : satCount σ (F.distinctVars.map (fun x => [(x, false)])) + C.card =
        F.numVars := by
      have hu_eq : satCount σ (F.distinctVars.map (fun x => [(x, false)])) =
          (F.distinctVars.filter (fun x => !σ x)).length := by
        rw [satCount_eq_countP]
        rw [List.countP_map, List.countP_eq_length_filter]
        congr 1; apply List.filter_congr; intro x _
        simp only [Function.comp_def, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
        rw [Bool.eq_iff_iff, Literal.eval_eq_true_iff]
        cases σ x <;> simp
      rw [hcard_eq, hu_eq, ← CNF.length_distinctVars]
      have hs := length_filter_add_not_simp F.distinctVars σ
      omega
    rw [isSimplified_nonUnit_length hS] at hsat_split
    have hn := isSimplified_numVars_le_length hS
    omega

/-- Exact identity relating the MaxSAT optimum of a simplified formula `F` to the minimum Set Cover
size of `toSetSystem F`. -/
theorem maxSatOpt_eq_sub_optCoverSize {F : CNF ℕ} (hS : IsSimplified F) :
    maxSatOpt F = F.length - (toSetSystem F).optCoverSize ∧
    (toSetSystem F).optCoverSize = F.length - maxSatOpt F := by
  obtain ⟨C₀, hC₀_cov, hC₀_len⟩ := exists_cover_of_maxSatOpt hS
  have hle : (toSetSystem F).optCoverSize ≤ F.length - maxSatOpt F :=
    hC₀_len ▸ SetSystem.optCoverSize_le hC₀_cov
  have hge : F.length - maxSatOpt F ≤ (toSetSystem F).optCoverSize := by
    obtain ⟨Cmin, hCmin_cov, hCmin_card⟩ :=
      SetSystem.exists_isCover_optCoverSize (toSetSystem_coverable hS)
    let I : List ℕ := Cmin.toList.map Fin.val
    have hI_cov : (toSetSystem F).isCoverList I = true := by
      rw [SetSystem.isCoverList_eq_true_iff]
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi; exact k.2
      · obtain ⟨k, hkC, hjk⟩ := hCmin_cov j hj
        exact ⟨k.1, List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hkC, rfl⟩, k.2, hjk⟩
    have hI_len : I.length = (toSetSystem F).optCoverSize := by
      simp only [I, List.length_map, Finset.length_toList, hCmin_card]
    have hsat := satCount_assignmentOfCover_ge hS hI_cov
    have hopt := satCount_le_maxSatOpt (assignmentOfCover F I) F
    omega
  have hopt_le : maxSatOpt F ≤ F.length := by
    obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    rw [← hσ]; exact satCount_le_length σ F
  exact ⟨by omega, by omega⟩

/-- **Lemma `chennew` (Section 5.1)**: From any minimum set cover index list `C` of `toSetSystem F`,
the polynomial-time constructed assignment `assignmentOfCover F C` is an optimal assignment for the
simplified MaxSAT formula `F`. -/
theorem lemma_chennew {F : CNF ℕ} (hS : IsSimplified F) {C : List ℕ}
    (hcov : (toSetSystem F).isCoverList C = true) (hmin : C.length = (toSetSystem F).optCoverSize) :
    IsOptimalAssignment F (assignmentOfCover F C) := by
  rw [isOptimalAssignment_iff]
  have hge := satCount_assignmentOfCover_ge hS hcov
  rw [hmin, (maxSatOpt_eq_sub_optCoverSize hS).2] at hge
  have hle := satCount_le_maxSatOpt (assignmentOfCover F C) F
  have hopt_le : maxSatOpt F ≤ F.length := by
    obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    rw [← hσ]; exact satCount_le_length σ F
  omega

/-- Association-list version of Lemma `chennew`: `evalAssoc (assignmentListOfCover F C)` is an
optimal assignment for `F`. -/
theorem lemma_chennew_assoc {F : CNF ℕ} (hS : IsSimplified F) {C : List ℕ}
    (hcov : (toSetSystem F).isCoverList C = true) (hmin : C.length = (toSetSystem F).optCoverSize) :
    IsOptimalAssignment F (evalAssoc (assignmentListOfCover F C)) := by
  have hopt := lemma_chennew hS hcov hmin
  rw [isOptimalAssignment_iff] at hopt ⊢
  rw [← hopt]
  exact satCount_congr fun v _ => evalAssoc_assignmentListOfCover F C v

/-- Finset version of Lemma `chennew` directly on `Cslib.Complexity.SetSystem.IsCover`. -/
theorem lemma_chennew_finset {F : CNF ℕ} (hS : IsSimplified F)
    {C : Finset (Fin (toSetSystem F).sets.length)}
    (hcov : (toSetSystem F).IsCover C) (hmin : C.card = (toSetSystem F).optCoverSize) :
    IsOptimalAssignment F (assignmentOfCover F (C.toList.map Fin.val)) := by
  apply lemma_chennew hS
  · rw [SetSystem.isCoverList_eq_true_iff]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi; exact k.2
    · obtain ⟨k, hkC, hjk⟩ := hcov j hj
      exact ⟨k.1, List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hkC, rfl⟩, k.2, hjk⟩
  · simp [hmin]

/-- Threshold equivalence between simplified MaxSAT and `scOpt (toSetSystem F)`. -/
theorem isSimplified_yesInstance_iff_scOpt {F : CNF ℕ} {k : ℕ} (hS : IsSimplified F) :
    YesInstance F k ↔ k ≤ F.length ∧ ∃ t, scOpt (toSetSystem F) = some t ∧ t ≤ F.length - k := by
  have hcov := toSetSystem_coverable hS
  have hsc : scOpt (toSetSystem F) = some (toSetSystem F).optCoverSize :=
    scOpt_eq_some_iff.mpr ⟨hcov, rfl⟩
  have hopt := maxSatOpt_eq_sub_optCoverSize hS
  have hmax_le : maxSatOpt F ≤ F.length := by
    obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    rw [← hσ]; exact satCount_le_length σ F
  rw [yesInstance_iff_le_maxSatOpt]
  constructor
  · intro hk
    exact ⟨hk.trans hmax_le, (toSetSystem F).optCoverSize, hsc, by omega⟩
  · rintro ⟨hklen, t, ht, htle⟩
    rw [hsc, Option.some.injEq] at ht
    subst ht; omega

/-! ### Exact `ℕ`-Power Arithmetic Bridge for Theorems `chenthm1` and `mainthm` -/

/-- `(394 / 393)^110 < 1.3226`. -/
private theorem scBase_pow_110_lt : scBase ^ 110 < (13226 / 10000 : ℝ) := by
  rw [scBase_eq_rat]; norm_num

/-- `1.3226 ≤ mainBase = 21705 / 16384`. -/
theorem simplified_base_le_mainBase : (13226 / 10000 : ℝ) ≤ mainBase := by
  rw [mainBase_eq_rat]; norm_num

/-- On any simplified formula with `1000 * (2 * m + n) < 3658 * k`, the Set Cover branching
potential `scBase ^ scMeasure (toSetSystem F)` is bounded by `1.3226 ^ k` (and hence by
`mainBase ^ k`). -/
theorem scBase_pow_toSetSystem_le {F : CNF ℕ} {k : ℕ}
    (hS : IsSimplified F) (hsmall : 1000 * (2 * F.length + F.numVars) < 3658 * k) :
    scBase ^ scMeasure (toSetSystem F) ≤ (13226 / 10000 : ℝ) ^ k := by
  have hm := toSetSystem_scMeasure_le_110_mul hS hsmall
  have hge1 : (1 : ℝ) ≤ scBase := scBase_gt_one.le
  have hnn : (0 : ℝ) ≤ scBase ^ 110 := by positivity
  calc scBase ^ scMeasure (toSetSystem F)
      ≤ scBase ^ (110 * k) := pow_le_pow_right₀ hge1 hm
    _ = (scBase ^ 110) ^ k := pow_mul scBase 110 k
    _ ≤ (13226 / 10000 : ℝ) ^ k := pow_le_pow_left₀ hnn scBase_pow_110_lt.le k


theorem isSimplified_iff (F : CNF ℕ) :
    IsSimplified F ↔
      WellFormedCNF F ∧
      (∀ x : ℕ, [(x, true)] ∉ F) ∧
      (∀ c ∈ F, c.length = 1 ∨ 4 ≤ c.length) ∧
      (∀ x : ℕ, 0 < varDeg F x →
        (litOcc F (x, true) = 3 ∨ litOcc F (x, true) = 4) ∧ IsSingleton F (x, true)) := Iff.rfl

theorem simplifiedMaxSAT_iff (q : MaxSATQuery) :
    q ∈ SimplifiedMaxSAT ↔ IsSimplified q.formula ∧ q ∈ MaxSATThreshold := Iff.rfl

theorem toSetSystem_ground (F : CNF ℕ) :
    (toSetSystem F).ground = List.range (nonUnitClauses F).length := rfl

end Papers.arxiv_1503_02920
