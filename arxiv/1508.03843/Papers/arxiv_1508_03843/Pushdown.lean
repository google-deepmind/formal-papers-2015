module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, "The Gremlin Graph
   Traversal Machine and Language", arXiv:1508.03843v1, https://arxiv.org/abs/1508.03843v1, DOI:
   https://doi.org/10.1145/2815072.2815073. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1508_03843.Automata

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic

/-!
# Pushdown Gremlin Converse: Every `PushdownForkStep` Recognizes a Context-Free Language

This module proves the converse to `gremlin_recognizes_cfl` for Section 6 of Marko A. Rodriguez,
*The Gremlin Graph Traversal Machine and Language* (`arXiv:1508.03843v1`, `main.tex:531`):

* `pushdownGremlin_isContextFree`: For any finite alphabet `Symbol`, finite control `Q`, finite
  stack alphabet `Γ`, and any `prog : PushdownForkStep Q Γ Symbol`, the language recognized by
  `prog.toOneWayFork` over `tapeLineGraph (wordTape w)` is `Language.IsContextFree`.
* `pushdownGremlin_iff_isContextFree`: Exact characterization `Language.IsContextFree L` iff `L` is
  recognized by a finite-state, finite-stack `PushdownForkStep` Gremlin machine.
-/

public section

namespace Papers.arxiv_1508_03843

private inductive PDAction (Q Γ Sym : Type*)
  | writeState : Q → PDAction Q Γ Sym
  | replaceTop : List Γ → PDAction Q Γ Sym
  | outStep : PDAction Q Γ Sym
  | guardSymbol : Option Sym → PDAction Q Γ Sym
  | guardTop : Q → Option Γ → PDAction Q Γ Sym

universe u₁ u₂ u₃

private def NFANode {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃} :
    PushdownForkStep Q Γ Sym → Type (max u₁ u₂ u₃)
  | .writeState _ | .replaceTop _ | .outStep | .fail => ULift.{max u₁ u₂ u₃} Bool
  | .chooseSymbol br => ULift.{max u₁ u₂ u₃} Bool ⊕ Σ sym? : Option Sym, NFANode (br sym?)
  | .chooseTop br => ULift.{max u₁ u₂ u₃} Bool ⊕ Σ p : Q × Option Γ, NFANode (br p.1 p.2)
  | .seq s₁ s₂ => NFANode s₁ ⊕ NFANode s₂
  | .union b₁ b₂ => ULift.{max u₁ u₂ u₃} Bool ⊕ NFANode b₁ ⊕ NFANode b₂

private noncomputable instance instFintypeNFANode {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃}
    [Fintype Q] [Fintype Γ] [Fintype Sym] :
    (s : PushdownForkStep Q Γ Sym) → Fintype (NFANode s)
  | .writeState _ | .replaceTop _ | .outStep | .fail =>
    Fintype.ofEquiv Bool Equiv.ulift.symm
  | .chooseSymbol br =>
    let _ : Fintype (ULift.{max u₁ u₂ u₃} Bool) := Fintype.ofEquiv Bool Equiv.ulift.symm
    let _ : ∀ sym?, Fintype (NFANode (br sym?)) := fun sym? ↦ instFintypeNFANode (br sym?)
    inferInstanceAs (Fintype (ULift.{max u₁ u₂ u₃} Bool ⊕ Σ sym? : Option Sym, NFANode (br sym?)))
  | .chooseTop br =>
    let _ : Fintype (ULift.{max u₁ u₂ u₃} Bool) := Fintype.ofEquiv Bool Equiv.ulift.symm
    let _ : ∀ p : Q × Option Γ, Fintype (NFANode (br p.1 p.2)) :=
      fun p ↦ instFintypeNFANode (br p.1 p.2)
    inferInstanceAs
      (Fintype (ULift.{max u₁ u₂ u₃} Bool ⊕ Σ p : Q × Option Γ, NFANode (br p.1 p.2)))
  | .seq s₁ s₂ =>
    let _ := instFintypeNFANode s₁
    let _ := instFintypeNFANode s₂
    inferInstanceAs (Fintype (NFANode s₁ ⊕ NFANode s₂))
  | .union b₁ b₂ =>
    let _ : Fintype (ULift.{max u₁ u₂ u₃} Bool) := Fintype.ofEquiv Bool Equiv.ulift.symm
    let _ := instFintypeNFANode b₁
    let _ := instFintypeNFANode b₂
    inferInstanceAs (Fintype (ULift.{max u₁ u₂ u₃} Bool ⊕ NFANode b₁ ⊕ NFANode b₂))

@[reducible] private def nfaStart {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃} :
    (s : PushdownForkStep Q Γ Sym) → NFANode s
  | .writeState _ | .replaceTop _ | .outStep | .fail => ULift.up false
  | .chooseSymbol _ | .chooseTop _ | .union _ _ => Sum.inl (ULift.up false)
  | .seq s₁ _ => Sum.inl (nfaStart s₁)

@[reducible] private def nfaDone {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃} :
    (s : PushdownForkStep Q Γ Sym) → NFANode s
  | .writeState _ | .replaceTop _ | .outStep | .fail => ULift.up true
  | .chooseSymbol _ | .chooseTop _ | .union _ _ => Sum.inl (ULift.up true)
  | .seq _ s₂ => Sum.inr (nfaDone s₂)

private inductive NFAEdge {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃} :
    (s : PushdownForkStep Q Γ Sym) → NFANode s → Option (PDAction Q Γ Sym) → NFANode s → Prop
  | writeState (q' : Q) :
      NFAEdge (.writeState q') (ULift.up false) (some (.writeState q')) (ULift.up true)
  | replaceTop (repl : List Γ) :
      NFAEdge (.replaceTop repl) (ULift.up false) (some (.replaceTop repl)) (ULift.up true)
  | outStep : NFAEdge .outStep (ULift.up false) (some .outStep) (ULift.up true)
  | chooseSymbol_enter (br : Option Sym → PushdownForkStep Q Γ Sym) (sym? : Option Sym) :
      NFAEdge (.chooseSymbol br) (Sum.inl (ULift.up false)) (some (.guardSymbol sym?))
        (Sum.inr ⟨sym?, nfaStart (br sym?)⟩)
  | chooseSymbol_inner (br : Option Sym → PushdownForkStep Q Γ Sym) (sym? : Option Sym)
      {u act v} (h : NFAEdge (br sym?) u act v) :
      NFAEdge (.chooseSymbol br) (Sum.inr ⟨sym?, u⟩) act (Sum.inr ⟨sym?, v⟩)
  | chooseSymbol_exit (br : Option Sym → PushdownForkStep Q Γ Sym) (sym? : Option Sym) :
      NFAEdge (.chooseSymbol br) (Sum.inr ⟨sym?, nfaDone (br sym?)⟩) none (Sum.inl (ULift.up true))
  | chooseTop_enter (br : Q → Option Γ → PushdownForkStep Q Γ Sym) (q : Q) (g? : Option Γ) :
      NFAEdge (.chooseTop br) (Sum.inl (ULift.up false)) (some (.guardTop q g?))
        (Sum.inr ⟨(q, g?), nfaStart (br q g?)⟩)
  | chooseTop_inner (br : Q → Option Γ → PushdownForkStep Q Γ Sym) (q : Q) (g? : Option Γ)
      {u act v} (h : NFAEdge (br q g?) u act v) :
      NFAEdge (.chooseTop br) (Sum.inr ⟨(q, g?), u⟩) act (Sum.inr ⟨(q, g?), v⟩)
  | chooseTop_exit (br : Q → Option Γ → PushdownForkStep Q Γ Sym) (q : Q) (g? : Option Γ) :
      NFAEdge (.chooseTop br) (Sum.inr ⟨(q, g?), nfaDone (br q g?)⟩) none (Sum.inl (ULift.up true))
  | seq_left {s₁ s₂ : PushdownForkStep Q Γ Sym} {u act v} (h : NFAEdge s₁ u act v) :
      NFAEdge (.seq s₁ s₂) (Sum.inl u) act (Sum.inl v)
  | seq_link (s₁ s₂ : PushdownForkStep Q Γ Sym) :
      NFAEdge (.seq s₁ s₂) (Sum.inl (nfaDone s₁)) none (Sum.inr (nfaStart s₂))
  | seq_right {s₁ s₂ : PushdownForkStep Q Γ Sym} {u act v} (h : NFAEdge s₂ u act v) :
      NFAEdge (.seq s₁ s₂) (Sum.inr u) act (Sum.inr v)
  | union_enter_left (b₁ b₂ : PushdownForkStep Q Γ Sym) :
      NFAEdge (.union b₁ b₂) (Sum.inl (ULift.up false)) none (Sum.inr (Sum.inl (nfaStart b₁)))
  | union_enter_right (b₁ b₂ : PushdownForkStep Q Γ Sym) :
      NFAEdge (.union b₁ b₂) (Sum.inl (ULift.up false)) none (Sum.inr (Sum.inr (nfaStart b₂)))
  | union_left {b₁ b₂ : PushdownForkStep Q Γ Sym} {u act v} (h : NFAEdge b₁ u act v) :
      NFAEdge (.union b₁ b₂) (Sum.inr (Sum.inl u)) act (Sum.inr (Sum.inl v))
  | union_right {b₁ b₂ : PushdownForkStep Q Γ Sym} {u act v} (h : NFAEdge b₂ u act v) :
      NFAEdge (.union b₁ b₂) (Sum.inr (Sum.inr u)) act (Sum.inr (Sum.inr v))
  | union_exit_left (b₁ b₂ : PushdownForkStep Q Γ Sym) :
      NFAEdge (.union b₁ b₂) (Sum.inr (Sum.inl (nfaDone b₁))) none (Sum.inl (ULift.up true))
  | union_exit_right (b₁ b₂ : PushdownForkStep Q Γ Sym) :
      NFAEdge (.union b₁ b₂) (Sum.inr (Sum.inr (nfaDone b₂))) none (Sum.inl (ULift.up true))

private theorem nfaEdge_start_false {Q Γ Sym : Type*} (s : PushdownForkStep Q Γ Sym)
    {u : NFANode s} {act : Option (PDAction Q Γ Sym)} : ¬ NFAEdge s u act (nfaStart s) := by
  induction s with
  | writeState _ | replaceTop _ | outStep | fail => intro h; cases h
  | chooseSymbol _ | chooseTop _ | union _ _ => intro h; cases h
  | seq s₁ _ ih₁ _ => intro h; cases h with | seq_left hl => exact ih₁ hl

private theorem finite_nfaEdge {Q : Type u₁} {Γ : Type u₂} {Sym : Type u₃}
    [Finite Q] [Finite Γ] [Finite Sym]
    (s : PushdownForkStep Q Γ Sym) (u : NFANode s) :
    {p : Option (PDAction Q Γ Sym) × NFANode s | NFAEdge s u p.1 p.2}.Finite := by
  induction s with
  | writeState q' =>
    refine (Set.finite_singleton (some (.writeState q'), ULift.up true)).subset ?_
    rintro ⟨_, _⟩ h; cases h; rfl
  | replaceTop repl =>
    refine (Set.finite_singleton (some (.replaceTop repl), ULift.up true)).subset ?_
    rintro ⟨_, _⟩ h; cases h; rfl
  | outStep =>
    refine (Set.finite_singleton (some .outStep, ULift.up true)).subset ?_
    rintro ⟨_, _⟩ h; cases h; rfl
  | fail => exact Set.finite_empty.subset fun ⟨_, _⟩ h ↦ by cases h
  | chooseSymbol br ih =>
    rcases u with ⟨⟨_ | _⟩⟩ | ⟨sym?, u'⟩
    · refine (Set.finite_range fun x : Option Sym ↦
          (some (.guardSymbol x), Sum.inr ⟨x, nfaStart (br x)⟩)).subset ?_
      rintro ⟨_, _⟩ h; cases h with | chooseSymbol_enter _ x => exact ⟨x, rfl⟩
    · exact Set.finite_empty.subset fun ⟨_, _⟩ h ↦ by cases h
    · refine (((ih sym? u').image fun p ↦ (p.1, Sum.inr ⟨sym?, p.2⟩)).union
          (Set.finite_singleton (none, Sum.inl (ULift.up true)))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | chooseSymbol_inner _ _ hi => exact Or.inl ⟨(act, _), hi, rfl⟩
      | chooseSymbol_exit => exact Or.inr rfl
  | chooseTop br ih =>
    rcases u with ⟨⟨_ | _⟩⟩ | ⟨⟨q, g?⟩, u'⟩
    · refine (Set.finite_range fun x : Q × Option Γ ↦
          (some (.guardTop x.1 x.2), Sum.inr ⟨x, nfaStart (br x.1 x.2)⟩)).subset ?_
      rintro ⟨_, _⟩ h; cases h with | chooseTop_enter _ q g? => exact ⟨(q, g?), rfl⟩
    · exact Set.finite_empty.subset fun ⟨_, _⟩ h ↦ by cases h
    · refine (((ih q g? u').image fun p ↦ (p.1, Sum.inr ⟨(q, g?), p.2⟩)).union
          (Set.finite_singleton (none, Sum.inl (ULift.up true)))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | chooseTop_inner _ _ _ hi => exact Or.inl ⟨(act, _), hi, rfl⟩
      | chooseTop_exit => exact Or.inr rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases u with u₁ | u₂
    · refine (((ih₁ u₁).image fun p ↦ (p.1, Sum.inl p.2)).union
          (Set.finite_singleton (none, Sum.inr (nfaStart s₂)))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | seq_left hi => exact Or.inl ⟨(act, _), hi, rfl⟩
      | seq_link => exact Or.inr rfl
    · refine ((ih₂ u₂).image fun p ↦ (p.1, Sum.inr p.2)).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | seq_right hi => exact ⟨(act, _), hi, rfl⟩
  | union b₁ b₂ ih₁ ih₂ =>
    rcases u with ⟨⟨_ | _⟩⟩ | u₁ | u₂
    · refine ((Set.finite_singleton (none, Sum.inr (Sum.inl (nfaStart b₁)))).union
          (Set.finite_singleton (none, Sum.inr (Sum.inr (nfaStart b₂))))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | union_enter_left => exact Or.inl rfl
      | union_enter_right => exact Or.inr rfl
    · exact Set.finite_empty.subset fun ⟨_, _⟩ h ↦ by cases h
    · refine (((ih₁ u₁).image fun p ↦ (p.1, Sum.inr (Sum.inl p.2))).union
          (Set.finite_singleton (none, Sum.inl (ULift.up true)))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | union_left hi => exact Or.inl ⟨(act, _), hi, rfl⟩
      | union_exit_left => exact Or.inr rfl
    · refine (((ih₂ u₂).image fun p ↦ (p.1, Sum.inr (Sum.inr p.2))).union
          (Set.finite_singleton (none, Sum.inl (ULift.up true)))).subset ?_
      rintro ⟨act, v⟩ h; cases h with
      | union_right hi => exact Or.inl ⟨(act, _), hi, rfl⟩
      | union_exit_right => exact Or.inr rfl

@[reducible] private def ActStep {Q Γ Sym : Type*} (w : List Sym) :
    PDAction Q Γ Sym → (ℤ × Q × List Γ) → (ℤ × Q × List Γ) → Prop
  | .writeState q', (loc, _, stk), c' => c' = (loc, q', stk)
  | .replaceTop repl, (loc, q, _ :: tail), c' => c' = (loc, q, repl ++ tail)
  | .replaceTop _, (_, _, []), _ => False
  | .outStep, (loc, q, stk), c' => c' = (loc + 1, q, stk)
  | .guardSymbol sym?, (loc, q, stk), c' => wordTape w loc = sym? ∧ c' = (loc, q, stk)
  | .guardTop q₀ g?, (loc, q, stk), c' => q = q₀ ∧ stk.head? = g? ∧ c' = (loc, q, stk)

private def NStep {Q Γ Sym : Type*} (s : PushdownForkStep Q Γ Sym) (w : List Sym) :
    (NFANode s × ℤ × Q × List Γ) → (NFANode s × ℤ × Q × List Γ) → Prop
  | (u, c), (v, c') =>
      (NFAEdge s u none v ∧ c = c') ∨ ∃ act, NFAEdge s u (some act) v ∧ ActStep w act c c'

private theorem reflTransGen_lift {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hf : ∀ {x y}, r₁ x y → r₂ (f x) (f y)) {a b : α}
    (h : Relation.ReflTransGen r₁ a b) : Relation.ReflTransGen r₂ (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | @tail _ c _ hbc ih => exact ih.tail (hf hbc)

private theorem nstep_chooseSymbol_lift {Q Γ Sym : Type*}
    {br : Option Sym → PushdownForkStep Q Γ Sym} {w : List Sym} {sym? : Option Sym}
    {u v : NFANode (br sym?)} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (br sym?) w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.chooseSymbol br) w)
      (Sum.inr ⟨sym?, u⟩, c) (Sum.inr ⟨sym?, v⟩, c') :=
  @reflTransGen_lift (NFANode (br sym?) × ℤ × Q × List Γ)
    (NFANode (.chooseSymbol br) × ℤ × Q × List Γ) _ _
    (fun p ↦ (Sum.inr ⟨sym?, p.1⟩, p.2)) (fun hst ↦ by
      rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
      · exact Or.inl ⟨NFAEdge.chooseSymbol_inner br sym? he, hEq⟩
      · exact Or.inr ⟨act, NFAEdge.chooseSymbol_inner br sym? he, ha⟩) _ _ h

private theorem nstep_chooseTop_lift {Q Γ Sym : Type*}
    {br : Q → Option Γ → PushdownForkStep Q Γ Sym} {w : List Sym} {q : Q} {g? : Option Γ}
    {u v : NFANode (br q g?)} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (br q g?) w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.chooseTop br) w)
      (Sum.inr ⟨(q, g?), u⟩, c) (Sum.inr ⟨(q, g?), v⟩, c') :=
  @reflTransGen_lift (NFANode (br q g?) × ℤ × Q × List Γ)
    (NFANode (.chooseTop br) × ℤ × Q × List Γ) _ _
    (fun p ↦ (Sum.inr ⟨(q, g?), p.1⟩, p.2)) (fun hst ↦ by
      rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
      · exact Or.inl ⟨NFAEdge.chooseTop_inner br q g? he, hEq⟩
      · exact Or.inr ⟨act, NFAEdge.chooseTop_inner br q g? he, ha⟩) _ _ h

private theorem nstep_seq_left_lift {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u v : NFANode s₁} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep s₁ w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.seq s₁ s₂) w) (Sum.inl u, c) (Sum.inl v, c') :=
  reflTransGen_lift (fun p ↦ (Sum.inl p.1, p.2)) (fun hst ↦ by
    rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
    · exact Or.inl ⟨NFAEdge.seq_left he, hEq⟩
    · exact Or.inr ⟨act, NFAEdge.seq_left he, ha⟩) h

private theorem nstep_seq_right_lift {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u v : NFANode s₂} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep s₂ w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.seq s₁ s₂) w) (Sum.inr u, c) (Sum.inr v, c') :=
  reflTransGen_lift (fun p ↦ (Sum.inr p.1, p.2)) (fun hst ↦ by
    rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
    · exact Or.inl ⟨NFAEdge.seq_right he, hEq⟩
    · exact Or.inr ⟨act, NFAEdge.seq_right he, ha⟩) h

private theorem nstep_union_left_lift {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u v : NFANode b₁} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep b₁ w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.union b₁ b₂) w)
      (Sum.inr (Sum.inl u), c) (Sum.inr (Sum.inl v), c') :=
  reflTransGen_lift (fun p ↦ (Sum.inr (Sum.inl p.1), p.2)) (fun hst ↦ by
    rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
    · exact Or.inl ⟨NFAEdge.union_left he, hEq⟩
    · exact Or.inr ⟨act, NFAEdge.union_left he, ha⟩) h

private theorem nstep_union_right_lift {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u v : NFANode b₂} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep b₂ w) (u, c) (v, c')) :
    Relation.ReflTransGen (NStep (.union b₁ b₂) w)
      (Sum.inr (Sum.inr u), c) (Sum.inr (Sum.inr v), c') :=
  reflTransGen_lift (fun p ↦ (Sum.inr (Sum.inr p.1), p.2)) (fun hst ↦ by
    rcases hst with ⟨he, hEq⟩ | ⟨act, he, ha⟩
    · exact Or.inl ⟨NFAEdge.union_right he, hEq⟩
    · exact Or.inr ⟨act, NFAEdge.union_right he, ha⟩) h

private theorem nstep_chooseSymbol_inv_aux {Q Γ Sym : Type*}
    {br : Option Sym → PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.chooseSymbol br) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.chooseSymbol br) w) a (Sum.inl (ULift.up true), c')) :
    ∀ {sym? : Option Sym} {u : NFANode (br sym?)} {c : ℤ × Q × List Γ},
      a = (Sum.inr ⟨sym?, u⟩, c) →
      Relation.ReflTransGen (NStep (br sym?) w) (u, c) (nfaDone (br sym?), c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ ha; cases ha
  | @head x y hxy hyb ih =>
    intro sym? u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | chooseSymbol_inner _ _ hi =>
        exact Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) (ih rfl)
      | chooseSymbol_exit =>
        cases Relation.ReflTransGen.cases_head hyb with
        | inl heq => cases heq; exact .refl
        | inr hstep =>
          rcases hstep with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
          rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
    · cases he with
      | chooseSymbol_inner _ _ hi =>
        exact Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) (ih rfl)

private theorem nstep_chooseSymbol_inv {Q Γ Sym : Type*}
    {br : Option Sym → PushdownForkStep Q Γ Sym} {w : List Sym} {sym? : Option Sym}
    {u : NFANode (br sym?)} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.chooseSymbol br) w)
      (Sum.inr ⟨sym?, u⟩, c) (Sum.inl (ULift.up true), c')) :
    Relation.ReflTransGen (NStep (br sym?) w) (u, c) (nfaDone (br sym?), c') :=
  nstep_chooseSymbol_inv_aux h rfl

private theorem nstep_chooseTop_inv_aux {Q Γ Sym : Type*}
    {br : Q → Option Γ → PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.chooseTop br) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.chooseTop br) w) a (Sum.inl (ULift.up true), c')) :
    ∀ {q : Q} {g? : Option Γ} {u : NFANode (br q g?)} {c : ℤ × Q × List Γ},
      a = (Sum.inr ⟨(q, g?), u⟩, c) →
      Relation.ReflTransGen (NStep (br q g?) w) (u, c) (nfaDone (br q g?), c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ _ ha; cases ha
  | @head x y hxy hyb ih =>
    intro q g? u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | chooseTop_inner _ _ _ hi =>
        exact Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) (ih rfl)
      | chooseTop_exit =>
        cases Relation.ReflTransGen.cases_head hyb with
        | inl heq => cases heq; exact .refl
        | inr hstep =>
          rcases hstep with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
          rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
    · cases he with
      | chooseTop_inner _ _ _ hi =>
        exact Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) (ih rfl)

private theorem nstep_chooseTop_inv {Q Γ Sym : Type*}
    {br : Q → Option Γ → PushdownForkStep Q Γ Sym} {w : List Sym} {q : Q} {g? : Option Γ}
    {u : NFANode (br q g?)} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.chooseTop br) w)
      (Sum.inr ⟨(q, g?), u⟩, c) (Sum.inl (ULift.up true), c')) :
    Relation.ReflTransGen (NStep (br q g?) w) (u, c) (nfaDone (br q g?), c') :=
  nstep_chooseTop_inv_aux h rfl

private theorem nstep_seq_right_inv_aux {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.seq s₁ s₂) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.seq s₁ s₂) w) a (Sum.inr (nfaDone s₂), c')) :
    ∀ {u : NFANode s₂} {c : ℤ × Q × List Γ},
      a = (Sum.inr u, c) → Relation.ReflTransGen (NStep s₂ w) (u, c) (nfaDone s₂, c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro u c ha; cases ha; exact .refl
  | @head x y hxy _ ih =>
    intro u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | seq_right hi => exact Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) (ih rfl)
    · cases he with
      | seq_right hi => exact Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) (ih rfl)

private theorem nstep_seq_right_inv {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u : NFANode s₂} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.seq s₁ s₂) w)
      (Sum.inr u, c) (Sum.inr (nfaDone s₂), c')) :
    Relation.ReflTransGen (NStep s₂ w) (u, c) (nfaDone s₂, c') :=
  nstep_seq_right_inv_aux h rfl

private theorem nstep_seq_inv_aux {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.seq s₁ s₂) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.seq s₁ s₂) w) a (Sum.inr (nfaDone s₂), c')) :
    ∀ {u : NFANode s₁} {c : ℤ × Q × List Γ},
      a = (Sum.inl u, c) →
      ∃ c₁, Relation.ReflTransGen (NStep s₁ w) (u, c) (nfaDone s₁, c₁) ∧
        Relation.ReflTransGen (NStep s₂ w) (nfaStart s₂, c₁) (nfaDone s₂, c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ ha; cases ha
  | @head x y hxy hyb ih =>
    intro u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | seq_left hi =>
        obtain ⟨c₁, h₁, h₂⟩ := ih rfl
        exact ⟨c₁, Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) h₁, h₂⟩
      | seq_link => exact ⟨c, .refl, nstep_seq_right_inv hyb⟩
    · cases he with
      | seq_left hi =>
        obtain ⟨c₁, h₁, h₂⟩ := ih rfl
        exact ⟨c₁, Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) h₁, h₂⟩

private theorem nstep_seq_inv {Q Γ Sym : Type*}
    {s₁ s₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u : NFANode s₁} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.seq s₁ s₂) w)
      (Sum.inl u, c) (Sum.inr (nfaDone s₂), c')) :
    ∃ c₁, Relation.ReflTransGen (NStep s₁ w) (u, c) (nfaDone s₁, c₁) ∧
      Relation.ReflTransGen (NStep s₂ w) (nfaStart s₂, c₁) (nfaDone s₂, c') :=
  nstep_seq_inv_aux h rfl

private theorem nstep_union_left_inv_aux {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.union b₁ b₂) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.union b₁ b₂) w) a (Sum.inl (ULift.up true), c')) :
    ∀ {u : NFANode b₁} {c : ℤ × Q × List Γ},
      a = (Sum.inr (Sum.inl u), c) →
      Relation.ReflTransGen (NStep b₁ w) (u, c) (nfaDone b₁, c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ ha; cases ha
  | @head x y hxy hyb ih =>
    intro u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | union_left hi => exact Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) (ih rfl)
      | union_exit_left =>
        cases Relation.ReflTransGen.cases_head hyb with
        | inl heq => cases heq; exact .refl
        | inr hstep =>
          rcases hstep with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
          rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
    · cases he with
      | union_left hi => exact Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) (ih rfl)

private theorem nstep_union_left_inv {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u : NFANode b₁} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.union b₁ b₂) w)
      (Sum.inr (Sum.inl u), c) (Sum.inl (ULift.up true), c')) :
    Relation.ReflTransGen (NStep b₁ w) (u, c) (nfaDone b₁, c') :=
  nstep_union_left_inv_aux h rfl

private theorem nstep_union_right_inv_aux {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym} {c' : ℤ × Q × List Γ}
    {a : NFANode (.union b₁ b₂) × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.union b₁ b₂) w) a (Sum.inl (ULift.up true), c')) :
    ∀ {u : NFANode b₂} {c : ℤ × Q × List Γ},
      a = (Sum.inr (Sum.inr u), c) →
      Relation.ReflTransGen (NStep b₂ w) (u, c) (nfaDone b₂, c') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ ha; cases ha
  | @head x y hxy hyb ih =>
    intro u c ha; subst ha; rcases y with ⟨uy, cy⟩
    rcases hxy with ⟨he, rfl⟩ | ⟨act, he, ha⟩
    · cases he with
      | union_right hi => exact Relation.ReflTransGen.head (Or.inl ⟨hi, rfl⟩) (ih rfl)
      | union_exit_right =>
        cases Relation.ReflTransGen.cases_head hyb with
        | inl heq => cases heq; exact .refl
        | inr hstep =>
          rcases hstep with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
          rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
    · cases he with
      | union_right hi => exact Relation.ReflTransGen.head (Or.inr ⟨act, hi, ha⟩) (ih rfl)

private theorem nstep_union_right_inv {Q Γ Sym : Type*}
    {b₁ b₂ : PushdownForkStep Q Γ Sym} {w : List Sym}
    {u : NFANode b₂} {c c' : ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep (.union b₁ b₂) w)
      (Sum.inr (Sum.inr u), c) (Sum.inl (ULift.up true), c')) :
    Relation.ReflTransGen (NStep b₂ w) (u, c) (nfaDone b₂, c') :=
  nstep_union_right_inv_aux h rfl

private theorem statefulFlatMap_snd_of_fst {V E Q Γ : Type*}
    (f : PropertyGraph V E Unit Γ → Traverser V Unit Unit Q →
      PropertyGraph V E Unit Γ × List (Traverser V Unit Unit Q))
    (hf : ∀ G t, (f G t).1 = G) (G : PropertyGraph V E Unit Γ)
    (T : List (Traverser V Unit Unit Q)) :
    (statefulFlatMap f G T).2 = T.flatMap fun t ↦ (f G t).2 := by
  induction T generalizing G with
  | nil => simp
  | cons t ts ih => simp only [statefulFlatMap_cons, List.flatMap_cons, hf G t, ih]

private theorem eval_mem_iff_relatesInSteps {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) (s : OneWayForkStep Q Γ) (hs : s.IsReadOnly)
    (G : PropertyGraph V E Unit Γ) (t₀ : Traverser V Unit Unit Q) (n : ℕ)
    (t_f : Traverser V Unit Unit Q) :
    t_f ∈ (fun T ↦ (s.eval outL G T).2)^[n] [t₀] ↔
      Relation.RelatesInSteps (fun a b ↦ b ∈ (s.evalOne outL G a).2) t₀ t_f n := by
  induction n generalizing t_f with
  | zero =>
    simp only [Function.iterate_zero_apply, List.mem_singleton]
    exact ⟨fun h ↦ h ▸ .refl _, fun h ↦ by cases h; rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', OneWayForkStep.eval_snd_of_isReadOnly outL hs,
      List.mem_flatMap]
    exact ⟨fun ⟨_, htm, htf⟩ ↦ .tail _ _ _ _ ((ih _).mp htm) htf,
      fun h ↦ by cases h with | tail _ _ _ hp hs => exact ⟨_, (ih _).mpr hp, hs⟩⟩

private theorem evalOne_pushdown_writeState {Q Γ Sym : Type*} (q' : Q) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.writeState q').toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 = [t.withSack (q', t.sack.2)] := rfl

private theorem evalOne_pushdown_replaceTop_nil {Q Γ Sym : Type*} (repl : List Γ) (w : List Sym)
    (loc : ℤ) (pc : Option Unit) (path : List (Finset Unit × ℤ)) (bulk : ℕ+)
    (q : Q) (loops : ℕ) :
    ((PushdownForkStep.replaceTop repl).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) ⟨loc, pc, path, bulk, (q, []), loops⟩).2 = [] := rfl

private theorem evalOne_pushdown_replaceTop_cons {Q Γ Sym : Type*} (repl : List Γ) (w : List Sym)
    (loc : ℤ) (pc : Option Unit) (path : List (Finset Unit × ℤ)) (bulk : ℕ+)
    (q : Q) (g : Γ) (tail : List Γ) (loops : ℕ) :
    ((PushdownForkStep.replaceTop repl).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) ⟨loc, pc, path, bulk, (q, g :: tail), loops⟩).2 =
      [Traverser.withSack ⟨loc, pc, path, bulk, (q, g :: tail), loops⟩ (q, repl ++ tail)] := rfl

private theorem evalOne_pushdown_outStep {Q Γ Sym : Type*} (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.outStep : PushdownForkStep Q Γ Sym).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 = [t.moveTo (t.loc + 1)] := by
  change (lineOut t.loc).map (fun v ↦ t.moveTo v) = _
  rw [lineOut_apply]; rfl

private theorem evalOne_pushdown_fail {Q Γ Sym : Type*} (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.fail : PushdownForkStep Q Γ Sym).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 = [] := rfl

private theorem evalOne_pushdown_chooseSymbol {Q Γ Sym : Type*}
    (br : Option Sym → PushdownForkStep Q Γ Sym) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.chooseSymbol br).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 =
      ((br (wordTape w t.loc)).toOneWayFork.evalOne lineOut
        (tapeLineGraph (wordTape w)) t).2 := by
  change (match (tapeLineGraph (wordTape w)).vertexProp t.loc () with
    | some γ => (br γ).toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t
    | none => (tapeLineGraph (wordTape w), [])).2 = _
  rw [vertexProp_tapeLineGraph]

private theorem evalOne_pushdown_chooseTop {Q Γ Sym : Type*}
    (br : Q → Option Γ → PushdownForkStep Q Γ Sym) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.chooseTop br).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 =
      ((br t.sack.1 t.sack.2.head?).toOneWayFork.evalOne lineOut
        (tapeLineGraph (wordTape w)) t).2 := rfl

private theorem evalOne_pushdown_seq {Q Γ Sym : Type*}
    (s₁ s₂ : PushdownForkStep Q Γ Sym) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.seq s₁ s₂).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 =
      (s₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2.flatMap
        fun t₁ ↦ (s₂.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t₁).2 := by
  change (statefulFlatMap (s₂.toOneWayFork.evalOne lineOut)
    (s₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).1
    (s₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2).2 = _
  rw [OneWayForkStep.evalOne_fst_of_isReadOnly lineOut s₁.toOneWayFork_isReadOnly,
    statefulFlatMap_snd_of_fst _ (fun G x ↦ OneWayForkStep.evalOne_fst_of_isReadOnly lineOut
      s₂.toOneWayFork_isReadOnly G x)]

private theorem evalOne_pushdown_union {Q Γ Sym : Type*}
    (b₁ b₂ : PushdownForkStep Q Γ Sym) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) :
    ((PushdownForkStep.union b₁ b₂).toOneWayFork.evalOne lineOut
      (tapeLineGraph (wordTape w)) t).2 =
      (b₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2 ++
        (b₂.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2 := by
  change (b₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2 ++
    (b₂.toOneWayFork.evalOne lineOut
      (b₁.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).1 t).2 = _
  rw [OneWayForkStep.evalOne_fst_of_isReadOnly lineOut b₁.toOneWayFork_isReadOnly]

private theorem evalOne_iff_nfa {Q Γ Sym : Type*}
    (s : PushdownForkStep Q Γ Sym) (w : List Sym)
    (t : Traverser ℤ Unit Unit (Q × List Γ)) (l' : ℤ) (q' : Q) (stk' : List Γ) :
    (∃ t', t' ∈ (s.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t).2 ∧
        t'.loc = l' ∧ t'.sack = (q', stk')) ↔
      Relation.ReflTransGen (NStep s w)
        (nfaStart s, t.loc, t.sack.1, t.sack.2) (nfaDone s, l', q', stk') := by
  induction s generalizing t l' q' stk' with
  | writeState q'' =>
    rw [evalOne_pushdown_writeState]
    constructor
    · rintro ⟨t', ht', rfl, hsack⟩
      rw [List.mem_singleton] at ht'; subst ht'
      simp only [Traverser.sack_withSack, Prod.mk.injEq] at hsack
      rcases hsack with ⟨rfl, rfl⟩
      simp only [Traverser.loc_withSack]
      exact Relation.ReflTransGen.single (Or.inr ⟨.writeState q'', NFAEdge.writeState q'', rfl⟩)
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
        · cases he
        · cases he; dsimp only [ActStep] at ha; subst ha
          cases Relation.ReflTransGen.cases_head hyr with
          | inl heq =>
            cases heq
            exact ⟨t.withSack (q'', t.sack.2), List.mem_singleton.mpr rfl, rfl, rfl⟩
          | inr hst2 =>
            rcases hst2 with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
            rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
  | replaceTop repl =>
    rcases t with ⟨loc, pc, path, bulk, ⟨q, stk⟩, loops⟩
    cases stk with
    | nil =>
      rw [evalOne_pushdown_replaceTop_nil]
      constructor
      · rintro ⟨_, hm, _⟩; cases hm
      · intro hr
        cases Relation.ReflTransGen.cases_head hr with
        | inl heq => cases heq
        | inr hstep =>
          rcases hstep with ⟨y, hy, _⟩; rcases y with ⟨uy, cy⟩
          rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
          · cases he
          · cases he; exact absurd ha id
    | cons g tail =>
      rw [evalOne_pushdown_replaceTop_cons]
      constructor
      · rintro ⟨t', ht', rfl, hsack⟩
        rw [List.mem_singleton] at ht'; subst ht'
        simp only [Traverser.sack_withSack, Prod.mk.injEq] at hsack
        rcases hsack with ⟨rfl, rfl⟩
        exact Relation.ReflTransGen.single
          (Or.inr ⟨.replaceTop repl, NFAEdge.replaceTop repl, rfl⟩)
      · intro hr
        cases Relation.ReflTransGen.cases_head hr with
        | inl heq => cases heq
        | inr hstep =>
          rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
          rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
          · cases he
          · cases he; dsimp only [ActStep] at ha; subst ha
            cases Relation.ReflTransGen.cases_head hyr with
            | inl heq =>
              exact ⟨Traverser.withSack ⟨loc, pc, path, bulk, (q, g :: tail), loops⟩
                (q, repl ++ tail), List.mem_singleton.mpr rfl,
                congrArg (fun x ↦ x.2.1) heq,
                Prod.ext (congrArg (fun x ↦ x.2.2.1) heq) (congrArg (fun x ↦ x.2.2.2) heq)⟩
            | inr hst2 =>
              rcases hst2 with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
              rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
  | outStep =>
    rcases t with ⟨loc, pc, path, bulk, ⟨q, stk⟩, loops⟩
    rw [evalOne_pushdown_outStep]
    constructor
    · rintro ⟨t', ht', rfl, hsack⟩
      rw [List.mem_singleton] at ht'; subst ht'
      simp only [Traverser.sack_moveTo, Prod.mk.injEq] at hsack
      rcases hsack with ⟨rfl, rfl⟩
      simp only [Traverser.loc_moveTo]
      exact Relation.ReflTransGen.single (Or.inr ⟨.outStep, NFAEdge.outStep, rfl⟩)
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
        · cases he
        · cases he; dsimp only [ActStep] at ha; subst ha
          cases Relation.ReflTransGen.cases_head hyr with
          | inl heq =>
            exact ⟨Traverser.moveTo ⟨loc, pc, path, bulk, (q, stk), loops⟩ (loc + 1),
              List.mem_singleton.mpr rfl,
              congrArg (fun x ↦ x.2.1) heq,
              Prod.ext (congrArg (fun x ↦ x.2.2.1) heq) (congrArg (fun x ↦ x.2.2.2) heq)⟩
          | inr hst2 =>
            rcases hst2 with ⟨z, hz, _⟩; rcases z with ⟨uz, cz⟩
            rcases hz with ⟨he', _⟩ | ⟨_, he', _⟩ <;> cases he'
  | fail =>
    rw [evalOne_pushdown_fail]
    constructor
    · rintro ⟨_, hm, _⟩; cases hm
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, _⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, _⟩ | ⟨_, he, _⟩ <;> cases he
  | chooseSymbol br ih =>
    rw [evalOne_pushdown_chooseSymbol, ih (wordTape w t.loc) t l' q' stk']
    constructor
    · intro hr
      exact Relation.ReflTransGen.head
        (Or.inr ⟨.guardSymbol (wordTape w t.loc),
          NFAEdge.chooseSymbol_enter br (wordTape w t.loc), rfl, rfl⟩)
        ((nstep_chooseSymbol_lift hr).tail
          (Or.inl ⟨NFAEdge.chooseSymbol_exit br (wordTape w t.loc), rfl⟩))
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
        · cases he
        · cases he with
          | chooseSymbol_enter _ sym? =>
            rcases ha with ⟨hwt, rfl⟩; subst hwt
            exact nstep_chooseSymbol_inv hyr
  | chooseTop br ih =>
    rw [evalOne_pushdown_chooseTop, ih t.sack.1 t.sack.2.head? t l' q' stk']
    constructor
    · intro hr
      exact Relation.ReflTransGen.head
        (Or.inr ⟨.guardTop t.sack.1 t.sack.2.head?,
          NFAEdge.chooseTop_enter br t.sack.1 t.sack.2.head?, rfl, rfl, rfl⟩)
        ((nstep_chooseTop_lift hr).tail
          (Or.inl ⟨NFAEdge.chooseTop_exit br t.sack.1 t.sack.2.head?, rfl⟩))
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, _⟩ | ⟨act, he, ha⟩
        · cases he
        · cases he with
          | chooseTop_enter _ q g? =>
            rcases ha with ⟨hq, hg, rfl⟩; subst hq hg
            exact nstep_chooseTop_inv hyr
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [evalOne_pushdown_seq]
    constructor
    · rintro ⟨t', ht', rfl, hsack⟩
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨t₁, ht₁, ht₂⟩
      have hr₁ := (ih₁ t t₁.loc t₁.sack.1 t₁.sack.2).mp ⟨t₁, ht₁, rfl, Prod.mk.eta.symm⟩
      have hr₂ := (ih₂ t₁ t'.loc q' stk').mp ⟨t', ht₂, rfl, hsack⟩
      exact (nstep_seq_left_lift hr₁).trans
        (Relation.ReflTransGen.head (Or.inl ⟨NFAEdge.seq_link s₁ s₂, rfl⟩)
          (nstep_seq_right_lift hr₂))
    · intro hr
      obtain ⟨⟨loc₁, q₁, stk₁⟩, hr₁, hr₂⟩ := nstep_seq_inv hr
      obtain ⟨t₁, ht₁, hloc₁, hsack₁⟩ := (ih₁ t loc₁ q₁ stk₁).mpr hr₁
      have hr₂' : Relation.ReflTransGen (NStep s₂ w)
          (nfaStart s₂, t₁.loc, t₁.sack.1, t₁.sack.2) (nfaDone s₂, l', q', stk') := by
        rw [hloc₁, hsack₁]; exact hr₂
      obtain ⟨t', ht', hloc', hsack'⟩ := (ih₂ t₁ l' q' stk').mpr hr₂'
      exact ⟨t', List.mem_flatMap.mpr ⟨t₁, ht₁, ht'⟩, hloc', hsack'⟩
  | union b₁ b₂ ih₁ ih₂ =>
    rw [evalOne_pushdown_union]
    constructor
    · rintro ⟨t', ht', rfl, hsack⟩
      rw [List.mem_append] at ht'
      rcases ht' with ht₁ | ht₂
      · have hr := (ih₁ t t'.loc q' stk').mp ⟨t', ht₁, rfl, hsack⟩
        exact Relation.ReflTransGen.head (Or.inl ⟨NFAEdge.union_enter_left b₁ b₂, rfl⟩)
          ((nstep_union_left_lift hr).tail (Or.inl ⟨NFAEdge.union_exit_left b₁ b₂, rfl⟩))
      · have hr := (ih₂ t t'.loc q' stk').mp ⟨t', ht₂, rfl, hsack⟩
        exact Relation.ReflTransGen.head (Or.inl ⟨NFAEdge.union_enter_right b₁ b₂, rfl⟩)
          ((nstep_union_right_lift hr).tail (Or.inl ⟨NFAEdge.union_exit_right b₁ b₂, rfl⟩))
    · intro hr
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq => cases heq
      | inr hstep =>
        rcases hstep with ⟨y, hy, hyr⟩; rcases y with ⟨uy, cy⟩
        rcases hy with ⟨he, rfl⟩ | ⟨_, he, _⟩
        · cases he with
          | union_enter_left =>
            obtain ⟨t', ht₁, hloc, hsack⟩ := (ih₁ t l' q' stk').mpr (nstep_union_left_inv hyr)
            exact ⟨t', List.mem_append_left _ ht₁, hloc, hsack⟩
          | union_enter_right =>
            obtain ⟨t', ht₂, hloc, hsack⟩ := (ih₂ t l' q' stk').mpr (nstep_union_right_inv hyr)
            exact ⟨t', List.mem_append_right _ ht₂, hloc, hsack⟩
        · cases he

private inductive PState (Node Q Sym : Type*)
  | init
  | run (u : Node) (q : Q) (buf : Option Sym)

private def pStateEquiv (Node Q Sym : Type*) :
    PState Node Q Sym ≃ Unit ⊕ Node × Q × Option Sym where
  toFun
    | .init => .inl ()
    | .run u q buf => .inr (u, q, buf)
  invFun
    | .inl () => .init
    | .inr (u, q, buf) => .run u q buf
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨u, q, buf⟩ <;> rfl

private noncomputable def toPDA {Symbol Q Γ : Type*}
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q) :
    Language.PushdownAutomaton Symbol (PState (NFANode prog) Q Symbol) (Option Γ) where
  start := .init
  initStack := none
  accept := { st | ∃ q ∈ accept, st = .run (nfaStart prog) q none }
  step st a g? := match st, a with
    | .init, some c => {(.run (nfaStart prog) q₀ (some c), [some z₀, none])}
    | .init, none => {(.run (nfaStart prog) q₀ none, [some z₀, none])}
    | .run u q buf, none =>
      { p | (u = nfaDone prog ∧ p = (.run (nfaStart prog) q buf, [g?])) ∨
        (∃ v, NFAEdge prog u none v ∧ p = (.run v q buf, [g?])) ∨
        (∃ v q', NFAEdge prog u (some (.writeState q')) v ∧ p = (.run v q' buf, [g?])) ∨
        (∃ v g repl, g? = some g ∧ NFAEdge prog u (some (.replaceTop repl)) v ∧
          p = (.run v q buf, repl.map some)) ∨
        (∃ v, NFAEdge prog u (some (.guardSymbol buf)) v ∧ p = (.run v q buf, [g?])) ∨
        (∃ v, NFAEdge prog u (some (.guardTop q g?)) v ∧ p = (.run v q buf, [g?])) ∨
        (∃ v, buf.isSome ∧ NFAEdge prog u (some .outStep) v ∧ p = (.run v q none, [g?])) }
    | .run u q buf, some c =>
      { p | ∃ v, buf.isSome ∧ NFAEdge prog u (some .outStep) v ∧ p = (.run v q (some c), [g?]) }

private theorem finite_toPDA_step {Symbol Q Γ : Type*} [Finite Symbol] [Finite Q] [Finite Γ]
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q)
    (st : PState (NFANode prog) Q Symbol) (a : Option Symbol) (g? : Option Γ) :
    ((toPDA prog q₀ z₀ accept).step st a g?).Finite := by
  let _ : Fintype Symbol := Fintype.ofFinite Symbol
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ := instFintypeNFANode prog
  cases st with
  | init => cases a <;> exact Set.finite_singleton _
  | run u q buf =>
    cases a with
    | some c =>
      refine (Set.finite_univ.image fun v : NFANode prog ↦
        (PState.run v q (some c), [g?])).subset ?_
      rintro p ⟨v, _, _, rfl⟩; exact ⟨v, Set.mem_univ v, rfl⟩
    | none =>
      let S₁ : Set (PState (NFANode prog) Q Symbol × List (Option Γ)) :=
        Set.range fun v : NFANode prog ↦ (PState.run v q buf, [g?])
      let S₂ : Set (PState (NFANode prog) Q Symbol × List (Option Γ)) :=
        Set.range fun p : NFANode prog × Q ↦ (PState.run p.1 p.2 buf, [g?])
      let S₃ : Set (PState (NFANode prog) Q Symbol × List (Option Γ)) :=
        Set.range fun v : NFANode prog ↦ (PState.run v q none, [g?])
      let S₄ : Set (PState (NFANode prog) Q Symbol × List (Option Γ)) :=
        (fun p : Option (PDAction Q Γ Symbol) × NFANode prog ↦
          match p.1 with
          | some (.replaceTop repl) => (PState.run p.2 q buf, repl.map some)
          | _ => (PState.run (nfaStart prog) q buf, [g?])) ''
          {p : Option (PDAction Q Γ Symbol) × NFANode prog | NFAEdge prog u p.1 p.2}
      have hfin : (S₁ ∪ S₂ ∪ S₃ ∪ S₄).Finite :=
        (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
          ((finite_nfaEdge prog u).image _)
      refine hfin.subset ?_
      rintro p (⟨_, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, q', _, rfl⟩ | ⟨v, g, repl, _, he, rfl⟩ |
        ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, _, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨nfaStart prog, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(v, q'), rfl⟩))
      · exact Or.inr ⟨(some (.replaceTop repl), v), he, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))
      · exact Or.inl (Or.inr ⟨v, rfl⟩)

private theorem nstep_loc_le {Q Γ Sym : Type*} {s : PushdownForkStep Q Γ Sym} {w : List Sym}
    {a b : NFANode s × ℤ × Q × List Γ} (h : Relation.ReflTransGen (NStep s w) a b) :
    a.2.1 ≤ b.2.1 := by
  induction h with
  | refl => exact le_rfl
  | @tail c d _ hcd ih =>
    rcases c with ⟨uc, lc, qc, stkc⟩
    rcases d with ⟨ud, ld, qd, stkd⟩
    rcases hcd with ⟨_, hc⟩ | ⟨act, _, ha⟩
    · cases hc; exact ih
    · cases act with
      | writeState _ => cases ha; exact ih
      | guardSymbol _ => rcases ha with ⟨_, hEq⟩; cases hEq; exact ih
      | guardTop _ _ => rcases ha with ⟨_, _, hEq⟩; cases hEq; exact ih
      | replaceTop _ =>
        dsimp only [ActStep] at ha; rcases stkc with _ | _
        · cases ha
        · simp only [Prod.mk.injEq] at ha; obtain ⟨rfl, rfl, rfl⟩ := ha; exact ih
      | outStep =>
        dsimp only [ActStep] at ha; simp only [Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha; dsimp only at ih ⊢; omega

private theorem stepG_loc_le {Q Γ Sym : Type*} (s : PushdownForkStep Q Γ Sym) (w : List Sym)
    {t₁ t₂ : Traverser ℤ Unit Unit (Q × List Γ)}
    (h : t₂ ∈ (s.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t₁).2) :
    t₁.loc ≤ t₂.loc :=
  nstep_loc_le ((evalOne_iff_nfa s w t₁ t₂.loc t₂.sack.1 t₂.sack.2).mp ⟨t₂, h, rfl, rfl⟩)

private theorem step_eps_same {Symbol Q Γ : Type*} (prog : PushdownForkStep Q Γ Symbol)
    (q₀ : Q) (z₀ : Γ) (accept : Set Q)
    {st st' : PState (NFANode prog) Q Symbol} {inp : List Symbol} {stk : List Γ}
    (h : (st', [stk.head?]) ∈ (toPDA prog q₀ z₀ accept).step st none stk.head?) :
    (toPDA prog q₀ z₀ accept).Steps
      (st, inp, stk.map some ++ [none]) (st', inp, stk.map some ++ [none]) := by
  cases stk with
  | nil =>
    exact Language.PushdownAutomaton.Steps.single
      (.eps (g := none) (γ := [none]) (s := []) h)
  | cons g tail =>
    exact Language.PushdownAutomaton.Steps.single
      (.eps (g := some g) (γ := [some g]) (s := tail.map some ++ [none]) h)

private theorem step_read_same {Symbol Q Γ : Type*} (prog : PushdownForkStep Q Γ Symbol)
    (q₀ : Q) (z₀ : Γ) (accept : Set Q)
    {st st' : PState (NFANode prog) Q Symbol} {a : Symbol} {inp : List Symbol} {stk : List Γ}
    (h : (st', [stk.head?]) ∈ (toPDA prog q₀ z₀ accept).step st (some a) stk.head?) :
    (toPDA prog q₀ z₀ accept).Steps
      (st, a :: inp, stk.map some ++ [none]) (st', inp, stk.map some ++ [none]) := by
  cases stk with
  | nil =>
    exact Language.PushdownAutomaton.Steps.single
      (.read (g := none) (γ := [none]) (s := []) h)
  | cons g tail =>
    exact Language.PushdownAutomaton.Steps.single
      (.read (g := some g) (γ := [some g]) (s := tail.map some ++ [none]) h)

private theorem nstep_to_pda_aux {Symbol Q Γ : Type*} (prog : PushdownForkStep Q Γ Symbol)
    (q₀ : Q) (z₀ : Γ) (accept : Set Q) (w : List Symbol)
    {a b : NFANode prog × ℤ × Q × List Γ}
    (h : Relation.ReflTransGen (NStep prog w) a b) :
    ∀ {u₁ u₂ : NFANode prog} {k₁ k₂ : ℕ} {q₁ q₂ : Q} {stk₁ stk₂ : List Γ},
      a = (u₁, (k₁ : ℤ), q₁, stk₁) → b = (u₂, (k₂ : ℤ), q₂, stk₂) → k₂ ≤ w.length →
      (toPDA prog q₀ z₀ accept).Steps
        (.run u₁ q₁ w[k₁]?, w.drop (k₁ + if k₁ < w.length then 1 else 0), stk₁.map some ++ [none])
        (.run u₂ q₂ w[k₂]?, w.drop (k₂ + if k₂ < w.length then 1 else 0),
          stk₂.map some ++ [none]) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u₁ u₂ k₁ k₂ q₁ q₂ stk₁ stk₂ ha hb _
    rw [ha] at hb; simp only [Prod.mk.injEq, Nat.cast_inj] at hb
    rcases hb with ⟨rfl, rfl, rfl, rfl⟩; exact Language.PushdownAutomaton.Steps.refl _
  | @head x y hxy hyb ih =>
    intro u₁ u₂ k₁ k₂ q₁ q₂ stk₁ stk₂ ha hb hk₂
    subst ha; rcases y with ⟨uy, ly, qy, stky⟩
    have hle : (k₁ : ℤ) ≤ ly := by
      rcases hxy with ⟨_, hEq⟩ | ⟨act, _, hact⟩
      · cases hEq; exact le_rfl
      · cases act with
        | writeState _ => cases hact; exact le_rfl
        | replaceTop _ =>
          cases stk₁ with | nil => cases hact | cons _ _ => cases hact; exact le_rfl
        | outStep => cases hact; omega
        | guardSymbol _ => rcases hact with ⟨_, hEq⟩; cases hEq; exact le_rfl
        | guardTop _ _ => rcases hact with ⟨_, _, hEq⟩; cases hEq; exact le_rfl
    have hley : ly ≤ (k₂ : ℤ) := by
      have h' := nstep_loc_le hyb; rw [hb] at h'; exact h'
    have hk_y : ∃ ky : ℕ, ly = (ky : ℤ) ∧ k₁ ≤ ky ∧ ky ≤ k₂ :=
      ⟨ly.toNat, (Int.toNat_of_nonneg (by omega)).symm, by omega, by omega⟩
    rcases hk_y with ⟨ky, rfl, _, hy2⟩
    have hrest := ih rfl hb (by omega)
    have h1 : (toPDA prog q₀ z₀ accept).Steps
        (.run u₁ q₁ w[k₁]?, w.drop (k₁ + if k₁ < w.length then 1 else 0), stk₁.map some ++ [none])
        (.run uy qy w[ky]?, w.drop (ky + if ky < w.length then 1 else 0),
          stky.map some ++ [none]) := by
      rcases hxy with ⟨he, hEq⟩ | ⟨act, he, hact⟩
      · simp only [Prod.mk.injEq, Nat.cast_inj] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact step_eps_same prog q₀ z₀ accept (Or.inr (Or.inl ⟨uy, he, rfl⟩))
      · cases act with
        | writeState q' =>
          simp only [ActStep, Prod.mk.injEq, Nat.cast_inj] at hact
          rcases hact with ⟨rfl, rfl, rfl⟩
          exact step_eps_same prog q₀ z₀ accept (Or.inr (Or.inr (Or.inl ⟨uy, qy, he, rfl⟩)))
        | replaceTop repl =>
          cases stk₁ with
          | nil => cases hact
          | cons g tail =>
            simp only [ActStep, Prod.mk.injEq, Nat.cast_inj] at hact
            rcases hact with ⟨rfl, rfl, rfl⟩
            simpa [List.map_append] using Language.PushdownAutomaton.Steps.single
              (.eps (g := some g) (γ := repl.map some) (s := tail.map some ++ [none])
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨uy, g, repl, rfl, he, rfl⟩)))))
        | guardSymbol sym? =>
          rcases hact with ⟨hwt, hEq⟩
          simp only [Prod.mk.injEq, Nat.cast_inj] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
          have hsym : w[ky]? = sym? := hwt
          subst hsym
          exact step_eps_same prog q₀ z₀ accept
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨uy, he, rfl⟩)))))
        | guardTop q_g g? =>
          rcases hact with ⟨hqg, hhg, hEq⟩
          simp only [Prod.mk.injEq, Nat.cast_inj] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
          subst hqg hhg
          exact step_eps_same prog q₀ z₀ accept
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨uy, he, rfl⟩))))))
        | outStep =>
          simp only [ActStep, Prod.mk.injEq] at hact
          rcases hact with ⟨hloc, rfl, rfl⟩
          have hky : ky = k₁ + 1 := by omega
          subst hky
          have hklt : k₁ < w.length := by omega
          have hbuf : (w[k₁]?).isSome = true := by
            rw [List.getElem?_eq_getElem hklt]; rfl
          simp only [hklt, ↓reduceIte]
          by_cases hnext : k₁ + 1 < w.length
          · simp only [hnext, ↓reduceIte]
            have hdrop : w.drop (k₁ + 1) = w[k₁ + 1] :: w.drop (k₁ + 2) :=
              List.drop_eq_getElem_cons hnext
            have hget : w[k₁ + 1]? = some w[k₁ + 1] := List.getElem?_eq_getElem hnext
            rw [hdrop, hget]
            exact step_read_same prog q₀ z₀ accept ⟨uy, hbuf, he, rfl⟩
          · have heqLen : k₁ + 1 = w.length := by omega
            simp only [heqLen, lt_self_iff_false, ↓reduceIte, add_zero, List.drop_length,
              List.getElem?_eq_none (le_refl _)]
            exact step_eps_same prog q₀ z₀ accept
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨uy, hbuf, he, rfl⟩))))))
    exact h1.trans hrest

private theorem nstep_to_pda {Symbol Q Γ : Type*} (prog : PushdownForkStep Q Γ Symbol)
    (q₀ : Q) (z₀ : Γ) (accept : Set Q) (w : List Symbol)
    {u₁ u₂ : NFANode prog} {k₁ k₂ : ℕ} {q₁ q₂ : Q} {stk₁ stk₂ : List Γ}
    (hk₂ : k₂ ≤ w.length)
    (h : Relation.ReflTransGen (NStep prog w) (u₁, (k₁ : ℤ), q₁, stk₁) (u₂, (k₂ : ℤ), q₂, stk₂)) :
    (toPDA prog q₀ z₀ accept).Steps
      (.run u₁ q₁ w[k₁]?, w.drop (k₁ + if k₁ < w.length then 1 else 0), stk₁.map some ++ [none])
      (.run u₂ q₂ w[k₂]?, w.drop (k₂ + if k₂ < w.length then 1 else 0),
        stk₂.map some ++ [none]) :=
  nstep_to_pda_aux prog q₀ z₀ accept w h rfl rfl hk₂

private theorem pda_buf_none_input_nil_aux {Symbol Q Γ : Type*}
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q)
    {u' : NFANode prog} {q' : Q} {buf' : Option Symbol} {sf' : List (Option Γ)}
    {c_a c_b : PState (NFANode prog) Q Symbol × List Symbol × List (Option Γ)}
    (h : Relation.ReflTransGen (toPDA prog q₀ z₀ accept).Step c_a c_b) :
    ∀ {u : NFANode prog} {q : Q} {inp : List Symbol} {sf : List (Option Γ)},
      c_a = (.run u q none, inp, sf) → c_b = (.run u' q' buf', [], sf') → inp = [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u q inp sf ha hb; rw [ha] at hb; cases hb; rfl
  | @head x y hxy _ ih =>
    intro u q inp sf ha hb; subst ha
    cases hxy with
    | @eps _ st' _ g repl tail hmem =>
      rcases hmem with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ |
        ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ | ⟨_, hsome, _, hEq⟩
      · cases hEq; exact ih rfl hb
      · cases hEq; exact ih rfl hb
      · cases hEq; exact ih rfl hb
      · cases hEq; exact ih rfl hb
      · cases hEq; exact ih rfl hb
      · cases hEq; exact ih rfl hb
      · simp at hsome
    | @read _ _ _ _ _ _ _ hmem => rcases hmem with ⟨_, hsome, _⟩; simp at hsome

private theorem pda_buf_none_input_nil {Symbol Q Γ : Type*}
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q)
    {u u' : NFANode prog} {q q' : Q} {buf' : Option Symbol} {inp : List Symbol}
    {sf sf' : List (Option Γ)}
    (h : (toPDA prog q₀ z₀ accept).Steps (.run u q none, inp, sf) (.run u' q' buf', [], sf')) :
    inp = [] := by
  rw [Language.PushdownAutomaton.steps_def] at h
  exact pda_buf_none_input_nil_aux prog q₀ z₀ accept h rfl rfl

private theorem toPDA_accepts {Symbol Q Γ : Type*}
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q) (w : List Symbol) :
    w ∈ (toPDA prog q₀ z₀ accept).accepts ↔
      ∃ n t_f,
        t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
          [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
        t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept := by
  let t₀ : Traverser ℤ Unit Unit (Q × List Γ) := Traverser.init 0 (some ()) (q₀, [z₀])
  let stepG :
      Traverser ℤ Unit Unit (Q × List Γ) → Traverser ℤ Unit Unit (Q × List Γ) → Prop :=
    fun t₁ t₂ ↦ t₂ ∈ (prog.toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w)) t₁).2
  have hiter_iff : ∀ t_f, (∃ n, t_f ∈ (fun T ↦
      (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n] [t₀]) ↔
      Relation.ReflTransGen stepG t₀ t_f := by
    intro t_f; constructor
    · rintro ⟨n, hn⟩
      exact ((eval_mem_iff_relatesInSteps lineOut prog.toOneWayFork prog.toOneWayFork_isReadOnly
        (tapeLineGraph (wordTape w)) t₀ n t_f).mp hn).reflTransGen
    · intro hr; obtain ⟨n, hn⟩ := hr.relatesInSteps
      exact ⟨n, (eval_mem_iff_relatesInSteps lineOut prog.toOneWayFork prog.toOneWayFork_isReadOnly
        (tapeLineGraph (wordTape w)) t₀ n t_f).mpr hn⟩
  rw [Language.PushdownAutomaton.mem_accepts_iff]
  constructor
  · rintro ⟨stf, ⟨qf, hqf, rfl⟩, sf_f, hsteps⟩
    rw [Language.PushdownAutomaton.steps_def] at hsteps
    have hinv : ∀ c₁ c₂, Relation.ReflTransGen (toPDA prog q₀ z₀ accept).Step c₁ c₂ →
        c₁ = (.init, w, [none]) →
        c₂ = (.run (nfaStart prog) qf none, [], sf_f) →
        ∃ t_f, Relation.ReflTransGen stepG t₀ t_f ∧
          t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 = qf := by
      intro c_a c_b h_ab
      suffices hmain : ∀ hinit_or_run : (c_a = (.init, w, [none]) ∨
            ∃ (t_cur : Traverser ℤ Unit Unit (Q × List Γ)) (u : NFANode prog) (k : ℕ)
              (q : Q) (stk : List Γ),
              Relation.ReflTransGen stepG t₀ t_cur ∧ k ≤ w.length ∧
              c_a = (.run u q w[k]?, w.drop (k + if k < w.length then 1 else 0),
                stk.map some ++ [none]) ∧
              Relation.ReflTransGen (NStep prog w)
                (nfaStart prog, t_cur.loc, t_cur.sack.1, t_cur.sack.2)
                (u, (k : ℤ), q, stk)),
          c_b = (.run (nfaStart prog) qf none, [], sf_f) →
          ∃ t_f, Relation.ReflTransGen stepG t₀ t_f ∧
            t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 = qf by
        intro hc₁ hc₂; exact hmain (Or.inl hc₁) hc₂
      induction h_ab using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro (hinit | ⟨t_cur, u, k, q, stk, hrt, hkle, hca, hrn⟩) hcb
        · rw [hinit] at hcb; cases hcb
        · rw [hca] at hcb; simp only [Prod.mk.injEq] at hcb
          rcases hcb with ⟨hrun, _, _⟩
          simp only [PState.run.injEq] at hrun
          rcases hrun with ⟨rfl, rfl, hbuf⟩
          have hkEq : k = w.length := by
            by_contra hlt
            have hklt : k < w.length := Nat.lt_of_le_of_ne hkle hlt
            rw [List.getElem?_eq_getElem hklt] at hbuf; cases hbuf
          have htriv : (k : ℤ) = t_cur.loc ∧ q = t_cur.sack.1 := by
            cases Relation.ReflTransGen.cases_tail hrn with
            | inl heq =>
              simp only [Prod.mk.injEq] at heq; exact ⟨heq.2.1, heq.2.2.1⟩
            | inr htail =>
              rcases htail with ⟨z, _, hzn⟩; rcases z with ⟨uz, cz⟩
              rcases hzn with ⟨he, _⟩ | ⟨_, he, _⟩ <;> exact absurd he (nfaEdge_start_false prog)
          exact ⟨t_cur, hrt, by omega, htriv.2.symm⟩
      | @head x y hxy hyb ih =>
        intro hx hcb
        have hybSteps : (toPDA prog q₀ z₀ accept).Steps y
            (.run (nfaStart prog) qf none, [], sf_f) := by
          rw [Language.PushdownAutomaton.steps_def, ← hcb]; exact hyb
        have hy : y = (.init, w, [none]) ∨
            ∃ (t_cur : Traverser ℤ Unit Unit (Q × List Γ)) (u : NFANode prog) (k : ℕ)
              (q : Q) (stk : List Γ),
              Relation.ReflTransGen stepG t₀ t_cur ∧ k ≤ w.length ∧
              y = (.run u q w[k]?, w.drop (k + if k < w.length then 1 else 0),
                stk.map some ++ [none]) ∧
              Relation.ReflTransGen (NStep prog w)
                (nfaStart prog, t_cur.loc, t_cur.sack.1, t_cur.sack.2)
                (u, (k : ℤ), q, stk) := by
          rcases hx with rfl | ⟨t_cur, u, k, q, stk, hrt, hkle, hxeq, hrn⟩
          · cases hxy with
            | @eps _ st' _ g repl tail hmem =>
              dsimp only [toPDA] at hmem
              rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              have hwnil : w = [] := by
                cases w with
                | nil => rfl
                | cons a w' =>
                  have hnil := pda_buf_none_input_nil prog q₀ z₀ accept hybSteps
                  cases hnil
              subst hwnil
              refine Or.inr ⟨t₀, nfaStart prog, 0, q₀, [z₀], .refl, le_refl 0, rfl, .refl⟩
            | @read _ st' a _ g repl tail hmem =>
              dsimp only [toPDA] at hmem
              rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              refine Or.inr ⟨t₀, nfaStart prog, 0, q₀, [z₀], .refl, Nat.zero_le _, by simp, .refl⟩
          · cases hxy with
            | @eps _ st' _ g? repl tail hmem =>
              simp only [Prod.mk.injEq] at hxeq
              rcases hxeq with ⟨rfl, rfl, hstk_eq⟩
              have hstk_cons : stk.map some ++ [none] = g? :: tail := hstk_eq.symm
              dsimp only [toPDA] at hmem
              rcases hmem with ⟨rfl, hp⟩ | ⟨v, he, hp⟩ | ⟨v, q', he, hp⟩ |
                ⟨v, g₀, repl', hg₀, he, hp⟩ | ⟨v, he, hp⟩ | ⟨v, he, hp⟩ |
                ⟨v, hsome, he, hp⟩
              · cases hp
                obtain ⟨t_next, hstep1, hloc_next, hsack_next⟩ :=
                  (evalOne_iff_nfa prog w t_cur (k : ℤ) q stk).mpr hrn
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                refine Or.inr ⟨t_next, nfaStart prog, k, q, stk, hrt.tail hstep1, hkle,
                  by simp [hstackEq], ?_⟩
                rw [hloc_next, hsack_next]
              · cases hp
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                refine Or.inr ⟨t_cur, v, k, q, stk, hrt, hkle, by simp [hstackEq],
                  hrn.tail (Or.inl ⟨he, rfl⟩)⟩
              · cases hp
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                refine Or.inr ⟨t_cur, v, k, q', stk, hrt, hkle, by simp [hstackEq],
                  hrn.tail (Or.inr ⟨.writeState q', he, rfl⟩)⟩
              · cases hp; subst hg₀
                cases stk with
                | nil => simp at hstk_cons
                | cons g₁ tl =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq]
                    at hstk_cons
                  rcases hstk_cons with ⟨rfl, rfl⟩
                  refine Or.inr ⟨t_cur, v, k, q, repl' ++ tl, hrt, hkle,
                    by simp [List.map_append], hrn.tail (Or.inr ⟨.replaceTop repl', he, rfl⟩)⟩
              · cases hp
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                refine Or.inr ⟨t_cur, v, k, q, stk, hrt, hkle, by simp [hstackEq],
                  hrn.tail (Or.inr ⟨.guardSymbol w[k]?, he, rfl, rfl⟩)⟩
              · cases hp
                have hhg : stk.head? = g? := by
                  cases stk with
                  | nil => exact (List.cons.inj hstk_cons).1
                  | cons g₁ tl => exact (List.cons.inj hstk_cons).1
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                refine Or.inr ⟨t_cur, v, k, q, stk, hrt, hkle, by simp [hstackEq],
                  hrn.tail (Or.inr ⟨.guardTop q g?, he, rfl, hhg, rfl⟩)⟩
              · cases hp
                have hstackEq : [g?] ++ tail = stk.map some ++ [none] := by
                  simpa using hstk_cons.symm
                have hklt : k < w.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; simp at hsome
                have hdropEmpty : w.drop (k + 1) = [] := by
                  have hnil := pda_buf_none_input_nil prog q₀ z₀ accept hybSteps
                  simpa [hklt] using hnil
                have hk1 : k + 1 = w.length := by
                  have hle' := List.drop_eq_nil_iff.mp hdropEmpty; omega
                refine Or.inr ⟨t_cur, v, k + 1, q, stk, hrt, by omega,
                  by simp [hklt, hk1, hstackEq], hrn.tail (Or.inr ⟨.outStep, he, rfl⟩)⟩
            | @read _ st' c inp_pda g? repl tail hmem =>
              simp only [Prod.mk.injEq] at hxeq
              rcases hxeq with ⟨rfl, hdrop_eq, hstk_eq⟩
              have hstackEq : [g?] ++ tail = stk.map some ++ [none] := hstk_eq
              dsimp only [toPDA] at hmem
              rcases hmem with ⟨v, hsome, he, hp⟩
              cases hp
              have hklt : k < w.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; simp at hsome
              have hdrop : w.drop (k + 1) = c :: inp_pda := by
                simpa [hklt] using hdrop_eq.symm
              have hlt1 : k + 1 < w.length := by
                by_contra hge
                rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
              have hcons := List.drop_eq_getElem_cons hlt1; rw [hdrop] at hcons
              have hc : w[k + 1] = c := (List.cons.inj hcons).1.symm
              refine Or.inr ⟨t_cur, v, k + 1, q, stk, hrt, by omega,
                by simp [hlt1, hc, hstackEq, (List.cons.inj hcons).2.symm],
                hrn.tail (Or.inr ⟨.outStep, he, rfl⟩)⟩
        exact ih hy hcb
    obtain ⟨t_f, hrf, hloc, hq⟩ := hinv _ _ hsteps rfl rfl
    obtain ⟨n, hn⟩ := (hiter_iff t_f).mpr hrf
    exact ⟨n, t_f, hn, hloc, hq ▸ hqf⟩
  · rintro ⟨n, t_f, hmem, hloc, hacc⟩
    have hrf := (hiter_iff t_f).mp ⟨n, hmem⟩
    have hproj : ∀ t₁ t₂, Relation.ReflTransGen stepG t₁ t₂ →
        ∀ k₁ k₂ : ℕ, t₁.loc = (k₁ : ℤ) → t₂.loc = (k₂ : ℤ) → k₂ ≤ w.length →
        (toPDA prog q₀ z₀ accept).Steps
          (.run (nfaStart prog) t₁.sack.1 w[k₁]?,
            w.drop (k₁ + if k₁ < w.length then 1 else 0), t₁.sack.2.map some ++ [none])
          (.run (nfaStart prog) t₂.sack.1 w[k₂]?,
            w.drop (k₂ + if k₂ < w.length then 1 else 0), t₂.sack.2.map some ++ [none]) := by
      intro t₁ t₂ hr
      induction hr with
      | refl =>
        intro k₁ k₂ hk₁ hk₂ _; have hEq : k₁ = k₂ := by omega
        subst hEq; exact Language.PushdownAutomaton.Steps.refl _
      | @tail b c _ hbc ih =>
        intro k₁ k₂ hk₁ hkc hk₂
        have hleb : t₁.loc ≤ b.loc := by
          clear hbc ih; induction ‹Relation.ReflTransGen stepG t₁ b› with
          | refl => exact le_rfl
          | @tail _ _ _ hst ih' => exact ih'.trans (stepG_loc_le prog w hst)
        have hlec : b.loc ≤ c.loc := stepG_loc_le prog w hbc
        obtain ⟨kb, hkb⟩ : ∃ kb : ℕ, b.loc = (kb : ℤ) :=
          ⟨b.loc.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
        have hmid := ih k₁ kb hk₁ hkb (by omega)
        have hnfa := (evalOne_iff_nfa prog w b c.loc c.sack.1 c.sack.2).mp ⟨c, hbc, rfl, rfl⟩
        rw [hkb, hkc] at hnfa
        have hpda := nstep_to_pda prog q₀ z₀ accept w hk₂ hnfa
        have hdone : (toPDA prog q₀ z₀ accept).Steps
            (.run (nfaDone prog) c.sack.1 w[k₂]?,
              w.drop (k₂ + if k₂ < w.length then 1 else 0), c.sack.2.map some ++ [none])
            (.run (nfaStart prog) c.sack.1 w[k₂]?,
              w.drop (k₂ + if k₂ < w.length then 1 else 0), c.sack.2.map some ++ [none]) :=
          step_eps_same prog q₀ z₀ accept (Or.inl ⟨rfl, rfl⟩)
        exact (hmid.trans hpda).trans hdone
    have hinit : (toPDA prog q₀ z₀ accept).Steps
        (.init, w, [none])
        (.run (nfaStart prog) q₀ w[0]?,
          w.drop (0 + if 0 < w.length then 1 else 0), [some z₀, none]) := by
      cases w with
      | nil =>
        simpa using Language.PushdownAutomaton.Steps.single
          (.eps (g := none) (γ := [some z₀, none]) (s := []) (by simp [toPDA]))
      | cons a w' =>
        simpa using Language.PushdownAutomaton.Steps.single
          (.read (g := none) (γ := [some z₀, none]) (s := []) (w := w') (by simp [toPDA]))
    have hbody := hproj t₀ t_f hrf 0 w.length rfl hloc (le_refl _)
    have hfull := hinit.trans hbody
    simp only [lt_irrefl, ↓reduceIte, add_zero, List.drop_length, List.getElem?_eq_none (le_refl _)]
      at hfull
    exact ⟨.run (nfaStart prog) t_f.sack.1 none, ⟨t_f.sack.1, hacc, rfl⟩,
      t_f.sack.2.map some ++ [none], hfull⟩

/-- **Pushdown Gremlin = Context-Free Languages (Converse, `main.tex:531`)**: Every
finite-syntax LIFO `PushdownForkStep` Gremlin machine with finite control states `Q` and finite
stack alphabet `Γ` over a finite input alphabet `Symbol` recognizes a `Language.IsContextFree`
language. -/
theorem pushdownGremlin_isContextFree {Symbol Q Γ : Type*}
    [Finite Symbol] [Finite Q] [Finite Γ]
    (prog : PushdownForkStep Q Γ Symbol) (q₀ : Q) (z₀ : Γ) (accept : Set Q) :
    Language.IsContextFree {w : List Symbol |
      ∃ n t_f,
        t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
          [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
        t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept} := by
  classical
  let _ : Fintype Symbol := Fintype.ofFinite Symbol
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype (NFANode prog) := instFintypeNFANode prog
  let _ : Fintype (PState (NFANode prog) Q Symbol) :=
    Fintype.ofEquiv _ (pStateEquiv _ Q Symbol).symm
  have hpda : ((toPDA prog q₀ z₀ accept).accepts).IsPDARecognizable :=
    Language.isPDARecognizable_iff.mpr
      ⟨PState (NFANode prog) Q Symbol, Option Γ, inferInstance, inferInstance,
        toPDA prog q₀ z₀ accept, finite_toPDA_step prog q₀ z₀ accept, rfl⟩
  have heq : (toPDA prog q₀ z₀ accept).accepts = {w : List Symbol |
      ∃ n t_f,
        t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
          [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
        t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept} := by
    ext w; exact toPDA_accepts prog q₀ z₀ accept w
  rw [← heq]
  exact hpda.isContextFree

/-- **Pushdown Gremlin = Context-Free Languages (`↔` Characterization, `main.tex:531`)**: Over a
finite alphabet `Symbol`, a language `L : Language Symbol` is context-free iff it is recognized by a
finite-state, finite-stack `PushdownForkStep` Gremlin traversal machine. -/
theorem pushdownGremlin_iff_isContextFree {Symbol : Type*} [Finite Symbol] (L : Language Symbol) :
    L.IsContextFree ↔
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (prog : PushdownForkStep Q Γ Symbol)
        (q₀ : Q) (z₀ : Γ) (accept : Set Q),
        ∀ w : List Symbol, w ∈ L ↔ ∃ n t_f,
          t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
            [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
          t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept := by
  refine ⟨gremlin_recognizes_cfl, ?_⟩
  rintro ⟨Q, Γ, _, _, prog, q₀, z₀, accept, hspec⟩
  have hEq : L = {w : List Symbol | ∃ n t_f,
      t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
        [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
      t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept} := by
    ext w; exact hspec w
  rw [hEq]
  exact pushdownGremlin_isContextFree prog q₀ z₀ accept

end Papers.arxiv_1508_03843

end
