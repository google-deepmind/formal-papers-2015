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

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Published CFSG & Primitive Permutation Group Prerequisites (Explicit `Prop` Hypotheses)

This module states the five published finite-group / CFSG theorems invoked in Babai's
*Graph Isomorphism in Quasipolynomial Time* (`arXiv:1512.03547v2`) as explicit `: Prop`
hypotheses so the package compiles self-contained under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) against upstream `PaperLib`:

- `ONanScottHyp`: Liebeck–Praeger–Saxl O'Nan–Scott classification theorem (1988).
- `SchreierHyp`: Schreier's conjecture — `Out(S)` is solvable for every finite simple group `S`.
- `AltInvolvementGLHyp`: Wagner (1977) / Feit–Tits (1978) / Kleidman–Liebeck (1990, Prop. 5.3.7)
  linear involvement bound (`Alt(k)` involved in `GL_s(𝔽_p)` with `k ≥ 9` implies `k ≤ s + 2`).
- `JordanLiebeckHyp`: Jordan–Liebeck small-index subgroup theorem for `Alt(n)` and `Sym(n)`
  (Liebeck 1984; Dixon–Mortimer Thm. 5.2A–B), with corollary `jordanLiebeck_smallIndex_sym`.
- `CameronMarotiHyp`: Cameron (1981) / Maróti (2002) primitive permutation group order bound
  (`|G| > n ^ (1 + log₂ n)` for `n > 24` implies `IsAltProductAction G Ω`).
-/

public section

open Pointwise

namespace Papers.arxiv_1512_03547

universe u v

/-- **Liebeck–Praeger–Saxl O'Nan–Scott Classification Theorem** (1988), stated as an explicit
`: Prop` hypothesis. -/
abbrev ONanScottHyp : Prop := MulAction.ONanScottTheoremStatement.{u, v}

/-- **Schreier's Conjecture (CFSG)**: for every finite simple group `S`, the outer automorphism
group `MulAut.OutAut S` is solvable. -/
abbrev SchreierHyp : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], Group.IsSolvable (MulAut.OutAut S)

/-- **Wagner / Feit–Tits / Kleidman–Liebeck Linear Involvement Bound**: if `p` is prime, `9 ≤ k`,
and a subgroup of `GL_s(𝔽_p)` surjects onto `Alt(k)`, then `k ≤ s + 2`. -/
abbrev AltInvolvementGLHyp : Prop :=
  ∀ {p s k : ℕ}, p.Prime → 9 ≤ k →
    ∀ (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin s → ZMod p)))
      (φ : H →* alternatingGroup (Fin k)),
      Function.Surjective φ → k ≤ s + 2

/-- **Jordan–Liebeck Small-Index Subgroup Theorem** (Liebeck 1984; Dixon–Mortimer Thm. 5.2A–B)
on `Fin n`: for `9 ≤ n`, `1 ≤ t`, `4 * t ≤ n`, every `H ≤ Sym(Fin n)` with
`|Alt(Fin n) : H ∩ Alt(Fin n)| < C(n, t)` is sandwiched between `Alt(Fin n)_(T)` and
`Sym(Fin n)_T` for some `T : Finset (Fin n)` with `#T < t`. -/
abbrev JordanLiebeckHyp : Prop :=
  ∀ {n t : ℕ}, 9 ≤ n → 1 ≤ t → 4 * t ≤ n →
    ∀ (H : Subgroup (Equiv.Perm (Fin n))),
      (H.subgroupOf (alternatingGroup (Fin n))).index < n.choose t →
      ∃ T : Finset (Fin n), T.card < t ∧
        alternatingGroup (Fin n) ⊓ fixingSubgroup (Equiv.Perm (Fin n)) (T : Set (Fin n)) ≤ H ∧
        H ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) T

/-- Specialization of `JordanLiebeckHyp` to `H.index < n.choose t` in `Sym(Fin n)`. -/
theorem jordanLiebeck_smallIndex_sym (hJL : JordanLiebeckHyp) {n t : ℕ}
    (hn : 9 ≤ n) (ht : 1 ≤ t) (h4t : 4 * t ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hidx : H.index < n.choose t) :
    ∃ T : Finset (Fin n), T.card < t ∧
      alternatingGroup (Fin n) ⊓ fixingSubgroup (Equiv.Perm (Fin n)) (T : Set (Fin n)) ≤ H ∧
      H ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) T := by
  classical
  have hle : (H.subgroupOf (alternatingGroup (Fin n))).index ≤ H.index := by
    let f : alternatingGroup (Fin n) ⧸ H.subgroupOf (alternatingGroup (Fin n)) →
        Equiv.Perm (Fin n) ⧸ H :=
      Quotient.lift (fun a : alternatingGroup (Fin n) ↦ ((a : Equiv.Perm (Fin n)) :
          Equiv.Perm (Fin n) ⧸ H)) fun a₁ a₂ h ↦ by
        have hrel : a₁⁻¹ * a₂ ∈ H.subgroupOf (alternatingGroup (Fin n)) :=
          QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.eq.mpr hrel
    have hf : Function.Injective f := by
      intro q₁ q₂ heq
      induction q₁ using QuotientGroup.induction_on with
      | H a₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H a₂ =>
          change ((a₁ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) ⧸ H) =
            ((a₂ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) ⧸ H) at heq
          rw [QuotientGroup.eq] at heq ⊢
          exact heq
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  exact hJL hn ht h4t H (lt_of_le_of_lt hle hidx)

/-- **Cameron–Maróti Primitive Group Order Bound** (Cameron 1981; Maróti 2002): every finite
faithful primitive permutation group `(G, Ω)` of degree `n > 24` with `|G| > n ^ (1 + log₂ n)`
is a Cameron group (`MulAction.IsAltProductAction G Ω`). -/
abbrev CameronMarotiHyp : Prop :=
  ∀ (G : Type u) (Ω : Type v) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] [MulAction.IsPreprimitive G Ω],
    24 < Nat.card Ω →
    (Nat.card Ω : ℝ) ^ (1 + Real.logb 2 (Nat.card Ω : ℝ)) < (Nat.card G : ℝ) →
    MulAction.IsAltProductAction G Ω

end Papers.arxiv_1512_03547
